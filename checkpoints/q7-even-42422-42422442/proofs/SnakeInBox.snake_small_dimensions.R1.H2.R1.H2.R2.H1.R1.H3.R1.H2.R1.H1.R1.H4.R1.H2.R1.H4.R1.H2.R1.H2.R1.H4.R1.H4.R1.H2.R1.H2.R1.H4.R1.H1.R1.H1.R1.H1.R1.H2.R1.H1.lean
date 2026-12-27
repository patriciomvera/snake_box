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
private def s31851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 101716168335525) (lf 1117024662070427760) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528773) (lf 9371954891426951331886) (lf 4899528773) (lf 4899528773)) (lf 136905372803273)) (node (node (lf 92918464454789) (lf 3309943) (lf 92918464454789) (lf 92918464454789)) (node (lf 92487031301390908245950482) (lf 9150539902853831098384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7584096273) (lf 118756383326216) (lf 7584096273) (lf 7584096273)) (lf 1974385)) (node (node (lf 1140957193) (lf 13087801408) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 12080218164) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043081) (lf 91269531746326) (lf 136903762043081) (lf 136903762043081)) (lf 140204444672215)) (node (node (lf 15101075615) (lf 1080971124496269356) (lf 15101075615) (lf 15101075615)) (node (lf 16980091053) (lf 6715371534432717832222) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 134156257230956) (lf 1990885) (lf 1990885)) (lf 140204243271902))) (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 95667175669776) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 9371954894725486215220) (lf 119310502125765) (lf 119310502125765)) (lf 1941613)) (node (node (lf 909820592747806859) (lf 3408255) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64325255864341) (lf 117658348077086) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 91268860657676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16309182643)) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 138550679928886) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810643) (lf 127554355527716) (lf 1810643) (lf 1810643)) (lf 9372063017957162926262)) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 1144001175227039774) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 135252279214136) (lf 7852630117) (lf 7852630117)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 9371657637358869921808) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 1135012667535753280) (lf 5167996939) (lf 5167996939)) (lf 139104127639725)) (node (node (lf 774698310208405636) (lf 107212048007184) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915996881045) (lf 131952670539816) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 9002686729286012026900) (lf 48934106488855) (lf 48934106488855)) (lf 139104664576213)) (node (node (lf 30238650327059) (lf 17046986878) (lf 30238650327059) (lf 30238650327059)) (node (lf 1116994424628740264) (lf 136352864600136) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1024093) (lf 118758396592166) (lf 1024093) (lf 1024093)) (lf 136905775554777)) (node (node (lf 8412526040113757855906) (lf 1135012667535679552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559225) (lf 8855337967672552390696) (lf 12953559225) (lf 12953559225)) (lf 7047274567) (lf 3227927))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 9371756716550672252944) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040648847) (lf 1144046255204073548) (lf 16040648847) (lf 16040648847)) (lf 140203907735787)) (node (node (lf 9731956875) (lf 11543085091) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258007) (lf 139649520484396) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 134150351650836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9150688575524852891828)) (node (node (lf 156136825323532) (lf 1144003926154002462) (lf 156136825323532) (lf 156136825323532)) (node (lf 1548349) (lf 123159664394326) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 108864805060676) (lf 1827031) (lf 1827031)) (lf 1711436585663037532)) (node (node (lf 8486285992611741450374) (lf 138549404860492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111478853765) (lf 1008900880974053420) (lf 117111478853765) (lf 117111478853765)) (lf 1908841) (lf 3260709)))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 1144046259834699888) (lf 101716168319113) (lf 101716168319113)) (node (lf 5973286983) (lf 8855301945472603127860) (lf 5973286983) (lf 5973286983)) (lf 9150666052579048063176)) (node (node (lf 756683911430455428) (lf 3539321) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12282388627) (lf 9298239956233342550032) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 9002839845076273135624) (lf 14430150867) (lf 14430150867)) (lf 132507124990184)) (node (node (lf 9731940489) (lf 622627) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 131953475846196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 135249997512726) (lf 136904298930377) (lf 136904298930377)) (lf 136905775308983)) (node (node (lf 15033958558) (lf 1135001672419401772) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 7379472335485979164702) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 135256305746036) (lf 1990887) (lf 1990887)) (lf 1148553160883421374))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 109960827043856) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 1080963973643862070) (lf 119310502125705) (lf 119310502125705)) (lf 59930564993069)) (node (node (lf 5167489035) (lf 3539327) (lf 5167489035) (lf 5167489035)) (node (lf 93091568025198314593222676) (lf 138549069316126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 1146892) (lf 134704738771141) (lf 134704738771141)) (lf 68727329415253)) (node (node (lf 5704425477) (lf 16107462768) (lf 5704425477) (lf 5704425477)) (node (lf 106115288719541) (lf 116561118134336) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 7231952429390097743908) (lf 1728715) (lf 1728715)) (lf 66528440393817)) (node (node (lf 88255274378863047984037892) (lf 1008906378532012067) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 8264916056523206393896) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 129755526299716) (lf 15906709733) (lf 15906709733)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 8855211853688846254096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167996997) (lf 1144024264971223112) (lf 5167996997) (lf 5167996997)) (lf 139104127590573)) (node (node (lf 94567664820356) (lf 963877532305375248) (lf 94567664820356) (lf 94567664820356)) (node (lf 9002857885867424759972) (lf 95669054717996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 6789140490831622602772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104933028053)) (node (node (lf 10256777031044682629126) (lf 783713201077731358) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499763) (lf 14362001484) (lf 499763) (lf 499763)) (node (lf 138553499295956) (lf 7231952430489609371686) (lf 138553499295956) (lf 138553499295956)) (lf 136905775325369)) (node (node (lf 1368103) (lf 1080973874818842696) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 8855392010868080934952) (lf 614467) (lf 614467)) (lf 7986798631) (lf 3440925))) (node (node (node (lf 13355835527) (lf 3309923) (lf 13355835527) (lf 13355835527)) (node (lf 131404458746023) (lf 7822284257551779889168) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528078) (lf 9372081028500401651824) (lf 130856783528078) (lf 130856783528078)) (lf 16175194343)) (node (node (lf 96217938927759) (lf 11678277678) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855638) (lf 109962840309806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 101165002326036) (lf 66526426882133) (lf 66526426882133)) (lf 69827109511255)) (node (node (lf 1302559) (lf 819747502097350696) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 139652339056726) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 134153572876356) (lf 1826975) (lf 1826975)) (lf 14020088509751603462204)) (node (node (lf 31338833174565) (lf 139646433067075) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 8855392013067104190508) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66527500509225) (lf 3457321)))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 828755251310133384) (lf 1144050655733727352) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 8855337974269622157364) (lf 57729259986953) (lf 57729259986953)) (lf 9150666052578913616040)) (node (node (lf 900812294115631236) (lf 3391869) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1482805) (lf 94568603549726) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 118756383326216) (lf 14430134419) (lf 14430134419)) (lf 16175186152)) (node (node (lf 5570207763) (lf 14228414548) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 105565330604086) (lf 35737953558581) (lf 35737953558581)) (node (lf 1117015867454570696) (lf 107762206408726) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 140204310323415)) (node (node (lf 303139) (lf 1135002774548742190) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 8855220868584682405918) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 7969876246530466807864) (lf 1925315) (lf 1925315)) (lf 3219847))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 123154966773776) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 9298167919530025418806) (lf 128107668906121) (lf 128107668906121)) (lf 62129722466349)) (node (node (lf 42334217707533) (lf 9664225296) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 98967321215016) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 118756651761676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528305913909)) (node (node (lf 117110136283269) (lf 16644333688) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 136352327729216) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321741) (lf 101166076067876) (lf 6510321741) (lf 6510321741)) (lf 66528306077753)) (node (node (lf 95119098552453) (lf 1116992774085738550) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 8855247895680004816936) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 134154915053656) (lf 16443613413) (lf 16443613413)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3391835) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 8855220860888101011472) (lf 1433647) (lf 1433647)) (node (lf 7315497029) (lf 963886874261880908) (lf 7315497029) (lf 7315497029)) (lf 1135037413930598572)) (node (node (lf 25840603750411) (lf 1116999919636250640) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424645268) (lf 109962706092076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 6789149498030877360148) (lf 119311441649815) (lf 119311441649815)) (lf 136905641074869)) (node (node (lf 100615985488007) (lf 86866519416862) (lf 100615985488007) (lf 100615985488007)) (node (lf 1414164371881738282) (lf 16912449612) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510338079) (lf 118758396592166) (lf 6510338079) (lf 6510338079)) (lf 136904835801273)) (node (node (lf 100617059377319) (lf 116559171977292) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 810742496027377708) (lf 1663171) (lf 1663171)) (lf 15638257863) (lf 3359007))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 8855337954478412857360) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583932489) (lf 7305577260705321746440) (lf 7583932489) (lf 7583932489)) (lf 16175194287)) (node (node (lf 10671480967) (lf 12080144436) (lf 10671480967) (lf 10671480967)) (node (lf 105015777091751) (lf 123156980039726) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 8560262109091584475156) (lf 66526963769429) (lf 66526963769429)) (lf 69826975162455)) (node (node (lf 1288081174635470862) (lf 819749701120606252) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 499757) (lf 139653010145376) (lf 499757) (lf 499757)) (node (lf 1585320401457348696) (lf 1622086) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139104060407996)) (node (node (lf 57728185999399) (lf 1135023665269669972) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 8264952088618760306734) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 136904835915977) (lf 3391789)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 1044936279962452104) (lf 1144052856904466556) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 8855392017465150701620) (lf 48933166948361) (lf 48933166948361)) (lf 15906726059)) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 105563719991326) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 81373255860236) (lf 64327403610181) (lf 64327403610181)) (lf 16577896691)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 117659958689846) (lf 66524816023607) (lf 66524816023607)) (node (lf 778323) (lf 91270471270436) (lf 778323) (lf 778323)) (lf 9372063017957968363734)) (node (node (lf 1351843) (lf 954870335466537012) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 8264961087021922041886) (lf 8523341855) (lf 8523341855)) (node (lf 1597603) (lf 127555697705016) (lf 1597603) (lf 1597603)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238057828838834188) (lf 139647641436176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560262138234951729288) (lf 8855337980866691924032) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68726792233005)) (node (node (lf 5167751181) (lf 878297594512916496) (lf 5167751181) (lf 5167751181)) (node (lf 103916265447573) (lf 11274911784) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1163278) (lf 1761367) (lf 1761367)) (lf 112434676543674628493180980)) (node (node (lf 954862087049461892) (lf 16912769148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614280873) (lf 116561655005256) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369941) (lf 118758262374436) (lf 8389369941) (lf 8389369941)) (lf 13872496543863466033208)) (node (node (lf 99517413499013) (lf 1144014371850010678) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 8855301938875533361192) (lf 175926223028284) (lf 175926223028284)) (lf 16443547813) (lf 3277077))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 7084360451406527102992) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 1080987063388209228) (lf 16040681671) (lf 16040681671)) (lf 69826572574767)) (node (node (lf 9961448981879765196810) (lf 10940039198) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424767508519) (lf 123156845821996) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 101165002326036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 134705544077493)) (node (node (lf 963857191810515078) (lf 1080950779504255006) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 131955623329876) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 129754720993336) (lf 15101321431) (lf 15101321431)) (lf 9187586568371679461560)) (node (node (lf 100617059360903) (lf 123158389325900) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 8855301941074556616748) (lf 46734412128261) (lf 46734412128261)) (lf 16040911015) (lf 3490079))) (node (node (node (lf 79791760605864921497911300) (lf 3195253) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 1080943082922934288) (lf 1466419) (lf 1466419)) (node (lf 7583932433) (lf 91268592222216) (lf 7583932433) (lf 7583932433)) (lf 140203773452463)) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 139649654702126) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764553) (lf 6125057705276382412822) (lf 119311441764553) (lf 119311441764553)) (lf 140204444672243)) (node (node (lf 12819095695) (lf 107213927055404) (lf 12819095695) (lf 12819095695)) (node (lf 12953559213) (lf 138555109113976) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 134154915053656) (lf 843877) (lf 843877)) (lf 1720444884563640382)) (node (node (lf 57727112224777) (lf 1135024766928781398) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 9298059828740921819182) (lf 15503909063) (lf 15503909063)) (lf 132506789388457) (lf 3457327))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 1135039058432458864) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (lf 136905372803241)) (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282405043) (lf 9298113855443775946768) (lf 12282405043) (lf 12282405043)) (node (lf 1513271052548505616) (lf 127552476479496) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 7584211053)) (node (node (lf 79724190736521) (lf 13423108168) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 116560312827956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 101165136543766) (lf 123709622493385) (lf 123709622493385)) (lf 140204444672183)) (node (node (lf 15101075601) (lf 1116987276527599660) (lf 15101075601) (lf 15101075601)) (node (lf 1135012671898681516) (lf 7822176178857304195102) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876163) (lf 135255768875116) (lf 1876163) (lf 1876163)) (lf 140204243271870))) (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 98965710602256) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 9372062981116543303732) (lf 128106595147973) (lf 128106595147973)) (lf 68727060930667)) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 123155906297886) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 6789149493632830849036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1108019665060905138)) (node (node (lf 3556941843) (lf 15033172035) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023593) (lf 139650191573046) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 129753378816036) (lf 1810635) (lf 1810635)) (lf 9372058511608756486326)) (node (node (lf 29140078370853) (lf 1144013272338382900) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 9371909846634584522782) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 108864805060676) (lf 7852564549) (lf 7852564549)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 6420241635954756255760) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328511995280900106) (lf 8855392024062220468288) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 139104396091621)) (node (node (lf 79174300680324) (lf 954852740864573456) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702859460773) (lf 136350717116456) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254295) (lf 9076473705580984451092) (lf 65426915254295) (lf 65426915254295)) (lf 139104664576181)) (node (node (lf 47830836371475) (lf 17046683715) (lf 47830836371475) (lf 47830836371475)) (node (lf 1116998273120780456) (lf 138551887888456) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101305045) (lf 127554489745446) (lf 15101305045) (lf 15101305045)) (lf 136905775554745)) (node (node (lf 8412490009117514285188) (lf 109964249628744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 9298059825442386935848) (lf 106115624304824) (lf 106115624304824)) (lf 7986864231) (lf 3277079))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 7379517363785671557136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130856783528134) (lf 9372062998708729348180) (lf 130856783528134) (lf 130856783528134)) (lf 16175194347)) (node (node (lf 87420906365063) (lf 11544059948) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633159703) (lf 98967723868206) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1212436) (lf 1777753) (lf 1777753)) (lf 9298262528114529304756)) (node (node (lf 156136825651220) (lf 1144021518340046878) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362575925) (lf 131955757547606) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 118760409858116) (lf 17114587351) (lf 17114587351)) (lf 1711436585663037500)) (node (node (lf 8486322021408760414342) (lf 138546787221571) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377182341) (lf 1080958476085723180) (lf 125908377182341) (lf 125908377182341)) (lf 66528037642313) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 1135043456478969976) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028807) (lf 900818886621462580) (lf 7047028807) (lf 7047028807)) (lf 9150666052579048063144)) (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16308953267) (lf 9372026932528314974224) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 101164197019656) (lf 16309199059) (lf 16309199059)) (lf 132507124990184)) (node (node (lf 79724123619464) (lf 1335372) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 136351522422836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638600) (lf 1228822) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 140204310421719)) (node (node (lf 123158188507280) (lf 1144008874291871788) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362592287) (lf 7379481342685233922078) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1998964) (lf 1892547) (lf 1892547)) (lf 3162371))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 9664299024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 8855392018564662329398) (lf 128106595147913) (lf 128106595147913)) (lf 68727060930661)) (node (node (lf 1140957189) (lf 1335363) (lf 1140957189) (lf 1140957189)) (node (lf 101716973740197) (lf 139648580960286) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470204565) (lf 101164465455116) (lf 134704470204565) (lf 134704470204565)) (lf 68727329415221)) (node (node (lf 5704687637) (lf 16107044931) (lf 5704687637) (lf 5704687637)) (node (lf 101717107974313) (lf 117660629778496) (lf 101717107974313) (lf 101717107974313)) (node (lf 122060556353738) (lf 7305739405685070168100) (lf 122060556353738) (lf 122060556353738)) (lf 66528440393785)) (node (node (lf 88255274414891845003001860) (lf 1008906378532118582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 8855211866882985787432) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 134153572876356) (lf 16443580645) (lf 16443580645)) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674252) (lf 9297933711458680799248) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7315497035) (lf 8855392028460266979400) (lf 7315497035) (lf 7315497035)) (lf 1135039063399416036)) (node (node (lf 1171471) (lf 1080953530431176720) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 98967589650476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 8560027921910960783380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104933028021)) (node (node (lf 10256777044238822162438) (lf 878297595452440606) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499755) (lf 15033172044) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 7305739406784581795878) (lf 1826911) (lf 1826911)) (lf 136905641238745)) (node (node (lf 30239724216359) (lf 1135017065582231619) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 8265105207707556298792) (lf 680003) (lf 680003)) (lf 6912794663) (lf 3473693))) (node (node (node (lf 11208417415) (lf 3342691) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 9150449830861283524624) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 76974940848136) (lf 130856783495310) (lf 130856783495310)) (lf 132507192058031)) (node (node (lf 10671497359) (lf 11677491246) (lf 10671497359) (lf 10671497359)) (node (lf 101717107957927) (lf 11677564974) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 7305793440084505690132) (lf 53332287348809) (lf 53332287348809)) (lf 69827109511223)) (node (node (lf 1288063580368977934) (lf 1134999476013858856) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4094074925) (lf 131956428636256) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 1605700) (lf 17114587295) (lf 17114587295)) (lf 139104597410012)) (node (node (lf 22542605918217) (lf 139651063988300) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 8265105209906579554348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136905372803303) (lf 3244331)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 1144050657881211000) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5973286981) (lf 9298059832039456702516) (lf 5973286981) (lf 5973286981)) (lf 7449976939)) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 95668115193886) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 127552476479496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16175169768)) (node (node (lf 3422740499) (lf 14227767363) (lf 3422740499) (lf 3422740499)) (node (lf 31339772813353) (lf 109963377180726) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454554312) (lf 118757322850326) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140204310323383)) (node (node (lf 319523) (lf 1144021519413788718) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 9150368773764572102686) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 107764488110136) (lf 1925283) (lf 1925283)) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3227975) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 131951059927056) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874296258756) (lf 9371954895824997842998) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 68726792429645)) (node (node (lf 3020005381) (lf 13087408144) (lf 3020005381) (lf 3020005381)) (node (lf 134702322573477) (lf 100066832859176) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 91268994875406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329300533)) (node (node (lf 98966046916740) (lf 16643981379) (lf 98966046916740) (lf 98966046916740)) (node (lf 136901614297257) (lf 138551351017536) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389402717) (lf 7305793448880598712356) (lf 8389402717) (lf 8389402717)) (lf 66528305946681)) (node (node (lf 125905692598437) (lf 1116992771199623222) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187619047702584) (lf 7379517376979811090472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 135254426697816) (lf 15906676933) (lf 15906676933)) (lf 3211535))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 9150368766067990708240) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167947789) (lf 1008922871206674508) (lf 5167947789) (lf 5167947789)) (lf 1957999)) (node (node (lf 25840603750407) (lf 1134996725959720976) (lf 25840603750407) (lf 25840603750407)) (node (lf 1499191) (lf 11543347244) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 7231871355800711905300) (lf 135804250415255) (lf 135804250415255)) (lf 139104664461525)) (node (node (lf 118208171532423) (lf 107212987531294) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 17046683724) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 107764488110136) (lf 8523604055) (lf 8523604055)) (lf 1121531563521933528)) (node (node (lf 96218610196615) (lf 116561319460940) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (lf 15638257831) (lf 3408159))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 9150485859658302554128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5167980561) (lf 90169080578056) (lf 5167980561) (lf 5167980561)) (lf 17114718443)) (node (node (lf 11745222791) (lf 12214255651) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091735) (lf 131953073193006) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 118757188632596) (lf 66526426865737) (lf 66526426865737)) (lf 69826975162423)) (node (node (lf 10671546511) (lf 900814494413422636) (lf 10671546511) (lf 10671546511)) (node (lf 8389107757) (lf 136355548954736) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 127557845188696) (lf 15101321433) (lf 15101321433)) (lf 1139544861982818492)) (node (node (lf 57727112241161) (lf 1080981571400237142) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 819750794793762862) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136904835915945) (lf 3457325)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 86871082516496) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 8855401024664405458996) (lf 57729259970569) (lf 57729259970569)) (lf 16040943819)) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 109961766567966) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 90169349013516) (lf 48933972254741) (lf 48933972254741)) (lf 16443662547)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 123157516910646) (lf 66524279136297) (lf 66524279136297)) (node (lf 680011) (lf 101166076067876) (lf 680011) (lf 680011)) (lf 9372063017957968363702)) (node (node (lf 1368227) (lf 963869287243235380) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 9371765731446508404766) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 129754720993336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 6715326490739862650896) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 9298059838636526469184) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 110016382146554406048989228)) (node (node (lf 81000834017446539126980612) (lf 810737552788455440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702859493557) (lf 116559507521576) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254355) (lf 6051207677487115059220) (lf 65426915254355) (lf 65426915254355)) (lf 139104933028083)) (node (node (lf 954862087049461892) (lf 16912449603) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184553) (lf 117661166649416) (lf 136902151184553) (lf 136902151184553)) (node (lf 761941) (lf 129753378816036) (lf 761941) (lf 761941)) (lf 13872496543862660726840)) (node (node (lf 125906229502117) (lf 107215269232704) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028280) (lf 900812289551695912) (lf 175926223028280) (lf 175926223028280)) (lf 15369543845) (lf 3293461))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 7379508356586416799760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13624729743) (lf 1117015860944044108) (lf 13624729743) (lf 13624729743)) (lf 69826438324271)) (node (node (lf 9961448981879765196806) (lf 10603749406) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424767508503) (lf 131952938975276) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 127553281785876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298276040563618513108)) (node (node (lf 963870386419851410) (lf 1080971123556745246) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 136353669906516) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 130854232637496) (lf 1843423) (lf 1843423)) (lf 1121531562716496056)) (node (node (lf 127005875364007) (lf 131952334995532) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 9298023798844391161900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781959) (lf 3522847))) (node (node (node (lf 9740205152083120300038) (lf 3277173) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 1116971880478769168) (lf 3691421747) (lf 3691421747)) (node (lf 7584096329) (lf 101164197019656) (lf 7584096329) (lf 7584096329)) (lf 16040911023)) (node (node (lf 9346855575561) (lf 12885426211) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669463) (lf 100067638165556) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043093) (lf 90170020102166) (lf 136903762043093) (lf 136903762043093)) (lf 136905775538391)) (node (node (lf 999903581552427150) (lf 954857689941966892) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16980123837) (lf 139654620758136) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1769560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1720444884563509310)) (node (node (lf 57728185999369) (lf 1144031964036055126) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430036103) (lf 1144009971320061998) (lf 14430036103) (lf 14430036103)) (lf 136904835899593) (lf 3227955))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 90119) (lf 90119)) (node (lf 128105521160359) (lf 1135039055815114819) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 7822239241346715402292) (lf 57729259987013) (lf 57729259987013)) (lf 132506789159081)) (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 12148170899) (lf 9371900831738748370960) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890715664) (lf 1114120) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 1657386792662171752)) (node (node (lf 9731956877) (lf 13422362691) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 117659824472116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 127553416003606) (lf 136904298930389) (lf 136904298930389)) (lf 136905775440087)) (node (node (lf 12886196368) (lf 1116987273641484332) (lf 12886196368) (lf 12886196368)) (node (lf 1564735) (lf 8264898036627138740254) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1933420) (lf 1876131) (lf 1876131)) (lf 140204243140798))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 100065222246416) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 864791189114060854) (lf 110514274869385) (lf 110514274869385)) (lf 68726792478797)) (node (node (lf 1140957195) (lf 3473791) (lf 1140957195) (lf 1140957195)) (node (lf 93091568025198314593337380) (lf 131951999451166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 101164465455116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 5704425491) (lf 15033983072) (lf 5704425491) (lf 5704425491)) (node (lf 11511308765289750364200) (lf 109964048269376) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827027) (lf 130852890460196) (lf 1827027) (lf 1827027)) (lf 2039929)) (node (node (lf 29140078338053) (lf 100066497495094) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 9372026940224896368670) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 118760409858116) (lf 7852564517) (lf 7852564517)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 7379472327789397770256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 8855446067257749012544) (lf 1925323) (lf 1925323)) (lf 132507057823917)) (node (node (lf 94567664820362) (lf 954870333050617872) (lf 94567664820362) (lf 94567664820362)) (node (lf 134702859460757) (lf 138549740404776) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426781003799) (lf 6125057704176870785044) (lf 65426781003799) (lf 65426781003799)) (lf 134706483601589)) (node (node (lf 47830836371463) (lf 17047249022) (lf 47830836371463) (lf 47830836371463)) (node (lf 1116998273120764072) (lf 139651399532616) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16980386013) (lf 135251071254566) (lf 16980386013) (lf 16980386013)) (lf 136905775456473)) (node (node (lf 8412526037914533249156) (lf 963880277192015907) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 9371846801737359360040) (lf 565315) (lf 565315)) (lf 7449927751) (lf 3375389))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943849737030778894) (lf 819734302119346192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122059348295822) (lf 9150666047623862812768) (lf 122059348295822) (lf 122059348295822)) (lf 132507192090799)) (node (node (lf 96216999387271) (lf 11543273516) (lf 96216999387271) (lf 96216999387271)) (node (lf 93694038668630720082395158) (lf 100067235512366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 7231952420594004721684) (lf 53332287348821) (lf 53332287348821)) (lf 9298276040562678857908)) (node (node (lf 156136825651212) (lf 774711505823563816) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362575917) (lf 136353804124246) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 127556503011396) (lf 14967038111) (lf 14967038111)) (lf 1711436585662906428)) (node (node (lf 8486322024707295297670) (lf 138551552344140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276696404162) (lf 1135001672419475500) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 66528037642281) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 1135043453861691459) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899528713) (lf 7822320306140008218676) (lf 4899528713) (lf 4899528713)) (lf 9150634525732254580904)) (node (node (lf 900812293645844612) (lf 3219847) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308920467) (lf 9372062961325334003728) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 107761266884616) (lf 14295916691) (lf 14295916691)) (lf 132507124990184)) (node (node (lf 1543675923) (lf 622659) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 138550545711156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570708) (lf 9076626829067826954262) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 140204310421687)) (node (node (lf 15033958544) (lf 819750800632234030) (lf 15033958544) (lf 15033958544)) (node (lf 8523358271) (lf 783713201681711134) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 2015350) (lf 1892515) (lf 1892515)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 116557896908816) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 9371909859828724056118) (lf 128107668906181) (lf 128107668906181)) (lf 68727060930637)) (node (node (lf 3020038157) (lf 9663963152) (lf 3020038157) (lf 3020038157)) (node (lf 101716973740181) (lf 94569274638376) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406084) (lf 7969876222341210996748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867093)) (node (node (lf 10182981059645083369476) (lf 16107724912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614297269) (lf 123158187999296) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 7969822192339821985828) (lf 1810525) (lf 1810525)) (lf 66528440295481)) (node (node (lf 88255274414894044026257412) (lf 1080963977066709046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 8264925063722461151272) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 118760544075846) (lf 15638241477) (lf 15638241477)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 6641611572038928285712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996941) (lf 8855401035659521736776) (lf 5167996941) (lf 5167996941)) (lf 9298240007368016167084)) (node (node (lf 17043571204103) (lf 1080971122617221136) (lf 17043571204103) (lf 17043571204103)) (node (lf 9002839869819446395028) (lf 100067101294636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415315) (lf 8707601874500905631764) (lf 135804250415315) (lf 135804250415315)) (lf 136905641205973)) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 16107044940) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 101166210285606) (lf 6510338135) (lf 6510338135)) (lf 136905641238713)) (node (node (lf 30239724199943) (lf 1135017070347386952) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 8855446054063609479208) (lf 1614019) (lf 1614019)) (lf 16040927463) (lf 3490077))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 900799095412162576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978770662473870) (lf 81372987424776) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17114734831)) (node (node (lf 11745239183) (lf 12080021539) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957911) (lf 116559910174766) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 7969876226739257507860) (lf 66526963769431) (lf 66526963769431)) (lf 66528440148023)) (node (node (lf 1288081172555022350) (lf 1135014319756378152) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 499765) (lf 136354475212896) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 127556637229126) (lf 1843297) (lf 1843297)) (lf 139104597409980)) (node (node (lf 57727112241189) (lf 1117009266760155220) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276495052932) (lf 8855446056262632734764) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132506789404873) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 1144052854756982908) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047028805) (lf 9371846808334429126708) (lf 7047028805) (lf 7047028805)) (lf 16040960235)) (node (node (lf 2885804043) (lf 3441021) (lf 2885804043) (lf 2885804043)) (node (lf 31339638579221) (lf 98966650126366) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 134149546344456) (lf 1744981) (lf 1744981)) (lf 7986913395)) (node (node (lf 5570224147) (lf 14228676692) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136309) (lf 12214435894) (lf 66524279136309) (lf 66524279136309)) (node (lf 778333) (lf 135249997512726) (lf 778333) (lf 778333)) (lf 140204310192311)) (node (node (lf 352291) (lf 819754099167117364) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 9371729702649489375262) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 108863999754296) (lf 1990851) (lf 1990851)) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 136349106503696) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 972888033719779464) (lf 900825483691229248) (lf 972888033719779464) (lf 972888033719779464)) (lf 68726792429613)) (node (node (lf 5167489029) (lf 878288798419763216) (lf 5167489029) (lf 5167489029)) (node (lf 134702322573461) (lf 105564391079976) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 101164599672846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329169461)) (node (node (lf 116558232961156) (lf 16644595832) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288703145) (lf 139650862661696) (lf 106115288703145) (lf 106115288703145)) (node (lf 794717) (lf 7969876235535350530084) (lf 794717) (lf 794717)) (lf 13872496543863466164312)) (node (node (lf 99517145063557) (lf 1135007172595253302) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 8264961092519480180776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 135255500439656) (lf 15906676901) (lf 15906676901)) (lf 3244303))) (node (node (node (lf 4764852231) (lf 3539291) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810471) (lf 9297942718657935556624) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315496973) (lf 1080980466318344268) (lf 7315496973) (lf 7315496973)) (lf 69826572574823)) (node (node (lf 9961376916589078724614) (lf 1135014318145765392) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 65424767508531) (lf 116559775957036) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116066455) (lf 9002758786880050085908) (lf 135804116066455) (lf 135804116066455)) (lf 139104664461493)) (node (node (lf 118209782210711) (lf 954870333990141982) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 117661971955796) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 118759604551736) (lf 6376054815) (lf 6376054815)) (lf 1121531563521933496)) (node (node (lf 127005338443943) (lf 117658683621452) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 9371765739143089799212) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527) (lf 3440927))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 1071961176664227982) (lf 9298059812248247402512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096333) (lf 90169080578056) (lf 7584096333) (lf 7584096333)) (lf 16040943791)) (node (node (lf 11745353871) (lf 12215148598) (lf 11745353871) (lf 11745353871)) (node (lf 135802505339063) (lf 136351119769646) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 127553281785876) (lf 66526963769417) (lf 66526963769417)) (lf 69826975031351)) (node (node (lf 12819095703) (lf 900827139401121836) (lf 12819095703) (lf 12819095703)) (node (lf 1024061) (lf 138554572243056) (lf 1024061) (lf 1024061)) (node (lf 15101305049) (lf 129756868477016) (lf 15101305049) (lf 15101305049)) (lf 2089087)) (node (node (lf 31338833158153) (lf 1117010366271782998) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430052551) (lf 8264961095818015064110) (lf 14430052551) (lf 14430052551)) (lf 136905372803301) (lf 3359023)))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 92368640737296) (lf 3154485291) (lf 3154485291)) (node (lf 5973286921) (lf 8855446060660679245876) (lf 5973286921) (lf 5973286921)) (lf 16040943787)) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 10603823134) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 6789140486433576091660) (lf 64327403610133) (lf 64327403610133)) (lf 16443662515)) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 131953610063926) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558297154291384394) (lf 108862657576996) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 9372063017957968232630)) (node (node (lf 1400995) (lf 1116991674574110772) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 8855337962174994251806) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 130854232637496) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 7822131135164449013776) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 1080969471202000960) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104396091627)) (node (node (lf 95117487743115) (lf 819744752043212816) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 117659019165736) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 6124994653782087483412) (lf 48934106587159) (lf 48934106587159)) (lf 136905641320661)) (node (node (lf 116560313360516) (lf 16913031292) (lf 116560313360516) (lf 116560313360516)) (node (lf 864792845495992488) (lf 123158724870216) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369933) (lf 134151425392676) (lf 8389369933) (lf 8389369933)) (lf 13872496542763149099064)) (node (node (lf 125906229436549) (lf 954868679756505152) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223011896) (lf 7822320299542938452008) (lf 175926223011896) (lf 175926223011896)) (lf 9003074085041038983332) (lf 3162391))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 7822230214356251344912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681615) (lf 1135030259721961548) (lf 16040681615) (lf 16040681615)) (lf 69826438291503)) (node (node (lf 87420906365067) (lf 13087522846) (lf 87420906365067) (lf 87420906365067)) (node (lf 30239992635415) (lf 136350985551916) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 129752305074196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9298276040563618513076)) (node (node (lf 963870385950048390) (lf 1134993975838007326) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 138552693194836) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 135252279214136) (lf 17114603743) (lf 17114603743)) (lf 1121530463204868280)) (node (node (lf 6715398561535624495238) (lf 131954482479180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 8855337969871575646252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927) (lf 3195173))) (node (node (node (lf 9740205152083120300036) (lf 3309941) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3557187603) (lf 1134986279256686608) (lf 3557187603) (lf 3557187603)) (node (lf 6510157841) (lf 107761266884616) (lf 6510157841) (lf 6510157841)) (lf 17114718383)) (node (node (lf 1140973581) (lf 12886237248) (lf 1140973581) (lf 1140973581)) (node (lf 100617327796375) (lf 105565196386356) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 9002749780780306956310) (lf 123709622509769) (lf 123709622509769)) (lf 136905775538359)) (node (node (lf 12953313425) (lf 963864889196724268) (lf 12953313425) (lf 12953313425)) (node (lf 12685058221) (lf 139654889193596) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 134155988795496) (lf 1892581) (lf 1892581)) (lf 1720444884026638398)) (node (node (lf 10920940896786378440712) (lf 1144031966183538774) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8486466154191170060422) (lf 9371909855430677545006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136904835899561) (lf 3309875))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 1135039060579942512) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 7379562419573154644020) (lf 40136939708425) (lf 40136939708425)) (lf 136904835670185)) (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (node (lf 16308936883) (lf 9150666003643397701648) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 7231952413996934955016) (lf 5839167571) (lf 5839167571)) (lf 132507192107241)) (node (node (lf 9731956873) (lf 13423370312) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 123157382692916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 129752439291926) (lf 136903762026697) (lf 136903762026697)) (lf 136905775440055)) (node (node (lf 15033680016) (lf 1135001675037114412) (lf 15033680016) (lf 15033680016)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1949806) (lf 1925351) (lf 1925351)) (lf 140203706269886))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 105562780467216) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 8855337975369133785142) (lf 128107668906183) (lf 128107668906183)) (lf 68726792478765)) (node (node (lf 3020005387) (lf 3506559) (lf 3020005387) (lf 3020005387)) (node (lf 93091568025198314593337364) (lf 136350046027806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 108861046964236) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 68727597867123)) (node (node (lf 3556941829) (lf 16107044899) (lf 3556941829) (lf 3556941829)) (node (lf 11511308769138242388008) (lf 12885524544) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1827019) (lf 1343524) (lf 1827019) (lf 1827019)) (lf 66528440393833)) (node (node (lf 88253503491431971867082756) (lf 963870386754863158) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 7379472340983537303592) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 127556503011396) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674276) (lf 774698305845559312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 1080973869248512072) (lf 1663115) (lf 1663115)) (lf 139104396091565)) (node (node (lf 94567463469188) (lf 963859940119330832) (lf 94567463469188) (lf 94567463469188)) (node (lf 6936804533563976614036) (lf 139649252048936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 90169885884436) (lf 65426780905495) (lf 65426780905495)) (lf 139104933028069)) (node (node (lf 47832447049751) (lf 878296495940796446) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 14227767372) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 1359910) (lf 16980353237) (lf 16980353237)) (lf 136905775456441)) (node (node (lf 8412526040113556504708) (lf 963880277192015939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 1080956277062467624) (lf 581699) (lf 581699)) (lf 7986798663) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3228003) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 9371765723749927010320) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855441318030) (lf 9298240000213807661152) (lf 130855441318030) (lf 130855441318030)) (lf 140203907735783)) (node (node (lf 9731956871) (lf 11677319203) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855654) (lf 105564793733166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 9076626827968315326484) (lf 48934106603593) (lf 48934106603593)) (lf 2023543)) (node (node (lf 1279072875734794252) (lf 810740302842593320) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 532541) (lf 138552827412566) (lf 532541) (lf 532541)) (node (lf 2089183) (lf 129755526299716) (lf 2089183) (lf 2089183)) (lf 1711436585126035516)) (node (node (lf 1384489) (lf 139648916504652) (lf 1384489) (lf 1384489)) (node (lf 954873085387358340) (lf 8265096202707324796972) (lf 954873085387358340) (lf 954873085387358340)) (lf 62129453998121) (lf 3424553)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 128105521160329) (lf 1135043458626453624) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 7896107282434980642868) (lf 48933166964745) (lf 48933166964745)) (lf 9150666052579047833768)) (node (node (lf 900812294115631238) (lf 3375485) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8929043885775664726162) (lf 92369580261406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 108860778528776) (lf 16309215443) (lf 16309215443)) (lf 16175186156)) (node (node (lf 3422724115) (lf 1597516) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 139650057355316) (lf 1515577) (lf 1515577)) (node (lf 1117012018962530504) (lf 101165136543766) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 135805995245751)) (node (node (lf 1335331) (lf 107214061273134) (lf 1335331) (lf 1335331)) (node (lf 4228309039) (lf 7895990176750040891422) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 7305793459875714990136) (lf 1990891) (lf 1990891)) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 117657408552976) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 8855446061760190873654) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930605)) (node (node (lf 5167521805) (lf 10939924496) (lf 5167521805) (lf 5167521805)) (node (lf 134702591025331) (lf 95668786282536) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117540287063797563540) (lf 107761535320076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867061)) (node (node (lf 117110136283283) (lf 16643981347) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719529) (lf 131954281152576) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321749) (lf 9002839860469435924516) (lf 6510321749) (lf 6510321749)) (lf 66528440164409)) (node (node (lf 99517413531813) (lf 1080971125167358006) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588483047582) (lf 7379508369780556333096) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241445) (lf 129756868477016) (lf 15638241445) (lf 15638241445)) (lf 3178765))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763625100) (lf 6715398548333900709904) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551710733) (lf 9372026963314640552008) (lf 59928551710733) (lf 59928551710733)) (lf 1080994218402152620)) (node (node (lf 25840603766799) (lf 1116982327450206224) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 105564659515436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 91269397528596) (lf 119311441748119) (lf 119311441748119)) (lf 136905641205941)) (node (node (lf 118208171532435) (lf 900827138461597726) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 16643981388) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 107763280150566) (lf 8523620447) (lf 8523620447)) (lf 136905641107641)) (node (node (lf 56628540203047) (lf 1144024269602144328) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 7379508371979579588652) (lf 1630403) (lf 1630403)) (lf 16577798375) (lf 3522845))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 7822320286348798918672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510190665) (lf 7231790284410349322248) (lf 6510190665) (lf 6510190665)) (lf 140203907735727)) (node (node (lf 11745222795) (lf 12080930868) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 117659421818926) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332425) (lf 108861583835156) (lf 53332287332425) (lf 53332287332425)) (lf 69826975260759)) (node (node (lf 1288081174635470870) (lf 810742501865848876) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389107765) (lf 138553498501216) (lf 8389107765) (lf 8389107765)) (node (lf 6510338137) (lf 129755660517446) (lf 6510338137) (lf 6510338137)) (lf 139104597278908)) (node (node (lf 31338833174537) (lf 1117009263874179139) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (lf 132506789404841) (lf 3375405)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 1144052852273938499) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 4899512329) (lf 1080962874132234292) (lf 4899512329) (lf 4899512329)) (lf 15906726091)) (node (node (lf 5033287691) (lf 3473789) (lf 5033287691) (lf 5033287691)) (node (lf 29140480991253) (lf 100066161770526) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 6789041407241773760524) (lf 64327135158293) (lf 64327135158293)) (lf 13651122103080490516530)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 116560447045686) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 91270471270436) (lf 761931) (lf 761931)) (lf 135805189939383)) (node (node (lf 417827) (lf 954862087988478004) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 8264952079822667284510) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 118759604551736) (lf 1990819) (lf 1990819)) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 138548129792016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044945627757707400) (lf 7822320312737077985344) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 59930162339885)) (node (node (lf 42334217674757) (lf 774708755769425936) (lf 42334217674757) (lf 42334217674757)) (node (lf 103916265447589) (lf 109962437656616) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 118756785979406) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 112434528969722038816768052)) (node (node (lf 116560313360530) (lf 16912449571) (lf 116560313360530) (lf 116560313360530)) (node (lf 136902151184565) (lf 13422395464) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820749) (lf 107763145932836) (lf 6241820749) (lf 6241820749)) (lf 13872496543863466164280)) (node (node (lf 125906229469349) (lf 1135007169977540662) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 7379562412976084877352) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 134156257230956) (lf 16443547845) (lf 16443547845)) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 61026049810447) (lf 9371729694952907980816) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939107644646129676) (lf 1135023662652096588) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129856897071)) (node (node (lf 9961448974183116652550) (lf 1144003925214478352) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772698647) (lf 117659287601196) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 9076545763175022510100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664330421)) (node (node (lf 819742003734659206) (lf 963877533244899358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 123159530176596) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 127555697705016) (lf 8523603999) (lf 8523603999)) (lf 1121531563521802424)) (node (node (lf 127005875314855) (lf 123156241842252) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 7379562415175108132908) (lf 55531042086981) (lf 55531042086981)) (lf 16040911047) (lf 3473695))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 9371846788543219826704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510190609) (lf 91268592222216) (lf 6510190609) (lf 6510190609)) (lf 17114718439)) (node (node (lf 6420178585566483398790) (lf 12214362166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107859607) (lf 138550143057966) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 134150351650836) (lf 123709622509781) (lf 123709622509781)) (lf 113038991888536552793096246)) (node (node (lf 14966579351) (lf 94568939356204) (lf 14966579351) (lf 14966579351)) (node (lf 12953559221) (lf 139654083887216) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 130856380121176) (lf 123709958095064) (lf 123709958095064)) (lf 1720444884563640414)) (node (node (lf 57728185999397) (lf 1135024764781297750) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 9371765740242601426990) (lf 15503794375) (lf 15503794375)) (lf 132506789388489) (lf 3408175)))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 94567664025616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028745) (lf 9298167918430513791028) (lf 7047028745) (lf 7047028745)) (lf 1071986469458493610)) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 116558836432926) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 8707601870102859120652) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 945853788350218387) (lf 15033172003) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 66524816023605) (lf 136351656640566) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 118758262374436) (lf 1827037) (lf 1827037)) (lf 9150697582724241866934)) (node (node (lf 1466531) (lf 1116991671687995444) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 9298059819944828796958) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 134152767569976) (lf 7047258149) (lf 7047258149)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 9150296708473952649232) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1116998268757835840) (lf 1663051) (lf 1663051)) (lf 132507057873069)) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025301) (lf 123156577386536) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 6789077440436839301140) (lf 65426915254343) (lf 65426915254343)) (lf 136905641320629)) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780468) (lf 131954818023496) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761933) (lf 101166210285606) (lf 761933) (lf 761933)) (lf 136905775554793)) (node (node (lf 6641602578041397330052) (lf 1135012670153392192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575609) (lf 7896107275837910876200) (lf 12953575609) (lf 12953575609)) (lf 1892455) (lf 3211543))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 11142328842320922066958) (lf 9297969740255699828752) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14966907023) (lf 1117024657037197388) (lf 14966907023) (lf 14966907023)) (lf 13503521126143666995246)) (node (node (lf 96216999387275) (lf 11275624488) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258023) (lf 138550008840236) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 130851816718356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9298276040563618382004)) (node (node (lf 963870386419851398) (lf 1135014319085289502) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 104466222563498) (lf 139652204838996) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101321375) (lf 1507384) (lf 15101321375) (lf 15101321375)) (lf 2072701)) (node (node (lf 8486322024707362447522) (lf 136352529055820) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377215173) (lf 963864884029259820) (lf 125908377215173) (lf 125908377215173)) (lf 15503777959) (lf 3227941))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 7717953587) (lf 1143993478645645328) (lf 7717953587) (lf 7717953587)) (node (lf 7583899665) (lf 108860778528776) (lf 7583899665) (lf 7583899665)) (lf 9372026984762366017710)) (node (node (lf 1140973577) (lf 12885450816) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418967) (lf 109963242962996) (lf 135801968418967) (lf 135801968418967)) (node (lf 136904298930391) (lf 9076536757075279380502) (lf 136904298930391) (lf 136904298930391)) (lf 140204444672231)) (node (node (lf 15100797073) (lf 1080958479508570156) (lf 15100797073) (lf 15100797073)) (node (lf 16980091061) (lf 6641584558137745408030) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1900648) (lf 1925349) (lf 1925349)) (lf 14093884494345342271550)) (node (node (lf 10920940896786378424328) (lf 1135030262339436640) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1646665) (lf 9298167915131978907694) (lf 1646665) (lf 1646665)) (lf 128108474212521) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p31851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd444308812822f045c180815c9dd70bac1af4ee98baa18542cd4e3383360c047194ee78a521382772c19b05f217740ef48439126210a771cdf5076513061e384c087bb0f141ee41e580d6066c18081e48b8317041f84ee181de0092260c4c107e5391e33e8e4689a301b4268445f88be14aa76fc3cf00da13541fe4edd808e0fa2235c4ef16b5119e233852708d521be43f886e9db700e40464ed982e60562406c89f101a0d4276bc37d059d3b462ad85769d833b447604ed58b521854343864e8af315e41f84e1b8336386a25bc039011112ce2598521096d3b4e1bc824487d70f341f54ed181ae1ed44194ecf8b9e182a766c5290a4e135a765c0370212022203ec42f00f91ef644587bc91030bec0ae4835879a010c1f446f7906a220437b4ec985f60d0a763c34506860e94156c2b9055a0d7a31dc6130c753b162d6860a89a317441e7842709a13b0e2b0852a9d8317141f84ebf807e030a75ec6f90b353aee34e835e9103215c44041e38336078a03ec5ad0c19000e001814a80f7006c063400180f6000403e4eb98f8e1f4a2e3c22906bd12fe1e385c7097e0fca75bc58f0cfd39f61e285a309320f7226fc3cf084a39f226ec4dd0a4a137a75ac48909b53ace28983f50a193ac601f887a9d5f171c26383f28f5b215c3d6430b80be0232184c30906b20c2a756c06301191ed643f87b489a313441fe4eab801a00240ab48718d321d0c38f47c390e21f0a754c7010e06056a168c1b502620b36168835505993a9e2a783991d4b1dec751cdc902dd3a862b083f509ad386e0378e1a9d3f159c33687809c3f0eac70f4e9d8a3e057e1d3878482b7057c00a815a9d371c0c3dd4e97863a3a5a74cc38b0aa2395a74bcb0b06462bf2372c11702651b7e37285810dbd3a561a98786816314f40588e590c7208dc44b87f390ea1fca749c29d161d0bd617a82ef06bd3a4654c8a9506222a5a747c3a306053a362be857f8afe19fa6eccdd904c13a2e04c80f68e4337ec1af869f051d1c7638e85890e4107962ee81e49d130e747104e87915220561a8882510293a1617488a3100f221c4034a5f8dda1ba4591488d848e093c11180c290f70264061487989161a8a418c831111a21e2417c19d044600923f0c04f105d0fc61e383f08d7316940d686b90fc221c443d44cf85060d7a249c19b0bb2166a08ec11d099e124a52ec05d1cd11f7610482448f571eac52f86ad14b91eae35786b1150501e603c87dd111a1eaa417c3c707e201e43d4c82f11161ea2741c22104d93a062508895108b221c4224e7f8cfa03dc2324e7d807a0faa73dc5cd0c1539e61a88819113e203273bc1911c2606b2448c38907691d862a087610f3f22443cf885b0ae139d62f48b3e8ec315043b04e7386ce0eda442c8950e721e863d0888487b70f141ed4e71911620ba0d4c191035139be2f18a289cdb28bc512814714351f7e3d887de9cd71a6c2954e698442027c07b4e678dae1dba732c117026903262b583ad0f0d0316062800b0191395e72b85709cc7158c38a87849cc318043494e5f87421be43c2480b8712202a72ec6d30d82166a72dc6e90eed39661b986390ecd395e1dc8e5590be21844104e53874215743c285d506f615143b88615027939462ae8e4f87421e1a726c4cb10961f52725c571093a058a3c8c4450ace19cc3c3835b0c3d04f63b787710d3216c42cd4137826e003409e4091833200ec2dc82bd04120712047c0910012023a3c7c0070f221e3a724c89d10b1391e1d587889c8b16b41f247bb874e1e0a3ccc7990f75390e145835e9c831b443ac4e3f85060c12405c36907711f963f2880a9c7b045c0ae4e3b8442091271cc5bb00920fa2415c857105538560b98157003603da3f2c88d0fb91e763ce87e48fa338543e842b3856616e434e86e29c5338a43e84e378ca609ca71ac1e50bb217743c44e338bba078a718c19b03c938be08d81569c5b045c0ab4e2b81ea09ca714c89f10b1389e0d882449c4b163c36e4e2381ea388611082729c3f159c33e87869c3b066c2ef81e48f6321fc3d847b990e21ee2436c87f10d920a644688289c37177c0f14e198f8e216a3f8c8930fe1385e6e9885a9c2b227c447484d90c22132425c7a11095384e41588570fc538461bc8df89c1f200444387c89c1b08846f84e0b8d5e0dbc3b24e098c2a1932703c801110e2252308c22104dd183e307857d0c213816122835f034209e41524e03877a2262700c0a30c4237e2439c5d50e351e8e3d188729bcf0dc46f34dff913a223a6fecdd31bef0db46fb4dfb833a067c1af4df98442092a6fbc5410d5e1d926eec3871bb937d640d87c791261f1a6f9cddf076937c60d7837d04891ffe44987fe9bdf0f441e9852a9bdb13a424384a49bd7121c2654de98556378a6f3c5410c5e1d9a6f2c2831bc708841be835e9bc315040b14ddf9ba6206a6eec27b05d1376e2a0876490cb22a4411c3b50f4f1e9c411478d8f1a21942bd4dd98efa22943fcc8750ff11fd644f87f49baf045c0124dd5891212c26e9c893112137461c583b91b9f05c46e6c8191b97227c3e84dc9914e1f6643087d8913b227c44e4dc78146092a6e2c37d048d370e1dc8dc1913a227c40c4dbf87121e961b383b9015a20840b283bd8f4a1f321ddc3bd068e0eea6dec53506ce058a6ddc551071605ba6dcc44508c5) (ReplayFast.packedGroup 6 0xeac3c347638d5e0dcc3178763112a225c40087f31f750ed61da8fe19b821dea7efc5450ee1077e2ee81de9fbb14cc7054fdb86f61dc27ecc06703b93f5e70d84669fab19647e9c3990aae1df27e8c5e51afd3f3e2f2873c9f9b158c7274fcb86d6068c19082a89f93111c0504fc78b6a070a7b4c1211ed13ade2c48eb69f8b14f43b34e878dd609ec743877a9f87032c71b47ef901a1fbc11a4fc18ace393a7dfcd271b0a07062da81c099c304ac6704fbd8e061e127ddc1a3046a0d3c1524fb98cb21de27a2c54f1e893ede10e82369cb314f472c4f598d6a3d627dac66f1d353ece33880ed08d1132e24384e909953ec6365876e9f5f111c07080a09f5b07647474fab8f2e20da7d4c70d0e263e9e322863f0b353dde2a98f769f4b0e343bd4fa391363d3a7d0c36f0d6a1d927bec545070215741d387710f0a1e1c3208f7c9f070e047c14f99817e3e627cfc22101da19f41d582729f3b0c741da4f9b8cb21df27ccc0bd00493e5e0d782109f2b10fc4084f9385060b2a7c8cdf30ec93e3e2ab8f469f1b377c3b34f8b87023e262a2876e9f0f07241734f5986de3d643b24f85900e1f527c1c5451ec13e062ec81de9eff19bc1d5826f00ce09ca7a5c6eb0ef63d2c39b4f7d8baa04f27bdc89d0ef93de60f58d42908f1f3c42348898f4e22227bbc6e90ef53dd61258f73848a16d40e24f7186ea150431087669edf06bc1644f6d891213627b5c6b10e713da635282ca9ecf072c1734f6582420b327b1c06700493d8632387709ebf1bac17447fb84f6072c3fd87f904b92e2e1cb839917153d761cc877b1b9205c27adc0a30c42092a7acce07054d3d5e4508dd31c153d561ae82469ea70d6c1234f518a721ab43b24f4f8d5a376a7a6cdff0ec93d2e3d088a29e931bd43bd4f4787263d16375877a85330a6411c4f4386d614dc05c812b02cd3d060748272909b21344534f3f8b72070279ec7a10e793cee12282250c95222e023888a9e7316c436e858f0c953cde09f86e7060d3cd60e8826c9e6716bc0e04f31838206fc2be800903c1018e215806287e306ac14f83f09e5f00d40d58e131cf91ae62d686b89baf01946eb426b80ce09aa796c55d0f09168e24f85a290eb019c43a45bb90320ee222fc5bb08bd1a7634e828e827700fc09d4f2b80d60bdc0f14f298b7601241f647e58c3a08aa000c1010001117e02483ea88b7116c22f41ab853e06aa3d4c5a707b506ae2d281aa8b8b0a0c18343f18fca0c92027c5df03c100a62e2804f005204041f887a900ed1ebe3c587af01753c9e2dc81c49e4b0a0c1d183069e47147c26d4f2186fa37e2761c5af038520b62448ec28f3b00d42d38f21053a20b43ce81aa9e43126c1ee43278fca0c9a78fc03b01153c7601d82488f6316ec0e247938f621e4a78dc5bb03853c6601d81be9e2f00ec044426b84d63c562ec8e3090eb09ac43a483d874a0c1a260c0590981026e11f86190135120e1cd83c2805f00bc229848290771fcc3fd45798ae21ff442d4483890620f441d88291ce215e2789c283058d3c46450877c81b708a42cd40d98a4a14a4234400581b6001406c44ab89560fb2787c56902f5026e04d822a9e1b2dcc2768b629e171b442564f0982d23c1e2b681889e0b17342d486870c153c0e1d3835e9e0315b40c34eff80be022277ec5450ed53bee4338ed09df31f1c6de4ef790221f1276ec4ed145d047e097811e8b47168c1ee4e4b8ad20e940bd40d79c96035a757c03d0b5a0fa274bc67108cd396e14182c89ca70274061487790ee346a725c7b50f2538d6049878e80c7018c4344e158ad605ea67fc2d705b233fa2bcc57907b537762768b3a913f175c1fe48938eba1a643ad488b8b660fa2443c5250a52119243fc3a3060921de69081f11a2d21d62ec81e090cf147c43347b98f72001a435c5df07f921a62e883fc90cf148c23248618a6a392a35cc3cd1db9093e035824e8323064435c40b186e602c242fc0651c29215e0cd8e34822f01ac08b4855878e3aba429c3b11d2d21467298e50909f154c72d41ad832206b20d3c191034d06ae0c881aa904b0c446ee43f3878e0fca3edc8250fb51f3e41287ce901f2184407481790c2217a3cac8170f291e6e40b879a8f2f215c3cb483990ea20e23f4c8750fd1200644388008fcf221c3f3469791261a5a3fec8930ff91fb644987ec9023227c4084803913e200a221c87f0885087e43f821e907f21fc41f478b91161e2a34bc8770d2d15ee435857a906f21a42bd481390ce15ea28ec8550a392046427851c901f214c28e47fd90a21472221c83708850d4640983508ff720441a847ed901e0d42140c7fd05011fae3fd8280843f1fac10f47958fda087a003c795000d1e4e3c980068f171e2c00347978f2e001a3cdc79b000d3bd602f8eca823b0f4c08e4e958aba3a52722c3cd1c8908ae0ce822a83c3066c0f041df8336077a0e3c199038d07160cc81c4838306640e041c38332070a0eec19b03b90f9e1e683e687db0f341f643fd879e0ff2147c19f051d06fe0cc81be9bb70dd46ed43e9879a0fa21f2c3cd07c938ce0358e329c8f159c7234edf8bb63b7a731c3a71cc538760378e1c9c730f3471c4ef386ba0d6c182424f833607740aa80f6849309241ab824e9de3148c2344eef8ce21a32776c6710d2120d62d988349bcb0e8c6f247cd8f9a)) (q (ReplayFast.packedGroup 6 0x44ee11490d8a273434426c513787ea10d289ad0f7209544ce6f7813c8cf30eac33c826f0bba4282876c0a302c9215e42b90ed214144463369110a2630d9c825512f8c0e1d72896c0cb22570fd42334f37a0b63cdc0b751298c061a2a893c81b077144960cf90d6a24708841d5866f208e433c2ee8610a24319bc0645117871a445a7e1cfd31f8640f286dc67d21b5447e1ac82c6a23b08941af511b86fa06ec36782c8a183155c86042df85be097288cc6530d19445e447889b222b41ac41150e98e0643a211ac62f043a08d2889c1bb0d9e0b32888c5670f0d443e30181af042544362a08766a21709e44064255869e09541735109872a05c2770c0f31dc1441e1428de2a20b15041ba910502c532d665a8fd91a7d42660678395213144167018dda9fdf3fbc881c7f30f95440603581e0a1ff152429550fd8a8236fa87dc6db059943e65b68319163543de6fa83b8a1eb37341dc50f39e3612ca878c615048d215e0f2885700ce3852877c50120f543b6135885700d605ea875c1cb1a7d43a62b38784a1cf0d741ab80daa1cb2d840a38aa2a1c70d741ab82c8a1c30a1c35150df85920b2c02281c2a1bb18bc5f050db8756388a86cc4450c3d435e1428024a1ab0df46f18dfb050e166a827c3730a82413c84550d38d4a0b3a84fc713213d43462948462a19f09bc866827281b737ec06d835ea19b019c0f150cb9bea0eea7d4c66d0ace0e9c7d48788a19306bc10a50c78c021a42862c28706bd430e1e683cf086543060678170a17f412c62950bd850e0b3a85dc24d059d42e61af8dfb044a166a819c3d1206542961be90a4a16f01ac42b50b583760922859cdef105d42c602183eca15f006c0ae50ad80ba3852855c1cb1a8d37a6110837d1bd20912854c34f04b9429e04f822aa14b091c851c2ab06bd42862b583ad0f11427e386859aa13b0e1c6f9509b9bb6048435284b2a13315540b850978cde1a2a058c3691cb202c444d834d212b1e9c1dc5093874a0d7a848c1af1ec60b1a847c1470aaa05ba846c37d035e3d8c1674fc58c5a3f12845c541192542266f385411c06324a843c59b0e0e076c182424d86ba0932383c6fd0e0e166a842c6630cd2166a41ec2831079420e0d78218a1031584234507f86fa06ec83ec221048d41ee1fa84dca0e31994335859a9e970e4c7a5402f880200ba28bc55b20bd112628b84489d8301547604f9b872e3e6a6f5c54d1bd51d8e19087629edf0df47b74029881a00a2729c03f1ca53b660328ed89bbb13d46ee47eb832e1faa140c19705011e560ca8794843f065410f44438792110a834c3712045416e2ab90709e930e4c7a4505586fe416a829c37520a93e862b390528f5300d43d445a38a723e82019c0330b45215602c88549fbf15a483444ab8b6e12aa78dc0491e353abe1bd8fde90d710bc757406f80de21aa774c3a11c9e3ba43c250798732372c44e855720e205bc373813f09b541de1d5867903aa1842811c53f204541d629f83b71bea408a41ace39106a0912839c89b0f4e202a838c3990ef53da61ba85410f8e374c0b18f691bb53a3e0e88e8e9e93154c7a4415f8aba057a837c365076541b629d8c92a0d7155c6e5889d02de0b6c3bd504b8a7e412a834c3a901ea05ea833c54f0ae141962a685350ae1418e0aa8e4a9c9b39340b742df913a1de416f880ca0c30d6c1a98246a0bf11a429185768f73024c01587b89c9315c4724877a9bd713946f54f3587463cd282ec56b075a1e1282dc6cb0ed9416633680c89ec70d741aa81af048d0266137827301323d8a7aac37d067206bc7aa8f6ea0af0da47a850558a820592829c6770dfe1e02828c165209f1f3c44d8766a09b19cc2cd504b815e0592824c6210d1d411e1d5866f0f053af637f8ebca08b0eb42b580c90f0a199c75e4e15875a3852758c5b1206104ee0828eb080f700fc03d813a8957011c255504388563aba71ec05f1c79384e364876e87b7169c01a83db1c2606a2820c12b14453b3e3a38ecea07f04d416740798b4e00d403c81a8a07b155c0b8503b8a820dd43b350399b9a0eda027c06f009d40de2ea830c8f731ee409650358e02135a819c3cf08c53d762ab8f5c9c4b389432647df8fbe02ea372c0470dc940c630a8492a05f06e41224e779cee0f6a816c4350c1900063f187ad00013fe62a88ff8a057174c0f05029810e10da813c38b076d409604382149ccf151c1bf8e66a04702e40b2502189de13c4539501f87a60f3c26c501d8aca1c240aa84da9d2f0fd407a8e96a0370e1c1729019876e405e403881c8c37186c2955015833a066c136501382621b442595011829e054c012500f8a9e14d43fe500d89ba13842448512a017122427c84aea013089c13950078c8618f42cd50058d861b542cd50038a9e3d147248570a00316242be86e09fff14d46494f4587263d127fec535192638642b84ffb8a52149c26d4ff982e238a671485709fef22746e583991fa605c432980cb08d93fd62b08ee708d93fce244856107ea13e475084d90dce04fc7534c9386e202b40b24415882e1054649441f991a107c6d34ff183a209c27f7c3651f6d146e2dc81c68893146c22484a29fdb19f41384feb875609d638085630f0909c613a835b04e13fa6076867104e53f9e3808e9e9fcb01a41fe4fe383a20c227ddc66f1f753dae18f8f6a9f77) (ReplayFast.packedGroup 6 0xe1c1db4e0186ea15043e38dd31c013f0e1cc8fc2a4f346947018fc4a11f0e448475277911e382a90cc221243138068298e010ecd49d61db86a523e93d5e2a08f571f1d49ce110927187524862937c7c702c51ec602487b0a4db1f1c6e98de124d70a846ed4f85896e00e400a813285d3051c2aa82e91f0a05ba934d0cf160d499e58d8313160d499610d880c9c1f383c1535263801a005404452618d9a166a92fc54106ea46fc8294f278496091c0208f26a4bb007400780c2a4b7010401f82c6a4b33ae483451fda3fa206292bc89d1f49495630b8468a4a70d9411b525186fe47fc3b9524f9cca4812926c2cb008a0b22925c0390421492638e8da0a0d70e4c83587c4a48f155c1cc816ea48b0dfc36b85470ee5490e1cc906aa07b0e6481e50cfa19e1f9607c80c50fca32a2920cb6d16ae13cc59e523f9bea41ba87cd0f91659316631c8c589c6f086c71b5153a2a62cb27b2c6a51ec948f61fa915d8ac24572919c0f5246548ee07a92398ce23f5a91bccb901fa32a291ac653019609c2919c67104e13f5e7eb8270a463163c2c3871ea45f02b46544fad82a23eb2916c5b10c9948ae0de82cca45321943be4fc9844e3f2290ac19d033609ba778c51f1de13b867709214a44f111441652259ab2346c1188ca4a40b0b1c90281c2a447075413852218dea1dfa843c2830d9e1afc84351f3873a47ca90fc6750cf6166a90ec89d23120e446e5889d207a0b84065880d043609ca90dc151029a009290cc0f51fbe485e0f1806b04d94856138900903b20092170c3930aae416c170816e83c709cc13685d903c52f861bf8fb08fcb02b40578be0813f027c3f252139c2a13542335211818a32a2907c6050d21483642684c8a4173704904c3650771481e303808a860f0e9418349d793ae27640124f378aae0e646e5889d1e6d3ef61d38fbca40b0b1c2dc82caa4071b9c2705201874a0c12849c283212547fe16485b521bd47f644e905a9f57440c11b42df872e1fd416f41cf871a0ee20e6c1cf039a3eaa8fdc06502ad09561c7889d1006095440651f989f637528fbc56502f547d66ef8ddaa3e70ddc1e151f1872e196413051ef87f2118a8f6c38f072e30ca8f5c3bd114d47a63018692a3cf440c1194cb583960c6c65a41f783ee350a8dfc7cf237d47961d09110a3c71f141cb8dcb218146a62e691a8a3c300fc44651d38dda393624385551c99471633991c49ef33a2c004887a9a43474c6908f791905477e21b8512a3a7474c0f981f91a2d42ce0bb8151029a42ca8eecf811a8d476e82e80c90ad6175489951d987860e7c0c34f539ea60f0a8ebc5d509c13ee61c78fb8a3ab3b2c8dd51659dfe459404451bb990a351c0f58d2685570df415591baa3a731cc0f68c76a3a30fb479480430489473e174813f1fbd47361ce83c2a30f0df40dc9186a3970e841e151c98022008c09a51c78ace1e1c3c28673213d471633b9004a3870df436a86490ed946f62e9860aa363004c0ee4ea58dce04fc75251a7815e05828d2c375209546263298fd2a30b1bac6c6517b86ea37828b9c3f708cd433e86791888433174c10c50cfa19e0e7c8d750d9891e1bec35f90e0a1ab3e9c86c859a9d470e642ab8ea31fa5433e8c491af22e646148d38335065203e486785d922f5433e11081e3219e00648d290d50c2a42928c2d185235d4696004801306fa06ec8db5177873245da8c7c283060546168b98221230945ce8b991b1237a2cb419a83291fb2463c57891a5197146f68b991bd165942b602f90aca2af0dd48ab51bda3620ca419a91bca0a30dd42a09050a383072c63b51bf91361da28decabf15e242ac58d51bb847a0d7a8dcc1cb1635450e8a18c84a36f030c12251b5911e22747a451b3806e02228d8d173234e2cb28d7c0f9030d46b63e9816ea357017c0ab40fb98ee32cc07d8ca0a353173c3c44e699cd23a2c12551a786fa0f0a8d2c0cf1545468e0e5831b1a7d46861fa856108c544e62b09138a33f177403381e0a33b22847a4519b8ca6119a8cac05d232a02228ccc60b1cf6173c3c1519782420b1a7d1c3751bc21f3c7d15195801603da826c5671f4241343c351938aaa0e647a481471d4545e61ca9178a3230e5c7bb42b185620d7a63ccd4d18f207d468c518f83ba3f640358f0ea31b017c0ae518b8baa3adc38d5189a2e62cb233cc6791e56433470a5187806e09128c2c0f504d9460e373877ea30301947345177844209b430880cb0ca645dc81e517f9f02077c3c1517d80be3bfc006815c80c301840f14dc99b923e6a78ac0611e2945ee07a8e88a2f3196486091779b923f4a8bac6eb0ef145ce1d89158a2e31c0c82e5095a12a226a8b7c4991b2545b62a98f9aa2d7088471551698752378a83fc64520fd38ae1d48e2a860f1c240aa8306a2cf2cf403a8c84a2cb0174787515b9f02456a8b1c53d08aa1d9a8b0cee51f0238740ee8fd91feb01ac7fa515f801207728aec88709b1456e70e8fd908cd456607c818ca2af37846ed90d38242434a8aac34f05c9454e58d8317157d454603a8b3c90af15ac1d68856a29f206c405514d86ba0b3a8a5c3690ec9452638a8788a28f19b43c44e2b8ce238aa8a2c64720a9450e65480fb19713ee63758fb884ab09543bc424d86fa09341635141835e092289fc601087544f636781b70599411606486612089))) (q (q (ReplayFast.packedGroup 6 0x8400b81590619071600881c4a6370a3c1af53198c924c5e363876ca62b0e841bd91990b5616a43b652ff82364a5e34f828ea4331b9c8eec27b05d30e4417450a983960c6c7b3d0a91ecd3e166c381cb23b93a1614e8d26852721947a44263828e3a12119c2630526366a0b3d2970466059a176cb7105da49a262dc1f31a8d0bb607c818d0fca3e145b592ff06f2433c07c921918b608841ce83c3030e0d7c176834098b70a9462d93138bca35fc57886591b0e3c1473d85ab0ed93e1e1b68f869f0b2dac5b78d7d16953ce61cf8f85190a459401b803b0492349c1518f391b1546e68dc8af0a4430e4c910521986f2384c98382a5219e03e409b902324ce33640c383bf24322c6c57886590396337c7c08ccea1830e5c86053118aca3ad2943c3a3250d2fb65e681a317d94c3e14d87eca61b068c6934e258d5e18bc6c58e251b093e166428f8519c54c2e0d18ad883833cfc0e0876ca6131c240ac530786f6319a982c27b1c1d4c0e1bd8e12a60309646a352ff83ce0a9297ec33f1abd0bb61768fdea52b0ea494a52fb8ac241e297cc2e302dd4bde0aa8fde80e3054c1fd8070a5cf0da43b352c788a2311a960c6fb250b123c26b50dd8df61c147d34ea587aa1282619c391073230ca747c21d06d61fb2704c36f0ed1319e1cd92c098b31ba46c647f1874607441cc85571d1e3a9418242939c1218549654235843a0dcc3f887ed052608d25f7cc5918ba2fbc3188c6698b3316431690dc98b331645f6501784f60e1c93d901705cd476e1c086bb0edd46be6e6927a93ff37ec1c089fea17f0e041af501986660c12774c3112031383e1b68e0f24f9314e1d68dfb18a61dc2632c701258d0a9e18883b2854b45648d787e5054a436c94242a581f2061c63292850fca2afc8678b0706f24a9442b8e050a8e433c07c90bf0f922004153836d06f20e841e1830f254a4aa4702854720ba191c774876d04461a9434c82a50dc206842fc8249259a0852153ce050a8e0de481190bf07420f0c18792a525522c6c5b682a716d538161bc83a11bf63f6c629c64123b50a9e13d836d0f92200415386a50d621dbc2a3847918a5319655f92850fca319470252798c420922152c2a504f62c6a774c56b1c9e198482e866706f20e846fd835f24f24b9c3228ee89c0b433c7028b06a523048425a4e0586f24bd497c8e0516dd3ba62b5905d0d3e3ba2702caf106f20e849488e050436381e1b68b1b071e09ec40a92f69c0b0db45b686af2532381c70252f981464be497252799bf60d7c12392e70d3e06cc2cd4d898ace166c84f86770f1135f61ba92788e5b36243968d7ca5f31f3c97bc89b25334a645b752f587424aa2350c6a109220a3a942d28516e136761ce83791b394a169428abea5e71bac8fe52f185160c12977c1d1074645da976c27b054948a61c69228a03709ec80d52eb990a040465452e9a5a61df280ac3a901ea4052903d2070421406e188901aa50b4a148ac428d851a0d7a973c59500460a3a971c01b001a030a942d285235d4ab66e5889d1f854a168678b0706da4ab43f2928506f20e74110835f25c609e495487c525220db41ce8b1b07264a52972d05316dd4b8e11080f51e694b861b192bca5bf0d9c1dc50bf86da49f485f52218aa64882942d285235d4b7631086a50ed144d61b39134a53737846ed812125354b6e3e3927ca5b349f470185a2a5af0ee496acdf524f94b4e1ba88a11152208e1338822a5a306640cd8212a50b4a148ac52cf873e0d041e152c186620f0a709c5471c254a1655f90cf160e1f941bc8c65073e4b04954929116e22bc41bc928506764b3c3238fdb0eda151c352836d16362d2c5ab827b2096383e0958e0ea59f0db45b58b1b16da2d2c7dc91eb20954a161cf928498cb1f941bc92a498b7319423c8c5aa583433c9608b06a59b00dc06152cb8afa19fa964cfc516954b1e27d8eb4a58b028c122425584aa223a961c6591b0d4b063f28379254a0e7c1e1830f06762dc41b68b6d163609ec57892bf111e37dc5b752bf8dd60952944d28910314af61c6831f076d4aee171905aa573206444e8f769f0f1bac7c352b59b96227481e8fd301964ad295bc6050d25146e109851b042d4ad632982769f0f0e4c18a827b0aae416c7ae8e871146032c10d88071f0e09b2959c6990e354ac61028690a55f031491752ada0962d2a955c39d25530cec1e152a78d8e1daa8a4c3a722914a961cd832f07854a8e450905aa543121c251483b8d921daa14ac0cb20c508ce14e8295107608ca94bc36b252d408e0958b569f6f3edc8819022a53f1a64800871aa3db3ee458d4c01a3da2fd41c98c00a53b0dec1e1526da4da3cd294dc6a523f149b61ae8e8ea1d30e9c874426786ea49b204fc267013d4a5e3e287cb101a1fcc94b52999bee2db228dc03b0a354a5e1a7829304654a56401880d04363f7c07a813f04da07241724e8587261bd47428f48a527048c093879a8eef194c3738776a5232db418a8b1a9c4b16c471242fd85fa09b2947c28906bd4a3612380410b5e0712945c6bd10f14a266e5903ca50f372c44e8f3706ba3f0a6cec2211c0222843e98fc284c719646ce425f84c60d3412f528586f20f0a941c5af04914a063e7889b1bed49fe583832116d9406680c88248d9b1b343ae527d86da14ec09581629eb315040958f58a4f7) (ReplayFast.packedGroup 6 0x2e66294846c972f37745b284eb16812e16291846293ff11f423b8b369357004c85749a98b2a162c38f4883913a372c11083a31f85219693e8eb9211d20ee1ca8bfe8ff71af493047f7a0d237d490447ef871a21947bb47918a8e159c3c8876b0ee239741a986770f0d1f962a3883a8ec70d4c3c24721817218c47db40bb81762c1a119c1cb1a0102ee05d823307421f942b38bf102fa1e1439083791dd11c86390823301761f945b58abf06820e8494e87628e4308cc05d8e1f0ace393c3398bf102fa0e843f2917f0f0a09d4702815b05fe1c841e08d028e43056c17f86e71c0a1fbc1e18d010e8e1c8468281bf03da33ea3f7cb85176a47745e547e58176159c7de8b6b0466393c339867707421e1437387ef06f21f9455f87f70ebe4c544ff91330a8e04dc8118b6d0bca336a3fbcb6d0bca2dbc35787371bfa220a3f7cb6b046602ec2b38fbd157e1fbc1bd87628fdf08cc05d85671c9e19cc33b8b6b1f7a0e843c28abf1cc61d8c0e093151bf644cc2a38137204614345f785e5199633c40d18beb09d22f9a3b1cb6d16de1d8c56c41c5838a05ea34ec1c1261902ee5838b710fde0de43fd8b6b172e2fc40be8233017626a43fb839d01da08841af81e304da005470d869d10ce1dba4d4cb97163502ee03980bb0fee2dbc6ce8aa28fef2bc432c8f84817708b44d489ab173230c405d8d9d17e91fbe3fd8b6b172e2fc40be82330fee0e743f7837b03820f0c1a08e13026e408c56c8ba98346331a3fdc233157d1fde6008b710fee2bc432c8ad906da08743fd8b1a8fef2e145d48bad0fee2ed25cbcb0716e22fc41cd8b9706f60f0c60f823316d64c1c55f8de1262630826f0c0ed1e7130865f78b96983f08cc5cb837b03822afc9868ad897df4c1c5b64b9784662fbc1bc8b9697df2dac5f88c6717de05f45518b71183e2bc46ce8b6e983f155c7cd88a11ba64a625f7c233172f2afc3f7d30b17de3efa3c9c5471cba1dba2bfc1db0cf609c205dc65906da3f4c45088a70f8e374c3ec90531bc23f1481e8093024e048c05d80d30f250cbe73d85cd0afd08ce1198e1f0ace2fc40be832f160e0e8418783c306f20dec5b58b9715462bc41ca8b1b16de2b6413d821d0fdd2e5e7de8b6f16da389456c432f865e2c1a403c3750f8e374c829910d014649e2197cbf102fa08cc2b383a10f0a393c33b86731c3e0cbc4038b9706f62c6c13d8921124a2db409e854711462d5a5cbcb6f16d6307c1bc8b9715e1307e5b58af115461b9c58d8b9704f60ba4490892516c22db438592811c0e166c972821b03664b125cbcb1b172e2b62403c3a1067609d475482ff1a050cbe1d08b6b065e4a941bd837916de159c7de8921124a2db456c8807238d1fbe1b685410c5e20343f7888f053e38225cbc21d06da0e3c13d85410c5e20343f787c5111e38241518de091471ac470748078d5e18bc6cf85b11b3508ce1198b0684a73e6c6ff8fc484672dc41198bf116d60cec5cb8c1f04a62bc41ce8f8716d9094e2ab827b07260cec1878b6d06da1bac7dc8e871eba228c129880705cd307e0be8aa2972f0cbc58d4233972e2fc41198b0716e20dec1e1839d070a05f45b58aa30aae2bc47cd88a11146229c40387d9207a2c6c13d8c1f0dd60c541b682e704a61fb260fc55706f60f0c1c2865916da2d2c1b68e130a7e04dc81181630f8a372c44e816f0efe0b6c66c42358d4a1dba119cb6b160e05f411a835306ae0de41198b7116de2a8c956888f1bce2b62119cc0104662dc211ac3c3073a08d45b84bff9b96200c406816b04a60b9211acb6f1546155c11a8f9b15e108d61b788a11ba64b22119caa30aae2b641198c310fee2ffa119c62f15e23e6c119823511412fc60398a308fef19642ab827b07263a3c10e88a10fa61fda5cbc073254a0e6c1aa836106ae0dec1bc8a3102fa2e5c5e9c1d101da09b25cbcb6b21ca30845cb8c1f17a62fc42ab85410c5e3e6c89ecdff0ecd43965b58d5f15462dc479b888f15b243946f38bfea1cb155c1cc8f9b114208d45b747f78fee1dfc97c825c9fa309ec74747218016003411587209e730884175c35f05d609b2774c3c3068209d475482ff1a1538169338abe8fcb49fc55f46798d5e2c1a17fd0e516350be61978335051d07160e2835e85db006c8fd42a5867244f211dc3ad22e209d40ae41c585fe4bfa07dc3871dd101ce07c818d01f2061c03987e505da38142a383a106f2032482e83c3054a079c86780f901f64c549678e6305f6143470a80f108c2071421d9151248232020e2c08f263e022207dc2ed0fca0de41d08dfb20ba01cc15281e7219e19e498c86f9038a4132039c0f9030e03ec17683a1054a079c039823b0b5e466211dc2a516da3f445b5407385da41741d087e506f203ec15281e7219e4b3c1e182f923761f9407d82a503ce433c07c80731e7249a207dc2ed07421f941bc83c3054a433c07c833104ea061c82e87490e8e19e4176856b20ba0e841bc81e71c3e45fc8b381e701f205ec97f835f047645f48dc80faa2cf0bb406481e701f203c42308f170876459a33cc7e506f20bb41d083c301f2061c82e87470e9209d419882a503ce433c9908221048a19e41af826d252e003443d532185da03241d081e701f245fc69090ad24c6023c8c680891c2a4c7e01e931e8037006c00a80f6a63f1184219531d833e)) (q (ReplayFast.packedGroup 6 0x404c39f87470b5e16a42fd85f50bfa00545d58c871b2e364c1b482cd024210641da927b1bea45ea1dac3b5184e1c246264419880610646ca8ead19150ed61da8b770e062c721dac6e7071a154c1da4bb18bea2c242fa8015165e1d143a385a90bf617d42d68bb1063a365c6c992c71b352ec62fe85f515812eae82a87e51f921db43b585451756311461e8c0917b230e45dc8c4307aa068c2778d3497572eac5e08c1118962f74623831d0256068c05c8cc900f632725d5cbe317622f245d58bc7179a13bc09580b907aa33b403d8cac97c72f8c18e8c1d1832305c9914be398360e1c5f18be91a562fb42778c1897d334bc694849917d241d462a4be39b2234b460b81a317d20f545f14c1798320f5460b4c1b9836365a5f6cbed1839306e60d8c2b09de30ba60dc709191232046958c1b09d63072695c1a317da13bc5f44c8986a60d5476f806f0605321e2fa8b74881f103c20c8e1b1a5207ac6a441ab990e126464440158b5217d439f931f002a06ac5ba4c5d8a8612b20d5cc5d0e7e17ec2fa85a9002a06ac98f8a36990334a42018d2a98bb1cfc2fd85a9002a11fc98f8b4283574c7c5a181ab03064c7c23d847118b906ae98f8b74802b17d42fd8745264e005424a81ab03064cac6bd41ab8e8a1cfc3a385fb0b5e16b42fe81ab002a023c6408d8f0932325469e81f51b3d00566ac9327035616b42fa85af0bf61d1c3a280151902363c963c413258d363e9948c8c9a671f1c8bd440f8832103c6c781f51a65005699385fd0b5a17d42d785fb0e8e1cfc3a28b59096600e4046801500723edc099532f8a52148c2564d598e8e17ec2d785f50b5217f40d59327265e3562999c543095a14942bb4a719b6e29c42378a789b6f11f423b8c469b5f36bc6db4d59811e3562997c183265d3ede1bb8fb707854cc65a680b915b54cbe5b58b4d265b11bc59f532b96b22dac2778b3e9ab332146ac81f51a454ca669b81f51b254c9e2d485af0e8e4c9c317862d064e2b4a536c47b090229b2993c5a91b094c9603793218e12386a7a9c7451af506ae2fe85ad0b5217d42d787470e7e06ac990432786f23d4a0d5cac1157218b41d887251b6e366c69d8da9053e00d419381aa9b5f36bc24c8da8a64713bc6d253218bfa1cfc2d48ac5263f0dec3b64dd58a8613dc6ea50bb86fa06bc85d5319a2f63ae40b75289a5120eea98ac36920ce392442d88631ba61e9c989d14b0e560eda442c88522954c2e1b4862f1f1a482297fc3ab0f05467e1cc8f76a057153427685709c970db40b14d6d80ce40aa6b0cd6d08cd106e8cf8e4a88230e5c7244407880e106c2088d60a5f31e9c1dd51a78a7e469a887c339221d388e1d48e2297b70d9c5ed4fc987024c62077c0ef1f9144ee33a913a8133485404c4ff78aae3fda8efceb323bd49fe5fb899386ce49fa4a5c94b13262fac4b1494ba2ce0e641cb894aa5cb41cc72c51678a9e459c2b84bf7871a0e241c38bf6a5932aec2778ab6996f2a9c2768aa088d713d42354c21996e30846a052c586e2059294cd1171cb12f6e1b88bdaa4ff3b8c0b24ba38a9e15442a68ba2a4f316dc1f64a418a9e15445204e039c063962934c7c720a6028c1be824b06ba3da26e3cf6920a60d746e34e73871639ca933c06f08cd44260679108a40b158426c4b998a4a2e628a6c06d07f943565bd84f5168935b684083fc9acb45345144c8389de11bc5a34c7f9c66135a203cd65080e35b22dec6cf0b790f9e5ad83e68b7b06ec2de4c7d8b36089486a4405990631f42028c7e896b14a429184b08843108425a51679ef621627dfc54f1f49392e7198e4b03bd3ede1ac83530591046608c81349dd306648b34bdb86ea2f6a53bce1d042d29ce0068285025e4812532c5d1201912367db8a28823f123408f4287850e3ba2531ca631f7e29948864a6394e629dc8018a62809716cc02552618c8e491292dc8c108de22fa09dc13b058d47ee1e985950b161c6c26b51ef8ac247ba8dcc36702c9459e0ce82469903355464081f51a3d45461b481cea29b13bc516510d94fe11bc53b50d1a1a21382532c46f20062992872c5ab0b5e0b2286bc47d166d3efe7df8a72a1732ca42728b2aa1630e3460050af96ba13945b34b5b80922d6a83ac37120e9428e07a8186a12b0dfc8028772970b147c5c24e498a9e3922810c39907222c8a0f2c1e509ad3f0e1ca8d049bc306646f04fbf88de29ea7dbc4f514693e1692d80c6823f0a1408f4e298aa238a40b64f3987160ee2781c6d905913ba636288789dbb14cc2988a7c9d53002c00480f69d0f3b7451a4e2586fa0b2a703c37d217138162728e989bfb00840ab4de1833608426eec7c720d135de2d983e49a8716cc8584d058aa238a40b741fb83f613b42788b54856f0adc8514cfb85063c0a5adc37d0086011c85d424d868609320fdcb6509ca2d6a0f9c35d06ae0b3a0f8c1f11a7e350c0fd8c7683e307cc64181f118f507ce0f981ef1aad00fe2d785ab111a0924123803f229933c621985b30ca1336e2b6818c999714cc8a54c418a6614c46204c579bf6435c1af4c319bbe0eea540d021150213d45374c2184b235da60fcaa709e22a7a600c369212a452a5ffd05706d237ca5facdcb17df20649044beb872a3fe25f3c5330a6214bc62b4bcb8cda159c02e903300492ed659484f116612eb656e84ed15ad) (ReplayFast.packedGroup 6 0x16642a585510a9e140427c86db0eee255c4aa88c512c703ac2324957879a1ab46d547778eee284a45acbc9121d16664648570835706ac1e783cd086a10cc2cc8601116a041c77d48d1871a0eda45ac5950ebe160c5e186db079a255c45a88d111821ab45e48daa916b2f0c4ab8011003e030c2ca875f0b061b6c1e688b513be1ab46b48bbf1af122d61e688b492af004400f80c3079a23144e988b5815e2f2465741ab835624922ccc75f0b22160c325892d06ea16643e7889b1f8a243a2ccd0530146243c5e483cd0b3211546d44599879a32ba0d5c5990356216c5f1890e8b330f341e78433086a152c2a8854f119222d430089570b320f3c011801107a2007c5e5846492af407c1e791fb02aa258a45ac54b07a60f3c46484d70a9e15441e68433086a162c2c18957116a021c5eb860a916b0f3c80f83d1116a05cc2324957890224b2464c54f0a9a15442a583cf07a2255c4fe846308ca19b407589f3090223220d5c3cd079e10cc0d5860117d9300e48e84e512292fb64878475125906ae0d585410ae22fa649a84ed12391dde1e783d113be11d42b38bc7140106ae2a0857103561dda5ebc70112891dde5eb83cf07a61ddc4e989eb09e2158c81a89de8eef1ddc5f1c37517bb1f1c6e98bd9a2c6414a5ebc3cd17ae1dde3e983cf079a10d448783d107a615849028465027e032c0b683cf07a21584232847708ea16640118011003e22cc075894517962a920d5c3cd035624543bb8bd78f8e374c84d917a979f181404441ab8eee0dd43e38dd303551dde4508776979b22d423b89528eef0f441e98ea10eee46825e4c45308a241425e3c66d08c52f0e1e683d30a862f0c2578bc58d4a04848824bc3879a0f4c62e4bc18aba37ba5dfc4990936441230cc6a50c42028c92f42f185e23baa2c3c6150c3209ca203c57d0b0e193a202c40708092ef61b9862f0a661d9a5ddc6152596192a5dcc7710a8a06221eec03507b9271e2a289c6976f1c1426b4bb386ea37cc81d4bb1865a3902418c05b0d2a12fc41886b6975f11dc62f45c189f23ca2081c1032365015602a85c0974f18048614a8996862cdc31c8ad094fb2d045898319164929e6083885e938f0dec3b7483b866e4732404c809151218e453c48098c6218bc53e47bd8b9a176410a478d87160d8c13d83b31076206217ec35d05f917f61c6853326291076278852f20cd103e1dc834b04c110261bc8e0087e30dfc2a28fb087b7206c41081ad8f8e374c40b81ab90c2376a024c31924f5011e1d0878480070c943a3873f0e8a1c94023804903ce0ffc3c68655041a081c0318edf097206ac6bd84131b5634dc0d68d1110120b5c02b87bd00060fc20d5cd4f08263542024c7451af61d1402489c7081217f2024c7451af610748218c84808f0ffc3a283db035600f40239325138d011e3a2832507b606ac023803d0e7e1d1c02480090b9e271416683ff138e0fbc1fe870915622acc207841d192a0a7c63a49c7938e10742068dac938f32442048c8e938b31e40f781e918e906ae1ed83250e8e1cfc3a2878d007200ec32a80630e120b3425981ab1ad60ffc2098db119e634e4207829f093e301232ac1ab0ca91ea614e829f19ed1e363c68c8d082632423c6c41d082e36921edc7451af60f6c20e8c84835710240d546559b46104c6d643db87fe0f6c7568d708bfb410c6b8459d83d2351a1edc745081235ea192c7471abd06b66c98dab1a6e34446a782d7053e0c920d5c4011b49005600a85ad0e8a35ac2098d7a80f700d40d64015835600542fe85a90b5e17ec1ed859d18762edc82a87e51f92301c61b8bd7186a04ac0d180b90c62333403d8c9e8b3b0f6c0d585fd0b5a16a42fd873f0e8a16745e187e51f922ef45d38655177516763a2873f0e8e17ec2d485ad03560f6c3c6859d18261f947e48c0d179e302c32ac6311b5d167682a8b4287b706ac00a85fd0b5a16a42d785fb0b3a1d1c5dc8b250caa0f6c5d78bb1062e300a1edc6550e8e17ec2d785a90b5a17f400a81ab164a1ea45d983111b26366c698862d0c5e0f6a3d4c7470bf600543c68b248cab06ac3a385fb0b5e16a42d685fd002a2ee459286e70e121c0c5e08655178a1e3618e8d5e8cab1b9c39f87470b3a17ec2d785a90b5a17f40d5801517722c94384870317820da41c68bc7177e27144e3831d1f3a364c6cf8d9b1a622064355862d0c4622743d48779104e19543c64bc78bf6005459286e708052f0660a8403181d2ee659282910b3a1b9c5d88bb916261c24381828316762d1488d838d0aa62b443bd862f1142374c81d4bb9862e2ada5d8cd931b3634c4316862f006a39da5d5d0f71b791066272906488070e342a98fe122a106ae2fa85fb167e1d1439f85f50b5a100c6d281ab08322d8c2758b5926662daa20cc4e716c506ae2fa85fd002a06ac5608709165e0c5c58e440f9b5a3b7c70d8d1305ae3542201c5fd0bea3d4c2018ac10bea00540d58b2f062e2c7439f87470bf616bc5d8870905060b246448d70876b0c5c56041ab97621d143a385fb0bea16b42fe80151b2e364c1da81ab081e310c8098418881f364c1ea8c3c876b1cfc3a385ad0e8a17ec2fa80151b2e30e41da8c4b22de367a0d5cbb10e7e1d1c2d782cd0bf617d42d685fd0e8a365c1da8ac116b2139c5b18709081e06ac01c84191b250ed63a285ad1762)))) (q (q (q (ReplayFast.packedGroup 6 0x4a72308ccb92602361a2c8c39d0c21162e30186908b0724f4008801f0c8e1a3a0fbc3290b89024643b809103d207da20fc6010eb50f361bd92a8803303b413840118356249400f85910b16160c1e7801907a200444648463170a358446285670ac2032c20f83cd117219441bd876f118219544ba89c3139e253c92c903c91831d2c28848b983562494008841f003e1a3a20fc41f13b122d65c2876e9167254c23a895a80230f3c00f846701960f4423185690ace152c00884e30356249429a857110b2216c6e587c7128a40f44a99069128d15ce1e7801f07a2118c2b481ab030d12be063810a879b007c3484011879a0f3c21a84330356249400c8011095e2f3c48044af803e0f3c23383cd1269103e3cf8766803f007c106c925035715cc10640919a7e07b46ab402381d2418a00fc01f118a243c011846f120d008e46e88b30a9e008c32983cf07a23f4c1cc88a70fb205c406584650ac212bc2718ba717d1007e32988b3003e008c460867111720e5c298916711920f3c00c8011079a138c4aa401f9166153c0118653079e0f4423b8671131e0e5c3be88a5114e22a43fc87d90f4e43045e6856908ca032c00f840f1375007e32988b30a9e11dc0118671131e0e5c3be88a70fb222843e388c9079e00441e6801f0a6a030c0d58fff116a459c860897906f6138c5e68647049230bc21a839f01220f0a464d25b08ee11f44e148bf8676476245ac8d508ee2792459c023178e2512241c37709051cc60d18c9a840f44f47e94023840e22fc01189250ace24046f784e3116622d2396c38b24111c9e39687271b6a1cac6cc47278e4e1cc46d0472d8e5a367a45fc207004615d45e04777a6060622257c53522cd081e0118573095e249461e858b0b2219fc4d4802309c6194c4af82070e430e648b3441f88f611bc4ee4415882a107a257c5910b1612bc2ad89250a9619fc01184e30ca614d42b88859113a26a44a541618242028c0b044af8b16164433f83d1079e11940768def0a8a26a40c343d386e21c82103c1ab1431008e1e983cf118a083449283cd004610d445f4023841a0f3c1e988c5003200441e6808b011210cc103820f031a0f4c2c58591135219fc462802311990f4e011820d0b16160c1e783cd139a10d4219860b010e061a011c20d124a194c2c8858b11f219fc1068925135223e41e783d1079a0f4c3bb80ed10ce11940118561095e14d44648859113a252a3bbc6550eee241a4d4c3cf07a215a407a8464919b0f3c1e883d3119a159c1d0905d08ca0f0c0b98355240a0c0c4d4494b91ba3f4c4a24023804600441e683d323923c2c099492d87164b7a47ccbc711f231740be8901929624b2464c8c9120131762b688f9118a06324a5c475129531561b48fc494e303a40c649c986d2395a48ec31106c646bc84748f991f23c1a48ac3770b2923e646e8567008e1b9c87483a104ea247447c908f028e1f544258deb122a4c0c49e48cd8ace0f3c00c83d1003e39fc23148bf917e233423e89c8917f120423d88be94db29c423a8a6c989b0ec40c44c178756305a625ce55076d311e6ee885a988b0eb413a4c438c0a022a61ec5330a6227924afc1ab12bd2efe1948bbe978f0f3c1e88567178d30ee33f84669873447c1e14c3787aa4a8261ac53b0d6237b2617c3810c8e1db2615c3811ec1309e1a99110908f49f442384a4983b151c60dc6471fb530666ff8fd2982f19bc1394c158c8e41f2609cddf204d30361c68c0c89070ca42414a0f86ee283a608c6cb06fe0b2a607c66d0d1d30361b192b92579302e13d83150dda0ba2604c3691f2130167b18f6e980737d40b14a0f85060ca41654a0787360c0a4fec339035e0b324ecc9c308ea27224a5c481118122d629683cf13b227f443348b388ee11d429683cf07a222cc4968867170a23147d988b50196194c4a5416d819605b24fcc39722cd24f60d5893c92db0e34724495790b6374c2d14901980615c22cac337078508364b6820d03062402106c20d12ae16524b6c20d12da157445a4999871641d24b6c96d13031514768496d841a30142ca86050c020f3c1e981ab06ce2864507896d071a0c8c1db87ef103227e42ac84d920f247ec0aa895e8b2b3b4432a8998841b30242ad8c050b22160c1e78019002216541e6801f181610d42bb85450a86192c06180892392181c107820d0db609244c08a0711aa11e44f24981859a2602605c655181222fc4e48479138530262ad8655079e0f441e684650aee041c21a8998980f15142ae8576980b0f3c1e68433139b195448349998a8a06ac4e6498193020f346d78d3b1b361ea44cc4981980a277431c8980980b18b4317897897db35bc68e8231194d2f5e1ce8e82979715145e4c5590aed2f0e2b1852a977f0ddc8e54a138ab640ca32ac3cf079a19522b9c5730aea37ba0d5c1ab142610041e78d7094270f346b549fd918a03b4065895317d6263a4efce0320d1274e1bc92f492c706540cb87ec90770ddc41d4957879e006400883cd12ab10d45e78432926b041c21a48b5879e0f445e34777879e006400883cd086a10cc30380888b33125c40841ab920e22d40d585990eee142449247778eee24540d585990a062492462c3cf07a215a44b147778ebe160c2ca84950db6255c49a45998356138c2a0875f0b060f3c1e88595121e11dc5f1885b0ae2) (ReplayFast.packedGroup 6 0x7a61e0821082033614007801d01f203041bb819b0332310c1e08de10202326c6508ca503d2259c4b5829f24bd04066f0819b033235640808c7b18e607a463b4c438782310c07c8c8a9887164c2c2864d001e03e400b8c4325a133a60ce819f06f20d7a45dc8cf11a61abc45d4ce7825623ba672c379001e06740cc801d236d33660cd80170042067c0ac920102b921fe0cd819f10fd335e1e08dfa99ab0c441dd425584aa33460cd80170042067c1cd8d6f140d09560cc88f504aa0c4c1bc8d1b198b068c4714cc3870e0e244c64cc182d20612638c19b001e005c0cc920725a1281e0cd819f140d31be1c5838d12c1105e2a98fa5100e2282206c3330c0e1d6209cc139122210062a185051da10ff62a18bc8827304e447792d9127104e62c685850336003c00b8021033e15144c084e30a0a13fc284813907d60ff4660840d120623bc48c848702fe056446c812b108e219420086a511ea02343b783331ad110364c08509001e005c0458cc10b1a13fc1fe85050b0a0fac010813911de240c09584018802103420b8cea880331c42008c6e998326042828910997f0f546b54cbd82fe22ba632c12b07aa3392604c6c923f11e366c988ef04ab09546fd42d98a82302212accc111fa0b64010800f1b2604cc00b825512820eb41d5815711b223a465e891118ca24640a3878c98cb158c6324cbd833604ac4328cd1197e2464171870119cd095666088fd04f60b640cd825511d20ea446c8cbd1272384c4888e0f0d4a3e240c44cbd8aae0e1c1b692d31a764aec6a642558eea330412883af02ea0b64010800f1b2604cc12a893905b200840078d930266384c65e4cc185b200840078d930266005c6fd839f073a0e840ab88e91282095449c9303197b24440958cd884ab0db413d819b033233a46a68d311a1e0a8c17182551bb50b660108d93002e0b640ab8cbb073e37ea65dc8ef062223f216ccd9319f223bc010800f0266066c0cc831311be331465e8cbb05b20a7c6618d9b1981331618988df0336066416b82db198a335c14f8d9b19a933e66c9819b033233e416b88ef053a346267ccd930336066467e8cf9053a23ba67ec1991b2e0c4c150829d11be33f467f8d9b8e7e4b426cbc8ef1b27003c010819f03320b2416386d1026936462c6819b0b2e067c1818309074e1c624c1c98312de1abc4c34d8f926223bc35789389b1315747dd4d798e2a391a6b7d309060935a61a983029ab302b44b2461f86224772293c63d1ab21e1c28f85270ee20d5c30f4d5986a60d6c3b885230c3d1eee4e187ba993b1c4464e4d5786224c126a7c1b10421291e032806d10cd20264048a47149218b45254d4984e626a413640c3842602444b24013802600240614d4389d2474a69dd03902dd018610180609a6f14fc05789929a6b14e43fe4d3387121fda697c38b21ea4422696c38b06ce370a695c6390f3d34a61ea8537094d34768ae8467027e194c7514d118e061e12680c7110e16166a676cf771b8206aa666c55b09b614842bb479f86d23e341dc45a38a9e14bc3cf85a299930fd490248d584422352657c2211c4223561368df911aa0912656c55d008d300e1b38c030355329e3e38dd32535327e0908d328dcb12c437284ac993b158c3c04c9587ea1192648c55d0a8a1e143818786908f14ec09588468cef19dc339859a848308f4120835e991f0b6c16b8d44991b342416c8d009917003c00b8088990f159c72f4c818ede147c3c28dfb135d31f64438ea098f3432c6494c758702476c7e487710c82166a381c5d50ee2185409e449b8e06057a1eec5a709360f7262fc5090c021d4a62ec3691e71315e2978570987b05c43dcd17b0f72414a42ac567088a19cc23446f790aa131c37b4c398e3e33ec38c4be98086350c1f685b70ee500460088dd6979f00447034bcd802231f25e3c01121292f060089124974f004462b479380221e4a3c8c0110f211fee00887fa9433004490d4a1380223622504c01121b928060088ee093e7004484349eb8022487a4f2c01123892776008908493b3004482649cf8022471a06dc01101b5273600890e69393004482249c38022427a4ddc0111f5102660088098935f004475e49a9802240c24c7c0111d6125e60088fa692eb0044838470780221c1a4afc0112021256e008900692ab0044802495380223e624a7c0111ef920be008882e89270044249494b80223972428c01110a104f6008813c8b3700442cd4025802200924a3c377187125162b187010f01103e299854f081d24f60c3817309c124d61c583670a6a249687b8164921f122427b84ac920f202c6e690c092030d741ab82c691f32ad4561831f1561237685c8b2c91ab00442da9030919b2c1420c8b0691930c3c94348c586460eea460c367009108363748fa48023004410648b3871a153c29989c8803f14d48338e55035500462b68011003e06322c1cef910b50f4607483a91c41007e00f8a1307a115ce1d48f4087a300444628188879f15743c041ab86ce2342008c8c10022160c1bc81ab124a007c1e783d108c6119c2b38561019615cc4ad8a0913e640f429a8dcb10b2464c81589af18ce28022b9c1ab124a11d42b983cf003e119c07680cb07a2118c2b3854b1182160c45989eb131e372481e48c182fa15ca45cc56b1c9d07de1cd81f690ef153c7cd46558742)) (q (ReplayFast.packedGroup 6 0xe0c19582bb1bf6008400b8157129a030c0cd84d50756238c47488f506ca08744608d47060e342a26ac94d03360ebc1b383b71032372c44e894111b20fae81e92351fa50e0e2c2859707fa1b8211dc0c311fa1cfc3c688e311d234cc485423187d6135411888af02fe2482118c23109aa08ec1bf8dfb070a067c0cc82cf0242131c080832b12de104c187873906ca0edc77c881a847708ec08080c3067e104c3a2896f0ada1354080830f018606343c683830a6a25cc075906292e740ac48c438390c61e9c1db838911d108c626a823b0202030c118833f07060e946fd423189aa030c2b6818d0f1a104c080830f0656330c4718535132608c45d9893892df08ec498496b89e2315a4a6c38b070e253226ac41302020c3c47188d907161352481cce31b160a8c69348bb871241d21fec4f707f92226299857090ff45ec435c1211ba908ee061823b11f91e360cd819d075222ea11dc101067204e4061823b03111d161b1836512dd08ee471873f020208ec19c813906660c3c0cd81990e8a180c10a81070f1a13523cec54f0ef91e360cd819d070a09b45fb47458e8a248211dc19b002e00840cc823b20ba38543a3810704291d161b2901517ee0edc40c889d11d224a443b89408e7f0fac457473b9e9223d239cc97113160e1c1b386eb076e300c40c851524ad1bb639c8889077519362a28576841f10d41078432898f0eb46fd4413818623f21f5c8e301f2003c00e80c1245d0b166738910820304046f092d11206021c30288af125211e4485429d8c9a0eda080cde107fe4b4414e85e1018623f449888e306ca0b141f5892109ea104c08086e7098e23d418c80490c9b222439d44c78dce066c0cf83030e2a0e144a0920b1f7d104e6f0800f002e0ffc04581070c9a0554263841311b1193647a83870632135683a890a898f04fc0cd819f02aa0c1446c838517ea36ea1f5cde1001e005c04581070b1a4b442c28609033600840cf817f11b20e2c1f5813f02ae104c18283a712822fd4923441389a6135438a8d1d12810fae1c5893102021b9c1f5831911ea1c544a0920b20b50fae373838b07d61c544a091fd03550fae1b2858d0336165c47a871b1b1223a410e8d3f1a060ecc183c2dd1cf104060cd830902010b16498800f002e0ffc045858d0042165c48c82c502fe056446c8d9111ea1c7c18c86ed028e3432162c92108de242a14ecc711abe4b4430185930b0a193c0f392d11bc2180c303829d0212030c0cd800f00420664162874511c60c1c3c682cd20aa04d427d8cd900c625ac4f88d0717da360c26389a6860f4b443a28de1020e180c2c9858d0336067c80c887f06120e9c2688c3a858b079c9688de10c06181c14e810701861d5c162800312e50b169688de110d61d5c96886070c06079c2c9858d033a067c0cc82c512d641544c0876d0f1a06248b88f35060e322461d42c59b02348c6b38d7508263cba14ec1090b26161400781990e961cfc14e8d930d961b44162864d07d62654471896b19ba348c6b38d7508261e724cac1991aaa48946a9841312e50a76061819b033e04e40c4905d053a0d4c1828d5f0f1b32ec47a429d8b26163480a867f0042003c099819d033e06641af83a50f1a26544c689ad1372196414e410193e223d2061c0c3073e0e6c4ce89ed06a6067c0cc833705920b1c50189e1033627c439f81010122237a501c0171c5927b606183a11282165c06183a10736163438d89e1133a0e744f6833511be280c37589309407066c6a281cb11d127b62cb80c307420e6c2c6871b13c20e7c0cd89ed13e327c45018c8d1a05280e1718c8f1a7d27c66ae8c8f1a1127b600b8dfc93c3030c1cd88f48b3b066c0cc8d270b3a357a4cec0c3073e23644ce80c3074225024edc33b18e1267606189db01860e6c4f088f5070a267447749e18aae030c1c2819b11421f4c4f08170853b349466f829d1ab52786065838513421df24edc39d11d126863298610933b09ec74788e2932f1f347a1498389ea400a4bfc5031da125960cf819907830b240f7cbc5058d040619a92d0818706740cf80c306f60d7a061ccd703de04046fd83c1130e030c4bf862d12ed1ea6341877c8187030c1bb89870b0a165c4b286dd13061ea24b2c6030c022592061c19b0332030a3d4c37712de06648828d9f1a7a04843d4496b92d6280c31889e092d718e431789da92cb003c00b808c878307bc08083c1195208c60cc82311a4d0f06007801d021203020f7c1011bf60f046f0819b033207bc12ad1bb12c907be1bb8de1001e007446f81ef12ce030412a88ee83df066c0cc823103dd259e0cd8199194231ac0f58c9a853f07a450589a10d6227c20f4c29f132e1ab44ce41019bf604040f448bb81d209b2190c1991a4d07a61bb81e9078223bc45d896702fa25ac189832119a223d24b5ccc50332346a4b3c1e7001e066445b8eff0346281c45e83131a6122ee1bb81e9078223bc0cc819b04aa22dc0d181ef98e6346c0f78d1684ab0f040cd819902fa095419087619a3631ec0f58d3e86430c84498429f8d5e1ad44f641e983d2237c1bb85850b2e0f043b0829f0db91d8614f893911761d8449048bb830622ba3b0c7611176362a3b0c08702fa240c4988d8f11b213d42a88760853f4b4430386030272240c490847b125107a60cd819903d2237a080c1011bf5) (ReplayFast.packedGroup 6 0x1b6e1b3853f02c51ace2728d0486071acc355857a8577067c0cc837d058d0a7e1ba81e9862e0eda0c7c4eb20c9040644e8fbe8183003c01080c1020213dc09a818f058a13fc27b829f0b0a165c36d8cf6831f24e42a080c1020213dc27f873b061e16142cb86db0042003c09a841709c622ac4988bff0d5a0e2c1c688850dce22da080c0c1031e07a449c81010576066c0cf81990e7e1c644b2830306a60c1438a894086070664181897113be2692181c367070e49ec181823a8e7f1cfc498831911e91cfe0cd819f033225941a9918f060a1c5445e87448e77161400780210b2e066409a90fa857724e40f480c10b0a003c010859710e1040649c81e90182161400780210b2e21c449c818f020107a609c818f1b260df449c88e313be242a0c7c0c1031e1b9c0f48139065a24e447a838702720cb41878367001e0084461823b026a1a9443f41e98182161400780210b2e1cfc060830f06ce07a449c88d912620e2c8138bff0476206c48886a50ec507a618789390a8205fc4578c7911c60df439d84c71281063e0c780c1127207a409c832d061e0d9c0078021118604d443f86a5057608ec1c28dfa90ff04e40cf8199059e0d4c13a887f0271230e09c85410ab20d9c00b854309121b448fc8ca709b60484716881b1806311493d89b883d3030449c81e9071a0e2c0c788b6917b0e1c1c68c6f02aa26e245bc8d920ba25020f4c30f06ce0edc11d881b0d4a1f1c6e9917b024237540f4841711563d3c498486b8d4a21aa0c7c0c1031e04e43808743127221fe2a0830f06ce1614007802107fa0fb409a841710fe0e34601823b1156127c24e8da4915727444ef897a90ff279c4ef898a90e31b740998dd503d1063e43f80c10b0a003c0108597031e1cfe36e813307fa0b1414f8cf6831f03041878367001e008443883fd026a105c1dd8819103622744a08fa520b6145446c817f0f8e374c0b2818f0e7d21fe06083b1001e008438a833f068621c41fe8135082e08c2438c5850b2e0ff436d47638f8e21fa3a2c54106ce0ee41818c00831f02b4057897682030df44b240c1818224e42a08101031e131c4988745063e23bc1be88e30ec624a48448cbc8ec736244748dbf19791d1649c80c10202063c26385410e8a363c1be88e302fe31e445747459862376a0c7c021002e05641b3818f126222ac48c88d9071615543b18745204e2ffc69d82911032206c0a181451b961f1c61e476392620c3c18c8d9111e91d162a083670e8a226c6c787648e8b0d9c3d3902711b107a60f482c52209105e0cf81991dad030649c81010aba16340078021033e066409c8fbd01821d1420b87630f0a22f443888c3026a22dc16748c38a8615da45ec1010aba3ef406089390e8a04e46c988b786fa15044a688e3261624a23b1c3530272105c2ae8fbd129a364c1878367001e00840cf81990aee150c09a9275059d105e2ae88b70ec6105a45bc00f0042066445b47458202309c3a248b78a0a04d412a4745827215740078021033e06646c984170aee150c09a82cf0e863a7a20bcd93001e00840cf81990a0a1d3c81f42558e921d0416640c18202416408083ad0b2e04e42c2858d033e2f3c2ae8fbd127215040078017003a05fc060841704621d14044838704aa25a405689668e8b003c2a08017046202243d282558336066412a4417919622f445b862f070e1e7a13bc487108d040649c8941020204e413b830f03321504858915106071a9440d8c9f059909de08081390b1a066c00b80210b2e067c20b86e70e460cb46c9835306fa0c0c0ac8277142a262c2a0817f18f2235a13bc021002e056409c8d9306fa066438c89f70aa6261c0cc81390e320e346c9837d06a6066c007819d003a1d140bf80c1194641bc0b98819192e22743bf865304b209dc4c84745815a05fc4694719871a0d9c2a08718882f040409c841706fa24e409c89410e770e343a24417820204e420b83671232230c0bf8c6f12820edc40c889d0e75230e4618939071a0d9c2a083b7103222747a489710f4a22f2461ca151372262c46b8387247e422a3a2c367033e06642a0823b21a6300a38cc23b1eca300a20bc19b065a1d12080c1011262165c2c687190336105c187874599b20c2220bc941071a105c67689f6882f25041c685970b1a1c641b3819b033e06642a084170476300c35286af0242266c167835306fa4c744be8c7902fe231a20bc38d19d904061b3819f0332040450a89fb137228444618387118208ec40c881b0d4a1abc6e587c71346423c8bd896102420b3c1be898b211605fc46b410186ce067c0cc838d020206ac40c881b113a1f1c6e987451eee27dc11d917b20a637dc352812113360b3c1be89d5017225f2080c931061e066418c8323136a269c4b486e9082e0402461c9b9063228423a2c9f51e9226c239fc8d3119e3d3c46147399032372c44e83ea8ddb0da484e876488270da418f8c131c150e0e70b902a860f13b46824231846225ba11dd1f5076d08c611886a502020c3c06185850b2e1c9411d86dd065623f449c88f506ce47d493d423b882604041c1832b060e08ec061818904621a94187891911de30344a0815f0dce1bb42718c0687070c1c209823b04620404061894d07061b5c46c88f51232244426ac1471a850e0e392833e860f104c11d87250462040418780c30312))) (q (q (ReplayFast.packedGroup 6 0x92016cebb0edd00862438e80803b188488c401781d60632007c00f018600740f38744801f00740f3858d0b0a066c0ce8199005a005c02b800f068a0d0c15c832123760bd4156860d086210ac17984dc801f015c016800f004200d40994017803a16740178017003a079c1a140578b3a0072017c01d0b3a016c00bc08d005a00740f3819b002e00840cc82d3005e1c940ac8d47064216748dd8d0b0e9a1d1c76d842b1b1636341ff8d710b921a5437b402f811a005c0108159003a079c2c685850336003c00b81991a8e0c848dd8d0b0c1a182c215807d0112015c3a286811ae235ac07c802f1951023600e859d005a00740f3819d1d8e00b4007802100b60cb4099405b805a00740f3833d006b0afc1488725061e00740f3819b002e06646938d47064246ec1928d8b0b4a1d4476d842f085636346bd83ff1ad635c424c8830805b00740f3819b001e005c0cc8ce31a4e0c842ce91bb006200b4392874d0e8e1d446c58d8d1af60a8c24e85a50d2a1adc43e882b011a0ffc2178e7d1ad500b600e819b033246ec2ce83211a8e349c0f3858d0b0a005c010860d00fa0ffc218842b1ad635ec6b883dd00b6172c4138e7109820fcc25f8d0b097222046c6401d8182007446f823106f2030c0cd8199116e0efc108810923b1007601680c111be08c42c9858d033a165c0cf818d03121e3400e8763070242fc26383a502ea05e433f82e2803b00b446f8231001e008400e81a906fa04cc09c8ce2803b00b401a8ce302720aec187801c8273066469385850b2e1b7430388ee803b030446f8231001e067400b8199003a37141be8df1174e105c31080a3070a1a9492f88c3137d00d60cc802d0182349c00788df031a28542c2823107d235ac01a8189045a16340ce80210b2e04cc09a82911b8a0df46f882bb06560afc24a8621098e028c38d8d8b20a2363434a8190805b237c118800f033a00841628df1026623bc01681991abe3a14671402d91be067411882c51be204e40cc88ef001e008409980f90b0a066c3048215010e041c1f48ca9005a167e2298d6a805b237c118822d033235fc6548d271972167c016460983321d3448146078546362a162c13911be16140cd800f004206640848211042a0ce430387510e9a04cc1f484b3058a338a09cc0c111be276c0c640c18182066446f819d04620e04122925d02721d8c304830f1426067c85f8385014623f445e890a9427060c92e40c191be08c450980c08577237c0ce82311be2066c0cc801d04220aec0848ebe97570e5c6ec4a158336066430290249427060c67240c3833a066476980c294231e9c8a84a0b843a47c2503c31d20e9280e05c8fef20d100b6049802c938b18b45d94761938a1d82500c63913f714f43cf49f78762336a060c0c111f9262e2a1898a93eb194c7bd49f386fa33ea4f8cf4d233d27b609f920293cf14cc3cf49e19e8a370446049d7891213dc26d49d5875242fa4e8c1b320f9273e24484fb1d6a4c8426c49b99e361d6602284b287c711b433889cd0ac226e43ac80ed07c51d6624484fb04e21d6470d89b51ed91d6613884fb0e120e8c75a82731e560bf41ab8758939b122427d856107f22eda3acc2292516036c3fd85f50eb10f8e27d83e30a863b421f1c3e3030d26e61f1867103364854138839d01da0612079c1d301e609c2236c6031dd90f8e338848909f60ea47ef80f51d2e45ac0a9814f139a08c49198273201200940ea835d04521fec23686a30b360f8c77884ac88db1fec27d85611dbe1bec23689b90b3527367ef92f7091213ec2b089b5246526e61f1932e936b386c63f49b19f02077c3c049ad8d22185434949a78c06085c01d82128f170434028878a81af014404980d6934b1b443ab44a58a7604ac25249a38a8e1b243f286430c7a1dbc3a983550bd621e42cd46cd802a1b324cec52107ea3a5c4cdc86710be13624cac75700061d724c8c55f030926362ae85430c1a262e281857680130034004815c930f0e342a792e892ff28647ef41d98746088413681d9070225fc947895292ff0e041d182211c8632ba4bec3671cad25ee18f88ce92ef04ac6014973827e3a8a4b8c3a306ba0a2c6a4494186c6250249cc3a3127124c6196893089ab0e4426a420d8a9e08324b7c12b18690bf61ac82fc92d3150c4bf49678a8e3022487c0391dfd169e1bc91cc8817150c48740558816015203dc5a700f525961ad89cc82cf0dc40b341cd832607324b0c1e719690bae1d182ea929b0e3c85449418622405a49cd215140124c61d189f287cf35dc1f3492993ba2f3207dc36301f524861b1901a81e30e9c509407181e201c248cc38118a524461d389ce91eb158c680878491d3158c46bc37b0742235a471c28b0d45236624484f91991235e6888e4e91a70e8413a48cf989615c2465c3a317a5231e08282449187003c00b8021003a264c45e853513ad1f7e19187398e72409a0d4c5930b0a192c774402d805a1f7c0d4426384f6098a45ec53f13250c860cd83211a8e07b46bf46098b1a16149688de1010e182245bcce9018522be373861e91571a946ab40fd86ce0e2c2a883b901fa373a442c381182921fe188907490e30d9c5d542e38e36066c6a38d0b1b1a1844171898c8ec70e043238ee88e8b066c00b819923a91cfe1b6904a8e7713f483d471987ea31f209cc3f10271) (ReplayFast.packedGroup 6 0x25fe450887c839f23fc41883cb0792403c40d8367039d25e633984c692eb0dec17a495f8c864c7a4aec54700b61daa4adc8310a6a0f2c1e4854f0a391b361d08567190e067c366878492b32f8482a837f0d96148428f86430c7a32040ba83590d461e0433380c292ab003c321863d12a71c1437d802e92a3122497d464d87960f24326494f86ce051c2aa8d3a8c2f185c3b848a384f60c54451494b8cc2149a4a4c6490ee525161c491348e531ca43b24931903224a644e887c92471594099817a91cb239448949119ff6420243ec3f50efa1dec32986e710f9242e1fd920491eb13b448d48f1922613c449948ef9286244c46988e589ca246a46bc62113cd22c622d84e09093199c64e484182aa236a418c2db12451fee1e583c90aa215e2071c6671289037607180dd00490e0e29983831c1516162a385848e83159c2c2454b8e9e1dba16dc54b1162060c16d454b8a962414239890c85b70b6c47f464da2f6150477b45db86fe1e32292cdd30f8e45ec4358dda89e715644eb43c59e4a23c2179c4c320b50b6e16d890c8477150411d42db921624ac17982db09e60ff46038fe70a96244c1e288ee89e70bcc16d854b094715743368e9f20be15dc5c285db1fc90bce179854305b63b421e3c5430aee149436487e52666222c25842f38c9a0bca1e2c90509e624ca179c913128614dc1e583c911b6155c408888f0f8a242c3fd84a285b70b6c4a183b1078a0f242ae88f5078e3e0c1798841116205fc472853f017241a43e5883908ae18845dc8efd06a61d043c242f391ea0f1c7c188310a96143c472853f078a0f2405c90690f9620e422b862105e50f1e41884e30a960f2c1e38905123624ec239853d116205fc46d855511ae1adc0af88490dce132246bc38b11ee15540a388d691eb242c4954831921624ac27b891309fe0b6c27189331062250c49d8e631f0623dc4728387063241d2477c8ef127519360bf88f485b70b6c32688f5916221062a584731209128e495893b1f0641a447242db8a7e23d42ab838d09c60f141e583c910221adc46b87c510322104450905b12220b6c27f8913123649f425084a320d206ac8c988f10d4a0484472830f0b3a23da16dc3c5079627bc36d9069035649f42508121130a0c3c16d899f0d4a0df47c989b29223138c1e283cb1226128439581aa91eb138c28284f711ea24ca485c54b08e2241246fc3ab07b919360bf88da8a97152c46d817f0c991e466fb831f186119363c888df0a9619344c0895c92070f84805464d8abe1e4432688df127523f64c885768f23237c3c884e30a1213f4281893311fa23d61c688f5123523f62a583cb1276250c48988db075a0f741bf88f111f31ac442348f587960f1c2a986e9241a3dda477c8311265237e45888df0f220e3489a890c91d33d8c8b448df9162250c46f84791219237e3c8854b11be25444ac91311b121f1c8a7894891bf0eb4888892a84770e341b48c0310d608ea3c8c8ff0302236c2a5c54b0a8a1e4476848d787960f2428e87db02dd230e1cc8827019622060b88f5d0fb21b9c453918907ea21f676691a090570da481347bb8c5a1e7a3d4c7011d41152e3d4893b0a9621f41c583cb079214e44408d3510221f4c447816f20ae24cc3dd882b128522de37386a518bd1eee24d87bb11ee051c48d48818716155c2aa894312361eec499905717fe226c18c87a711ee35e440588ea8a971e4443e88ff030622c4440854b0aae15544a1891b07ea3b4470f8e630a42266a440c3750a720f2c1e48d3510221f4c3e2888f221245ec649905311d6127447280a30ed21884708487d92d2244a429c48f09312146316903a8f531ea43c883c712360fd46d64831878a0f2c35685391d02415a415c3cb0792284428e482787ea34723fdd2e708aa46e23ddc7910e023a842908ed08f531ea449d85410aaa0f2c1e4851d101e1f6c453908f11ee126c4a1903d0196126c4a187911fa6194c28b47a9926624ec2a0855507960f1c1e487fd101e206c424889909921b9c3748943195a23fc3c9c36907164c4a3c8c4e30a1213f4281891b1266244c26a88f70aaa0f2c1e387910992212429d86b68f231b9c374815f12851e361d383dc8ec70ddc26747458ace451a397c6c5005d1c1e42988f88e0713fc5e446f7844204f48948f2684b70e3c0e5825a8dbb0de495446b787920f2c3fe467786320c5457e460996160c44598406980d221a2303c38d06d217f429983b70e5e1ccc7a68fbe845f0d3411789248b970cdc98181368b4b0024185459d850638922cdc819113a0e342a787a913cd165e07482708b2718b44fd458d95fe04ac59c400f801e268a0ecc00f03b1161600788d689bb003c47444c7801e23d2260c00f12fd12fe00787ba8933003c33b442f801e340220bc00f0e050fce0078c7487bb003c6484011801e0042192c00f12510c860078bc685eb003c3c942f3801e1e42171c00f0ff50b160078a1881e3003c07842bb801e282215cc00f126108c600789ea8423003c4f241a9801e27720cfc00f13b1067600789108337003c4e44199801e270a0c8c00f226505e600789ba82eb003c4d74159801e25e209ec00f12e904e600787068267003c4af40c3801e256a060c00f12a90236007895280fb003c4a7405b801e252a02bc00f10a100d6007813c805f003c2cd4025801e)) (q (ReplayFast.packedGroup 6 0x1a425f6c48f0d452f7e90284e109c61b9c4b64bd98c921b825e9c6471bf12f365bd84f116bd2f2614490be8b7b056419285f50b792f1e1d190be9773140443e4a8786221ad43764a7b94f611d45434b8f905e0d7a4f2ce6713c9286619a91d8942f15b44f24a0d8332411a4f1c1fb16c126e683a8ad693671b5436180c3134f06a43a5c5ed0d211a2636386bb0e9606a4344483787a62b5a37fc9b90af51be65178b2b0df2269c1c689e2847b08f416746f9969228bc59586f9136644d237ccb2b05e206342a28a2f106e24643c591348237046c13646f78702191c6178fc90d761bda293c66f0a4e3eec28f90470dfe1be450680c3254d285633691111d3e3e8429383530df205d4061931694273f240ba492586ce2492506c17525fd28263e39130940b14bc2988c5091eb0eb42b588f48f87052c003c7c3000d27be29a87a493d703d46a449e98c92190401749e583f614346bd49e3a26a2d224eed1fd11811e0e83b866f0756180c84b87830df205624edcd2d20b527663018fa11d3e19b437c81590d1518ee2d0863a93970e3489a49c986da05924c2c30f0eb91e2e1c689848c771e2c31d4837945e03144a38ca8819b491c7e986950b86033408687978f2e20da4e1c3ab222127063e38dc6937f0dcc47249bda3c646924a3c0af015a2f7a178c2f116cd250e19a81af128d081633882050d210bc6517894305e22d244de8aa10716245c4a28aef0b262d8c6c48b690aae0e2c2c9853d06d21e7c60083b90c66189440c889d1f4a3f4c2e1865f8d2a197a4dec0b115ae25145778d7d22d62d8a437c6030ea9197e32f886f102526ee1c68387185921b60d78dc48f1721b4409417982f21e2a06bc17901ad0c0e0bc83028f7305e43dc49b982f24a4a0e6c1790399001e0bc80068f3705e43cd481382f2204a41bc179106d15ee0bc857a8f2f05e43cb478f82f21e3a4dbc223058926ce1c58389171d269e70f8b6885e30bc459589431692269c6c48b6903022a846ce89df15ad26be0378270934f2d245178d7d16c50bc65958943134e28bc5778b4905e246943e28dcb23ca43045b449a796c628bc23c8b4885e30604550420586f2169c1108e890b2208142e982f12199268e1bc8c66933f1afc36781a893370df484681af026222324c8c3a7222126262848ed0930b0e245fe4981a1064324195885692b7180c7204943926a2d8249dd0c5187124d6517893388ee2d2207ec0fd126924ae700885a92370a0c7b447bf86521efa489d1e516d124362e78690920b188450148ff8dfe0f3a0e3c60307e2074419982130a36269c77e8643038d067e2b3819e91ef0dec82a86cb0c420b240d0823891eb3f240cf48f18fee18c405c9069069a440c929419f8f0a1be40cf48ef90362302444c38d1b863e6a08dc11b111123ae1a28308803b14cc207801d22cd166e2cd880a91cb3d4470b896a91b7046c5eb82fd111301ac0ae4869985e191c8e186c303520c942f6868890c3180443448319f420fca407ce9f0cda1be47d08159064a17d434447fb81a21fc63e38dd30f5d1cce40c8859111e0edc444873319951ebe0bc83750a8245ec0b28fc5021a00ac3d742e18732372c44e82e110191efe1bb82831ed20f123bbc6cb1f6d107e20f86010d26224c34885d502b106fe0df8f3f13711ade141832b0fe119361b48f471b820122049c17906da0ee440d87c70a8230043cf905322f6184c04992930605108e1ab8c668797166c8a843c98a7e0e6445e906b2371049e0bc86af00a237dc8828899021a049c1de814b20a638d43df43c58fa6228482d92470dce04fc0fb4017802e418a0bcc17911dd0b6e3e2888f17b105e60bc883120b224ac23a890c82f3236c41885350ff620c42a8853507960f240bc82db06ea147440786b70f9e226442d8ddb10c21ddc47289bc839f16b424c417987920f2c41885350aa2203c44c81cf02f21a946ed82db85b624ea0e7c8310aa20b6c090864d127505e616d83c507920f2c41885350aa2203c44c82db0846188481d89e307920f2c41885350aa2203c44c8621207614743e787a7039e0b6c834846f08ea26244e58a0502f219b48f289b7218e27044608a0c884720c429a855107920f2c27184b3096a203c44c81cf05b623ac81d89e308de11d44e58a050ace19b4346842308c523ae41885350aa20f241e5851d0f9e059422a890c8eef0f241e588310a6a154428e87a71e71073e16d88310aa2073c29a83cb0792285c1ba851d101e1f3c44c816522c627a216dc2db0eee23ac2a388ef09ba23fa477c1cf128523ae418853511d61fea16dc16905b63132475c16905b60624472c1cf106223bc4784777906223ac3bb88e49083159c2c24777908205a449982db0eed23ae41885350ff5210641885350ff623d4418434789c624420e7c1cf10820d1c981891b078b0dd449d434787960f24418900f1142153c1a385350af2138c48988e509de21f448243479082073c4ad87cf106214d41e583c90a9e15e41a38399072e0e4c46d88eb11ee0cc448d891311ca49f40aa87090789246e418853512b61f3c0b28841039e153c1e583c9101e2264981893b22c62432420c8310a6a0f2c1e4900f10b62284499902b1e8a246c47b898107320e5c46d88411fbe23aa4c0c8310a6a0f2c1e4854f0af224cc27a8905201e216c815891b09c6) (q (ReplayFast.packedGroup 6 0x17fc21b40758cc2131a00dc01b1e0100de348868f0b520bb4532860c8037106c01b8173186a336c1bc856500363f3403a89ff0516120c11f805d1d963c5c25b824902ae1a4211fc41b006e336c03a801b186a05cc4ff828b073e0de4348868f0bda0564862823f25d50a2e1bc839f07864b3c348868f1ada16a42f682ed0516056220dcc350036483c4ff41578bda10c4215815902ae4a12177c6910d1e119c2d483f507f21832176c70f0e2e0bba0abc71b256642f2081c5610836013c868401b806e1174230807519b60de42b6801b10ea055c047805d0206022478b8ea9007200f44bc8249048a0e7c782835d191e10cc46c84e305da123c186870f0e2e056433f448f86f20bb429a85610ada4b3c1678a770cd2191c0ac85491cd50bb6731808b259e083e2d882ce82af006c01b807519b60de42b689ff02ae0bb410791d885db1174230856105da19a426686930c8e123a266c39b10ea17dc0d487630e1e0a2e145830c891f10ec27c848e85db0e6c43a8379065e3a34675835d044a1d8c81b867e841f336c03a801b13fe055c1a0820f10d2006c4ff8cdb006e11740ab820f0cd215842b6885f11b2123c2fb82ed0351123e349815905db123c87f420f806e118403a8cd709c614d453b41578742444461a401b806e1174230856100ea336c1bc856d254a170402e89ff041e133433486050d26191c0ac848f0a56223400d815705da236427084e317cd22362b08bf3133913361bc91d906f24a9475b887308ba11842b083350b9a2eec67289d51279083e1bc92a508ba11842b083a10f0a022c1e18a7911b217342d9820f099a2f0c32485488b9b0de444645c199b60de42b691d9006e336c1bc92a504d611844ff84370b9a082c2ff808b12f2181433f4437887610dc2e0821496ff2dfc5c088a3170532561bc90a50785131e1d084c692f30894878408b874225e201bd23701fe004c2b092cd006e111c64a808a836731ac42b81b284130de41048085048a0d6c050818699db0e6c7214ceb886e10ec27c91d099d31dc43b685472001339e5848b1d11462d6243dc22106f221ea63bc0651c5d0bbe1778c7699cb151c4164cdf958a3d3c55d40a19e1e053c4918447014133762d4928299b3158c8a44cd7887610d42d68e7a99a3173c7664ccb9dea3c7477f476382e61d8a630c3f50ac210ec89b91a91d891d8e754837910be460403287631cd23a2c7b94c29a0c6457c4914bf389f2152253bc48108ee2ebc614900318c1002e0058eab1996248a214c427085229da5f3cbe70dce11dc5a78b53200610445f94ccb90ae353a662c3f510cd2ede10a87bd1c612236104888d049106ce0d9821485db0bb4664407599b60de42b6807504424aac6339271030d21ee708887b048d01d666d83790ada47645db850100ea1d3c6178a6c917f0de445f407599b615b41bc91d9176e140466d833b011e0cdc19884fb09c6234c8b0807499232c745ac9305161107b668f8d4103da35ca3a1c6fb0e852ede64885a313fd175e2448691197a175c5db4cc3a51a092a65ec693135a0aec17187529923336c1bc8c910ada476265dcf791d523dd265acd471afe07b46934c9199b615b46488187195f0fd419d833706f2319c1cf8ca10bf71d1c2fd4ca1886610ec01e91648e871c143a18ca098f310cc651843a8bf717ec2f88c791d41328e01e9278994327a43b64c9f96b22dd496c8b08993708841bc8f731c212e3e1bc839f1e1e053c1478b8e992f418c0c34c91890236da647c173030d323679d8248991706bc8718df09563061c0b993108b471584280860107ea1a4434992c10cd205620eece1d1fb23e040ee81df1fe901d65588c8b00ea32348e08afb16422c8c2d18b16991b2bb45718af90b462bda645caff168a2d0c2d18b3895632ac455d8ac7158a4b242d14c898e8e1a4a643c3f50a02158438c8c8708ce221c382861b8c3619fa643c52107ea332475088670e120bb263fc24b0b6a091263ecb7718f711d45a946a18d420d7a63cc48f0d4231de88e802e87f71a8426b84db07f638ba63acb231aae2d7a635c0c920ba1c2c24c41ad86ea22840d688a698231b2c6358c1098e710cc01e843a98e3158c7dd4c6f8d221a3c2f5815898d749347324c6386fa06bc195914123c23132629d1130931223601b888c92b70ce44ad4c5193d24152626c37d21210f9e1f285b707cd312e1fa9138989327341924b9b871a0e1c5cd4c238a3225aa5ecc4e310f9185e3568c008323185c0c84a75984649f463149d587021484247876f17b21dc2371c22113a916262c4857d0e0a1b8c3a940ff997203fc642487b808221ea537c6470fc9296e3238fc9185e1aec19281a90d1717ac3454a59a4fa29624a4ca6f14b64b6453a46c787021b1c4a44c3ba08228b20fac1f500f1073e1fa91a1226e073c21d404584960924022882e849b06e48a0824c986b120423b8b4c8c13182461a4baf89022eba304c6091875310e3368e9f193a1c2c0ac8325187b17e43454c3b963e0c7c57d4c3990ea30b261ac609162130c61c68859222a218a508ca111151309e2908f22947b28f42788a3e8cef309c51646098cee1822616c2830619309e2788a34950714cc2978a82982b1ec421c40a182a604cc41780a098272c8c1888b0e981311f423b8c4897fb17c42fd802e97bf221c5ef4bf58bde) (ReplayFast.packedGroup 6 0x4364266846722560fe414244cda1b219a40d481590bea1a4a263ce390eb112de33692130e890a161f385bc826b0a1405f8134891f0e245a9907515c1123651a8a250412287a197c32f16a511865688d33166d0bee10e81e480172b9c82c8b27165e002c040c3d3159d002e1d68c450aca336c17d80eb1c2a418c05090b71622117c304833f001643ac55a400b8102002a22fc2fb075a03ac05081b90492192463544398c72279a21bc389241110568348ac8865f34cc57042fb875a02fc05e810512450be61bf86d50ed90bb60438980849f13ec4aa87e4848f190c4a9420986323d146e0820186ca22420f2c37104f6265a081c60925f903de56e8f451599019e18c8ae480bb41a4521404f836e06a201bc2131e3e085a00dc05d006e15b400d92f7030d006e01b856d214600dc70f856119b615b41bc839d0786088400d8e8917ae19ec07b8067086e325486292711e56386c43989e9201a3b7446c804f1471019e66d8379006e08841ce83c30ac22f5c744867b01ee0d041008e3b20fa006c70f86750a6a040c4ba80670cee01c2081d2e319b600dc1bc839d0442192c2c0931a81ef0e7419b92ab0d423cac70d84e10e92136202ec0370ada45ac0c3404f806e006c66d8e890ca6013c2718a81104e28f2027c72101ed00fe2b08e1d03ca481201bc56d030e336c01f8379073e0f0c01b8337090615b421b8565009e017427c88d907ea217c8958ca108ca19a434385f7088e332c81683e11245017600d8cdb007e0de41cf83c3006e0cdc8f284830a6a082201bccdb007e1594027848923ca00dc2d184f911b23a840aa885f133a44ac3728669256500de66d803f23ca006c2b2804f0a6a0de41cf83c3183a15b402e89a3254a055451c848d0a9e15c442d8dd302060e5c8b38653006d017666d803f23ca006c02785350ada0174104ca39091a01c651a9003144901761bc839f078613ec19d805d011e01c41048ab105763222104c379073e0f0c19d89cd09f61594244817b041217d43a68c490dca148c123874710f20d7466142478d0e3582104c9cd09f632f20d9cdd3049d040e5298a551fba2932033ca8d150a29844518a66809f15b40c3801b19b614d42b68103090615940d98677009e28e4104824722ce392432986e707ea119c8d08b8510be019a123c39308c108262898d7a8367336c2b68379066e4762081c137003630ec67140f7947e400c51d40858ca644aa033c5291161013e66d91e5007f00fc2b6808519b607741cd81b30412013c6728103088e21d403380f6809f07741cd83790786077419489d5009d082666d8085007e07741cd83790412122402783c28207040c0c3404f83ba15840278ee505ee1382104ccdb010a00fc0ee839b06f20f0c0d98cdb010a00fc0ee801b065208220d9c085007e07744d18cda80bb15844e681b2807f0be42b6808519b60de42b0805d007e151c3b7922700b60fe48ec83790a8e1dc43248e6709120efc1a082ed09c21d8c64b403f99b60de42b6803f23b1017e15582bd0ed901762b68cdb06f2476402e8489010a0be400d8a6d09f23a8446c8cdb077e0bec1a0885f00be462c25b405f91b213e41fa856106f21e1c123808b07be1b6420a843880bb0be400d848f19b60de433b8a83007e0f0c1d0839f073629045108a330ae221646a3889d03963e6c533403f85f2123c66d83bf007e021422f856d0a2610c47598561065e32d478b805d00be119c44391d708350cbe2b0808519b6398c3c3808b068206ec65a403f99b60efc2b682f9010a123c22f8eb30a26158401f84c7099a16bc197912b1d9e46843b18ee6899b0be42638f290ada477c22f44c7a376123a01fc3bf0ac20de473187870682022c0dd8d211e0a00fa22fc01b0cee35ea01ec03d07d9105648784b285f3336c1bc856d23b2336c1bc82f914da1404633874321de217c38c42f999b60de463388d305f2273453688d910be106a17cccdb11a60de40428415011e117c1e1839f05f1117e2b08085082a023c28083f52582498c66d837918ce0cdc1df828f223a2ff42c4808f0a02234c65791950835105666d856d091e0de46338085082a476428083f506f20cdc1df85fb182a348220accdb091e0de42b691d90036336c6b28d7b066e1d44690845f082912de3088a20882b10544a442478ac6183c8d484f90c1616bc66e85a907be16ac12384b304463afa127cf711381040e83191b1185103de127810301ed123e00d8085143911861cb8a4e88bb19644fc42f9a32a321a0d9d101139d02160428cdb06f24a940d9885f05f106ce0d9856d19b622fc00d8535086e02141bc92a5026e30ec22e846107ea27542b08379254a217c270918b253e22d2230c67714c506ce2b68cdb06f2476445f8437010a4a9400d818710be06cc10482f991b229b2104c137187611720d9c3a10ac21e1c3398785085e1c2c3888379254a27a42e6876d0b5606ca0f2ce1d03c9021666d83790ada47641df8cdb0ada061c1bc8a6d086e476410483f5254a119c2b0817b029e054c1bc8eb7171e0be40d88085223a1ef433f445d8dbe28d43d58cf6841315841bc92a507421e143c38673098e061c2ff81c50366088c9668208886f0de450c442b9c7220d4123441b87ea15848958cc5110e186a145ca8b08ea29fa11fce43218a0d0200dc56d030e006c8b58c3482af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106c06582dd072e0e645c842dd89c617fa156c4750a9e05f4298857110b21c3c552428b8096055a135c37b155608561fa83950c1e3fe4065886682af11d45bb4107872e2a4a073c5471205012e005804b23ca1c62045c46b168213c459c404b8016479423a84771466137466283f50116038407385631c9e234c73183a10f0a1754385826b042a027c1bd8655020e041402581570681012e17c82b7174e0ab4025421593d2470c32a931f0682041c2d585b904290a1616e8350849f11d4109c477146508265b983d315b9013e5ac83d315a9010e1b2836917c9007e271892913fd002e005801f05160d9c29a8b5115d608245a98043153a3a64044907309c61f1c3b281630d4a12740908b47096625447f98e39103210dc4038ad28087007c29a828b19b608245a9854f00162bac1c48b51086a0d9c02180eb20c62c543268b4f049e122427d803f050a0c3c188831716022ae486c86030426013c1714285876e48a440d86531de213ba127cb530a9e03ac8318b150c9a2d3c5a3843907b60a14305401f886a007c127800b05163f9c38b843308711d8e604910c8eb32ebc53d47498722253a160c6451879022e0458fc085630b041584707866e1dda1d8c3b10e0d1d1e1c58b9a8e8b0e045e946f7a28a1bda2c1c01b126913be1ba8ca689a709444b0448d871634ea1edc37507b50a7e1c3829e88732d4c59b8b471602153c2778c570256160a21ac01f0516002c1048aeb169a10745a985010a9e222432c841b0696032c5d54209803e15b46228188803f0a2c5a7801f00160a2c1048b37153a13d429a83671d31007e21a82090516002c82c8b37169e2d4c23e84f5145603ac8318b150632007a21ac28b0412107659b847b16990eee1c4838b17190826145800b04122a745a78aeb0712154429a83671cae0ee42788819168e372c246420980160a2c5a78aeb077641645a9843500362b4c1048437162a20840aa881711b210745a34435a0b22d4c29a80428777002c1458b4f15d62d342408a2b01d6418c58a88c11032227443b84d316a50a2e1dd828b086a10e438c8fe708de14c454d8b43168a11865f18088887310d41dd828b0e3214c42378717049e3f9c54d8b4516722bfc96d8088886b0a2c1dd800b0e8a118482c853108ee11bc21a8ae916862d1407583890872153c568874705c6194c5f18f108e8f03ac8318b1316720a145438afe88c311bc52d846115d11d16145871988ea4cb2145c3bb00160a2c03284330e86140423a841b019617fe5528b770aa22202145c5010866311423a8477083603ac00d8a51149217fc14584370a9e24c220dd12b0836175438c474387120e341c58b948bff0e241c68a5689a731ac82e83ad07ea158407584651c2a111c269813318e6020c2ff8c608e430e1c58e448d891a36ea1ddc3bb1e0d1ae65ac848d827e23621ddc53108ee11bc00583bb091a1ae4390854f086a03ac021906316822d0c3268b12886b006c51b8a1f08722882021c3f5071a1584075912b08ca2f7c32984470266459c04184e3086a010c085472196fa2dec51c80eb20c62c8c5f188ee891b0eec23b846f001641642468a2916822d14075906313c22c4a30dcdc11e8912361dd853108ee002c30d854f091a2bd451080eb20c644ac572865306ce0c64914448d8a9e0e34390801b143e12341b281551cae236433b47218a9e0e340759063198a44ac32986630cd21df435088a90c124be230dd05915f228e40759063198a44ac19786630cd20e0432383210ee62c3c352805b18e90eee23a847708de002c5198af3167e03ac8318b1d0c362dd40e783ba8c3703ac8318b1d198a2bcc5b9800b0b12230440c889d1e8a24645bb449192960dfc35080c10a421db432180c3085e4382206c389071a2fea1a3c53506ce233a00ec3690039073e5f1881a8113154445087d310b6416c7e99247207a15c43738653027e032c1a3400b964e002c2378b2480cb15841fa850125821c043d490ef1d9a1c6424884892342073c032867323562ff463c8c73081a00940708088886714041fa8601227e186c219803d0b661a4a387c3990e1d1ae625b8cda8017002c6208ae7164e2ccc33d86b91fce140459a861b0a9e0e5c59481ad17711ae623b8a2715ce2cc45f188a10fa61c8454c86b90aa20e54336912d02e11c8625b80eb166a418c7a28b108e370dd45ee885a8c1f3fe468280cb027e183a005c00b1e0d1c5e86c905517c2190c0618523035247ba387c3f50ac2372c44e817102de032c09f912b110e194c8c184e08d732b9c54c8b35072e3fcc5da80859ff2459c06580848017002c59346a186fe03043b7400b801619ec237847715ce2cd45138b25072e03ac8318cc5162230ac567821d20d20dc43e2889d101a3d1413d8b3117c22bf2005c00b1e0d19ee5938475165d192e8348ae08c3712242b083f50c023a84960843307be254c0d48db88c1f15841fa912b110e105c27043d98c5a4b9a1ebc3d907ae1e5a1ddc80b07760c645bc460b886e2b4a2fdc10d01ad10e61c484388b9b18b44f345af86fa201c2d781b28b83470c21745af835e0d0a26cc53509b216bc2c444b7875a03ac25b45af87124c2c4f3862d15a516265a68d3315b5136656f84cd9a662d42263c0bf098e0922171c4fb139a12248408ef1088a0b8c25684b50d72222c346428581d6) (ReplayFast.packedGroup 6 0x1f143e5925f101a1fcc14c43f986ea4c64829812101460b2c96e824a87bf436462480e085c7158c1718e4e84d71f3464942158d96436482a833705ba030c30187050ea903862d190d907ce31bc33485bc8097158427d83fa803f0e5c7e8400b8ee226cc3b7400380962bac29a8003009628ac005801189022d32005c04b0006006c515800b23ca2d4c1cb8ad30a9e324c7fe801f0f89000e0258aeb0a6a002c0be804b153a09ac005817d0ac2000c0258551072a2d4c5a688d307422d3c07084e309ea13c459b8b4707ea12242c288d909ae2d4409f87150e161c440b78eab0fa6374c7ee8bbd1602004456940e18016012c00180e116a20dec10a841c81c315442b8885b1ba61f1c5f580d301a23f0c0258003169a242407c8bbd0f5d00461fc80e118ee00445e783df0db212ca1fcc56107ea122426b870b2256331424c83df0db212b2135c535001605f40258a9d0006012c5a68877114e10743ec88170861000e0258aeb001647940258b530a6a002c0be804b153a002c135800300960fe45a884332606320c59b426b8006002c025853502fa2a740be8b51169e0dec21a826b09ea2cda21acb4f072e2fac8b390030196194c58a92a505dd000e005817d0ac2012c2998435153a02241fc87c71ba6138c81d917b1bb6188424e8e610d1e1a4c5a38b370ca6000c4b98eb487f30e5c2a78beb22ce15c4065865310b2268423383f91c3910d6299817d169e2a7404487c71ba63f74580853322f6376c7a781210d4a2d1c5078ff3162a260c59b441b8ece1884730404b886a106c23b804b09dd10d623a843515e6012c20d843508ea002c2308b7502fa11d423785311cb2223c44c8dcb102e16344698c4f08622e92230c435083611d4237804b00160e5c0be8b750a9e14c41b98e590c72223c6e9840f113a0224271887d173910d60058461086a1184005841b045a11bc025817d0ade14a45fc8b8b08d515be0be8a930732091c57b44618016106c025846113be17b2218c551072a05c40b78571019610c2230c00b083608b4237804b0a620e5c0be846108d614a45cf8ddd011114a61fa85010c0239844d68cf088d7153c2988e59111e374c44e808917722a6a230c17d072e14c4123856e810b09ac04242478a9e14c41b98e590c72223c6e9840f113a0224271887d048d106e23b846b08ea106c579841b001610d4005804b083605f4549846115ed106e23a846f0096002c29485f711a6175c6278c690a0205f420d8ba5019615441ca81710bff2f8c3e945d78bee14a423a804b00162dd40be83970a9e11d423784610bae2e722fbc52908ea012c0058b750b1b05f423a8aa508ea15441ca871916e62f8c1ba87d311ca1ae40b745298096002c294858d11a62b84469846f0b462d122c6c00b009611bc294817d0b1a2b7c2d18b428b1b0e5c005804b0a52153c23784610b1a2e242ebcbe311422ee22c6c5a315350fee2eb85f51892436437d86bd07f62fb2294c46f0a6214a42c685eda3ca2df22c6c17d0adf15bc5548b4304d7153c3ba826a8adf2aa41cb8085168514a6294817d0b1a15bc8f28aab21aa2f341ca88d917c604fc8d6458da3ca2aac298855109f114a6294817d09c60e5c2a78461048e2f8c4bf426b9fe609aa230c53108c114a62a7853109f31c6c2b844ef93be28da235c01b143d10e68348a1e886304fc21842e385c601d221ad1e515f110c6271923c87f30e6c1988c6706aa3cda1f0c64521690cee5548e5915210b8e1bc864523960d042fc86928517194c8244247954e13d454d408b8db204c4915405d8c5a18c456f404b80160174145808b2606012c271846f048e0ab416ec37b0d9641548a28915066e0d648ff42ad8b1a04dc67142478c060cec34989ad048e1d6a025c00b01160a2c02e804b0a6211bc23b8a29168a05f4981837b171639248b386e70ca61a4434785eb0186436435d81370b1a2fb467983590ea20f0a045c00b051601741bd82ad09c6022c2a387710ede18f432186c112ea20b40d483f919a21a42156c00b05160174025853108de11dc57482ad00361d8c522854f056b311c2b842ad968a05f4298856d0a9e0e5c2b8916710b6194c3e3868f0d22191c31e8d7b0a2625d42e989a101963fe48348b888517017438c4173a0d22f52073cb4507aa2d7a02ec05d08660a2a02ec04b00160dec145805d01ce138c2b7817304d7138c5e688c3183d05ce2a384890ee23a8431e84170e9600d2073c00b0a62012c145805d01ce0fd40b9854f0ae2216442d82ad0f8e09ac1cb82b484d7153c2b883f510b20ab444e856106f6459c43e865309f244ac5c28db90d22483c34790a70bda35b421880c30d4233b479983410ec22dfc561417395f214c413540e787ea15841bd8c1b185e191c4348521170a219c3528ce90d26194c06585e10c0a17dc793832506b61a641e184e1061e04fc7148aab0a9e459c2b8839710ba3cf45c9405d88ee012c005817d0036017427180e70ced01760be801b08ee0fd42b0853105ba153c2b8885b0f8e01741cb841122ce1b9c329817285bb11dc51c42b5a0d22e1a145c28b049d0ab644e8dcb0ac23fdc923905b0a5227b20b9d12b23422e1429481731161039e2448ea111b2151c1bd839f029e05546729227088e08ac099835f07c2039c94b82b509590a2e025800b02fa0a2c23a82ad09c6)) (q (ReplayFast.packedGroup 6 0xe9c141911d0aca0b3c36286d9179e066433390a08acb04c409782c501ba38520dcc37d2126088c1d38283223a06ec0dc8199058a428461c8e1489f73dbc060871303ae38fa14fc283074a42fc111837d223a0a7a27ac62118c5058619c8160896f06bc1959141189a418405f8e650b8911f64db883c883b415436591fe87c703d446d8fde87b73a242c8887b03b627a216ac78f0f6505860d78c8b02c20b3214fc32d0d96446c9268139058a1712123c4e3001d0456862813c8047003c321863d0271004637484108007091c0118a2b00060042011c02309ea000e0018c710047091c0428b2716a60e34011801b145627bc5694023848e2d4c0118535048e021459383670006091c0428b2701da0a7c1c6854f05aa2c541ed8a9d029e2b4c08a920887b7091c0428b271862419c271882708390b560018247010a2c9c076829f071a153c97b81d9153a2b4c39681159032395c44e8bd90839008e1238b53000604540118604822b091c5a78085164e0d9c01184b71629008e001802302290a7e1238085164e14d45a8829f145612042fe8b4d08fa2d3c2198b36853f091c0428b2716a219ac12383e3168e0a7c56980030c0e2c540428b2716a20da429a838d0a9e0f6c0d68bef045e06ac7df877d153a0b5432992650ae50f8e1238085164e14d45a885fd169e13ec244829f15a6000c3038b15071a153c5f7889d1f7e1df43738653045e2a742b293110b2e04fc0e489b51242256c580422f871a2fbc1b4911705c208bc81d429f848e0214593853516a217f45a78607162a153c1f18b47000608841238085164e0f6c96c829f16022ae486c910f10da07540ac4607848e2d440428b270c0e19ae1e58b4c8c0f091c5a8860715a60f8c5a38247010a2c9c1c6854f07b648221f1c24700060214593853516a217f41f18b4e8c0f000c1238b510a6a021459385fd169e19ac5a392d90c0d19ae00182210746091c0428b27091213ec80e8a9d255a4bbc55c881903560c74303cde5160117f61b4838d0a9e17f43038733103622746e987291f7d186e299930a8bdb0e341c58ba08a030d941b18bd0896f186c02441159e0e021608a8247169a12dc0428115048e234c5a9800302fa2a74076841d0a02209a042c247010a28ac08a8010810b091c0428b53022a13d612380030bda1072042c247022a2d3404284b7890228aa042c17d022a14d41238a9d010a107208ac2470006045454e817d14563a5c86b4115848e000c6388b530a9e0454515867108fa2cdc3878859096e431c5a744b78a9e091c7f9896b168d04561238003022a2d3c211c39d1fd2108c3024115848e000c6388b5301f20e64484839d04a214d407685610ce23ecc2eb80891c4210fc59b87c715a6403c27a92c51ff23414059811501ad111648482d3024e1efc58041279bee223c6e59247024e40f2042c399010910260958cc682a72c0493e8b46829f0ea407491f702a6053c8318221011a02841c08e2724e1091e1238003081211bc23b824f1d2e28a2204c24700060ea4074906323ee05f40a7815308de11d438584090cd619ec59f858d16ee1c842eb87c50a9e27d2204c003048e03a483183a923ee053c0a9846f08ea1c2c0be8531096e3fa474b8409088a086c5928b1306ca41a405c838d0f8a264c44e880d05aa3efa385c0e9075245ac59f8221011a1bec0f14705870e164a37dc08702151af61b287f7069a0fea2b7d0691521091e123856f08ee286a2b7c2470ade183e23a8aa48adf091c001846f0ade2a6a123cf01048e183c33546b9965e2dcc4608b1c8cef2b3456588a315a919ae001846f08ea17b459f460f848e31c400145c1a0d22b722c6d06915b513865ba92e7165d091e1238f010b1a055a26dc56109c2136c22c8ce51d6516362a8858d10b211bc23a870f167d16362a88531000611d42b8846f09c62cfc0768826888b11bc2b78b44881315bc56842038406042a123cf071e02000c1ce824708124c1c1e685d08813000c26b8444848f091c1bd85c0848f1544123858d16fa216c6e98e5908122b82123c3990c1e11bc33885d7048e2d0a307c4d709722b7c56e88e1073a0dd42b1921d1b962b34923903d250e049c1948aca8c170cd48e643058cd6488a17ec671241d05b60e88fe3060a04fc0b682fc899f0e8c26745a98b521942302c6710b161812222c5610ce23ecc348868f088a17d4328460581da3f5a145c28b245117de1968f248bdb19f42eb446b874611aa2ebc0ed2255174607692388b834734076867105de4ac413845b781da19c49078fd685df03b433882ee84170dec8e6839d044230bc44286470b6e3c9c10586928b7b441c85286491bd2431404680e51a9116e607681d88b6f191c852458d8a6215c486a856f81da19c4895456386ea0b6a294c0ed0ce23fc417744ef865247ca26ed2ad24ed135e1ce846b84423fa2230c46b08c1107e19b841e80eb158c1d087850e221c2c72780750186257c256c5ab0d2511ae2b183a10f0a1c4438585c113d2089464a44618ac60e843c287110e1613742908e4f1cc61614469837b13d20f0c98f83410dc216e42d585b7049204245db91df148e242a142cbe10a3e148419b90d90d964c0c1bd8c51122a1c141ac8755182217442704265850a099221ad1c30d8610c60d4868e87f741a405c8faa85330dcc31c90690172) (ReplayFast.packedGroup 6 0x2a405a80a31afa289c4ef8acf113615747cf8ae7072a00a424d8b3108e211345928179156a021c08580cb02e205ac2aa813f16561c5439d4179874e0e546e588fb0bca1a143298cd90f122cac373855502de05c4408814302f2095c24384bd0f6e2054096829b0e6900a65938d7d144e18b4428888f13be2b3c44a88970f463e7c573839502d21f9c6e5905101462c448478b2b045e11c459284fd07ea00a4043810b226e10ec06585ad02d604fc6258853199100a65988b1115ce2ad40ee83430636072c2f28d4b03fa00a4342422f964e019410fc4711649033638083ce8127024c5b88b3516a62ddc5be88511afa226c51c87a702fe31745554093845e024c0668b5116662dbc1c68367226a28dc3fb8adf043e12360bf8aa8843f0e342ab888915ee220c2dd40cd891a03343cb8b26819b0e341b4859916962424515854121122b4c8a890b10f3e206440d86a50c56188c44e87f50f8e058c0b28121014a033454e874715d64bdc5a4855308061df42e186951bca204c580821f261d1d1e1d2865922da1de45a486e702aa418c6ea80cb168e097c96c81c9185a2c02066c3690a82454440d87c702ca02940558163103222746e5838d0f3e188c31590b10aae276c0668dd0891b12345968b2710a2277c4478acf0e8e1ea60bf8a988e8f22744418fd515cd12361c68599169615049858ad3091a1c260bf8a9c8e0b154c444448d86d2155c4448aeb1106206462e4093845e2d345978b6b071a024c89a8a328127024c1ecc17f1549024e5ba89df15b62cbc1c683d916c6024c584848d16e61bc6374840281270e3449392d320b63f4c37891511032372c923903d028a024a1eccb7513be2b6c597838d07b237945799073091a2dcc1fe905716b112361be83690e42449a1ecc4b9124e2dd41698b09193e049c2928b730fa61c24923813f09e508be1178b4b169a2d445938b53162a15041c6836926162b4c8a890b10f3e206440d8621113a1f1c7a4816302ca2d240518525168e185c24e849f04922d3c79484ff1b4908be1178b3516462ddc3828b7c845f08bc1ec848d1666272c51b448d8b321e5a1eccb2f14662dd458e838d128a02c40578d3715e62b6c82883b506220884310886d161108be11783d902fe2dba1ecc3d9091a08ba38fc7471e921c7a3a3c17f16c11236246871f82fe2c6a246c71f10a2226c3d3848d0c5a414405189df0356202c0bf8ad922a63834578448d891a1c7e0bf8b2c891b33540bf8b0687b308bc0bf8b6a845f08bc38f848d07b22cd451c874722690f661cc83d916661e0e89a8a3687b30f6458e8d7d14490f663c183d90f2f35f45134783965e28cc05783c8891b1c7c246871f0f061e3e5b387878f0e2df23c1c53d0f062c745918b110c5a0e643cf47838f062da45bb908f0fa221423c3d19316411e0e8c98b2b07b22d8a38fcaa515322aac55485998c5a0e344fd448d8e3e123458e8b2316222c84316839913f5123607c859916ea2df459989370aae0d9c1e48889014602e405a8af715be08846f88ac5062e12343c192888b330e4429e8599166a1eec5bb459981f2155c2cc862d07b223ec428837520a2223c12980b51b96491c81e87838282035a2ccc5570a7a2cbc5b5836913be0f2488b876515b6028c2708621089e45041da81ab180608ec40c859916b11c7e38f878316422c6c57d92d907fa2c5a3c1c78316662dbc586853f06220ff4601812b16b91e0e3c3878307fa0f6459492d915f91e1e5b58b2d07b314f41b4911707b11e0e5978b09193e0c4411d477796d62dbc62a8b2c8e3f2cd45bb8b7d0e8e304c4e2422f96962d345a88b2716a62c5454e8541045e0dd41c6855723262b4c44491170c9a2d2457592e722962d3c31086a50e3e2c047908f5501462ae418b89928e3f4b64188823b168d1c362fa802e8a4f4174293871e897f252c350857d097d03c636086d301e10be6386819901860be230ec37f212622e4194905d0c3a1c4c0cc80c105f216d487144bf8cce12fa399c28303720df42e2472d865a0a0c39689f3044a446c35f80f08daf151c36b925085bb0b740c34721865a246a34fc0e90ce248cc863926680f3013403c466f87422452256c0c90cce198482e8647185e19ac4ae8699095a1b82293c0c90cc2448482e83ad0d321a7c617835f0456429c39043418caa0dec4a58fbb0a4e19bc823851f06822fd401a470786f63eec28f87328d7703ac778451b8c060ccc3488693135a190c09c87550d76263c28d442986fe1b2c82a832d0506190c31e91ff027221ba011c7e50a0e008a16ed307260620ec36583370e0e0b7479486030eba142c214902888fb0dec2a38fdb0ede190c31e86c1134e016a164c6211c110ac61be83a5065a0a0c7c9924d0592447488d82b1027211f23bac7d9114e48823b1c99f0ea91d863e38dd307f11d2e195918e8e67252c50686430ee11cb64f9832d0372438a394c66f0f063a6c891409f9276027c11587219356385238dc50d19611c6688e81988e230de40dc83291e2515961bc81b90652396a220c1b90ac90f5e22083d68e170df436590551f921904640466b985e252c82e80c90baa0302303c3ab220e08841be8c171efe037c046902f174d17f66178c1b1296030428f86671c9d13ee14183a7065613ea2e2cdd30f8e455a0dcc1af037115961be90930446))) (q (q (ReplayFast.packedGroup 6 0x3046f881af02121ef41e785dd0b9e4322049c5451062151448c818507021dc43b785b107ba0e141ad88df00fa157404981031cce02948e889b103fe0414108861083ff167c65440b196520ff459540a5870215143b8864107ba0d6c3b780c11be206bc08281090f7a0f3c2ee861081271a945738af515ca0d9c4608319103622f43ff80a3048a06849768ae3057a357a032c915017500a60328b4b16de00a44ef8ad8805301940398a31005205f45518b6f16962dac0528b711b3a024a052c06516de2dac5a5885111320ef48bd81210c5a41440518029014a0de41d083c31c3e02ec2b38fc10cde02c415584831e0a2afc4d88cb4814b2dac3168d8480cb00a403280a503fe2d34569862f0306413c51541ff80520294032831b00ca02940c1862d015641420eec9df15c102ae05780b9143d02960328183014a02ac088c181153902ae5158b4d01562d4c6ce917915d502ae0b48a2b0742387c57580cf06f20f0c65c8f7925d629743ee9194814b060c0528065146646943e287cf1b96226c0558181154902ae51980ab16ee36748608af2815728cc6568e1f15e642645b1870116e63d3c1fe8b58814b01940c180ab014a01940c18110839b11e451c4111822235f4049411186f235f44288a391442223c44a88991ca20e846568dcb0fea200c3d083bd0ca61b9c8bd81cd146a04441e141cd8936234c512908f145d04461878111144630ec35789691cde1cda088c483066a28944a68a1c814b01940c180a5015706046be8a1a814b01946ce818300ca387c6be8a388127155c316837510a24144129888f113202d44738dcb077a491c81e85fb22f501965ba8b51030611e451b405d89ce3932014c09300522d445ba8b3316de019424d8b79014a28dc02e80ab128a2bda055cde5161a44c418f90ca814b2dd45a8805d091a2d445ba847116860d9c29f838b09362de41dc881b0f8e0594226845502c60484051881f0f4620646e583a70aba029456285e506461a143298cd90f122d9c3738555053a05bc25e87fc814b02c4586927d12d22d72032cb33014a12345ba8b3316a2019402ecadf00ba1af2032c16916ea2ccc590838716a20d9c05583b91032372c8478b67022201942388b4282232d4429f8b3306ce2c841c383b910361f1c0b1812102ca028c0888b0d24fa0ff45ae411196662c845bc831915ee02c456281dd068643aa058c37d035e37c48a08c8d06ba083a055cb331f3e029659083870f062d42014c093005202945a5877711361e9c4058e1f15e102960148093014a04445a680ab09362d3c384838b01620e2c48483690a82104c580828306fa3794575880b1032206c40f86171b961f1c7b485c50fd22d1c0b1830f065606842928ab9169217942aa81ff02de05c40268179821a1ee2055c709162a0e1c05580b195a6150498540ab82d22c541c383690a8202c43b3914b0c4202ac575880b1032206c6e587c7211e058c5a48525168e4b6430b849f093a2c045a7806509fe0f9c6d240ab8a822c541b48179169e012420980ab103505e61d5855d1fd61e145a486e7211e1d2430f87d3061e49a45804111812600a405281cd022205e421c443b863e2b8a21cc17f076b277c548417989363e7c0bc8b7315e62a941c483b516120fd6357831f05b10ed61c482830e66206c1da417986d23f1444d87a7101608ba088c53d071604442c98d2b15b504461c5849b0a7a0da40bc892716e6104c5848283076a206440d8dcb0f8e374c0b1816509c23d442278b590a4a2d8c2aa881102de05c408881450f710ed61be8369076e23141878ac11ede06bc0f741cd812600a405281cd07b20c6c58e8387076a2dcc35c831910361d245ff8b630a4a2d621dac53d06d20ed444788991136372c1de87a7211e058c93d8cd516c604841878b09019a436462943b58a7a13848a586210d4a073c66a8b0906d249ec7aa83b48637277c56d41cd8a7a0da47e2889911360ef43d3880b01620734117c17f152507360bf8a97070e49ec90483171d222a44547837d035e43b471d40b191361e9c62e40a586d202c45a68a2b014a126c5a7822f15d6202c1c488191036372c6e98f51168e0c6c54e83f509362d3c39981cc8637033c84c816b169204fc38a84f2845f02c40528b4d14560fd424d8b4f1bca07363c88b00814b02c45a68a2b014a0fd2055c5af160102965a68a2b045e2a7418d885715d60da458a83870772206c6e987c720ba1b9c2a0816302ca40ec6ed8121014602ac05286210c56188c352843921762c044a081230d56073221ccaeb21562ae218dc31b07eb4224569431b845e436c54e422f86d22c541c383b91036374c40c8dcb211e2d2470f8aeb019e05ac09f822f09fe1c04666422f969e3d440fec525168d02c60fe8a3301622b6c1178b1d09362dcc1fa8de516124a04898422f845e2a9418d83f5928a2bca18dc38701622b6c0578d3720a20ed4188862111d22c22117c38706d208bc5b98e1f15e6202c0678d2f103215546e58b6302d613fc380813f199908be1c383191a6d07f61b48fc51132226c1de87a7101607f41179131144107f61b48fc511320ef40fe8438845f05e40fe90db143507f61b48fc511320ef489841798716164a014c093165a2c9c5978d7d144e1ea4593853d06ea214444c83bd02c6225c3d188950f42223c6e5862d20a2) (ReplayFast.packedGroup 6 0x1f61c085450ede1a945608b2f16e60c8c579838906ce0ecc40e87a100fa2ddc3f78b630ab215dc27184fd1cea1cf203ecac116e62bcc2ae807d13622c741a191a281cb05fc55340a582fe2aaa049c03700520e042a28001165e024c1f886c71f161b24584877107e61a945ac86410be649f46ab87c9163a211409c83330eb6138c27f84a5090e2d8a049cb4d165e2bcc4a28a3307b20e042a287710ede16c45978b7301262ddc4a28a330aae0d9c29f83890772206440d8dcb113a1f1c81e92470efa3e948c891b9019604fc32986e716c6028c085846709e6137c0ff40938a7e2cbc2a28919030a0e042a2876f0d4a01f458e831912322a941ee835b01261f4c8478b6307fa0294673409386ce1f1c3ff91b9014637c41228b0903424bb2000c0370052024c1f88f8b0d9200045a38b2715d62c041c4836325ad024e01b802900022bac5938389169e0d9c1dc8819113a024c5a986591faa45b47dc8779153a2d2458a86e702fe0554515873b01c9024e593838906ce0ee440c8dcb070215142ae807d162a24643b78771153a16c4320908f169210bc3c08211020500de0148093006e28cc597838111be2ddc1c69135169900de04980290a8a00dc0008a2b1312039623f8b36806f00dc04980290702237c0008b2716a62ae45a7838d118a0c8c40c889d10063ddc5a480e519822a72072c22107524bdc7ef90bf162a04fc13c8f5e806f024c014816d169a2cbc51981b116e615141f985f303aa0e048ed80e50ab6262411880f3006e152c2bb41b18702237c5bb838d044234dc18f83191612133c58e416d80520e0446f8001164e2d4c1c683670772206440d889d0f8e05b45a783f11f161b240a9416d9eee2d240b68a9d1c464bdc3299175162905b6977905b0dd62c5206fc6eb13b9024e0bf822100520e0446f85450ede1dc42d8809302da037c5a68b2f16ee2a94560836703f20fc470983f30be21d34584813716b206c459f831d18c907e65608b73237a1f7a06fc16d02fe0884014838111be00045938b53153a17b41b383b9103203b46e5889d11064ab41f582691fad024e01483810a8a1dbc352822102da07e45a68b2f1582024c1f88e1316122d6418e8e0f192209e45e340938702237c5bb817f154a155c59783670a7e0e6456080f9044209445b9809304860c8c39c81ab2452264c06f8e1b103202a46ca8dcb1d8205c20fcc16d005215140008ab91afe179c2f28b3713122d3a0b6c029070215143b886410ede16c4352817f11be094c5978b77154a155c0fc83f11c262c245ac927d1aae1f1458e8dcb02720e8c199816c84a700a41c085450ede1a940bf822111be00045938b53153a156c46585570aee2c548c98b4909fe13f45a78b370bc60c647a5424395822cbc5b980930bd20c8c6cc41f996e64bbc58e92f30d7107d659891351469079e11081d304d20a3404641b1870247445f48c7e834f2cd44a28a3881cb0e0432489d081270d14267834280f711c423c8a2880ef08841d18bc880030004014854513120e0470983f100ed01e6594812b15f901de23882ac800300a4049800080632dec1918ac6804f2b9c57a8323155d00061c085450ee21dbc2d880310002009c03b807900f60f946518be91da24bac27e8a2714721be41b3870480f712a447e407980ee06141d285450ee21dbc2d8807900f61b8421c802c80f725a42388a29128a2c9203cc5450ee210e4849407795ce2be41c68252804f06141d283810a8a1dc43b785b1044242fc07a8970800300c41c085450ee21dbc2d8822d00ee040c1488e6700f201ec6b583e7095647446518f2917d20fb41ff8901190a349c65480270686079c00081a680f714dc1ea807b08f2114c93f8a2680f729f476884fd08f21c7437c8a3518b228e203ccb29145a2fdc89a4077830a0e042a287710ede16c411083a9005a27aa018c2ab01be00c403b807b061e0d140f383810a8a1dbc072847101f20e043b886410ede16c44f4867f05ea1a6c6c38ca317d20fb403c86570216009c22d83aa80f70e042a287710c8215143b784ab1abe338c026807b01cb40042548ed080f719fc17a8d871e5219647498d2680ef00c41c085450ee207d41a281e700ed01e65738af915c62bb429f897680ef03e41168d6b03fe11c40828109048632e464280791a4d0136573843b15e900c607c83810a8a1dc4320876f045a0a4473380c10b7e039415f82bd19c6349c018804d07ce328c1ff8c851da20fdc21683ab03f235fa026c0f91ad601ec3f187ad03fe11c4082810919723214026807681cb16c40fa91d109563ca448040df870215143b8876f0b6208841d18de503b200b485f80df01ca04144f486e105120ff412281db004a3b6413781b1082e23aa155c10301f20e042a287710c821dbc2d88e67018216fc15583e723a212ac6518f2907da0ffc48080270686079c1fb83ab990a1f846b842ab870215143b7877102fe0aac1d783ab055e42fc21cc09b03fd0eae1c0854503ea1dc2033cae700ce2bd2155c10304420e042a287710c821dbc2d88e670182474415543859aa6114c65242ab855607d66b581f51abd0aae1108343057a37c40ea810502121ef413841f581f208b4238845319520414084824319723214693804d03e9094e573820fa26a2882049c093005102961c085450ee219041ee835b0ede)) (q (ReplayFast.packedGroup 6 0x300c40c80b50152372c44e80f2801b2bc46998b2c800f43e483a4001805200045a58007001a00b4578839d00c900b60398a3102fa2dac55180bb07a62b644d182850cde2c6c5b08b71211e19643ba400d80022fc4003817d000200a40038b4b15462db45b5800d15b2015c5b8837b005a0e7411080ed22ee38840ec8b1b1f0e2c1c8f98335214a470c11f89a8805b2dc45b68b6b15e23f5432c88a1114a229c3d187d9207a032c0168b071b0e120c8c59185163500b63e386590a7e2724051845508e21a140168b3c80af1d047cf85470176120c2308b57163613545b0400d8c620dc41e9906907f62bc43e2821b073a03b4139867d255a2dc2003c001031a00045a58b6b0052003402b80070311016608d90be800f2cb447a8b71071a03ac1b3853f0772206440d889d0f8e46e436d80b50152001c578814f03b21c7a003c121165a0d9c47a8b71071a0ee440d87c71032200c3fa889d02d2247c32c916d16c2005c4b38b1b16ae0b7c93e8125069e2c1c36589fd157e454c0e5825f05ca0144003814880af00340008b4b16d600a402c8b2d06ce2db402b8b71071a370c596838d1eee2d840a7801723da2bc202bc3ad165a0d9c29f8b6d1f3e2bc41c483b91036207c3e387a323721b6c090805708be11547cf80eb16da11c459e805b0ca61a142f085e505da2afa02dc85507024284778917312760c84060835d0479015e1b38f9f15e20e241dc881b0f8e1b6c090853f2372028c40f87a31032200c0758f0f027e15ac1c08b0724fa2d5c2a380570c421dcc36086d30932428437381c5104a08940788b1a80af11c459e885500ae151c23380d922e6016c21086e480b300040c440578ca61a14016c5e50df62afa006c001165a2dac56c88f116950006014800100ae01f4006802d169a2ddc579805916e60fc49818b0916b249f43e28dcb0302060c55290c11465016602b8b77072e14fc4938eaf0c82271c35285450302060c5528a330aae43043e987d50fb21f6c3e388431096229c39f91a720962c241a48e670d422d642df812508e62cfc76884fd09c62d8c374848709921dfc72684a10d2e147402c865b07ad00b603e800d00ae060c01683f1260601ec5758b5314562c045a3927d0f8a372c860811080f700b40c18545131201ea016c18300fa003402b802d15d62d4c5159179022100b60c1807d001a271c75785b100ae0dec2a2802d0ca63adc20b8181039a11e450d8ea3027e040c4b4873b0dc207dc736410388e228a2016c18300ae073403e800d030611e49618a20801b271c75785b106f615140c1839d0442169c85f802d055e27a4118859107b60754147800d25c6326a03ec183018a00dc027ca2b245e2b4a01bc183018a060c0558ca8800300a40008037169a2cbc56d804f00fa0fc424d8b09163a02061c3887e80fb2b6c5a6854516e6387c5798389140641d4310831f0ee20dfc584404f806e2cbc5bb838d15b61fdc5a6403780fa00dc593808115cd00de03e804f15a62bac01b83f11602040c5a9849b162a0c44100881b0f8e49f40fc8b46820708741b288890cb210dc2ab855310322a745a487f505be282c14a8b14806f01f40278aeb15a62d3c01b8093a55e28aa01bc365071210dc40c809316a620743d0881b0f8e372c0bf8a9d180e138c0818b1502be1e34373837f16020c7c7b5829d168e178c01b410389c6151418c908f16920ff427e8b47166e49f42f18b010e7a0dfc11a40938fea227410e865905be3ddc7ea8a0b162a2d2414a8a9c809f01f408183f111e22b24565838906c6024c24d8acd06220ecc40d87c724fa013c0fcc505180d024e5708889128a155c0498a1e836302ac908410380fa23c456e8ac907120d9c4a283b9143e206c3e3810302fe2a4460381b108e22b420d8c96909fa2b5456b927d09aa2b2c2ed8acc82070e241b383b9103222744a28a1f15c23f54049c17f036101f603e8b27012611e4513409380fa2c9c2a280931312087a049c07d02fe2a645938e1f159e0dc431883fb069a41a43e2889d16622cd42ab877d233e11c43298b2b0bae2c9203ec09300fa387c5a9407d81262b4c03e810314560fc42a2838d24121e9440c85150a7606144c480f5113a2d1c7ef877d0d921f942828bcb0dca194c203914d1731040e1f88b010a8a05fc54e892d1036156c3e3857724fa14145a34093820601f44788a1f226a0e341c3809309362b32081c17f00fa23c4548892d020620645708dcb09363fac0facacd211e2b5a081c92d103222746e5807d0a8a40f47e980cb0ca6156c4c4810308ce15dc1a9835709fe01bc95a41538a7e46e203ece1f00fa0d9c5698b4f16a60e341dc8819103622743e38f771692054c515906d07fa2d1a0a9c55b0a8a03b408183fd06fe054a03ece1f00fa06142af80c501561514049838d03ea03d4081838d06c20dfc1dc8819113a3ddc37c92f7067e1824655409391e22b8203ece1f02fe06c4049838b0a8a01f42ab855b01da040c1aa835306c20d5c1bf83b9068a0ec440c8f3724524ad470d919a83632aac548816d871a1fda049c5450ab603b404981038ede1dc42d8864f0c2a4952049c35706fe3cd4081407d8fee2b8201bc503166d00060148037012600045978ac115e60e2403e83f11f161b245848b5902ab0c741b192d5076503ce923903d20b6043406986eb0f85) (q (ReplayFast.packedGroup 6 0xe4400f8b3120ea2b7200fc01307220a4460588a3003e0ff433b90751651007e4dc8b2a80272c441c58012802f2cac56b8a0315dd004e58890751599003654c8a9111762a4a003c001002e00348b58001000e005c00684d7030d0036003801706f22d2c578801316de007c1cf817d1462433c583800d16da268c45f91d916362afc18791a5071e09ec0e587c510060b9409f8f0f1fb2351a006c17d1462433c0068b06803f2bc455183951696004c5b7853d000e000400b8379003e2c1c025805b16da0cdc337891516e20d641ad855722360f7c58d8aa316c20bfc84787610fa5016e5518b0700962c6c48f91e516e23e3c37588a1114e3d743e38dd30fb2034c92381411e9e1ee2025c37906522efc5b881b30789007e5788aa3072a14f41bc801f1346016c5b88075012a2c6c13d804b16ae3d6493e83130f9e2afc44d82c923d1025635a804b16ad01d65518557163609ec1b78b6105fe423c37a93190fa60ba43e38dd30fda0a844e48e0904363d6a02dc9a316362bc41d088d313a60bfc0ad8abf22fe08ca00fc36f052214f45b6801f163609ec18a8c0b16c20b8c5b892bf24ed007e5b686af06de14f448f82d323ca2dc44f881268027001c000801706f22d2c60d8c1d0c8e30bc2968b570d4a007c1cf817d078628c418790cf015e2c1c09b89c906da04ac70787c904f6200458d82a913464a940d09001157e092400991b303c231b40f58cce803f2a8c6178647003e10d4583401f985e1a9460e8b57183614b42908647052249f409587c50f92372c42291e516e2296c3478693248e2db480085ab027e37b41928b610d32136a00bc0071696000456c801f00b62c1c00b90cf146220ec5b683771cce05f424191cd16ae2a8c58d833509aa0bbc5b0405b8002001c00f8ad916960dac02d8b6f0c7201d4715821b07f501d60c38ad916de18e405c925f0d5e108c5b6405b95b20dac0008007003e2d2c1bd91cd061e016c890817d16e202ac06290690f8a01d49528b1b04f60e4c94a407585222b6455f81c10e61016e00f800706f64734148839d15b2016c9548abf0382068c9818b570b96102202dcaa3003e001c0008ad916962db41b58291073a02e483487c50f961f241de8dcb113a1fcc400805b16360d04619827b16e2155c81e86eb06a2032c71b877e80b70dec8e6836b0e0e4a945b88abf207a068c06582eb043608e4310931f1fb61a942a390231f95007e003801f1546016c58390cf00e9016e56c8af1043a2d2c1b5805b012901d60be8a3080b72b64578821d003e2a8c003817d1462016c58d827b071e2d2c1b5853f04d5016e003837b06d6016c5a5401f95b22bc410e80071696007c03a8b07066e24541ac80b920d20dc43e587f311ee02565b780818c720fea03ac395043a01d414c8b6e80eb0e5410e930301022d5c0f28b1a803f2b645a5801716da2bc41ca8007169600041bd801f160e399c5ab8483163613545b0807516e21bac2ab856120d21f146e5889d0e1e491c81e877f0a26490409f80cb0ca624446108ef108d217740c8401f95e20e540408b1b062a09ec8f28b710dd6155c00f88a10fa620143bf903d04b20b9a040c36b06f6087402dd2a5157e068c016c0b923ce41a2003cb4b00022cb4003802d00b62c6c04086f70e522dbc5b8809522d62a8a04ac3690a7a08b448f911725ce452c3108625012a2c1c79080a3079102561b482510622335439c88190392372c1708941207a025437987950605020602d8b1b005a001c5968b4b00022b640408b07002e433c5188be10a3e148c7d9407d86ca4a6202dc02d000e2cb45a5800100b645ac7da8b71071a1fdc56c405b8002001c0168fb516e20e8c5968aa300b61bdc1108b6f1bca0da458392ef255a2afc40c831d204d016e5518001000e2cb45a58ad900fa2dbc214805b160d01f61c58a0080b72b645968aa3005a001c5a5800107163ed45b890690f8a372c923903d027e032c83a830f063a49b455f402d965a2d2c0008af1005a2dbc0c4905916e2073c8a8405784ae0b82016c007165a2d2c000802d1636016c02b821d071201ea016cb2d14b600b203dc53f0172059c83a405b95b245145378c2f160e22ac5ab4057960e241482a402d871210a456c8b070a36281c55f400d8a7a382c44c83bd0e7d001e0068b2d16da00045a580071462433c583831f005a44845b8838d181a4b845b0881910064bdc58d827b0dd6473a016c0011696001c0c5400d969600040038a31219e2c1c596836315e20e245b6831f0766206c3e3873e800f0034003916b0311005e4ef8b6e800f2cb456c800d031244840748b71071a001c5b6906316c241a48f58f76801b2db45968af1071206240068ad900ae2dbc29e802d00b6005c5b84073a452228418781b2802f005c5b08f7700cb2f8c450402d96da2cb458d90f9005a19e4376405b96da2cb41b483f5160e1ccc1be8283088206e440d8b57076e3e8c187919680af003456c8189165a2bc41c48b6d0702191c29f8367095a2dc402b8b1b21f2012445e8c031032028c090889d257e092c8c8827b06b62d8458380eb049a028202bcb6d0312003456c84ad16e22bc402b8b0724c22d5c1d280eb002e3c3c5b0813f0dd2154c8c8884d0995015e5968c0d002e2d82016cb6d165a0da458d80490b5e206a014c53f07120c7c60692e1117a) (ReplayFast.packedGroup 6 0x2d1c24484f7009b41e45f74043a0ae2ffc464888e806b2c9c6c48b53169e0d940bf8a9d0a8a010c5a4855907fa15dc5a384fd006a1f1440c927d009239cc5808b1506461adc55c4035969e372c44e9247207a0fac7e9905b027e032c32986eb0d1e1a4458a86430ba600d430640438dd230347ae807b160100b60168acf0086012e4ef8b328087362459a817f1532151402187030099010e2a2817f1532362459a8b3120d21f143e48dcb113a211481e80cb00962bf40218b2b0ab20ff42bb8b2909c613f409586b11a522c92021c55707321ba4605896f0efe2c44594865307461a3c13882730c7a076c021402d82fe36240168ae1152214fc1b3808115be028456e80750ab213fc381852120f20b6a03acadf15ae10040bf8a911b122b848c98acd15aa4b64565832d250e223c03a903a8143155c1c684130c9a2b2c56686b7155a0c8c5ff882b15aa206440d8525113a3ddc56b4081805a05fc548854501020fc43818acb15ae028456a850500de003c4578acc814314fc6c48ae102fe2a442ab848724fa1f14408843f0ab63eca040c54502fe2a446c48ae115ba020456b83fd01da14a40258676812b35dc722869281031ba46068f5d159601ee065804a809b41a402687c480df141401183c6809b372c81e80cb0ce226244d78466805b05b40164035860a0e8c0e88ff11e6a19941ae8357006a0c32016c53f20d202e43e588390ce203b4778802c80970dfc3b787710daa1b0c09e80c30d22174c138404386ae0bd2016cd890ab619c40768fb31da21a3c348846704e210fc310842700de115c1fe80e68017001c000800b005a2c9c5698aeb1456010c87e8b50808700b45698a2b164e2bac0218b53015a03140258b4f07e210045808b47026e04ac64c404b886e36fc40c853b113a2d1c8c883fd169100b6021802d15ce2b240b68af8805b010c0258acf166a08740168b3306e60202016ca27159e156c1cb821d0a8a15dc271853f20d20dc41fd802d04d61f2431088450ee21dac1bf86a515fa0a5c026898b00b711cc592404d8a7e2ca422884a68097012c972804c8097012c026c945143d012e0558945043a0e2451b85450a7e280c83a862102ce1dc41bf8a22808741640c240138cce23fa005c0070002002c3af801300962c9c5698aeb16a61034021821d1016206440d889d0f8e374c0268b4f08022d1c29c92d920a645ec81d8ddb101a029c09284970c4e1aa4384855705c2204422187ea809b374c7bb905703fa2d22025c001000e002c0bf804b0026013429e805b159e2b84548836920e64b9c2ad840100ea2b5c27f87030a4241e43e2845520a501d656a85570a7a121c225916310221f14829404d809614f40268acf15c22a4456e907320ae452c56a86f115ae08ec292872b254501361b98639043a4b9447d8a9916622cd41ca8e59111e225c6e5889d05c220343f99247207a3ddc11b811301a6034405b87c2802705fc0098b27077615043cf8621181d004e009849b009a2b2420a8a9315ca18e43e280b91b96497c84786a515de033427f82750e02038c33083590ea62fb4386404d809a2b3c02dc371043a0202026c49b25ca2a44566804d1fce2b5a026c36907121d7c2aa8147263204848478dcb103224741d98acb062e2ab430191e9054a26b432840138026012e4ef8ac880271d7c0098acf166218e405c925f0d5a2ca41fe866d22223a7c3478691074e48c42d440138a7a4b945488add0712202c30b881915aa44446e583fd074e07d2005c00702fe001c000800b00262ccc56f84cd15ed004e2a283f1142a1c0c0098b2707762a742808b011692247458a84010a362d1c55c927d063a3b8a009c3f100262a645488a93152a1d0c02540138a8a1c0c1f8801315ce2b2420a8ae315de0e2c3e28dcb211e2b9400bc51b140e2aba009c3f10a8a004c57e8acb1406188477e86891da1004e2a2870300262b3c595853f20d21f24422840113123b445948b2509c604ac61b40138a8a1c0c1f880130c06146c34986211406005c48e8acc80270d8c1ca8013155a0c741d9881b0f8e49f42008ad480270e54025400d90ca2caa005c007000203e4340800b16a22c9c5698aeb169e0eec54e8365043a00345a984371032372c44e82e1101a491c81e91910226034c0a587c1107e1212006c545169e2c9c4a58991162a0c641d988191b96423c5a4866d1d3e3a5464e8034801700340058b3315be004c554400b8a8a013402d800b15ce004c564400b86fe1dc4310800b159e0dc410e83fa80170dfc3b886211cce280c56a800b15a235dc65f405b95fa2b2c009c38b0fed00360068013009b2a645488d331525004e1488013009a0e5402d8acf0172087429f816680b70c7c56e804b843a01ea009c01300960e5402d88fb159e2cd41b5821d20d20fec01685570f8a0ef431086370c5206941a88dcb113a1fd4347827f04fa40f432980d301a209743bf879b0b9215ea02dc39506c6123c1d985571032372c81e80cb2452357c32992b11341004e009804b95ce26645644013872a004c56788e115c200a456e401386da087483a802d03462ad2006c013001a2ccc56f8aa916f20e2c83a801f86322644590400d9322007c54c8aa7152e0c64006401f9322252c2a2801f0d42199c48683ce803f2bf456586091331004e14889910c12003414886090026))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8a03dc18520b2069a026cb7d20b22aa201ecd371441007e84c86f8801f001c000800b1f06007c007804d007a08bc05b848c807b3e0c2ab803d00f62bdc5578ae5062e029203dcf8300f602ec049cac5062e2c8203dc38d1f06024c590807b06ce0ecc40c8dcb211e2d9c20080e0807b155c7c1803d15ee2abc052830f063a2b8c1be8721018622848c4868e814b0da41c6828b176500f67c1803d061e029405d828322360df47c18ac50186398406685050da2131c1f49332819b10c437e80a081870a0c88d837d0c7e04e4061928b0141030e141911b0c7e04e463789a90d0e0c2477981f10eb6461c284830a81430a0c05040a5814a02ee29e907325ce1884347865314223f4a052cac5063a2c3201ec38d1f06024c03d853f06ce0a0c19683b32236206440d8dcb0f8e40f48dc80cb0146042c200803d0709024e2ab853d06d241cc14592e680f72c341b383b310361f1c93e840116b9013600f804d101e0292026c00f003e01ec4078ac716460c5c5638af91646072c026836907160ecc40c8dcb211e10048ad8b691a7e038419e407b809a0e2c24d8ac700f60c3c18e8b0f06fa0a0c88d80930b1e06a463740938272024c28289a4812704e414180930bd600bc050c6bf21c23e4c926811881271d8c348407b89360da41d9881b0f8e414c36d8401014604845af927d161e0df4141832d058e3ca41c2404d9f06203c5be400f803e47a4301858b0c42194c007838d009a01ec29e836925ce223c44a889b113a21143d3877d0ef20edc28c85530dce0c3c3ad875509c613fc28285090d4a2d547528b3a80f73e0c246404d8b16194c8f48621009a14f460c92e6809b47a431f86450b16180c7c18013164201d4586831104c62d9c27f82bb07fa1d4c4558b5c8027180c7c1833302721d6c3aa84e309fe14143528b6716ba121c4238b0d221e1afc249400f803e47a431f86450c42162c3018f83001e01341b4802100ea029431f86450026066c0ba8159152e2a547488f2d04f60d647ac928b153d01365be819b1551003e00f91e90c7e1914310858b0c06003c1b4802100ea203c609804c80eb180c19c910f1e2a420a026c38b0c422eca010c53d09360ccc09c87550eb61a9427184ff0a0a14243b48b6916be039c010400f9f06003c5be401f9f06007c03a804d091a039403d832302fe2a3a03dc38d1766115445e404d80f6013405b8af4809b14f41c68413009a009c57188bd0146024a026c5570c9a0da429e907300de1d9436d86a502420134187832307621674559404d86d201bc82980a30a7a104c1c6804d012623b203dcaf716f224dc5628323009901d603a80e51f0601d4246822f1f060e2403d80a10146054c45e87cf064600c418c889b151e2acc2208cde81430e2403d83e101260c8c0188319151e2acc82e80c90cc20662049c37d07ea0da45ff8bb305b222f41db86210d4e02d440d824b0f8e16bc10d86db05a6024a03acf83071601d41b480a116f62b0c05d80a302a644443e383a7103607a458f40bb95860e2c05d837d07c2030c18b8b1f02be0e9c141871881872bd4561819d22b60d0c8758b1e81770da429e83b1068a2c2c1d98385194a206c3d884550f8e374c68d8e0905461b6a05bc1cf101502867c18075071602840519051117a1884607803081430da403d80a10b5e206c02488c5156502861f0837d05a60a0c050803102be0e9c38c40a18a7a104c1b4838b17fe2ecc16c88bd1056188435380b51036092c3e3821b0db6024e3f6810f05021e64096407b87620d146af407595ee2df45bc8ac522223a7c1d381df0686468c590401f803e01d40728f8300ea12341b4853d071a0fd404980a302a6414445e87cf0c420c3c44d87650d4a301403d40939f0601d4246838d07ea01ec8a080810c420c3c5d94081835e37c46458bc5120101ee0bf8a9480eb0e347c180290a7a0da403a8af520e601bc3b2876720a61b6c31080a322822c2c8a892d3053620647e9880d1b96095c81e40758a7a01d405181530f8a1f1c3e7889d1036226c3c9905a80eb155c326853d082601d45728ae306560a0c1be81af03de322a03ac53d08260da4839806f0eca1d9c82b86db0d4a1884090914116061bc46ea8b0480532bdc5bc893700520d9c586837d035e0134187831916420a0c16381210db601be1c690f6809b14fc1c688bd016a02a40d58c031032372c44e8043a32203ca01ac3191765003e7c1800f0146054c3e28dcb2222310c1d38b67211e2c8200fc01f008605fc5498389006a0132021c01f0716010c026c53d0f3e32a43108451017e4adc3498d6b0bf20fa2021c38b003e00d629e802d88aa1e7a00fcf8315ee2df45bc848d1f060d9c1c4800f0146054c3e3881b003e0eca007cf8322223a7c621835b074e1b9c5b38df11642187c586400b800e0004005802d15a6003c049402d8362003e6c4817f005a2c9c5698b53153a17b401a800f16a2010c2ac84ff0aee148402640439b122d4c0bf8a9d06ca17b45a49193162a0e8c5f78541250e4ab4187832d04360b646018b0105362032007c02d15a600d45938d8902fe17b454e854507e22c043818b4900862d1c282806f001e22bc58a404387e22c04569836510ca49f458a87c7038e206c7ce8ab8806b36245a9817f153a155c59385ed169e00d45a8864d162a1bc45a485590086) (ReplayFast.packedGroup 6 0x120c590825b12862b12013d1e51f062be451c8b7d0a7e46943e287cf077a372c3fa889b23ca3e0c5be837514722dec0c08aab072a033c84c816b05e20ff45af86ad0ed218843478653004e2c8c4518265161e086c4368c95158e0efc269402796fa2dec5af86ad09062c3c09b86df19c1004e005800703060314027800b006e001a007cadd0dd22b5a006cb790dd22d9a005c0070002002c0078013004e004c0b48b27001a0612013d16b153100367c18b330a7a362459a817f153200d4006846b0ba1003600f817f1532362459a8f831666180c2c589ad027a009c57e803d1622010c18788930a0a13fc0068b28808709ec1318f59016100f61d181d1066604e49784035966200d45888f8f1eae22842d78afc806b08841d184dd1bca2bf2013c22106fa37c40f3910e802745ac0c2867122d608846c48f8301da3fa4138846701b20d641a983a30bbe386c23682c1064a004c5538aa9004e2a5a009c221002600d42ab8e011142206c7d281ab0dce0c3c30486a301021864436403596f62c8c013ce0111dd004e5be8b7901be2c82007c0070002002c0078012803f17d4322869280272c9c7c18b5106d22bac1c480131456007c5a7880f08022d4c5a3890722a214e454e8819103642c43cf889d0f8e1a9435a8621160247a40b182b11572456c24e8b1503963d246a884ff1691007e59383891016206440d8dcb113a374c82b8b47003e2d4c7bb85251691007e515905907fa007c54e4013964e0e247c18b510026203c2008b53168e4b64580837d01c22d242a980a5061e06cc450877d1f4a3d2432986e7162a02846374013964e0e247c18b51169e004c5a987090a820da4484907300de00a4378914b02c62d1c4358b48802719b4888868f074e188401a8b14801f001c000800b001e2b9c0098027144e016c5138f831666330454c91a50f8a22740579059166a0e5c30084330df2154c86386930ca618843bf88b724bd009e009802715322cc45138f83166614f45739059166a0e5c05791a520a21f143e78621113a226c7bb8e0b1e9e376c37c8afd16521a941be854309ee1224416840b0962111c7298b5b025e04cc4858044804f3304009c7a915ce3e0c5998013166a00f45988557004e0e5c2008b2900862c9404a83d5009222843e99247027e019c34786930ca619a42fa877f064a1b9c02684ff19990136592840116523e0c5998b2b090e139c8478d63009a2c443a88afd06fa0282033c067165613fc38182bb184d019e55a8f831666121c273908f1622013457e832d0185013635a884680932b9c7c18b3300262cd401e8b3108022ca42ab853d0f8e414c93e8afd01c22cac243844d0ff9010e2008b290aae3e0c59985090b46398430090c71656191432981a9090e224c02188a10fa61dfc91092470dce130c5888c5f065a1a944238afc808714f43e387fd089a414a01ec39711f6156c0148b2917c622843e98f7720b6491c59586e7027e275a014c3751f463d44094888f1b96227481e80d10085009e00987a9166a3e0c599853d15ce009c59891e90c8a188430189ad0b163e0c5998375080206a4594802900ea2bf493e86b5237d00a6199813911261d5427184ff0d4a1afc595827715f9009e2ab83971f062ccc29e88fb004e188401488a10fa63e3c7bb877b248e2c4459581270dce04fc57e84f3096d00a66e988071c1606bc57e402786ea14f43b39051111e226405a80a91b9622741de804302c5004e3d4880f15ce004c598866d22223a7c3478691074e191431f85cf131a2c442178b2909aa2caa009c39516623e0c599866d22223a7c62182c1241e1a441a9835b074e2cac91884a30bde10ac5888555181615d4287802f028e2bf424586c525224c62007c0070002002c0078013071a083c4a28f83016e28da009c013004e3e0c0148af915ee2abc510849b06d22b941c380668053330400980271f0601341b48029007a0e240244067a2620c5c771404986d2416456380af22621f1c40d83b3063a0c5c5878b2305621a9436786bf133e497c19286210d1500a61c48a391436287424d905d019228943738653062e072c1d988190fea200c7b340138052009c024838d0c0647a42c589ad0c4219144fd8f8300260d9c8988b2100ea1f1c586881b054d01267c18a37071a47a4310903b1766414444c830f01460ef404086db080230ea014c027198200a47c1804d06d200864ec840123d2162c0108b5f0c4201d4057925f0d6a2c3a01ec80f155500a651c8a1b033619148f440218c0647a44d686210c8a0082013c07b071a00a402480270079012605d853d128a0da41c68a35143a0c8c30b87ef145a08ec37c402980f60e347c1802900922bdc57a8a21015e0fd469b905115c613d40334049871a02ec89a8369071a28d450d83f514460df40d788071142206c7bb804903561be4512830f20c60a0c09d808081773e0c4a28a368053155c0148af715ea14f4209864d15c62b941be81af05060cac1e04029805214f41b4890720e628d470590570ece1d945118a2d0c421a944cd407b80f602ec57a8aaf14422314504881a81773e0c03d8cc1009a25141c48a39146a286c50e905d01922314373865307ea206440d8a230fea200c399894d144901ee7c1807b15ee2bd4510853d06d202bc89890510f8e1f3c310881b113601247058ae518c6)) (q (ReplayFast.packedGroup 6 0x36f44608af906fa048457283ad05061ccc0dc911d15ee3c4c16784fb0cd60c3c3528aaf1f9e2bca029c4ed15dd00a600e8af500062bac0148af920b200c2014c029006311d4579402995de14d4029803120ca25b442d80290f8e10541be91450e422bda029c6d100a6399c57b405393be158c564889d05623d24572403195da1394577401d93ee00740188052811f2d248348ad680a7000c04780530a9a016a047c0030e4a13b47868475169101ce001805b9692012623a8b628063416439280490062399c00181fb18fa14d42a78367082222243748b628063012402d872524c2000c0fd85350c8e0dfc1c4807316d215341a383190062023c59140738006104480186e900ce2c6202dc07300b60cba039c0030e4a13b45d68d331691016e2a78053871202a2024c53507120d9c00183b91036208440b902b16922f8c5b3401d93ee0074029804900b602d404d406d88ea2dca02dc0530092016c1048b4e80b701241bf83ad0d9631148b88e130eda032482e88571daa1854327805b0b6a16cc4d58009045639945d382a504aa42b4036843d080a348455b404992b20122029d05900a601cc04dcb73012711d45a740738a6a1cb442b80810e5a0eb41c480730126202c3cf85cd10322c5455c87f510060c5c0e5868300b6097409f915481270e240168b4c80e70ce47cb810900e502065a8807588ea2dd2039c3390101014e82c84d88087053408f401d93ee00740398c7d00e6014c2a7836711122dcc2a78367111214d414f86cb00062c745b18f490086228456087c702c101ce029914516f649848a285350c8e0dfc0018b6503f6104437a8067163d014e19780530a9e0d9c444858880a7014c031cadd1a662d3a029c3890d962f8482a86bb06ce14d42a786530d0e459c91484e31309007600e8389007f2d4c5be802d8a6a00b401f403981ba042c8c6817a803b153c00e89f706ce222401c800300c603ac029406380060df45a68b7316c6158c44e8f49163a0ac439086d110b610645ac405386ce153c1be838900a60e2423380730216018c46b868c80e7028c824905080a7194c039879c8073153c1b3888900062d9c5bc8b750072194c4cf9229056201d4049403981d60df4778846700a60e941418067065a424c02d82410136240485980390215014e5908e1d0086443c562401d93ee007429a836707120ee440d87c723724cc405780b0803b0d9c07c80eb00a62b7407c836701d6014c2b485350712000c56b8adf15a62b842a68563113a1e747df8f490ca62b342348467074a10fc02d881102a212ec430801c80a715a429a838902d20874699843710e2206440d87f50f8e46e401580a70182014c329846900062d445a4843f16a622cc201854d09762042029c25d04c2064c02940c1821e203205dc6e91c9102de37a8f49109a37aa021c317008501960328f48816b0eb438540b196fa186c57040af8a9e166c444836515bd02a629a897c814b442c79b40839a4e3ccc78c8f311afe316c642407f810601fc01240a1870206bc19a83c31f6e0c9c1ad86c31be227a408482191f2d02566f8833913fa04d47b7408f8c8e21b4112835b24c2191c8a081af065602fc62690e31cca03040eb874a80f70754037c0ed046209c2029c05305aa0352034c381075a15ac82e8a130c8208940e281050495019e1d280eb00b605440a6808d0492092c085803b105d0126022837f019201243338526803319c400c405d9a8e077c6c6405b81d63c3a027c33707360a0c1bd83cd083901363b787710b620672024c849092101164a584bf1d3a1c4c17c4043871a0a4a01fc53f124900f63e8908e806f088c7d74035890e13a447c4027832a065c40640218732041a00fc6af06de27c2009c6f5163d002e32c8206800f252c2568a1320b9000600080070016004c102801f1f062bac0c08a9d23ca060c5158b5321821f64453802113462c543e98dd30f8e155c1ca8b5106f210045a3854124fa2c0448a833701c20d641ad82f1028e0fe2010cb53072a2d445a78f8f1eee111458a401f804e268c0c1818106f23e0c8f284010042007c50d8aa9152e2a7c29f91a50f8a00d42198473153500d644e855b05e2154c24392211022194c21f90c70d22118c0348468803f0de40c08183004e268c8f28021003e3e0c2ab8035006e46944de87c515ca372c81e9247211e032c09f82f109fe3b4428b8c270cc6254a01bcf8303060de40c08027134647940108557006a0e642008a25145a00dc27f80e108663b4409b8a2318760254514852104f61ad498c83d5007e383c16b8cd2806f268c512839905e239b443286f500ba39345118a2909c6107a010c4011f0628e457c8b7d16462aac8d280cf06ea1f140108dcb0fea456c563909904b6072c178821b1966038465d40278306009a014cae50dea2bba013cf830ab6009c01481811526286c5548aa7072e46943e287cf113a226c7bb8f4f05e20ff454f402986f23e0c2ab8035007a00dc2ab8029234a1f146e5889d21823d1c572402994422894014919307fa0bc201ec557254a120c01e803795ea00dc51a403d86ea14f401e898b07fa023c17886e913e23d7435780cb01fe288a01ec03d15c64b64576403d8aae00a401bd1a51d724422014c8ad005228b201aca3715ee442406787d30fae1f1c3fc904b0e7e469c1a58b0d0242) (ReplayFast.packedGroup 6 0x274232889f013613b439384271af501be072811902ee039c141811b052200741d4857f023e3b2417b827104da089c1628131025221e416781bd00dd04a636c86c50461047e1d482830b8e0d7c11382c5249a022c397411b80be12e450b40e780be12e4148801d07520d0c05780e70236088490b411b80be12e44d58009052200741d48f8514e600e2073c3a9015e378c073411981ca336a073c34301610396148801d01ea0a4400e817d0906017c072811f10b649cc25c80c51fbe45f48a180e7145503fe7a48a2481cb046402f40e39c8e38cc7f640c9836a492c48040b18012493c057c35d0235017e02f817d0ada160c0018a2f05e203144a38e6713c61c6a050c3770c15017e148801d00e6000c5a4912116562da41c6916b0fee2b5a027c5872459007600e837701fe1534008856d00be0cdc337804f0162120c48a853506b2028420c8571020e138c27586d10eba18040578a9a8143216c0508f690f0d02062c0857d0e45013e008808901fe007402f866f06ee013c0648125010203941bb847501c62d4a072c0e316ed03260928787021e158c23a8dcb211e2c72057cb4523262c4a027d3030a6a02bc4d1804e815f041c20c84e510b2039444e8aa522da2aaa049c5712056024a02fc01d0906017a050cf691551017e07f80890022017c08c80c9072a1e1c29980a1092a02bc8c98147060e2dea064caa7152e2aa4555838f0191046625c856d13c9041e0848a9e81cb0e542a685711a0a21640a3889d163a45b4591405f803a4794072801d01fe12e4044801100be14d409283950142125405781471a0a13b4049c0931e1902be4798b1f164213b429980de814312e40fd81190a6a341442d81471ba602bc590405f874212e40ad83770ada399c28681fb1a26419442c8dcb024a423c08386552386028402f917f233207b45594125954a11d454e411f8a6a40ac3ac41198832153425c81fb0ae214cc5ae4045808a451421489591622464c59a4045966201147338b28822714c405d40458a5e135405d8b11008a2cd2088cb5d16b2186c56a410f962a464c5a94109962e464c5af4107828e2c5456683d3163904165ac8475168d03fe00180110112007403980ff23ca2e8c08283771542041c19b8c6716ce2d245b48b190ac6490c6af4107872a2d245b38b6516d2158c6e5889d02de416c7c7813f0dce07dc58c41058ada399c05885fd090614d45b289e316d2400c58c40ff80220074001807301fe040e5a48ad713be2d9a07fc56d1cce02c45028b6513c6120c58c9003122503ce078883716c503c60018b4881cf20243e38dd320d240ec52540e580223c02048ca9115522a7c0488aaa81bf0dd42a88ff91a0a15c470c80de801718bc1b9800a80a314d41ca85511a0a3fe42b8805101a2216c6e98de70fe1038e39083c481c30da42998e04817302e41e440df80a205e40b1408981122b8a058c21505b9022600e80df0022037454991e515f202245779193016102268f28af9066e0ddc10a8af70a6624541ac8f69011101fe03f810a81bf004457a853501c22be401080de81c300748f280dc81bf02ec0018aee81bb2bcc23a8aea8163120c572401d9e0e0046008817d003900460088aeb08ee2882048c37301610076008801d15cd0046048817d0022007457e40c98a6602ea048c011010b2c0423b8a22802b216c20c40118022007400a817d20b219ea00ac0850022336c06480150c3a1c442b28bc5146d005682c8a330a6a160c2a6801b06ee15ac2b68857144a0054743857110b6374c0488a370b0a143450c8d5103962872048c851145500562b583ad066e011c4e9819f143a00540dd80908193004482c8c34813f06dc78140858022336c06e83770192417433980df0652021404f405d8396017206fc01119b60ddc1d683c281bb0ddc1d68594813f17541d6809e81ab16345a640cf9ffa2b6a066c4ed166102ee27680ba81971bd4208403b80762402058c54f11c902be58f8f4f162d00460578535003a15b406580b10a9e00440be80eb0cf6451421487171cce2f845888b2b1652237443386f51e92121c1f7920c802302c40be8b3100060042065c0af003a000c05880cb02fa2ccc5938b2b019a2ca42a781ad13be10647a48acf10b62c441be8720819b1b444ef8563159e22741588f491621032e05880030a6a05f4598801180222caa058c17d166902be00e80030a6a02d406080af016228bc5138e67145a139420886f50dd2289451a89a3085102c600189330a9e02c40658ffc816302c4065c4ed09ca11dc5a78b2726062d1a058c53508221bd43748477169e2b4c59389a3162902be060800305e202bc5138a2b146e0e7c2b1889d2322245451a40af816213b423b8b4f015e2c9a058c681072e000c29a91670822196c32e86ef01622ccc057800c8163153c29a857110b61f1c7fe91a50161030606084810187093c51540c184262d3205aca3908ee2d4a058c54f0a6a15c442d8dd322ce0dd4207876512c618ea057c39f1229014e2728b5e803b00745718053071200740018b050a9a13b4054401189da0042029c01d00a62c0482c80a788ea2c22029c01d06ce2c2c5878b010a9e22246998b091596014c52d8b0c80a70e24016402988d212ec7ca401d803a00a4001805315de2bac832885910b62174431889d0f8e1e843d3820d082a))) (q (q (ReplayFast.packedGroup 6 0x7441d8003000a00e401d878f00f601145708b23007a3962022c033052200748c984770c0a289201dc06b155646d454b403980062a845a48b6916ce01f4595400f8006003c5d68039008a13b401d4045809e00e6733800c801f000c0028ba3001a12541488039008a14d42b8885910b622743e38dd300d6003c077804f233e022a01cc005007100360198291003a270c0064053962a41a4566400d806614d4001800505220074006883b00aa2aac59a8b6900a62d7c1c580e11a0a2df40a38429164501f656b807d163101560028033000614d4006808701220a4400e883b0ada23745d1809307460a0c19684291e6e013c42c80548127000c048807b01262b5c05c8b18810f000c0028ba30ae2216c3e38859113a0a4400e802500320e64682905b027e1b9c2fb807b20d2021a006c00303f60a4400e8251000a00cc340800d008b000c0028ba3006614d401c857110b61f1c0128019090601141c580ef0176192c5a9405380a62da2049c4e5020d024654f84e51541023e2b888591b96216c1cc91671c9240f492389630c26170c37784c5102615e404b8442811714d45be8b35127e0e2c06f400f8a6a0ca41418291003a0ddc2a8857110b2216c9438f6916f9003629a808b174615c4047885b0732374c8b38e490b8600340078373081e1d944b186270b42197a047cb7b16fa2b844df8b5e811702445534045800a2a64595804507322cd2040c10720421aca019c0050ada0624148801d107600ca03dc003021e2d22021c0051e0d00ce021853500e600cc030406b86762a72030c54d0006024a021c0051e0e0a4400e839d06fe000c002804305060ca432a8ba3001214d4030857103f603b492286d70b0e027c327406190b2216c3e380d500324a1c63d4043800a000c148801d1cce07ec70f80398a6a000c5d1857110b2216c6e5889d0f8e00640128013021e423c82d8172804b000c04740198ade2a72004c56d030e001600c80090522007400283a906fa08848628de5023203a41e888d5017e02f40128221075209b436880391ede074c5e040399bca49ca012c33924e1002600c800906720cb403d400980320a4400e883b001203a466d4009852200747ef803905060a4400e8fad0032002400280430da20ea40308025044e38aa030c08b020209b4139830100c100e6148801d1fbe0a4400e800900f60c1400c8603000a1b44168811500060ea44d580af0072031c136806b02ba04bc10182cc80f7039c0044061850e04f201cc6d106ae0394165928b1c7a045c10b40098522007400c8115000a000c07486d107523f7c2b48061065a0ce493880091356031c01c810b025e16940f9850721e50186148801d1fbe001408a801902fa03a4368806100f626548978b3715a22cfc4788b2480f71b441d4875d0eae03d4719826c80c30014271811502fa01842a68e670a6a15c4019c85b0f8e374c06a8475006501be937885a80c3000c5a48b631656017e4788ad6800b000c00c8291003a045434f800480ab14d40018571083242bc5a389df15a9013e0018102800b0a4400e811500320ea4002822106fa37941e890c524e208c43678094800b0a4400e811501d2000c00c83a90ada00142b9826d0bb23f7c33a804f067201bc4d58009018e399415282310d7e0b34030810a809f3f7c1d4826d24e23cac71982b90eaa1d5c28584d117fa221c471403395a6379c5a840058522007408a80e9000600641d4835d06ae3f7c002833900de30440048e65054a2404165805f0d7e01ea002c1150ad20a4400e8fdf06ae0d7407480f9000600640b482510ada038c02780db065a00240508e650b0215f404081f31e563ca47618fc70b2e02c42a487530a1604741ff852b08b2362c65c80050f661ed44148833022200cc6d380551b45044667a805519dd02c682a8018809f0a4400e811501d23f7c071817d06ae000c00c83a90d4a1b2c02780b1061e1d3c0888d7a823320ec66d41158032045419b8cda822b0a4400e856d0229013e365804f22760ae202fc6bf0586017a088c56d11ba42bc08889bb05b104462b688dd00a613941c68110822b47cc0c640f586ba0d5c07a410186ba0d5c92640f5a1ca437a06dd24d249d02860048e6503860b3a043cacd1e922b8202fc2b301b500be25c871d0026021a00cc291003a00bc02f84b90142046c7338101003213b45d6803b969e277c5bc401980be153401780a105220074074817d0236448407a80431cce04045ed85350ae2216c3e3816502c6028c090810b1fbe0ea433880191fd224e417b803a82030ea4110907f06fa04541e840f589720a4400e871d0026021c73380f51b6613b40668b4f16f62de4080856281eb15b42db8510810f15b428681fb1b65004e52f801316f501be037808681430a4400e802f0ada06340508483247503be2e08b4e81cf0a4491d801c81cb0d7404f896481932ae48348aac813b0dc429a8162805f0a4400e80f5052200740178fde810f0cac936402f8522007402f802f0ada02840c680871af613b404d408780be12e4148801d005e01bc1d480af135600242b68511010e378c257406f83a23cd40a8832b029a089c0648024805f0394148801d0ada29c4148801d1fbe017c25c8291003a0ea40bb806f06aa0d5c08d826d04e638cc03585d903c63cac33a812910f200bc04584c101de) (ReplayFast.packedGroup 6 0xdec1cd9307254a0f0c55e830f00321a7456b4013800a003c0038013260e00745858089161e14d403e4013801e001c0b4800300f614c40099303010204240a3841910b6296c3e38052802705a40ad902100261c7468a814700432c8c05d8b1e803b003c1bd800700060e6c98392a5078614d41878019000a070400e8ac3261a2b7200ec5352056216442d889d0f8e467c064930d15c100660028551183a191c61781fb0d1e1a4c35285710ca6178442c885b10ba22743e387a11fa61cf453a401780d6024a007cf09000f005c54e860f000e479400b8aab000a2a540018aa1153a001c0078aa9005e0e0c4ef8029154d003e00b8007003a000c550837b041600643e287c7113a216c7a49065152e319c007401d802e2a74307800723ca005c5498a9d0a62000c55080071556008405d8aa7003a2aa401789df0053268c548401d802e2a7429880031542001c9839303152e0244065401782fa001e2b68189000a001c00e801700472c2423a8b00802f19ec001801700462d8c02f80f08047387c00b854d06c603a4002802316a62d341c68c0d07960ee443880a9169e2d4440c812b09c63f7c44e8b470f3a151c364865301b21b92011c47516ee05b456d4017a1b60f4432980290046005a014c3a901d2000c02c8fde803b001c00e803700522c9c5678ae707a62cba014c037000600a40798aee805300a41d68363006e14d406e83890116018c1dc881b0f8e03ac787813f22e2417437380fb00a500a61b1853518fa153c039838d01d615a41dc80a9103222747df80290ef900de01b867b0a6a000c02d80eb06c615ac01e80dd0712022c04d8023169a2d4423d92d918022cdc43881050d4a0a842838121132612d425980a308ca10940854023804611d466a81cf16e900f61b1800500d2018442d88630f8e1e9c93e8cd5007a022c0118b4e807b2b940268aec806f01cc33d8c7d0a9a0d8c01e802315d622245a64023806e03ac23a846f163a01fc59f4007800a000c2b6800700462bf45808b0522d62b2c4ef9069161a1f143e39121113a216c5878fbf041a233483286e71616091c5814023a24245ac0018023164e028456790690f8e216c832869f0199008e29a80030ad23ecc21f869f0046012c012906901de30345a9404b80061f1c42d804b16d240ac5bd404b8f8e216c40d87c5113a153c9708fbf20ce204425d8b6480472b5c5708c0d15b9005e5a9898716a1001e00e9059000e005c025836d01d615a4011805480972c9c0258ace804714d41c4802315a6013c5a84023871234cc0168ade802f001c82c8535000a000c00b8023164e02845678b3520d20e5c3e287c70176227442d8b310f3a063c32990c71649008e29a8003065e019c1b1808b00c60e241b18005007a008c5698b15086e087428d8819101a21c455c82970105008e1c480051a6611bc5668ad10a36008c556815515a9019e0788d3315ad005e5758ae715922be405c80bd071a005a003d059000d00fe5778af707062bd2003c007000603ac2b48055007e2cac5b380f10f1600b201fc56901d60db429a854d007e2c9c59a8b3317c6158c1cb88a110b61e743bd85710053194c014403f8a6a0e2401f854d0ad203ac01e806725a602bc4c38fbf0ae2194c25d8469087e403c408881b01620eda033c03701d62d44590846f074a019c5a1407f874a019e7878151029a023403f40558a6a000c5758aef15ce2be457b80550a9a0e344c392d30ac615c432980291f7d001e0028003000e0e043238a5b00ce0cfc30480b316562da45b289e1163102ce52d8003000e0e043238067016502f65778ae715f200f4572405590c61e9c42d836d15ce2be402a8af681732bbc5738af9181a2bd205bcb291e862b3a059c0132491016611081d900b1007600e8011152902c63e2888f24d636f2057c36d10b6208c431408b8712022a026c3810a8e0132050c0031655027e0608000813b14d4000401d8522007201bc0bd006d02567ab8126804f2ef404a80268133194c04c409786da14bc095806e812b0194447406f8aa201bc2b840938aa214c415a408f87323fe42618f5c81171534276897a810f255c20c407d872a02ea01cc4eb0071009e2a885350ae2117442c8dcb248e216c3e3853506e2027496280b3021a00266e58399004e0022035c7c500cb372c44e82f3248d015613388d0809f08745f7880d10e20a6c6004043a4fa1f1c42d84f1184623e201ecf491b82335201dc147016d00e62078635011d00ce1cc80ba8013491c06b903c800b0a4400e80050ada00242778188805f000c54e8aa115522aac0328a96801b464c0ab400980860034148801d00120df4110800510760e748f98033007641fc303800300721c740178287192a0adc4638d48807700340048291003a3e7c006800905220074019853510760df4002800300720494030892b0f1d00e60018aa116ce36745b44033a3e60e741be82210b7900360198291003a270c006400f800632da006c00d1cce003c5a981dd16f9003e019800d001e399c01c804f007a13ac271800500760cb41418291003a0e8c29a849507323cdc3e2888f008a0dd43b38a890c022ec43738ea720b63d740a281431142258c3dc404596a241a456f403d800a00340078e67007614d4148801d10761254043808a80772a741da8aa8807300340078e670522)) (q (ReplayFast.packedGroup 6 0x31455e8ad7002604dc50f8a1d18762ea2007c4e5001d0046006837b001600242b68011013e000c0c392cf05fa2e5a008c00d06f60024271800b013e082c00180c5254a3a1c0fd8bad037e004c23b8ab8801b001c66d4009800e002466d8535001a153c2b8885b0f8e272400a80110156005c7fe8ad2802f1f1c29a80171391005651b847716a100360048cdb001a004400a800305e10046005858306f224ac832400d80322df2004c00d0062153c0048cdb260614d42b88859113a01c47fe847701ee160c7a48b14801300c42a7800b19b614d41b6857110b61f1c4e48e4b014600ac091800908ee3ff4008820b15a500462a785350ae221640088481019d00461bd800b0746006c1108e11048a4ab412083e3005d00262a7857110b2002c12880091436004400bc0ab14550046005801b0021005600c854d14723ff4570400d800614d400682f10a9a15c442d87c700060bc40168087001f28b423b8b46801b14d4018854f0ae2218c3d3800d071a0d8c1dc400d806214d42a7857110b2227442d87c7002e3d24005809f001a00541058052801b14d4018854f0ae2216c3e38017013e216444e80030ada0074006837b18ce4a9428680ef001e070469c81a3003d007600583a3044201dc10587450dee221401180410132213a00bc58300490056010801c80230f8c371400b8022002c0134011800e2884005c02901f2005c005839f006200cc008800326060bc423b80f9002a4abc56940158dba268c55c8b150dea0172008c029002e004423b80f108ee00545a34033805200c41cb847701e214d405d8b4e805b49f45ae4029801600c400b801102fa00b41cb8003145628bc0149303146e277c2b18a1f113a268c07f402d945a00540018a2e801715b48ac803100660e5c00c800b145600b451340338062005c00883970032002c0018a2b0186289c51b8a2f1a6600540148a1f14de28b200ac01524f900c600c800b016900be23b8a9c805328d40898a2a804f11dc575402394d611dc61f40158f8e0052010c73f1849007e0218ad4803b29645344019800e336c8f2801702fa027a00bc0071e01004e0568730801f00d455d400d897215b446e85350a9a2c9c57e8b2900f202dc24387c50f9220444228448800f000c00380f100260122003c0170016001c70f8aea800f002c0078017000a2c040068b5107062d3c0438b4700262d34484800701f20144271856721d21b340238b15061e486200bc013000a029c009800b001a001c00b807508ea43a458e85ff211d005e009801708ea0e0c5b940178026003403a401380164794007400b801a003c003800300162da40098aef16ce36740814013801e001c005800d00062da42a88003000a2c145b3836f0732245c0788103012a158c5b28dcb113a268c0b88fd300ae2c62005c01718fa002c00b800f001a001c07c801316a22d340138d9d15a5004e009807508ea0c6a009c4751b3a2dd2005c017000a008c00b8c7d002e001c006801301ba001c8c9800d013a003c07c836d003224245a88b4d0cb23f540058ea3114205143fd808e80330e542a8847516ea2c742b1839b0662372c44e80a502e2095c7e94013800a027400980610062216444e802f00322c3a00bc005013a003c003801d002e2c3c1cc80bb08462c2a00bc00f003a0e7400680070846001404e801700260064110839901764ab42b18b78803b001404e8007003a2c3c1cc80bb003e2c2a00ec00d001e001c00e801f16a62df42b189df1b962b8484789a31645007e007800d013a001c2a8801f00f62d441cd89a318ce0cc41ba8ad306aa00e479b8b37111e106a00fc00f001a001c00f839b1346319c19883551e6e1f142b18044803f001c006809d0aa21e1c2b1806509f10076002809d000600fc0098395003202ec5bc892f06ea158c6e5889d00ca40f47e9905b081e01bc06980d10cba196c37786330dfd00665be838316f5004e04e8b0116a62d4400f8b4e801b000c009805b001e0dec00e8e13000a004c003800d004211d400c4021800a2c2458e886516b1003600e90e900190076002800f001a000c00e8b65160a010c4208b54803b0074002800f001a14d4009800700c221646e5908f15f62c7c0218841162d0076009800300b60014007800d003a2c045a7804310822d1a00ec013001a14d4030847510b61f1c0028b0916e60354021804d16b10036009800f000e000c00e9303260e01ec024800502120034272809715f50076009800300b6004c003801d204201ec298800d0041007600380170b72004c007800700e60074981809d006601ec0848029001a1394591845d163900ce007801300e64c1c00ec033000e14d400e4033802614c4018806110b22274017801302ad00be8c8806c80532be4572803b15d9004e00791e5002500665808b1510ca2d1a009c005001e001c001856d00260e741058019160a03c45b48ad7004a0db404987c51b96227490e92ad07d62c64114842303b625d44f140198a6a0dec0b4801718ce4c0c03d80810212051c27280931599005e29a801d00322dec56e80170b8100765a98033169d0066276902b10b222748cf809315c1004e002800f000e000c0098aef160a03c45b483950a62006458c801d2606296c5aa82fb15ad00762b68b652006278c23e8b968033004c001800701e214c40028b05001e) (q (ReplayFast.packedGroup 2 0x540088477166e027c300801315a6413c3108eee8027002c0098b2706f2268c700919d1629004e00580fd22d600ba008c00d0062002400182f1002a002c51589df0ac611d450f8065146645ac50d400f801a002400182f11d0e13b423b8b4e801b001c006837b0012002c00893032556003c2c181c10006) (ReplayFast.packedGroup 0 0x200140038085000e00c4007800d0012002c00182f109d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31851 : (runProg 6 (evenMask 217) (s31851,get4 s31851 0) p31851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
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
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h102 h103 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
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
  have good : Claims4 f s31851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1017,Z4712,Z1017,Z1017⟩,⟨(R u40 Z1819 40),Z5580,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2671⟩,⟨⟨Z179,Z3856,Z179,Z179⟩,⟨Z1278,Z4886,Z1278,Z1278⟩,⟨(R u40 Z2050 40),(R (R Z6822 u24 24) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2840⟩,⟨⟨(R u40 Z366 40),(R (R Z4080 u12 12) u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1406,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1406,Z1406⟩,⟨Z2276,(R (R Z7320 u24 24) u88 88),Z2276,Z2276⟩,Z3031⟩,⟨⟨(R u80 Z813 80),Z4356,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1535 93),Z5196,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R (R Z4737 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z5646,Z1846,Z1846⟩,Z2734⟩,⟨⟨(R Z244 u77 77),Z3882,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1323,(R (R Z4931 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2157,(R (R Z6959 u24 24) u88 88),Z2157,Z2157⟩,(R u113 Z2939 113)⟩,⟨⟨Z459,(R (R Z4102 u12 12) u76 76),Z459,Z459⟩,⟨Z1428,(R (R Z5000 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u109 Z2314 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3050⟩,⟨⟨Z883,Z4462,Z883,Z883⟩,⟨(R u93 Z1583 93),(R Z5284 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z4783,Z1139,Z1139⟩,⟨(R u45 Z1880 45),(R Z5723 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2769⟩,⟨⟨(R Z294 u78 78),(R Z4016 u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1350,(R (R Z4948 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2198,Z7185,Z2198,Z2198⟩,Z2978⟩,⟨⟨Z524,(R (R Z4118 u12 12) u76 76),Z524,Z524⟩,⟨(R Z1463 u76 76),(R (R Z5018 u12 12) u76 76),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7571 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3081⟩,⟨⟨Z931,Z4547,Z931,Z931⟩,⟨(R u80 Z1644 80),Z5378,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u49 Z2578 49),Z3425⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),Z4837,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2022 103),(R Z5813 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2815⟩,⟨⟨(R u103 Z330 103),(R (R Z4061 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1376,(R (R Z4965 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2241,(R (R Z7235 u24 24) u88 88),Z2241,Z2241⟩,Z2996⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4250,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1500,(R (R Z5042 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7643 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z985,(R Z4614 u102 102),Z985,Z985⟩,⟨Z1753,(R Z5476 u102 102),Z1753,Z1753⟩,Z2628,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z4720,Z1029,Z1029⟩,⟨(R u40 Z1823 40),Z5604,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2675⟩,⟨⟨(R Z188 u76 76),Z3864,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u93 Z1292 93),Z4899,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z6836,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R u80 Z390 80),(R (R (R Z4085 u12 12) u76 76) u102 102),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1410,(R (R Z4987 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2285,(R (R Z7341 u24 24) u88 88),Z2285,Z2285⟩,Z3035⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4363,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1555 29),Z5212,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R (R Z7685 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z4741 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R Z5676 u102 102),Z1853,Z1853⟩,Z2744⟩,⟨⟨(R u14 Z256 14),Z3886,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1333,(R (R Z4935 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2176,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z2176,Z2176⟩,Z2952⟩,⟨⟨(R u14 Z477 14),(R (R Z4106 u12 12) u76 76),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1440,(R (R Z5005 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z7512,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3055⟩,⟨⟨Z906,Z4493,Z906,Z906⟩,⟨(R u93 Z1593 93),Z5322,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),Z4809,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1925 40),(R Z5760 u102 102),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2778⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4028,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1355,(R (R Z4952 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2210,Z7204,Z2210,Z2210⟩,Z2984⟩,⟨⟨(R Z534 u12 12),Z4199,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1469 29),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2381 u78 78) u102 102),Z7578,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3088⟩,⟨⟨Z936,Z4576,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5399,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2590 49),Z3454⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1192,Z4852,Z1192,Z1192⟩,⟨(R (R u103 Z2027 103) u104 104),Z5871,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2819 103)⟩,⟨⟨Z334,(R (R Z4066 u12 12) u76 76),Z334,Z334⟩,⟨Z1383,(R (R Z4969 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2245,(R (R Z7247 u64 64) u128 128),Z2245,Z2245⟩,Z3005⟩,⟨⟨Z724,Z4266,Z724,Z724⟩,⟨(R u29 Z1504 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7649 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3183 u61 61)⟩,⟨⟨Z991,(R Z4619 u102 102),Z991,Z991⟩,⟨(R Z1761 u102 102),Z5490,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2648,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),Z4726,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,Z5613,Z1828,Z1828⟩,Z2680⟩,⟨⟨(R Z193 u76 76),Z3874,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1307,(R (R Z4922 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨(R u1 Z415 1),(R (R Z4094 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,(R (R Z4991 u12 12) u76 76),Z1414,Z1414⟩,⟨(R Z2293 u76 76),(R (R Z7361 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3042⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4414,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5231,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z7690,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R (R Z4746 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1864,Z5700,Z1864,Z1864⟩,Z2750⟩,⟨⟨Z263,(R (R Z3975 u12 12) u76 76),Z263,Z263⟩,⟨Z1341,(R (R Z4939 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2185,(R (R Z7021 u64 64) u128 128),Z2185,Z2185⟩,Z2962⟩,⟨⟨Z505,(R (R Z4110 u12 12) u76 76),Z505,Z505⟩,⟨Z1446,(R (R Z5009 u12 12) u76 76),Z1446,Z1446⟩,⟨(R u45 Z2331 45),(R (R Z7521 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3067⟩,⟨⟨Z921,Z4502,Z921,Z921⟩,⟨Z1606,Z5348,Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,Z4822,Z1148,Z1148⟩,⟨(R u40 Z1936 40),(R Z5796 u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R Z2785 u102 102)⟩,⟨⟨Z314,Z4040,Z314,Z314⟩,⟨Z1359,(R (R Z4956 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2224,Z7216,Z2224,Z2224⟩,Z2988⟩,⟨⟨Z555,(R Z4219 u102 102),Z555,Z555⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z5027 u12 12) u76 76) u102 102),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2386 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3098⟩,⟨⟨Z967,(R Z4594 u102 102),Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2604 113),Z3460⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R Z1197 u88 88),Z4864,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2042 40),Z6755,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u103 Z344 103),(R (R Z4071 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1391,(R (R Z4974 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2254,Z7272,Z2254,Z2254⟩,Z3016⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4322,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5050 u12 12) u76 76),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z998,Z4666,Z998,Z998⟩,⟨(R Z1788 u39 39),Z5516,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2662,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),Z4732,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z5634,Z1833,Z1833⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,(R (R Z4926 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2150,(R (R Z6905 u24 24) u88 88),Z2150,Z2150⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z441 65),(R (R Z4098 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1420,(R (R Z4996 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u45 Z2302 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3046⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4444,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),Z5253,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2520 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1120,(R (R Z4750 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1868,Z5713,Z1868,Z1868⟩,Z2754⟩,⟨⟨(R u14 Z267 14),Z3996,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1345,(R (R (R Z4943 u12 12) u76 76) u102 102),Z1345,Z1345⟩,⟨Z2189,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2189,Z2189⟩,Z2971⟩,⟨⟨(R Z509 u76 76),(R (R Z4114 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1454,(R (R Z5014 u12 12) u76 76),Z1454,Z1454⟩,⟨(R u45 Z2335 45),(R (R Z7551 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3075 u64 64)⟩,⟨⟨Z926,Z4510,Z926,Z926⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5369,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2557 113),Z3417⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z4827,Z1167,Z1167⟩,⟨(R u103 Z2015 103),(R Z5807 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2796⟩,⟨⟨(R Z324 u39 39),(R (R Z4054 u12 12) u76 76),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1369,(R (R Z4961 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2237,(R (R Z7227 u24 24) u88 88),Z2237,Z2237⟩,Z2992⟩,⟨⟨(R Z560 u76 76),Z4239,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R (R Z7638 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3102⟩,⟨⟨Z979,(R Z4604 u102 102),Z979,Z979⟩,⟨Z1730,Z5460,Z1730,Z1730⟩,(R u113 Z2614 113),Z3465⟩⟩,⟨⟨⟨Z164,Z3843,Z164,Z164⟩,⟨Z1254,(R Z4872 u102 102),Z1254,Z1254⟩,⟨(R u40 Z2046 40),(R (R Z6817 u64 64) u128 128),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2831⟩,⟨⟨Z353,(R (R Z4076 u12 12) u76 76),Z353,Z353⟩,⟨Z1395,(R (R Z4978 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2270,Z7307,Z2270,Z2270⟩,Z3026⟩,⟨⟨(R u80 Z758 80),(R Z4336 u102 102),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),(R (R Z5054 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R (R Z7670 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z1005,Z4688,Z1005,Z1005⟩,⟨(R u103 Z1808 103),Z5549,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2667,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,Z4714,Z1018,Z1018⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,Z2672⟩,⟨⟨Z180,Z3859,Z180,Z180⟩,⟨(R u93 Z1281 93),Z4887,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z6823 u24 24) u88 88),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u40 Z2843 40)⟩,⟨⟨Z380,(R (R Z4082 u12 12) u76 76),Z380,Z380⟩,⟨Z1407,(R (R Z4984 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2279,(R (R Z7332 u24 24) u88 88),Z2279,Z2279⟩,Z3032⟩,⟨⟨(R u80 Z823 80),Z4358,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1552 u78 78),Z5201,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2509 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R (R Z4738 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5651,Z1847,Z1847⟩,Z2736⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1327,(R (R Z4932 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2158,Z6960,Z2158,Z2158⟩,(R Z2942 u125 125)⟩,⟨⟨(R u14 Z465 14),(R (R Z4103 u12 12) u76 76),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1431,(R (R Z5001 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u109 Z2315 109),(R (R Z7507 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3051⟩,⟨⟨Z894,Z4466,Z894,Z894⟩,⟨(R u93 Z1590 93),Z5302,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z4799,Z1140,Z1140⟩,⟨(R Z1894 u39 39),Z5734,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2771⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4022,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1351,(R (R Z4949 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2199,Z7186,Z2199,Z2199⟩,Z2979⟩,⟨⟨Z525,(R (R Z4119 u12 12) u76 76),Z525,Z525⟩,⟨(R Z1464 u76 76),(R (R Z5019 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2356 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3082⟩,⟨⟨Z932,(R Z4556 u102 102),Z932,Z932⟩,⟨(R (R Z1654 u88 88) u128 128),Z5380,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u49 Z2586 49),Z3427⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1173 u24 24),Z4839,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5851,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u103 Z2816 103)⟩,⟨⟨Z331,(R (R Z4062 u12 12) u76 76),Z331,Z331⟩,⟨Z1380,(R (R Z4966 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2242,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z2242,Z2242⟩,Z2997⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4252,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),(R (R Z7645 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z986,(R Z4615 u102 102),Z986,Z986⟩,⟨Z1758,(R Z5477 u102 102),Z1758,Z1758⟩,Z2645,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z4722,Z1030,Z1030⟩,⟨(R u40 Z1824 40),(R Z5608 u102 102),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2676⟩,⟨⟨(R Z189 u76 76),Z3866,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u93 Z1293 93),Z4900,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z4086 u12 12) u76 76) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1411,(R (R Z4988 u12 12) u76 76),Z1411,Z1411⟩,⟨(R Z2290 u76 76),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3037⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4366,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1556 29),Z5225,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,(R (R (R Z4742 u12 12) u76 76) u102 102),Z1091,Z1091⟩,⟨Z1854,Z5689,Z1854,Z1854⟩,Z2745⟩,⟨⟨(R u14 Z258 14),(R (R Z3899 u12 12) u76 76),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1335,(R (R Z4936 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2182,(R (R Z6991 u64 64) u128 128),Z2182,Z2182⟩,Z2953⟩,⟨⟨(R u14 Z478 14),(R (R Z4107 u12 12) u76 76),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1441,(R (R Z5006 u12 12) u76 76),Z1441,Z1441⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7513,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3056⟩,⟨⟨Z907,Z4495,Z907,Z907⟩,⟨(R u93 Z1594 93),Z5323,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3352⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨(R Z1145 u88 88),Z4811,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1927 40),Z5770,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R Z2781 u102 102)⟩,⟨⟨Z300,Z4034,Z300,Z300⟩,⟨Z1356,(R (R Z4953 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2212,Z7209,Z2212,Z2212⟩,Z2985⟩,⟨⟨(R Z536 u12 12),Z4200,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1470 29),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z7579,Z2382,Z2382⟩,Z3092⟩,⟨⟨Z941,Z4583,Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5403,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2591 49),Z3455⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,Z4856,Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6719 u24 24) u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2820⟩,⟨⟨(R u103 Z335 103),(R (R Z4067 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1388,(R (R (R Z4970 u12 12) u76 76) u102 102),Z1388,Z1388⟩,⟨Z2247,Z7248,Z2247,Z2247⟩,Z3006⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4306,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z992,(R Z4620 u102 102),Z992,Z992⟩,⟨Z1762,Z5494,Z1762,Z1762⟩,Z2659,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),Z4728,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1829 40),Z5615,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R (R Z4923 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2133,(R (R Z6873 u64 64) u128 128),Z2133,Z2133⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R u1 Z420 1),(R (R Z4095 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1415,(R (R Z4992 u12 12) u76 76),Z1415,Z1415⟩,⟨(R Z2294 u76 76),(R (R Z7382 u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3043⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4420,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5232,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R (R Z4747 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1865 u104 104),Z5701,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2751⟩,⟨⟨(R u14 Z264 14),(R (R Z3976 u12 12) u76 76),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1342,(R (R Z4940 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2186,(R (R Z7095 u24 24) u88 88),Z2186,Z2186⟩,Z2964⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4111 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1448,(R (R Z5010 u12 12) u76 76),Z1448,Z1448⟩,⟨(R u45 Z2332 45),Z7522,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3068⟩,⟨⟨Z922,Z4503,Z922,Z922⟩,⟨(R (R Z1627 u16 16) u24 24),Z5353,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2554 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z4823,Z1160,Z1160⟩,⟨(R u40 Z1937 40),(R Z5797 u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2787⟩,⟨⟨Z317,Z4042,Z317,Z317⟩,⟨Z1360,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1360,Z1360⟩,⟨Z2225,Z7217,Z2225,Z2225⟩,Z2989⟩,⟨⟨Z556,(R Z4220 u102 102),Z556,Z556⟩,⟨(R u93 Z1484 93),(R (R (R Z5028 u12 12) u76 76) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R (R Z7633 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z968,(R Z4596 u102 102),Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2605 113),Z3462⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R Z1198 u88 88),Z4865,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2043 40),(R (R Z6794 u24 24) u88 88),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u103 Z345 103),(R (R Z4073 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1392,(R (R Z4975 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2256,(R (R Z7277 u64 64) u128 128),Z2256,Z2256⟩,Z3017⟩,⟨⟨(R u80 Z755 80),Z4330,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1509 29),(R (R Z5051 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2468 80),(R (R Z7667 u24 24) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3209 u125 125)⟩,⟨⟨Z999,Z4680,Z999,Z999⟩,⟨Z1789,(R Z5523 u102 102),Z1789,Z1789⟩,Z2663,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,(R (R Z4734 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,(R (R Z4927 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2151,(R (R Z6947 u24 24) u88 88),Z2151,Z2151⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z4099 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,(R (R Z4997 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u45 Z2306 45),(R (R Z7501 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3047⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4446,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5257,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,Z4772,Z1127,Z1127⟩,⟨(R Z1869 u104 104),Z5715,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2757⟩,⟨⟨Z270,Z3998,Z270,Z270⟩,⟨Z1346,(R (R Z4945 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2192,Z7174,Z2192,Z2192⟩,Z2973⟩,⟨⟨(R Z510 u78 78),(R (R Z4115 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1457,(R (R Z5015 u12 12) u76 76),Z1457,Z1457⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7560 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z927,(R Z4520 u102 102),Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5373 u102 102),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2558 113),Z3418⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1169 u24 24),Z4828,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2016 103),(R Z5808 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2802⟩,⟨⟨(R Z325 u39 39),(R (R Z4055 u12 12) u76 76),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1370,(R (R Z4962 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2238,(R (R Z7232 u24 24) u88 88),Z2238,Z2238⟩,Z2993⟩,⟨⟨(R Z561 u76 76),Z4240,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7639 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z980,(R Z4606 u102 102),Z980,Z980⟩,⟨Z1735,Z5462,Z1735,Z1735⟩,(R u113 Z2615 113),Z3467⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3847,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1255 29),(R Z4873 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2047 40),(R (R Z6818 u24 24) u88 88),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u103 Z2832 103)⟩,⟨⟨Z354,(R (R Z4077 u12 12) u76 76),Z354,Z354⟩,⟨Z1396,(R (R Z4979 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2271,(R (R Z7308 u24 24) u88 88),Z2271,Z2271⟩,Z3028⟩,⟨⟨(R Z776 u77 77),Z4342,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1530 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z1009,Z4690,Z1009,Z1009⟩,⟨(R u103 Z1809 103),(R Z5558 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2668,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1024,Z4715,Z1024,Z1024⟩,⟨Z1821,Z5591,Z1821,Z1821⟩,Z2673⟩,⟨⟨Z183,Z3860,Z183,Z183⟩,⟨(R u93 Z1286 93),Z4888,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 (R Z2054 u39 39) 40),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u80 Z381 80),(R (R Z4083 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1408,(R (R Z4985 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2280,(R (R Z7337 u24 24) u88 88),Z2280,Z2280⟩,Z3033⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4359,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1553,Z5203,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R (R Z4739 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R Z5654 u102 102),Z1848,Z1848⟩,Z2742⟩,⟨⟨(R u14 Z249 14),Z3884,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1329,(R (R Z4933 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2159,(R (R Z6971 u24 24) u88 88),Z2159,Z2159⟩,Z2946⟩,⟨⟨(R u14 Z466 14),(R (R Z4104 u12 12) u76 76),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1437 u12 12),(R (R Z5002 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2318 109),(R (R Z7508 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3052⟩,⟨⟨Z900,(R Z4478 u102 102),Z900,Z900⟩,⟨(R u93 Z1591 93),Z5309,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),Z4803,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5743,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2773⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4024,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1352,(R (R Z4950 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2205,Z7202,Z2205,Z2205⟩,Z2982⟩,⟨⟨Z530,(R (R Z4120 u12 12) u76 76),Z530,Z530⟩,⟨(R Z1465 u76 76),(R (R Z5020 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2358 109),(R (R Z7576 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3086⟩,⟨⟨Z933,Z4565,Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5381,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2587 49),Z3451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1174,(R Z4840 u102 102),Z1174,Z1174⟩,⟨(R (R u103 Z2025 103) u104 104),Z5863,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2817⟩,⟨⟨Z332,(R (R Z4063 u12 12) u76 76),Z332,Z332⟩,⟨Z1381,(R (R Z4967 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2243,Z7238,Z2243,Z2243⟩,Z2998⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4254,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5044 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R (R Z7646 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z988,(R Z4616 u102 102),Z988,Z988⟩,⟨(R Z1759 u102 102),(R Z5479 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2646,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,Z4723,Z1031,Z1031⟩,⟨(R u40 Z1825 40),Z5610,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2678⟩,⟨⟨(R Z191 u76 76),Z3868,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1299 93),Z4902,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4087 u12 12) u76 76) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R (R Z4989 u12 12) u76 76),Z1412,Z1412⟩,⟨(R Z2291 u76 76),Z7351,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3038⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4374,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),(R Z5226 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z4744 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,Z2748⟩,⟨⟨(R u14 Z261 14),(R (R Z3973 u12 12) u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1336,(R (R Z4937 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2183,Z6994,Z2183,Z2183⟩,Z2958⟩,⟨⟨(R Z483 u12 12),(R (R Z4108 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1443,(R (R Z5007 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2329,Z7515,Z2329,Z2329⟩,Z3061⟩,⟨⟨Z908,Z4498,Z908,Z908⟩,⟨(R u93 Z1595 93),Z5335,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2551 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z4813,Z1146,Z1146⟩,⟨(R u40 Z1928 40),Z5775,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2782⟩,⟨⟨Z305,Z4036,Z305,Z305⟩,⟨Z1357,(R (R Z4954 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2218,Z7210,Z2218,Z2218⟩,Z2986⟩,⟨⟨Z550,Z4206,Z550,Z550⟩,⟨(R u29 Z1474 29),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3093⟩,⟨⟨Z953,Z4584,Z953,Z953⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5408,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2602 113),Z3456⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),(R Z4859 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z6752 u24 24) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u103 Z336 103),(R (R Z4069 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1389,(R (R Z4972 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2248,Z7250,Z2248,Z2248⟩,Z3009⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4308,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5048 u12 12) u76 76),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2435,(R (R Z7654 u24 24) u88 88),Z2435,Z2435⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z993,Z4662,Z993,Z993⟩,⟨(R Z1763 u102 102),Z5499,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2660,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),Z4730,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1830 40),Z5616,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u1 Z206 1),Z3876,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1310,(R (R Z4924 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2136,(R (R Z6882 u64 64) u128 128),Z2136,Z2136⟩,(R u49 Z2895 49)⟩,⟨⟨(R u1 Z421 1),(R (R Z4096 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1417,(R (R (R Z4993 u12 12) u76 76) u102 102),Z1417,Z1417⟩,⟨(R u45 Z2297 45),(R (R Z7397 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3044⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4422,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z5234,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),(R (R Z4748 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1866 u104 104),(R Z5708 u102 102),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2752⟩,⟨⟨(R u14 Z265 14),Z3984,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1343,(R (R Z4941 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2187,(R (R Z7107 u24 24) u88 88),Z2187,Z2187⟩,Z2965⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4112 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1450,(R (R Z5011 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7524,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z923,Z4506,Z923,Z923⟩,⟨(R (R Z1628 u24 24) u64 64),Z5358,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1161,Z4824,Z1161,Z1161⟩,⟨(R u40 Z1940 40),(R Z5798 u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2792⟩,⟨⟨(R Z322 u39 39),Z4044,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1364,(R (R Z4959 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2235,Z7224,Z2235,Z2235⟩,Z2990⟩,⟨⟨Z557,Z4228,Z557,Z557⟩,⟨(R u93 Z1485 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),(R (R Z7636 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z969,(R Z4598 u102 102),Z969,Z969⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,(R u113 Z2612 113),Z3463⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨(R Z1199 u88 88),Z4866,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2044 40),(R (R Z6805 u64 64) u128 128),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u103 Z346 103),(R (R Z4074 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1393,(R (R Z4976 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2259,(R (R Z7282 u64 64) u128 128),Z2259,Z2259⟩,Z3018⟩,⟨⟨(R u80 Z756 80),Z4332,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5052 u12 12) u76 76),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u80 Z2474 80),(R (R Z7668 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3211⟩,⟨⟨Z1003,Z4682,Z1003,Z1003⟩,⟨(R u103 Z1796 103),Z5527,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2665,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),(R (R Z4735 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1836 40),Z5643,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,(R (R (R Z4928 u12 12) u76 76) u102 102),Z1321,Z1321⟩,⟨Z2152,Z6948,Z2152,Z2152⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z447 65),(R (R Z4100 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R (R Z4998 u12 12) u76 76),Z1424,Z1424⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7503 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3048⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4458,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5273,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R (R Z7729 u64 64) u128 128),Z2522,Z2522⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z4777,Z1128,Z1128⟩,⟨(R Z1870 u104 104),(R Z5721 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2762⟩,⟨⟨Z276,Z4002,Z276,Z276⟩,⟨Z1348,(R (R Z4946 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2193,Z7175,Z2193,Z2193⟩,Z2975⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4116 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1460 u76 76),(R (R Z5016 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2337 45),(R (R Z7565 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z929,Z4527,Z929,Z929⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5375,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2574,Z3422⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1170 u24 24),Z4831,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5809 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2805⟩,⟨⟨Z328,(R (R Z4056 u12 12) u76 76),Z328,Z328⟩,⟨Z1374,(R (R Z4963 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2239,(R (R Z7233 u24 24) u88 88),Z2239,Z2239⟩,Z2994⟩,⟨⟨(R Z562 u76 76),Z4247,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R (R Z7641 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z983,(R Z4608 u102 102),Z983,Z983⟩,⟨Z1736,Z5469,Z1736,Z1736⟩,(R u113 Z2616 113),Z3489⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3848,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1260 29),(R Z4874 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2048 40),(R (R Z6819 u24 24) u88 88),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u40 Z357 40),(R (R Z4078 u12 12) u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1400,(R (R Z4980 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2273,Z7317,Z2273,Z2273⟩,Z3029⟩,⟨⟨(R u80 Z811 80),Z4346,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1531 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z1014 u24 24),Z4692,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1815,Z5576,Z1815,Z1815⟩,Z2669,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,Z4716,Z1025,Z1025⟩,⟨Z1822,Z5598,Z1822,Z1822⟩,Z2674⟩,⟨⟨Z186,Z3861,Z186,Z186⟩,⟨(R u93 Z1287 93),Z4898,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z6829,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2867⟩,⟨⟨(R u80 Z384 80),(R (R Z4084 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1409,(R (R Z4986 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2282,(R (R Z7338 u24 24) u88 88),Z2282,Z2282⟩,Z3034⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4362,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨(R u93 Z1082 93),(R (R Z4740 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z5668,Z1852,Z1852⟩,Z2743⟩,⟨⟨(R u14 Z255 14),Z3885,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1330,(R (R Z4934 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2162,(R (R Z6973 u24 24) u88 88),Z2162,Z2162⟩,Z2947⟩,⟨⟨(R u14 Z476 14),(R (R Z4105 u12 12) u76 76),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1439 u12 12),(R (R (R Z5003 u12 12) u76 76) u102 102),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2319 109),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3054⟩,⟨⟨Z904,Z4490,Z904,Z904⟩,⟨(R u93 Z1592 93),Z5317,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),(R Z4804 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5757 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2775⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4026,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1354,(R (R Z4951 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2209,(R (R Z7203 u24 24) u88 88),Z2209,Z2209⟩,Z2983⟩,⟨⟨Z531,Z4196,Z531,Z531⟩,⟨(R u29 Z1468 29),(R (R (R Z5022 u12 12) u76 76) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2361 109),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3087⟩,⟨⟨Z934,Z4567,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5386 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2589 49),Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,Z4848,Z1190,Z1190⟩,⟨(R (R u103 Z2026 103) u104 104),Z5864,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2818⟩,⟨⟨(R u103 Z333 103),(R (R Z4065 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1382,(R (R Z4968 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2244,Z7246,Z2244,Z2244⟩,Z2999⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4262,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5045 u12 12) u76 76),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7647 u24 24) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z989,(R Z4618 u102 102),Z989,Z989⟩,⟨(R Z1760 u102 102),Z5489,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2647,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1035,Z4724,Z1035,Z1035⟩,⟨Z1827,Z5611,Z1827,Z1827⟩,Z2679⟩,⟨⟨(R Z192 u76 76),Z3873,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1304,(R (R Z4921 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4088 u12 12) u76 76) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z4990 u12 12) u76 76),Z1413,Z1413⟩,⟨(R Z2292 u76 76),(R (R Z7352 u64 64) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3041⟩,⟨⟨Z830,(R Z4388 u102 102),Z830,Z830⟩,⟨(R u29 Z1564 29),Z5229,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z7688,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R (R Z4745 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1860,Z5698,Z1860,Z1860⟩,Z2749⟩,⟨⟨(R u14 Z262 14),(R (R Z3974 u12 12) u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1337,(R (R Z4938 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2184,(R (R Z7000 u64 64) u128 128),Z2184,Z2184⟩,Z2959⟩,⟨⟨Z495,(R (R Z4109 u12 12) u76 76),Z495,Z495⟩,⟨Z1444,(R (R Z5008 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u45 Z2330 45),Z7519,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3062⟩,⟨⟨Z920,Z4500,Z920,Z920⟩,⟨Z1604,Z5342,Z1604,Z1604⟩,⟨(R u113 Z2552 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u88 88),Z4814,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1934,Z5785,Z1934,Z1934⟩,(R Z2783 u102 102)⟩,⟨⟨Z308,Z4038,Z308,Z308⟩,⟨Z1358,(R (R Z4955 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2219,(R (R Z7215 u24 24) u88 88),Z2219,Z2219⟩,Z2987⟩,⟨⟨Z551,Z4216,Z551,Z551⟩,⟨(R u29 Z1477 29),(R (R (R Z5026 u12 12) u76 76) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R (R Z7596 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3094⟩,⟨⟨Z954,Z4588,Z954,Z954⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5433,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2603 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),Z4861,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2041 40),Z6754,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2822⟩,⟨⟨(R u103 Z342 103),(R (R Z4070 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1390,(R (R Z4973 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2253,(R (R Z7264 u64 64) u128 128),Z2253,Z2253⟩,Z3011⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4318,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u40 Z2440 40),(R (R Z7655 u24 24) u88 88),(R u40 Z2440 40),(R u40 Z2440 40)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z997,Z4663,Z997,Z997⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,Z2661,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),Z4731,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u40 Z1831 40),(R Z5621 u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u1 Z207 1),Z3877,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1315,(R (R Z4925 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2146,Z6890,Z2146,Z2146⟩,(R Z2916 u61 61)⟩,⟨⟨(R u65 Z434 65),(R (R Z4097 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R (R Z4995 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u45 Z2299 45),(R (R Z7489 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3045⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4442,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),Z5242,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1119 u24 24),(R (R Z4749 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1867 u104 104),Z5710,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2753⟩,⟨⟨Z266,Z3990,Z266,Z266⟩,⟨Z1344,(R (R Z4942 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2188,(R (R Z7111 u24 24) u88 88),Z2188,Z2188⟩,Z2970⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4113 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1452,(R (R (R Z5012 u12 12) u76 76) u102 102),Z1452,Z1452⟩,⟨(R u45 Z2334 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z924,Z4507,Z924,Z924⟩,⟨(R (R Z1629 u16 16) u64 64),Z5363,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1164,Z4825,Z1164,Z1164⟩,⟨Z1949,(R Z5800 u102 102),Z1949,Z1949⟩,Z2794⟩,⟨⟨(R Z323 u39 39),Z4046,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1368,(R (R Z4960 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2236,Z7225,Z2236,Z2236⟩,Z2991⟩,⟨⟨(R Z559 u76 76),Z4232,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R (R Z7637 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3101 u128 128)⟩,⟨⟨Z971,(R Z4602 u102 102),Z971,Z971⟩,⟨Z1729,Z5454,Z1729,Z1729⟩,(R u113 Z2613 113),Z3464⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3835,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1200,Z4867,Z1200,Z1200⟩,⟨(R u40 Z2045 40),(R (R Z6806 u24 24) u88 88),(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u103 Z2830 103)⟩,⟨⟨Z347,(R (R Z4075 u12 12) u76 76),Z347,Z347⟩,⟨Z1394,(R (R Z4977 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2269,(R (R Z7291 u64 64) u128 128),Z2269,Z2269⟩,Z3023⟩,⟨⟨(R u80 Z757 80),(R Z4334 u102 102),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1527 93),(R (R Z5053 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z7669 u24 24) u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z1004,Z4686,Z1004,Z1004⟩,⟨(R u103 Z1797 103),Z5531,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2666,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,(R (R Z4736 u12 12) u76 76),Z1065,Z1065⟩,⟨(R u40 Z1837 40),Z5645,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,(R (R Z4930 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2156,Z6954,Z2156,Z2156⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z455 u77 77),(R (R Z4101 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1426,(R (R Z4999 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u109 Z2313 109),(R (R Z7505 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3049⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4459,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z5275,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,Z4781,Z1131,Z1131⟩,⟨Z1871,(R Z5722 u102 102),Z1871,Z1871⟩,Z2764⟩,⟨⟨Z285,Z4012,Z285,Z285⟩,⟨Z1349,(R (R Z4947 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2197,Z7177,Z2197,Z2197⟩,Z2976⟩,⟨⟨Z512,(R (R Z4117 u12 12) u76 76),Z512,Z512⟩,⟨(R Z1462 u76 76),(R (R Z5017 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7567 u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3080⟩,⟨⟨Z930,Z4546,Z930,Z930⟩,⟨(R u80 Z1638 80),Z5376,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2575,Z3424⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1171 u24 24),Z4836,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2021 103),(R Z5811 u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z329,(R (R Z4058 u12 12) u76 76),Z329,Z329⟩,⟨Z1375,(R (R Z4964 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2240,(R (R Z7234 u24 24) u88 88),Z2240,Z2240⟩,Z2995⟩,⟨⟨(R Z563 u76 76),Z4248,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5041 u12 12) u76 76),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2412 109),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3158⟩,⟨⟨Z984,(R Z4612 u102 102),Z984,Z984⟩,⟨Z1752,(R Z5475 u102 102),Z1752,Z1752⟩,(R u113 Z2617 113),Z3491⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,⟨(R u29 Z1261 29),(R Z4875 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 Z2049 40),(R (R Z6820 u24 24) u88 88),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2835⟩,⟨⟨(R u40 Z360 40),(R (R Z4079 u12 12) u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1402,(R (R Z4981 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2274,Z7318,Z2274,Z2274⟩,Z3030⟩,⟨⟨(R u80 Z812 80),Z4354,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1533 93),Z5195,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z1015 u24 24),Z4702,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,Z2670,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31851 ok31851)
