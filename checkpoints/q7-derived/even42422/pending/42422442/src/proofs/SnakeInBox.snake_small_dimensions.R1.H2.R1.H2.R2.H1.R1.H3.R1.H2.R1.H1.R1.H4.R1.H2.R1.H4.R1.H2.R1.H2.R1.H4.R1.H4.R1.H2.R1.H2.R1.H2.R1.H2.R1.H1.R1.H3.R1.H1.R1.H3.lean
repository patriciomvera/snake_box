import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s34694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211543) (lf 57349) (lf 57349)) (node (lf 6509797401) (lf 7527046286976412385308) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 698140415144149006) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8781623031379431981064) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205143287027277830) (lf 3391829) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460010125) (lf 139650862661696) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270217) (lf 1130537656955863062) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091597) (lf 1153003977911222292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1187857) (lf 83572547584016) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 8855220876281263800364) (lf 12148170899) (lf 12148170899)) (node (lf 7852466197) (lf 140749300785200) (lf 7852466197) (lf 7852466197)) (node (lf 958579) (lf 1153030368069730352) (lf 958579) (lf 958579))) (node (node (lf 118207768879239) (lf 7527136352371890192400) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 1130480481410842632) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 140753058881640) (lf 1810643) (lf 1810643)) (node (lf 141304224719037) (lf 9003074085033454960744) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 1490998) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167947781) (lf 1130534357884059662) (lf 5167947781) (lf 5167947781)) (node (lf 7449944167) (lf 8559955859918876213260) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 139654083887216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980293) (lf 1062939682415673380) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735783) (lf 8707836061681529323540) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11879456911) (lf 94567664025616) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 7896026214343152943150) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 891820488761327684) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 9076680890955053170744) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 6346382606463792283672) (lf 5972893719) (lf 5972893719)) (node (lf 1548467) (lf 1130511267736879112) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 140753461534830) (lf 6510321741) (lf 6510321741)) (lf 9408965512754617893054))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 100067236438150) (lf 131952938975276) (lf 100067236438150) (lf 100067236438150)) (node (lf 15503909063) (lf 882790749048438804) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 8707836057283482812428) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 123156980039726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1630351) (lf 1130512369261789222) (lf 1630351) (lf 1630351)) (node (lf 1657386792527921200) (lf 9076843001849941131286) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 15944596496403) (lf 109960827043856) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 9372026952319524274228) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 972886381565771846) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 8707836088069808390212) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507017) (lf 109961363914776) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 140754333794312) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 9002650693891923230728) (lf 8523620447) (lf 8523620447)) (lf 1157563658807279808))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 117659824472116) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 747682760361295894) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 8560172033800502018062) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 123158187999296) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174915785) (lf 882802294390292528) (lf 16174915785) (lf 16174915785)) (node (lf 17248952553) (lf 9076770953051996094502) (lf 17248952553) (lf 17248952553))) (node (node (lf 6641530511650192507012) (lf 9371720687753653223440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 9372081002112122585152) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622395033) (lf 1062968269717995608) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693418338057388088) (lf 9003056051943247773766) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1269899) (lf 117658213859356) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 972862741059141644) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 8707655911099364409352) (lf 843877) (lf 843877)) (lf 3211529)))) (node (node (node (node (lf 155659) (lf 3490077) (lf 155659) (lf 155659)) (node (lf 4362280977) (lf 7896026204447548293148) (lf 4362280977) (lf 4362280977)) (node (lf 141300197744825) (lf 792718756098211854) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 8707908112678497615880) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 3539285) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707655931444491223180) (lf 117661435084876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 747687708499165220) (lf 1679563) (lf 1679563)) (node (lf 139104127393965) (lf 9002803822876323872788) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140973577) (lf 6641512492847125954576) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 8855301941074556616748) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711205908) (lf 891813891691561016) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389566517) (lf 1153040263674527792) (lf 8389566517) (lf 8389566517))) (node (node (lf 963853893275631750) (lf 9371810759746200797200) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565532897460) (lf 1130484879457419272) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 1099008061853302892) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 9076897090125446414440) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642884) (lf 1753174) (lf 125355869642884) (lf 125355869642884)) (node (lf 112163609419908) (lf 1130538755930636302) (lf 112163609419908) (lf 112163609419908)) (node (lf 7986864231) (lf 9076590794773249785868) (lf 7986864231) (lf 7986864231))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221927) (lf 105564659515436) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 1098968479434702884) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735727) (lf 1153055654958497812) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879456905) (lf 105562780467216) (lf 11879456905) (lf 11879456905)) (node (lf 103915996881045) (lf 8855337970971087274030) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164759) (lf 1044942876092203076) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 8560262128882793775160) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3825410069) (lf 98966247473176) (lf 3825410069) (lf 3825410069)) (node (lf 1564851) (lf 1130522262853320712) (lf 1564851) (lf 1564851)) (node (lf 1024093) (lf 140754334679156) (lf 1024093) (lf 1024093)) (lf 141304358904033))) (node (node (node (lf 1006706695) (lf 3277113) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531652230) (lf 100067235512366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646665) (lf 972862741596012564) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9003056020057410568204) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3408241) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688749) (lf 105565196386356) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 1130531060959739942) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419363561) (lf 1153030367264423972) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1946361877) (lf 131951059927056) (lf 1946361877) (lf 1946361877)) (node (lf 93696104730989123407855638) (lf 8265105215404137693238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 1062958374113345606) (lf 6510288969) (lf 6510288969)) (node (lf 7986913369) (lf 8707908145663846449220) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007061) (lf 7379508360984463310872) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389107765) (lf 1130485979237498892) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 8707529810309797806088) (lf 17114603743) (lf 17114603743)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 105565330604086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 882790749182656534) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 8560262105793049591822) (lf 1941613) (lf 1941613))) (node (node (lf 1215980696489771014) (lf 3441021) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 132504104607919) (lf 123158724870216) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079625) (lf 972874286937866288) (lf 16175079625) (lf 16175079625)) (node (lf 9445818464107210014896) (lf 7969822198936891752496) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 810733704834072708) (lf 7084360451406527102992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 9371954907919625748556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 1130537661385048152) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 1153051260267364422) (lf 2072827) (lf 2072827))) (node (node (lf 6241361933) (lf 139648446742556) (lf 6241361933) (lf 6241361933)) (node (lf 4362592303) (lf 1062934733606715404) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 7305793433487435923464) (lf 1925349) (lf 1925349)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 1297071878934036496) (lf 8855337961075482624028) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 869299194305118384) (lf 891797947900542990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 9003074032256896827400) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 3359067) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 139651667968076) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 1130504672546062372) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 8560117993903508357140) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 26939175837705) (lf 6346382602065745772560) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 8855355984270085161004) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 1130531062167699512) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 9003074054247129382960) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870385950048390) (lf 8855355968876922372112) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499763) (lf 1130493675550572552) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 1108015258960576620) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 1153052362329145452) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 9463472261) (lf 9463472261)) (node (lf 1324114369164197927) (lf 2080894) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1630279) (lf 738675560972320788) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 9002839847275296391180) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957921293) (lf 3342697) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 131952938975276) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 140748495478820) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 7305793441184017317910) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422740499) (lf 131951059927056) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 7379562419573154644020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 1071964473856475204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421687) (lf 9076843020541638803512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3825410057) (lf 117657945423896) (lf 3825410057) (lf 3825410057)) (node (lf 1466539) (lf 1130533257969762312) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 8559919828922833928200) (lf 8389369885) (lf 8389369885)) (lf 141304224686273))) (node (node (node (lf 1543626759) (lf 3473723) (lf 1543626759) (lf 1543626759)) (node (lf 11611234443) (lf 123156980039726) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 1062934734143586324) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 9002803819577788989454) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049477) (lf 3539313) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605713) (lf 109963377180726) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679505) (lf 1130534359494672422) (lf 1679505) (lf 1679505)) (node (lf 141303419363505) (lf 7305793449980110340134) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83417800140907063963435012) (lf 6641602564839673528336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505339063) (lf 8855337980866691924032) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973286937) (lf 1098987171132375110) (lf 5973286937) (lf 5973286937)) (node (lf 7986683961) (lf 9003074065242245660740) (lf 7986683961) (lf 7986683961))) (node (node (lf 972878684850667668) (lf 9371810764144247308312) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 1130494775330652172) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 8707538817509052563464) (lf 1843297) (lf 1843297)) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577771) (lf 138550679928886) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1130522263792844822) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 1153040261392826382) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080969475564880044) (lf 131955086458956) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069563076752) (lf 1062946279485440048) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16577896691) (lf 7305793455477668479024) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256632912558071889926) (lf 9297969740255699828752) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1515577) (lf 9372026971011221946454) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 1062977065811017832) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 9076843038133824847960) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341871) (lf 1098963530625744908) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 9002893888271801679880) (lf 1990891) (lf 1990891)) (lf 3293453)))) (node (node (node (node (lf 80273610948740) (lf 3309861) (lf 80273610948740) (lf 80273610948740)) (node (lf 1315106069726666756) (lf 9372080982320913285148) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1153027620231119024) (lf 1044920335231418382) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 1153052355618258952) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803497552822404) (lf 3440993) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 131956428636256) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124496039062568972) (lf 972867689868099620) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826572574767) (lf 9076680871163843870740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015053) (lf 7379400270195359711248) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593337364) (lf 9372026947921477763116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 1098979474550980664) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 9076897059339120836656) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301653) (lf 9371954874934276915216) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 1130500272620437512) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 1099009161364930670) (lf 1663131) (lf 1663131)) (node (lf 141304358887647) (lf 1153056760912593012) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 105564659515436) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468229559387742214) (lf 792718756500865044) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15638257863) (lf 7969885229540465754124) (lf 15638257863) (lf 15638257863))) (node (node (lf 80999653353768227677749252) (lf 3309933) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 100067235512366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958091) (lf 1130504672680280102) (lf 1958091) (lf 1958091)) (node (lf 62129856946225) (lf 1153030366324899862) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013723795) (lf 95667175669776) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 9298059832039456702516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1107993270875504708) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 8560181070686570725444) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 1130537656016338952) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 7305550239107557474312) (lf 16980353229) (lf 16980353229)) (lf 1157564759124345024))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 1130537656821645332) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033582792) (lf 9002839848374808018958) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835161333678124) (lf 138550679928886) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1974497) (lf 140748629696550) (lf 1974497) (lf 1974497)) (node (lf 132507057856689) (lf 8560181054193896308774) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 86321931657349) (lf 7527046280379342618640) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 9298167925027583557696) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 140750777180230) (lf 5973286937) (lf 5973286937)) (node (lf 7047159865) (lf 8560262136579375169606) (lf 7047159865) (lf 7047159865))) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 882790748511567884) (lf 12685058221) (lf 12685058221)) (node (lf 15101305049) (lf 7231916385199915925512) (lf 15101305049) (lf 15101305049)) (lf 3482023))) (node (node (node (lf 9739988966106397196292) (lf 3440973) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 117660629778496) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 1130533258909286422) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873069) (lf 9076861011850404134926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745239183) (lf 3473791) (lf 11745239183) (lf 11745239183)) (node (lf 1080969475564863632) (lf 139654889193596) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14430134419) (lf 1098975076504469552) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1153029268558086192) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238889312262) (lf 8855256889685120040976) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825655833) (lf 107762542403652) (lf 3825655833) (lf 3825655833)) (node (lf 679963) (lf 1099005862830047336) (lf 679963) (lf 679963)) (node (lf 14020088513050138345532) (lf 1153051261475323992) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 990895282651873420) (lf 131951865233436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292335) (lf 140747891376140) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 8707754990291166740488) (lf 7852597349) (lf 7852597349)) (lf 3195157))))) (node (node (node (node (node (lf 90117) (lf 3277079) (lf 90117) (lf 90117)) (node (lf 4362313745) (lf 8855211860285916020764) (lf 4362313745) (lf 4362313745)) (node (lf 4362543153) (lf 738675560569667598) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 9002983960264349253640) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143287027277828) (lf 3424597) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130303739076749) (lf 131954818023496) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 1130538756467507222) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091565) (lf 7231871355800711905300) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9346855575561) (lf 83572547584016) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 9371729710346070769708) (lf 12282388627) (lf 12282388627)) (node (lf 7852302357) (lf 140754334122032) (lf 7852302357) (lf 7852302357)) (node (lf 1024117) (lf 8560262124484747264048) (lf 1024117) (lf 1024117))) (node (node (lf 118209782161559) (lf 8265006115321614434320) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 698136016694919176) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 140754334580840) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 9076861061328427384936) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 1572928) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940561512800755716) (lf 1098963530759962638) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7986815079) (lf 6789194529629104635916) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 139654889193596) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980237) (lf 1130533259848810532) (lf 13758980237) (lf 13758980237)) (node (lf 16175194343) (lf 9076770943156391444500) (lf 16175194343) (lf 16175194343))) (node (node (lf 97316510998665) (lf 95667175669776) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716973625493) (lf 8855256906177794457646) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1130512371275055172) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 7969885253729721565240) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759301641) (lf 1245208) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 891797947497889800) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 140754334629998) (lf 8389402717) (lf 8389402717)) (lf 141304359002353))) (node (node (node (lf 13221798021) (lf 3506485) (lf 13221798021) (lf 13221798021)) (node (lf 126456052433063) (lf 138550008840236) (lf 126456052433063) (lf 126456052433063)) (node (lf 14430036103) (lf 1130511268542185492) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 9002983962463372509196) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 3309935) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450033) (lf 131953073193006) (lf 1450033) (lf 1450033)) (node (lf 1958031) (lf 972868789379727398) (lf 1958031) (lf 1958031)) (node (lf 132507192107241) (lf 1153049058022850582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29138736029715) (lf 112159850332176) (lf 29138736029715) (lf 29138736029715)) (node (lf 65424767508519) (lf 9371810780636921724982) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 1130522267014070342) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050110474928310) (lf 9002983993249698086980) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119309428007063) (lf 131951596797976) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389140541) (lf 698136016963354636) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 1152999579059339272) (lf 8523604055) (lf 8523604055)) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 90671650296583557193433100) (lf 131953475846196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 792718756635082774) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 7969885230639977381902) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980976582788) (lf 3375485) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524526737) (lf 131954281152576) (lf 97318524526737) (lf 97318524526737)) (node (lf 13758963857) (lf 1130511270421233712) (lf 13758963857) (lf 13758963857)) (node (lf 141303419314353) (lf 1153040263003439142) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 702645114753925252) (lf 7084333429808762830864) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968320663) (lf 8855355999663247949896) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 1130533263338471512) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693417238545760312) (lf 9076843028238220197958) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 1130522263121756172) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 9002803816279254106120) (lf 876645) (lf 876645)) (lf 3227913)))) (node (node (node (node (lf 1161938600137375748) (lf 3522845) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 6509764625) (lf 9371765730346996776988) (lf 6509764625) (lf 6509764625)) (node (lf 141300197744817) (lf 1130500273023090702) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443580645) (lf 9003056017858387312648) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709976289488486540) (lf 123158993305676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1925323) (lf 792723704772952100) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167116) (lf 7231952420594004721684) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 26939175854089) (lf 7895891089861657165840) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638579237) (lf 9298023798844391161900) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711091220) (lf 1130512370469748792) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 139104664576181) (lf 9003056039848619868208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386017198226) (lf 7527172381168909221904) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717040857240) (lf 698140414741495816) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827019) (lf 1130537662727225452) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 1153055660595642472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513796) (lf 1835104) (lf 125356406513796) (lf 125356406513796)) (node (lf 1026932878649892996) (lf 140747891392526) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927751) (lf 7305739392490930634764) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 109962706092076) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758931085) (lf 1130537657895387172) (lf 13758931085) (lf 13758931085)) (node (lf 16175194287) (lf 7305703369191469744150) (lf 16175194287) (lf 16175194287))) (node (node (lf 792713258540826760) (lf 112159850332176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702859460773) (lf 9371954891426951331886) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 1130531062973005892) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 9002983986652628320312) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5972893717) (lf 100065759117336) (lf 5972893717) (lf 5972893717)) (node (lf 1564843) (lf 1044920334828765192) (lf 1564843) (lf 1564843)) (node (lf 761885) (lf 140753998405750) (lf 761885) (lf 761885)) (lf 141304358904001))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 105564793733166) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 1130522263658627092) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274569) (lf 9076861010750892507148) (lf 7047274569) (lf 7047274569))) (node (node (lf 95118293082253) (lf 3457393) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622097) (lf 109963242962996) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679561) (lf 1062940781927301158) (lf 1679561) (lf 1679561)) (node (lf 16175194345) (lf 8707836070477622345764) (lf 16175194345) (lf 16175194345))) (node (node (lf 3556974613) (lf 138548129792016) (lf 3556974613) (lf 3556974613)) (node (lf 101717107957927) (lf 8855401025763917086774) (lf 101717107957927) (lf 101717107957927)) (node (lf 794713) (lf 1130533262130511942) (lf 794713) (lf 794713)) (node (lf 7986913337) (lf 9003056050843736145988) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007049) (lf 7084369463003828371480) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 738675560435449868) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 1153002877594271752) (lf 1827031) (lf 1827031)) (lf 3260675))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307602444) (lf 112162400469046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512009) (lf 1130511268676403222) (lf 13490512009) (lf 13490512009)) (node (lf 68726792478765) (lf 8707836058382994440206) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751766673) (lf 131954818023496) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101141137) (lf 1130522265537675312) (lf 15101141137) (lf 15101141137)) (node (lf 1990771) (lf 8560118009296671146032) (lf 1990771) (lf 1990771))) (node (node (lf 810733705035423876) (lf 7379508356586416799760) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076626847213796245654) (lf 9372026965513663807564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 1130538760896692312) (lf 123159866572952) (lf 123159866572952)) (node (lf 2089211) (lf 9076897071433748742214) (lf 2089211) (lf 2089211))) (node (node (lf 33537050976269) (lf 94568469331996) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523358271) (lf 1130533258238197772) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 7969876220142187741192) (lf 1990885) (lf 1990885)) (lf 3178765)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 9298077833243826683932) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 1130512367651176462) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 9076861008551869251592) (lf 15906676933) (lf 15906676933))) (node (node (lf 684626317392527492) (lf 3318163) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941189316623) (lf 131955757547606) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 882795697320525860) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 7305793440084505690132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3288473613) (lf 6420169578360718196752) (lf 3288473613) (lf 3288473613)) (node (lf 64325255864341) (lf 9298077842039919706156) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 1062950677531951160) (lf 65426915254295) (lf 65426915254295)) (node (lf 138554908754100) (lf 9076861030542101807152) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1253401) (lf 9298077826646756917264) (lf 1253401) (lf 1253401)) (node (lf 499755) (lf 747682759421771784) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1130538762238869612) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 9076897092324469669996) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 10000343173) (lf 10000343173)) (node (lf 1324114368627269638) (lf 95669054717996) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1468220762355195910) (lf 1130493676355878932) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 6912794663) (lf 7305793435686459179020) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3178861) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746023) (lf 138550008840236) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 140754334023716) (lf 130305886822541) (lf 130305886822541)) (node (lf 9372026984762366017710) (lf 1153029266813255702) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 7527136372163099492404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1130534361507938372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805995245751) (lf 9076861034940148318264) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5972893705) (lf 123155503644696) (lf 5972893705) (lf 5972893705)) (node (lf 1466523) (lf 1071941932593037320) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 8707493781512778776584) (lf 15101305037) (lf 15101305037)) (lf 141304224555201))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 15772000427) (lf 131953073193006) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 1130533258775068692) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033582820) (lf 7305739393590442262542) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112710479093893) (lf 3252619) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446957) (lf 117659958689846) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843401) (lf 1098969578946330662) (lf 1843401) (lf 1843401)) (node (lf 16175194289) (lf 7969876236634862157862) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657363) (lf 6715389541134645952528) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 9298059838636526469184) (lf 101717107859607) (lf 101717107859607)) (node (lf 729113) (lf 1130537660177088582) (lf 729113) (lf 729113)) (node (lf 7852597337) (lf 9076861041537218084932) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684850667656) (lf 1277980) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 792718755963994124) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 1153003977105915912) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 139650191573046) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 1044920335768289302) (lf 14564270277) (lf 14564270277)) (node (lf 68726792233005) (lf 8707908115977032499214) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 1080961229026328720) (lf 139652339056726) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728595) (lf 1130533260654116912) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7969876242132420296752) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256777027746147745798) (lf 9371756716550672252944) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35737953558581) (lf 9372026976508780085344) (lf 35737953558581) (lf 35737953558581)) (node (lf 778323) (lf 1130533264412213352) (lf 778323) (lf 778323)) (node (lf 14020088513050675347548) (lf 1153049062452035672) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 846763051944411276) (lf 109961632350236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 1130537656284774412) (lf 12953575607) (lf 12953575607)) (node (lf 133056612319460) (lf 1153029265873731592) (lf 133056612319460) (lf 133056612319460)) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3326245) (lf 1089541) (lf 1089541)) (node (lf 1315106070263537668) (lf 1409068) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1153027620096901296) (lf 1130531059349127182) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 9076897037348888281096) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803498022609030) (lf 3473761) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 34637770711055) (lf 138553498501216) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153036) (lf 1130522264732368932) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503521126143666995246) (lf 7969885233938512265236) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9731956877) (lf 9297861653864642740240) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 9372080991117006307372) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 1130537659237564472) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800691) (lf 7305793459875714990136) (lf 8523800691) (lf 8523800691))) (node (node (lf 48929945346069) (lf 9298239956233342550032) (lf 48929945346069) (lf 48929945346069)) (node (lf 417835) (lf 828747552714588168) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 1130537662861443182) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099734106334))) (node (node (node (lf 11074117765) (lf 3244337) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 1130500273425743892) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 8560181039900245147660) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000833945388945089052676) (lf 3162479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 105564793733166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663119) (lf 882796796832153638) (lf 1663119) (lf 1663119)) (node (lf 62129856913457) (lf 8560262110191096102934) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 98965710602256) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9298077846437966217268) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1130538759554515012) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365782) (lf 8707755023276515573828) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 101715094462613) (lf 95667712540696) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 1107970729612066824) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 7969633025762309292040) (lf 14832738461) (lf 14832738461)) (lf 1157564759124213952))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 1130538756333289492) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033566408) (lf 9076626824669780443150) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124826914795126800) (lf 139650191573046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1843345) (lf 140754334040102) (lf 1843345) (lf 1843345)) (node (lf 17248952557) (lf 8560262118987189125158) (lf 17248952557) (lf 17248952557))) (node (node (lf 99516339658901) (lf 8264916043329066860560) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418983) (lf 9371954901322555981888) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 140754334302278) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693418338862825560) (lf 8707836089169320017990) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 221203) (lf 100066027552796) (lf 221203) (lf 221203)) (node (lf 12685058205) (lf 1130511268005314572) (lf 12685058205) (lf 12685058205)) (node (lf 17248821469) (lf 7305703361494888349704) (lf 17248821469) (lf 17248821469)) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3457357) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 1071941933532561430) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 9076897040647423164430) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 6641611587432091074604) (lf 1466419) (lf 1466419)) (node (lf 133055269986450) (lf 1130537658700693552) (lf 133055269986450) (lf 133055269986450)) (node (lf 16309182643) (lf 7969885249331675054128) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834835) (lf 9297978747454954586128) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543157) (lf 129752774959212) (lf 4362543157) (lf 4362543157)) (node (lf 614427) (lf 1130537662458789992) (lf 614427) (lf 614427)) (node (lf 114852565098911132447113276) (lf 9076897081329353392216) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414155484147122316) (lf 138548935098396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 140746884603916) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1153030365385375752) (lf 7047258181) (lf 7047258181)) (lf 3277077))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 90119) (lf 90119)) (node (lf 6509797393) (lf 9371720694350722990108) (lf 6509797393) (lf 6509797393)) (node (lf 11806208975238779568176) (lf 747682759824424974) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 9076770936559321677832) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 3473749) (lf 84122371432583) (lf 84122371432583)) (node (lf 6936768500368374268044) (lf 138551887888456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 140747891458070) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057627309) (lf 7969741118750436147220) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140973581) (lf 6346364587667236257808) (lf 1140973581) (lf 1140973581)) (node (lf 16308953267) (lf 7527082324569524437036) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262711205956) (lf 882806692436803640) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8389566517) (lf 9002983982254581809200) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145159) (lf 8855301925681393827856) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719513) (lf 1130481580922486792) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1071986464089030764) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 1153051262549065832) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1409392645) (lf 1409392645)) (node (lf 98967590576260) (lf 1638472) (lf 98967590576260) (lf 98967590576260)) (node (lf 125907571875973) (lf 1130537656418992142) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 7969786150348663422988) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 95669054717996) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 1071946881670430756) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 9076843000750429503508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940489) (lf 98965710602256) (lf 9731940489) (lf 9731940489)) (node (lf 134702591025317) (lf 7379562416274619760686) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 972885282054144068) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 8560181064089500958776) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 94568200896536) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 1130512367248523272) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1130538762775740532) (lf 6510321693) (lf 6510321693)) (lf 141304359002337))) (node (node (node (lf 7231862348606289805445) (lf 3522869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126455515504774) (lf 139649520484396) (lf 126455515504774) (lf 126455515504774)) (node (lf 15503777927) (lf 891797948303196180) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 9076770938758344933388) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 3342703) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416622125) (lf 139649654702126) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681615) (lf 1130522264866586662) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363565) (lf 9076861016248450646038) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29139004465171) (lf 117657408552976) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508503) (lf 9298059833138968330294) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 1044943975603830854) (lf 5973401673) (lf 5973401673)) (node (lf 9372058511608756486326) (lf 9076770969544670511172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101715094446217) (lf 138548666662936) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 698139315498287116) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 5534689829625983565832) (lf 15101321431) (lf 15101321431)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 90673421184014633310388236) (lf 138550545711156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 110514274869385) (lf 1130500273559961622) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 8560181040999756775438) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 112163608428616) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079629) (lf 891809493645049904) (lf 16175079629) (lf 16175079629)) (node (lf 16175145137) (lf 9076843010646034153510) (lf 16175145137) (lf 16175145137))) (node (node (lf 810733705035423890) (lf 8855220860888101011472) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7010591510958326464662) (lf 9298239987019668127816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687640) (lf 1071975468972752984) (lf 123159866687640) (lf 123159866687640)) (node (lf 1024123) (lf 1153049061244076102) (lf 1024123) (lf 1024123))) (node (node (lf 1946329101) (lf 131951865233436) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 1044920335097200652) (lf 1564735) (lf 1564735)) (node (lf 1594336947366314084) (lf 1153018270757289992) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3260681)))) (node (node (node (node (lf 1106053) (lf 3211553) (lf 1106053) (lf 1106053)) (node (lf 6510092313) (lf 9371810766343270563868) (lf 6510092313) (lf 6510092313)) (node (lf 106115557171377) (lf 882790748645785614) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241477) (lf 9076842994153359736840) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 3408215) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709974640019669132) (lf 131955086458956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1130500274499485732) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167084) (lf 7305739396888977145876) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3288473615) (lf 85771570872336) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 7527172396562072010796) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 1130522266074546232) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 9076843016143592292400) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026202252887867526) (lf 8855337954478412857360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532881048) (lf 1130485978969063432) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056415) (lf 1108015258624950299) (lf 2056415) (lf 2056415)) (node (lf 69826975227999) (lf 1153056760107286632) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631049348) (lf 1966192) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125357748953220) (lf 140754333843470) (lf 125357748953220) (lf 125357748953220)) (node (lf 7449927719) (lf 7969822179145682452492) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 3211625) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218744414351) (lf 112161729380396) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 1107975678689460260) (lf 15906611405) (lf 15906611405)) (node (lf 17114718443) (lf 7969786155846221561878) (lf 17114718443) (lf 17114718443))) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 7527091336166825705524) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 1062957274601717828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 9076770962947600744504) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 1130531058946473992) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 140754334695542) (lf 8389369933) (lf 8389369933)) (lf 141304358772929))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 7181033515) (lf 109962840309806) (lf 7181033515) (lf 7181033515)) (node (lf 57729259987013) (lf 1044920335634071572) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 9076897039547911536652) (lf 7584161865) (lf 7584161865))) (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446959) (lf 131953475846196) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843405) (lf 1130533259983028262) (lf 1843405) (lf 1843405)) (node (lf 132507192074417) (lf 1153040262869221412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29139004465157) (lf 139647641436176) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669491) (lf 9371954895824997842998) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 1071965573368102982) (lf 6510288921) (lf 6510288921)) (node (lf 7986815065) (lf 9076843027138708570180) (lf 7986815065) (lf 7986815065))) (node (node (lf 828746454143238280) (lf 8855301930079440338968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107757) (lf 1130493675819008012) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 7969669054559328321544) (lf 17114587351) (lf 17114587351)) (lf 3293443))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 97318390292645) (lf 117659958689846) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 891797948437413910) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930637) (lf 9002983963562884136974) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1215997189231337482) (lf 3506557) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 132504104607917) (lf 138551887888456) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174882961) (lf 1044931880975925296) (lf 16174882961) (lf 16174882961)) (node (lf 7986913395) (lf 9076626843361478115376) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 7527082309176361648144) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9372081008709192351820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 140751984590875) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 8707908156658962727000) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 95667980976156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 1071941932861472780) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 8560172030501967134728) (lf 1925351) (lf 1925351)) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 1315079681447600132) (lf 9371864809538799108124) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1153027620231151800) (lf 972862741193359374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 1153051256106614792) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026184060967) (lf 138552827412566) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153092) (lf 891802896575283236) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298240007367613317292) (lf 7969876226739257507860) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3288473609) (lf 6641530507245635469328) (lf 3288473609) (lf 3288473609)) (node (lf 64324987297813) (lf 9371864818334892130348) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130533261190987832) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615604) (lf 1153051258790969392) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910037) (lf 9371864802941729341456) (lf 1677910037) (lf 1677910037)) (node (lf 499739) (lf 1130494775062216712) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 140753327317100) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 1153055660864077932) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 11074084997) (lf 11074084997)) (node (lf 1324114369164140550) (lf 98967589650476) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1468229558448218118) (lf 747682760227078164) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040927463) (lf 7969876222341210996748) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 3195245) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 139649520484396) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 792724804284579878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 7969885235038023893014) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 139647641436176) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 8855301945472603127860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1098986071620747332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323415) (lf 9076897063737167347768) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5973155865) (lf 131951596797976) (lf 5973155865) (lf 5973155865)) (node (lf 2056371) (lf 1130534357481406472) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 9002641686692668473352) (lf 16980386013) (lf 16980386013)) (lf 141303419248833))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 1071941933398343700) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 7969822180245194080270) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835717) (lf 3408249) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672337) (lf 123157516910646) (lf 62125695672337) (lf 62125695672337)) (node (lf 1974473) (lf 1130537658029604902) (lf 1974473) (lf 1974473)) (node (lf 141303419347177) (lf 8560172046994641551398) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516071190675) (lf 7084324422609508073488) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 8855355995265201438784) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 1107994370387132486) (lf 6510288969) (lf 6510288969)) (node (lf 7852597305) (lf 1153051260133146692) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850651272) (lf 94568469331996) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559197) (lf 1130500272888872972) (lf 12953559197) (lf 12953559197)) (node (lf 15101321433) (lf 7969741112153366380552) (lf 15101321433) (lf 15101321433)) (lf 3416479))) (node (node (node (lf 40133852209159) (lf 3342663) (lf 40133852209159) (lf 40133852209159)) (node (lf 130303739125901) (lf 109964048269376) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 1130531059885998102) (lf 15638012101) (lf 15638012101)) (node (lf 110016382146554406048989228) (lf 9003056021156922195982) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (node (lf 8855301943827497320592) (lf 138553498501216) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 712787) (lf 1071953478740197424) (lf 712787) (lf 712787)) (node (lf 16443662515) (lf 8560172052492199690288) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777044238889312274) (lf 7084369458605781860368) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 3825655861) (lf 9372081019704308629600) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 1071984265065775208) (lf 778315) (lf 778315)) (node (lf 14020088513050675347516) (lf 9003074076237361938520) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990878240020267148) (lf 112160655638556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 1107970729880502284) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 7969885227341442498568) (lf 1876069) (lf 1876069)) (lf 3244303)))) (node (node (node (node (lf 872488965) (lf 3162407) (lf 872488965) (lf 872488965)) (node (lf 10773348927599370608644) (lf 1425454) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1613893) (lf 1062934733740933134) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 8559928838321111941132) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900803498022609028) (lf 3490145) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026049777679) (lf 139653010145376) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 1044925283906158628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735787) (lf 1153030366190682132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316511015049) (lf 9371648630159615164432) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573477) (lf 7084360467899201519662) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881991) (lf 1130538758749208632) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896983) (lf 7969876246530466807864) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910025) (lf 9372026932528314974224) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 1130504670667014152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1108016360619688046) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230))) (node (node (node (lf 13221601413) (lf 3309873) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427527) (lf 117659287601196) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512007) (lf 828747553519894548) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1153030365653811212) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 3211631) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 109962840309806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1827015) (lf 1130511269750145062) (lf 1827015) (lf 1827015)) (node (lf 62129722695729) (lf 9076770944255903072278) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 100065222246416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 9371864822732938641460) (lf 31339772796967) (lf 31339772796967)) (node (lf 729175) (lf 140750642962500) (lf 729175) (lf 729175)) (node (lf 1144050111280365750) (lf 1153030369411907652) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 119307280507029) (lf 98966247473176) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150015983770) (lf 1130538755527983112) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 8559928836122088685576) (lf 16980353181) (lf 16980353181)) (lf 9482770506746634698944))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 109963242962996) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745161) (lf 140754333892628) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 7305793436785970806798) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124835161333678096) (lf 109964048269376) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1974417) (lf 828759098861748272) (lf 1974417) (lf 1974417)) (node (lf 141303419347121) (lf 8781623047872106397734) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 99516071190661) (lf 8855211853688846254096) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 9298239982621621616704) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509721) (lf 1044953871208480856) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693418338862825528) (lf 9002983994349209714758) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1286299) (lf 105563585773596) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 891797947766325260) (lf 16980091061) (lf 16980091061)) (node (lf 17248821465) (lf 7969786148149640167432) (lf 17248821465) (lf 17248821465)) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 3490125) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 131954281152576) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 1130534358420930582) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091621) (lf 7969669061156398088212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 3691421747) (lf 7084333445201925619756) (lf 3691421747) (lf 3691421747)) (node (lf 7852466245) (lf 1107982275759226928) (lf 7852466245) (lf 7852466245)) (node (lf 9224480056519836713138) (lf 8560181059691454447664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879251) (lf 9371765723749927010320) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 130852286586990) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608356753915930) (lf 1108013062084804712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224719085) (lf 1153055659521900632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946361873) (lf 6641602571436743295004) (lf 1946361873) (lf 1946361873)) (node (lf 17114325167) (lf 140754333827084) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 8560262102494514708488) (lf 7047258149) (lf 7047258149)) (lf 3293461))))) (node (node (node (node (node (lf 155655) (lf 3440925) (lf 155655) (lf 155655)) (node (lf 6510092317) (lf 8855220867485170778140) (lf 6510092317) (lf 6510092317)) (node (lf 106115691389105) (lf 1130494775464869902) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778560549) (lf 1153040260990173192) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 3490133) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488486564) (lf 139651399532616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 140754333909014) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 8560036929110215540756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854093) (lf 6420151563962208682000) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177462849682) (lf 9371756731943835041836) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12544200349672228290580) (lf 1130511270958104632) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 958517) (lf 9076770958549554233392) (lf 958517) (lf 958517))) (node (node (lf 819738705199775878) (lf 9298023783451228373008) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288703129) (lf 698139315229851656) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 1130534364192292972) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 1153052362060709992) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 2483134469) (lf 2483134469)) (node (lf 125356406571173) (lf 1671244) (lf 125356406571173) (lf 125356406571173)) (node (lf 125358017413317) (lf 1107970730014720014) (lf 125358017413317) (lf 125358017413317)) (node (lf 7047274535) (lf 8707655913298387664908) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 98967589650476) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 1130534359360454692) (lf 14832738501) (lf 14832738501)) (node (lf 17114734831) (lf 9076861015148939018260) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 100065222246416) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 8855301942174068244526) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 1130522266879852612) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 9002902921859335503928) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893641) (lf 95667712540696) (lf 1677893641) (lf 1677893641)) (node (lf 2056381) (lf 972862740790706184) (lf 2056381) (lf 2056381)) (node (lf 761933) (lf 140753864188020) (lf 761933) (lf 761933)) (lf 141304359002305))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 126456052375686) (lf 98967723868206) (lf 126456052375686) (lf 126456052375686)) (node (lf 1035945575462789254) (lf 1130512368053829652) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503777959) (lf 1153040261258608652) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3375473) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189365777) (lf 100067638165556) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040648847) (lf 1044926383417786406) (lf 16040648847) (lf 16040648847)) (node (lf 16175194349) (lf 9002803831672416895012) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946329107) (lf 123154966773776) (lf 1946329107) (lf 1946329107)) (node (lf 65424633159703) (lf 9371846809433940754486) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 1130531063107223622) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986913385) (lf 1153040265016705092) (lf 7986913385) (lf 7986913385))) (node (node (lf 119307280490633) (lf 7084333434206809341976) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 698140415009931276) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 7969660047360073564168) (lf 1843423) (lf 1843423)) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 139650057355316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 1130504671606538262) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 1153030365788028942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751783057) (lf 117661166649416) (lf 106114751783057) (lf 106114751783057)) (node (lf 16174915729) (lf 1130512369932877872) (lf 16174915729) (lf 16174915729)) (node (lf 17248952497) (lf 9076861025044543668262) (lf 17248952497) (lf 17248952497))) (node (node (lf 810731505810817156) (lf 9297942718657935556624) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 9372081006510169096264) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 1130534362850115672) (lf 119311374549144) (lf 119311374549144)) (node (lf 1040507) (lf 9076861042636729712710) (lf 1040507) (lf 1040507))) (node (node (lf 4093878285) (lf 138548935098396) (lf 4093878285) (lf 4093878285)) (node (lf 4362592311) (lf 1130531059214909452) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 8560117987306438590472) (lf 1892581) (lf 1892581)) (lf 3293449)))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 1138821) (lf 1138821)) (node (lf 6510092305) (lf 7896107269240841109532) (lf 6510092305) (lf 6510092305)) (node (lf 141300197695665) (lf 1130511268139532302) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 1153049057083326472) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 3424599) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 138552156323916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 828752501791981604) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 7969822183543728963604) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140957193) (lf 85771570872336) (lf 1140957193) (lf 1140957193)) (node (lf 31339638464533) (lf 8855337969871575646252) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 1044936279022436408) (lf 65426915254343) (lf 65426915254343)) (node (lf 138554908754148) (lf 1153049059767681072) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 963870386017198214) (lf 8265060158517142978576) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516157) (lf 738675560167014408) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 1108015261108060268) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 9076870070726705397868) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 2064508) (lf 1368103) (lf 1368103)) (node (lf 125358017388676) (lf 698140415546802196) (lf 125358017388676) (lf 125358017388676)) (node (lf 7986798663) (lf 8560117989505461846028) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932939) (lf 3309929) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971431) (lf 117659287601196) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480269) (lf 1130538757407031332) (lf 15906480269) (lf 15906480269)) (node (lf 16040911023) (lf 9076590800270807924758) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 123154966773776) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 7896026217641687826484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 1130533261996294212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 9003056044246666379320) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48929945329673) (lf 112160387203096) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056383) (lf 1062934733338279944) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 5239505895649074839560) (lf 6241755165) (lf 6241755165)) (lf 141304224686305))) (node (node (node (lf 4764803079) (lf 3440955) (lf 4764803079) (lf 4764803079)) (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 1130531059751780372) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 7969786151448175050766) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552868493) (lf 3506545) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688721) (lf 138550545711156) (lf 62125695688721) (lf 62125695688721)) (node (lf 1974477) (lf 1071947981182058534) (lf 1974477) (lf 1974477)) (node (lf 17248952559) (lf 9076861023945032040484) (lf 17248952559) (lf 17248952559))) (node (node (lf 3557007381) (lf 6420241635954756255760) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091751) (lf 9372026953419035902006) (lf 105015777091751) (lf 105015777091751)) (node (lf 729161) (lf 1130534361642156102) (lf 729161) (lf 729161)) (node (lf 7986815033) (lf 1153049061109858372) (lf 7986815033) (lf 7986815033))) (node (node (lf 972861642219094152) (lf 9298023787849274884120) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107741) (lf 747682759690207244) (lf 8389107741) (lf 8389107741)) (node (lf 2089183) (lf 8559964864919107715080) (lf 2089183) (lf 2089183)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292621) (lf 131953610063926) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 1130512368188047382) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930605) (lf 9076770939857856561166) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1215997189231337478) (lf 3539325) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 132504104607889) (lf 139651399532616) (lf 132504104607889) (lf 132504104607889)) (node (lf 16175079569) (lf 1130531061630828592) (lf 16175079569) (lf 16175079569)) (node (lf 7986896979) (lf 1153022671488221232) (lf 7986896979) (lf 7986896979))) (node (node (lf 47832447000599) (lf 8855247882485865283600) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 9371954913417183887446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 140754334449752) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 9003056061838852423768) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 98966515908636) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 1130534357749841932) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 8707745983091911983112) (lf 1990887) (lf 1990887)) (lf 3244301)))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 1315106070263595045) (lf 9371909845535072895004) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1153027620231151792) (lf 1130522263255973902) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 9003083039456151584776) (lf 16443547845) (lf 16443547845))) (node (node (lf 900799099506311300) (lf 3408225) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026184060943) (lf 139652339056726) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052438445024641036) (lf 1130512369127571492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1957999) (lf 8560172037099036901396) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 7084252365015470014480) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 9371954890327439704108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 1130534360702631992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908639412) (lf 1153052358302613552) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13745439023113) (lf 8855446040869469945872) (lf 13745439023113) (lf 13745439023113)) (node (lf 516147) (lf 792718755695558664) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 140754334613612) (lf 2056395) (lf 2056395)) (node (lf 141304358953151) (lf 1153056760375722092) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 100067101294636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736550504451858438) (lf 1130494775867523092) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577798375) (lf 8560172032700990390284) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 98967723868206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663175) (lf 1130500274633703462) (lf 1663175) (lf 1663175)) (node (lf 62129856946281) (lf 8560181045397803286550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 94567664025616) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 9298023803242437673012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1130537660042870852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 7969885260326791331908) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48932092846089) (lf 138548666662936) (lf 48932092846089) (lf 48932092846089)) (node (lf 1400987) (lf 1098963530357309448) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 7231763262812585050120) (lf 15101304989) (lf 15101304989)) (lf 1157564759124345056))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 1053937981860438154) (lf 139649654702126) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57730333745221) (lf 1130534358286712852) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542600) (lf 8560117990604973473806) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446929) (lf 131953610063926) (lf 62126769446929) (lf 62126769446929)) (node (lf 1646737) (lf 1130538757541249062) (lf 1646737) (lf 1646737)) (node (lf 16175177961) (lf 7969885243834116915238) (lf 16175177961) (lf 16175177961))) (node (node (lf 99516339626131) (lf 7379472327789397770256) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 9298077853035035983936) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288921) (lf 1130538759688732742) (lf 6510288921) (lf 6510288921)) (node (lf 7852466233) (lf 1153055658179723332) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269787) (lf 95667980976156) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 828747552983023628) (lf 16980123837) (lf 16980123837)) (node (lf 17248821471) (lf 9002758780282980319240) (lf 17248821471) (lf 17248821471)) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511141) (lf 112163071557696) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 1062934734277804054) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091627) (lf 9076842997451894620174) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 1080969475564880016) (lf 138554572243056) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16309215443) (lf 1130534360165761072) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 9002893910262034235440) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 7527091316375616405520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362543159) (lf 9372081028500401651824) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 1130534363923857512) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 9076861052532334362712) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990895282651873428) (lf 117658213859356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114341567) (lf 140746883817484) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 8560181037701221892104) (lf 7315726437) (lf 7315726437)) (lf 3293455)))) (node (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 1474612) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167980613) (lf 1071941932995690510) (lf 5167980613) (lf 5167980613)) (node (lf 1892455) (lf 8707502790911056789516) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 138554572243056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601103884) (lf 1130531060825522212) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194347) (lf 8560262109091584475156) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956873) (lf 1179664) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573461) (lf 9297969756748374245422) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415303) (lf 140754334187576) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 8560172056890246201400) (lf 7986896951) (lf 7986896951))) (node (node (lf 3825410071) (lf 85772107743256) (lf 3825410071) (lf 3825410071)) (node (lf 1564861) (lf 882790748243132424) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 1130538762373087342) (lf 794717) (lf 794717)) (lf 9445881521099197104318))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298439) (lf 123156845821996) (lf 127005875298439) (lf 127005875298439)) (node (lf 118210990497927) (lf 1130504671472320532) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 8560262104693537964044) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720907) (lf 3244399) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959783715618958) (lf 117659421818926) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958087) (lf 891803996086911014) (lf 1958087) (lf 1958087)) (node (lf 1657386792662171696) (lf 1153040261929697302) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 9298167918430513791028) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973401625) (lf 140754334285892) (lf 5973401625) (lf 5973401625)) (node (lf 1144050111280234678) (lf 8560262135479863541828) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 101715094462601) (lf 105563317338136) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 140747891343368) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 8707502788712033533960) (lf 6510338135) (lf 6510338135)) (lf 1157564758318907584))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 112162266251316) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512069) (lf 738675561106538518) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 7969876223440722624526) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124835161333661712) (lf 117660629778496) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101173961) (lf 1130504673351368752) (lf 15101173961) (lf 15101173961)) (node (lf 16175177905) (lf 9002983976757023670310) (lf 16175177905) (lf 16175177905))) (node (node (lf 99516339626117) (lf 9297933711458680799248) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 9372026958916594040896) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441666201) (lf 1130531064315183192) (lf 119311441666201) (lf 119311441666201)) (node (lf 1693418338862694456) (lf 8707908146763358076998) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269907) (lf 112160655638556) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 1130512367516958732) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942040) (lf 8560081958509419560968) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178761))) (node (node (node (lf 9740205143286557491204) (lf 3375445) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577741) (lf 138551351017536) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 1098963531296833558) (lf 15638143177) (lf 15638143177)) (node (lf 132507057823917) (lf 8707538824106122330132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 783705509597364358) (lf 5756068777307456864272) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282405043) (lf 8264925065921484406828) (lf 12282405043) (lf 12282405043)) (node (lf 5973254165) (lf 1130538758212337712) (lf 5973254165) (lf 5973254165)) (node (lf 2007157) (lf 9076689893756261417008) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 7379562399781945344016) (lf 100615582834823) (lf 100615582834823)) (node (lf 11511056563710617616408) (lf 698134917183275016) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827037) (lf 1130538761970434152) (lf 1827037) (lf 1827037)) (node (lf 141304224719069) (lf 1153056759033544792) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362313753) (lf 7379472334386467536924) (lf 4362313753) (lf 4362313753)) (node (lf 1144019871287656622) (lf 698139315632504846) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315693637) (lf 8707836055084459556872) (lf 7315693637) (lf 7315693637)) (lf 3162391))))))
set_option maxRecDepth 524288 in
private def p34694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43263178515086d1f9e44987e6a18f070402f8098a18b190c1b6c063088d0dae1b583a906d9430e0188117213543060288172a17f182c32b50bd852608cc85dc0e7217320843fac8d30fe942de2908446a16b00440068186a16708cc835807ea16304bc0cc8341046a23060bb8823100723044014339890a026a19ac33907420cd2857c5cb087614b27f7c06f1fdd42b62e786a70f353fee1fe8ffaa15711d40c7c60d0ca1062e0c7801503151c5e01d82248e2704cc0b046958e2e17ac38946918d2a17a434850a98eca16b405a90330ce6099c853c8eb105f233441750a58c3608b2851c65f0d6539b605080d89cb31bc41a8c6170e210d361a8834d077939561fc83649c6339b472a4e2fa14638b47188e2e9caf179c2f486b29cab395472b87531cb139b685287590eaa39b2852ce690eae39d2458c8551161428e8518e430eaa38fa851c7590eae3922718c7531c611f163e288aaa143009c1308218a13f04cc0b3509d814203fa84dc0a101b942663b587690f751d0e37887148e7f1cfc2f78742a12f26d41058a98a12327940fe89b491fb40bc848485391fa0e744308852a12b18f43ca873ca127185c21750919366423e0fe89e2a11b4234847820f1359423e4d9908d8416082453d508b8e7a1cec1b1852ea1130d5c29741f983ba07e2843d0870412080c4cf5087935a07f44ee50858142036a775c1e103ba036a774cee91dd5420e1288018a10310d482e8080a0c3013c830507f868608d283ec3f5082141ee027802120c121ae3ef87c58f8a21ac21a4f7b8c6610d279acf350eaa1d4c7964f359e6a1d647bd507980b610da83bc2ff077941d63a587491e5141ce1d283b7050941c632085f2a0df06741a3807920db08d4835cfaf0fbd41a6383870312e1419e03e88139026419647087e09077234c41d50638c9e08cc7d788aa906f237c41b5061886a417e03e905d90d6237c3ef48f191e223cc43f505b9a360c3c62c505991d2220e46c8882a0af11ec82ac0370859414e2f9876d0dee166a828c4790ca1413e31a8652a09b0fa420248d791d21d7c3ebc7d711ad412e2d18772a0932044823c8df10d541161a18ad08eeb1d943ba504383ca243a3b9c7650ee541063b283c90ee940fe31a86508de71db4379503d8c221c3a379c6f30b3540ee18785fd0056086a053c24f014e03fa071c13302c5037e06f800f01c540e63b585cd0e6e1e7281bc7670e421e3a819c3cd0ce61de23c3c76b07ee17243d6879d0c7a0f5c2da87870adf197c0b5449f8b9240ca24cc4990ade127a81ac59f0a92174a7d3c5ad0cda3e9a819c76b0f5a40c61fb879ea05f082c102899ea05b16e43c3416b8ed21e143c386f10c2217ca0b2c165002205aa815c0350837186420cc3250455027620d839f0831026e04e800d01353f6602f809a8f93010421447c780161f243e344a3814a128c06e4f0d9f422252776c2e11fb13bae7818eeb0ea23c32774ceed1dd21d3c7834eed8eb21d34776502987fa1e82813c60d084d40963078654a04717f410c47fd86a6091a3e7c81902a21f3c3fe50218dca11a432c501f8a3e111a80ec63b04893b9605382ad01fd3b8618283bc9db73b8476d87511dc93b863ac874f1dc1406e17f8366a03301040b3500783ba401a73bc1330319396e80c8e771cde1d6472d5019a03239a43a78e54a0331d443a68e568f431dac3d048499182212280bc0430031405621784cb08591fe647087f89177237c45d5013896e12f625e85270b3540466108c1f0b35403e80588aca01b186c021842a90cf224c433500b91c2204a804c6f10e81206e2908467088d1f4e09a83bc854b1f4c40d40a983c202a2151c2a505460ef2803c59b074e07ea802c4c1097e0af2801c645048d40060998186901316dc4044fff898233927fec5f10e213fae0ee8fea9ff71dac2e786b10f3d3fe632382489fef0f5420b4ff590ca1fbe46987ee9fd30f5c20b48b783ba3fa23fdc8c10ff5211646988b68fbb1f744224ff38ed21e1a7f8c8e110c53fbe32382469057239c4154fed9f46225a445c88b11e6238a447c7d7111d3f8e0ee8fe29fd716ec7f4c3d503f13f9e43388931031035e2dd80d6900f210446c88069fc716f47f14fe590c623844564fe387c607e27f0c70507921dda463c8c70d7d3f7e42088d911d13f7612782b88cb7179c39e46598cb2179c32d48e58fb623b2465c63d0e791f56472866f0faa232436048c791e223cc46347d98fb2232a7e2c3cb1f893f6e7d088e29fb30f4c2084fcf878e3f3a7ebc3871f393f561d882c09fa7034c0fc4fbf849e0a2a4c6cfbf131a0b445874fd18ed20f8434487889f6b1d947da4fcf8eca16c43828776900b239c4024fcd9f7610127e5c857107f239c41f4fc98a7a13d42844fa59f4a1b027e3c66f04cd3f162d8866f0ef13f0e17f8fc1849e0f641de4fbf85a60b5c4ab4fbd8eca0dec38284050eea3eee7d188569f730f6c0ad81f69f6f07e40fa83db02cd3ed62d887769f67185c2164fb190223ebe46f881c9f5b23f4202885f8fba217a450c7c5114217927d5c17f03a520d6466883490670ff41fa87b885430a8446388f310653ea609980189f4f1afc3bc8fa591923e8e47388e49f4323cc4784f9f87420d9a7cec3d10821035e0ee80d710130f7c0fc47db8fb620220fbc1dd03ed3e6e33383b70b35) (ReplayFast.packedGroup 6 0x10aa8e7c0610131473631b8656a3971aac12251c987aa07da8e3c031012d47163648650a387018404b513f8c6e44fa8e0c34115a11b8e3718658a11f018c84751bf8c1a10b28decc95192e166a8ddc7cd104945be029916ea373189c11951b78bf6193a8dac63f088d46ce0df8098a173014c1498233217203ba8d8d0d5226546a68758f7aa32b184c2155183a2a619628aec0bf0031454e3da809ca27716dc0fa511f80aa445e7bd8633052643aa86cc6410489002e0a887fb001522fe45f869aa167182432850a98c8e111a847c639088d422e322908aa0df012c837417380b205ca83ac0532179414602690b29f4f1d947d34fb783ba3eda81bc627232940ce2fb915c9fc318ac8c14fd9879a42a27cdc76f1f353f1e1e68fc69fa7019c7ec4fc580ba46a2479c1c921b1239e024916e91c318d48a948df8d72447a46cc04d21d9234e02d9116919b016c89d48a98e8e41d2453c20b211d22963b290328f0f1e1c24f489f8b8640da44ec60d20a1224e2dd8fd28ef71d943bd41ed83b207b23c8c7670f211e3e3b3878e91231d947e248618eca3f823bbc7650eed1de63b287788f271d9c3c9480b90c2202a443c89f113921f644f888690ab227c43e47d190aa1f423f4c8550fd11f3644987cc90e7224c43947f791261fda3f8c8930fe121ee466887a9083236442047cb91ce1f2a43bc8e710ed15f6479857c901f234c40747ed91c21fb23e1c8df0f85179645485e490a3229c2f2484f914a17922bec8910af90e76427839c909b21441ce47cb909a0e72005c7cb00151f0e3e1800a8f9b1f3400547d18fa2002a82ac77d0c224152886c0552219436e0e490da8673072c19c50e388a6438a850c601214142b63b590ac9ef7016c7bd502d8ed240b2776c3f51dd940c63b590308ffb01ac3fe481b80da206a812c63b20493b960338ee490130774404413d83be04f237ec76d0df91e6e3b5879a8f3b1dac3ce479f8ed61e7a0f9c1dd03e507d60ee81f483f707740fd46678ede199a3c2c7690f091e0e3b487828f131da43c44fb5879e3ed2801c06b2005457e2e7915ea2ab190c8aa50f180d643c280ec067203940e61fd90389ff301bc7fc4fd18b723f428d7c4ab085546b61d883ab06cd3f6608e8096851f06fc7ec428985120e8c14751ab827e07428d4c11d0125469e08e90dea34b043448f51a3813e03aa8d0c46f0a3e4312889c61322253f0e1fc8fc2a33f0c240b350fd80c243f2413c855104d0e36207838ca33b027c074519b805202d4211519983ca02ea8cbc1e502a1460631e9180a32b0a5435d9062a32700dc23d90c6a32318943e2500386c6400a868d0d10c9d463e2c88536a0030d4c0359000a31b1914121518b848e09141a582a2a313225c440c8e711014026322835520111e063c08694a30f189c892518587ba0ef28c1d10d053a43aa8c0c7950e7545fe081807ca1eb184487a517d8c4a10d28bdc00300f945e600f81af00fd45de07d8018a2eb144421b51738386159a8b8c3531fdd45be31390eca2db17ec31086bb0c9d45ae37891698c2e440287ec64521f9459e0d3807ea2cb045403e51638cbe1df434548b18fd222c4327516191621fa28afc6b12051457635e864ea29307148a4515ba0d601e28acc8270bca215445450b780da42da8abc19d00f14556036852b088d42c602b90b08013002407551538d9a195245ac8e111694546244859aa29f03ac3f9c8df0fe522fe46988bea23f097c2ff8493223d45360d380789183013c0cb812f1181448e40e82daa1e7070c89148c1868e145446090f2a297071c8a4c0330131451e0848078918b1a6c4138855118943be30690eea28b00f42165143801205c2425c8f310960e728a0c3f70f56105a89fc6f10e7544f6896910ca1d306c487444338fd2215443a8432a2770d048795139838e00cc04a50e780b6439c87951378372026289ac0330125439e8738826a267016c87951318d92413a897c435225b03ac3fa886ea257182c894c6370ca520de2c8858b0a590b7611982dd103b20dc40e51278c76419623e90648fff237c3ff5125868208d2889c03d2225448e291835703154486148869aa1d343a403f511f8cba19d288ec32702c9446e0978176a16f18e423690b6a03b0a9c80e511989f214c288bc347219243cc86ad0d510e54456304803d08c6444e259842aa22306c403f501f8c6e11b480f510f8c561a6a886c62b0869442e0c181d2a213013c21a50e3809e438a1b0c6f507790d6e1ad83610779441e200837ea20b06cc00048a391c2228c2f251038c72118c8325101864e1c5287fc6090ca541fe02680838c6241fa040c65f0d1d00060408001010543f61aa8246a1f71b5432950f98c66418287bc5350d1543d6378877d0e1d4196306865690c7419443150ef808243ba879c633046943c631d87fca1df11e4216506d83460d048368080a1db0a4c11950eb90e6435411950e98fd2439e42a88751ef5439601c80e2a1c718bc2878436a1c30aa480e50df8396026a13ec00d1f6509be13e826f077943767f8886ca1b7003400a90d9864e059a86bc73f0e8218f424f50d591262092869c5f10d65434682388aa83df07bc73650cf852a08ca82ac68d0a6b17c4387446588ca4152299c5330b1214d2866c6f10c2e17ca865c61720ad21c60ce807e82e710dc0b9880310e1)) (q (ReplayFast.packedGroup 6 0x79405c87c30fd5039e02887f30ffe450c0734fc59eee48bc7bb8fc5245a3d9c90c92311f063b3c89386070c0a3d4c7c9847d1f65449e9188f83224e48949198f530266487a893d2311f063b3c0058f13061248d40dc81bf1d4e0cd4015860b043620447d78f9709fe3d4c23e9127238a3b9c7c7805b0c66433a91ac05f012548ce9128f5309fe3a9c0dc8166a44b017c9125231a45e48c290ccfc51eee00d490c8f8324631d644238f32a43300d47e2805f243148b67bb922d245f00dc019921f1ea548b67e2846b2455476635d91d8a457017c04b5021850208927e2cfc52041488e7a9860d235d40868108e789f8b3f1472580311d8a3ddc02e80970892488c773805708d63d9c2888633086e21d4413909d052208ca911c05d1f8a392c0188097245a01740cc8f8f1f8a392c0188097089202847628f770016364c6c780590a2218ac21b886d10e63fc445792231f0611f4914863b1ea63b3c1228607005e108c156848f01ba42141ef8286a4473e3c02e800b1e261aec8db9222a38b18d48e24fc59eee408473c922b00ba02ac0058f13012e00dc01a8f531d9e0a2412d8fc50226255a915d22b245b11ac7b3522b9eee3b1491584310a2214cc4a2522b8016044c78952298c76183c123824504563f0c1145021801646947894fd38c3608aa0cdc3d3082205ce1d5828a801705cc7738061033604a49108f5300163ddc22b844b1f0611ee8108f66801711ec73c819b089205cc77380610252025c0188e4b013e00d4767809b0326006c7e98ea721be07047998ec5061e0794028812f0015485e8f48ec48337485c725847b1cf204a49148f770902066a914c1731dce018409492211ea63f4c90f521782e63b9c0308fd31d4e00c40918097090211dc908d2271eed1f4630d822882e704a40b946d1806e10a20b9c6d11f06120c0b947cf84f208a20b9c17300be1f3c23d8e79012e00c4725819b820a25020b9c6d11f061f447bb8fd31d4e3b140b98f6700c648a20b9cfd31d4e1f447bb819b025e1f3c319851102e5211e02f81bf01251b463e88f770da247fa400ce4b1d4e07cc08290428da311ec73c8fd31d4e1f3c3e886d11d9e211c7bb46d18c4e3ddc029802b0bfa484481d90231e66096440088ab1f5e08cc148829d05e63e3c3688f969003193c35a880105f14846313881120163ebc45682330c9e0a4435a875905ee3ccc400c40f1f2d1f4624081290f9e08bc86f8f3301360704762836b23811f3e22481290136200476787cf1ea6181c22481290fa2437c7998fd31d4e00b4187821b10221ffc23d8e7900a607047629057868205c2400cfd31d4e1f3c7a9802d089204a43e890df1e6611ec73c8053006a025c86380631d8a3d9c0978341089a05c47c188010c1e1f1c114809f04f2392a3e7c7d10f9e3b3c30d90568f9f3f4c753844902521f4486f8f3321963e4c01b802b0c0a48447c1860d0f9e46bc72547d1825211247bb87d11f06114422b8f671ea6018c01b8096a3b312fc7c747d19eee3f4c75392270dca04a4224847b1cf2014c7e98ea7006e183491291af0caa018c02f8e4b0c3e3d9c762809f004a04bc28887d110ea10e2371c6e31f2d3f4e0198fd31eee071c8ec8f6700c648062378098a3b304a47e98f77038e00cc9008ee723b2026a900c061012547667e98f77090a3e0c23d8e7900aa1894224843510ea209c900805f1d8a461c79980550c4a10d443a882704663f841488f8f23b23e5a900cfd31eee44d60e391349fa700cc7e98ec500be06e409480929fa705b429c80330252485c7b385330a2248047c184832386026c77381c51fa63cca900d2171ece144429c816d0a66068490089b0a42f04a40198063242d486e00780fe9f8b112c902447b823a017490d8fc51ea600dc23d80969f8b486c08e8fc5003600d401980311d9e3a9c725860709021f3e04d90df032607047998ec5061e079409787cf043548a6912922789fe3d4a7e2c11d00ba025c2248fc4a44b00dc23e8096a4373ddc08e805d2436488e7a99221806e11dc04b521ba436487e27f8ea6a43b103c12c82f8a437047402e8033012e024c22481c51f8a3ccc7a9847d0eb23e0a7e2c11d00ba3f147c192198906025a901c3711fa70dac1a08ad29f8b3f149018f77039607047998ec51fa63b9c1b5848123813f4e9018f7709023f4a90bc46b012d48562ee8f96a4271d647bb5211a196483e3aa8f92a41b0a9c07f520b82b60f6c2dd81f6a4133d4c903c4ab085148162608f66a407047402e84ff1d4e024c900c759038a3cca8ffc7591e65467e017919f0435211e81583498ea63e4a186c7e10fbe402c7d7821b043208cc11a83c5061a092c1f687cb108e0d228fec7c10f6e10243d051fb8c66016c14a91a8a3f30ad4320824883330ad486c4171825e06640b8517580b245d28f5c385082109d613a866323d544b602a910d052e44b28fbc2ff065d03be322824481db03bc00280eca3eb04f400c51f3838e058a8f8c2970d3547be2f6868aa3db19948f5c0a304ad47a602880ee9feb17fc04f802904be02f47fa8422a3cf18d430491e58d86194a8f1c5bb23914786305904e925b144449651df8d9a413a8eec63721fd476e1fd83bca3b3103c36882f6a3af103c17c51d58c2610ba8e9c057230d242e2ab8541121522fe81b88210bc622fa8e8c0370c1a) (ReplayFast.packedGroup 6 0x283e9118e4b0892002c709925d1ea6113c22c8a0f1ecd497692d860d008249642158ecf091e096c05e5223889211bc7b391391d4e00e4911846f1ece002c7098459141f3ddc85b8a0ea4b7002c709801b0042007c7678ea724b3183c929c323045503b60058e1303823c4c0858f8f24a6392c076801b00060084011801f1d9e3d4c753860f21de3ddc0db92590fbe000422491aea4b3002c709810b052e01248a752578c5a2362371c3110dc54956305865081db07047898f8f052e002c709810b0092493c3ef87f301d9494e0058e1303823c4c0858f8f052e012400e809f21ba493e0058e1300fa01e40db81a3035a3ddc7628ea7216e43bc7b3844f1ea549363038422a47318b400e810324711b8e302821a83831b8c85c800b1c26070472584691ece043c7c7862b0016384c0e08e4b2493007483051e985fe0da223dd1e91ecd07060058e1308f6006c01081c11d9d11ee92686e5249e3e3c0058e1308f63b9c31692530fbe01fc224846f1ece18e426086551cf2183c14e8ecf249208ca929cf8f0c5a493c7d7904704660a7473c84c11ece11bc21a447ba49a1b949278f8f0016384c80e8e7924a201fc3ef9047221a11ea928c4490cb1493e0058e13009a0124773901d1cf14936372800b1c264824925c1b31eed49260058e13004220943f3807f00f211bc923d2471ecd11be0058e1308de113c01e8f52a48f002c70984c1021239e2922c60d08f2195a921c63908c642fa91fc60d1ea548e614e921580fa41ac119520988fe1962900c00b021e384a8f4c4c11cf1476631c91cf88da195a89cc00b1c26065c0d78ec5216e3dda86ed14f0fbd43462818f92a18318ec32b50b9889240863728658941f0674762477f8c8e0912325c26d077911be0058e130892113c91143498fea47a20e0c279246103a6016827904521c5c2f385e90636462c15180130486095c1a783bc805b0c84810400b869203a40058f6700c600c40168f3303964802005c0e900620d240168f330396002c31286331f063b9c24291ce801703a40188349005a3ccc0e5800b1e2607047c184850672040408b80991cf2018485c8ee6838303a4018834909020704226920883830d240058f1303820184773805d1cf245bc240882510e6011c0168f33039610dc28692150ad107060748031069200b479981cb013212041a440e99c960d240168f330396002c78984810136040408f8e79013e03a403180611ece3b9c319907481d30d240168f330396120404d811f1cf204040748ec51c96002c789914901323a9c01a91271d9d03a61a484811c960d248c98f530052017c0168f330396002c78991490136431c7538101006a3b3c12d8607247a20543f7811f1cf2027c0f280b8805b0d2491f83491f061d547c98f9721963d4c24085dd01d23d9c226802d00b20702074c64b1dce01847c18f970692177424087551f260dc46c98d8f0c8e42a428c851d0982206c2868e79096e3b142cd877f0ad61a540c981c7141e3a9c767812f207643043ff8810805b192c77380611f063e5c1a485dd09021d547c990cb1ea648e40058f1308de03a408f91391d4e13040168f6721ba1fde868843481d33e0c1a487551f26432c7a9800b1e2611bc73c87f701d2469286ec6b523b213c47b3886f891e10d486e84228fef1fdc3fa88af10de46dc21a91d91ecd03a60928e4b013e040407441c19d8a07042b5524188463f94327464b9f060d243aa8f9321963d4c0058f132482192c023806300ba3d9c73c844d222d49060058f1308de0404092811f1c9639e491ac0532469192e7c183490eaa3e4c8658f532472002c789864b1c9649047b3844d00b640dc7c784c3222e39e2920c00b1e2611bc2608e79246f014c91b464b8692120489c8ea71f2e17742378031012a070476290b10a1a158a237c34924823e0c32586251ece11bc5125241869248fe24286590dc23e5a91ec02704b6086291dc02d061e086a892c057224948e61a485fb0bf23d4c8658f92a46f027c08390bca46b027c85e51c58c3208aa507c03500c211bc3238fef218e091417f83f906d10d261a4846b141d3f162bf8530941f002c7898349238a3e0c8ec8a0f1f8a137457552338bce08a2917c3d91f7d47161a491c51d9e183c23886390cad283e1a491c51d9e3f142248a0f1f06183c31c84dd0ca9283e8e28ecf08923f147bb8457141d48b60be813c869348b49178f67238a3b3c7e28f770692112c507cf5309a240321a4d1c51d9e0d2401a860f04560f649178fc500163c4c9198e7900ba045c04c828b07563f5c5078f3308062b72507ce4b06920f649178f67238a3b3c7bb8323037e3a9c0f98ec50a6607942888a0ea467363c6c991c51d9e48cc7738349006a183c11583d9245e3f140058f13052604947df8abca367017c8d95233806a018491452318c1e08a21a4d1c51d9e00d47bb82290c1e18641a48f82a45f471476780351f8a3ddc048922f024a120c7c19231045218641a452319ea6471476780351eee48c4115861909fa3e4a918cf53238a3b3c7bb800b07b20a2c1d5923120560c8c7c985031d4d48c67898f33082206d420189bea45f11f4916cf83238a3b3c7bb87531f261d648158f32a44b402c90fc8ad0c9d48668b88f32a38b084c7e2800b1e26049472582892287096c50d5127813e096c0138051025e))) (q (q (ReplayFast.packedGroup 6 0x124027847aa14b147476284a703de392c0058e13115e1f9c925800b1c2607bc72584a7115e1f9c923464b8bfa188435d922524790d7e0058e131f1e013425381ef1c9648e473c80ed1f060a8c76785fd02420074310864f0d6a3e5c92b87e10fbe402c7d7902304360964852432b81da3e0c28e8ec5094e07bc7258f8f0016384c18e87df208e44347b387590c8e206c7bb431d803a01248bf42a38a3a3b147c780ed1f06364c6c792630fca212490386b50d763c4c9028f5324d63b9c035835f007e3a9c2818f930c320c74113871504ee17bc37a82a304890c7601f8ea70016384c6c98d8f0612087c192832b063a3ccc15181ad04820bc419d910686bf483c7c98619241e3e4c0768f831f1e481c35d8f1324d63b9c28e8ec500d6364c6c7822b06560c74151824104520d7c325526b9f1e498c25381ef1c96002c709804d2472480473c520f81da3e0c9028f53241e3ddc28e8ec50a061d547538f33039249a6099832302cd48169078f770c364812933c4730859481e9078f7724c61f9c4579206a4cb44347b352638a3a3b1425381ef1c96002c709925724970134087804f1dce00049258f66a4c3148423090a8a497191c0058e131036492a92bc4a70016384c0f78e4b248f0074919c10f00f948a60218418a41f48a49078f52a45313fc27e8ea71f26486601f832d2389483e0768f830c36010c3ac87531e6610647c95207894e3e3c0768f830c42193c8db85f51ea6481623985e2a4031f7c82384a71f1e03b47c18621098221c621a8f668a3b002c709804b094e3e3c0768f830c4214747b3886b094e002c70981ef1c96012c00e8870a2af22c403e451d8016384c0f78e4b021e002c709804b094e07bc725801d00fa1f7c3f984c1233a39e2253c0ed1f06147476291571d9e17f425351578016384c22480ed1f06116c7a990bb8c36178e021842c8a3b07bc72580ed1f06002c70984551ece11747bb92011f1e206c32384c11dce39e4026829d013e42ec92e44a783de392c0058e132402007402591570016384c0768f8308b63d4c22e8f7708aa3d9c22481ef1c9600746c98d8f0fc21f7c8058faf043614742f184a722cf12dc1c644a7894e109c3e486171d4e0c547c9451d81da3e0c7c7806f00d214722f1c00b1c2603b47c184551ece11247c790a909821476773925d1cf10e3628e85190b3507be0768f830016384c0f7844908b63d4c156c03d240d07be0058e1322ce3d9c902804b009a3b14773917122ce3d9c0058e13240a01347738647009239e40258ec5008e0e340768f830bc63b3c2fe92291f1e18846c98d8f1e66483c78986bb1fde091432783f906b20ab445688af077a402c3f390232076000412c8ea7020200e40f7520f8016384c90280491cf202840268ee7008e04649065205871a03b47c185e31d9e17f491491671ece3e3c310800b1c2601fc3f087e71fe2402c45790230436193c12c86b50d763c4c7cb812723ae3ccc18786e30eb23a9c7c98f770072495c23385dd1ea613c48f8c48f084542967c780ed1f0618848dc823505220dd417a840f1e650e360768f830bc63b3c2fe92291f1e18840c991f1214a1f843f3900b115e086c32783090d760df47898f97071a3cca8f8d1671ece002c709804b009a3b1477381b124314296914800b1c2601f48b392468bc748a48b38f670016384c01d90a51d4e481473c80490bc601fc8bc807d032e3ddc0858ec51e26206c13c92328bc7481473c8f8f01da3e0c31087df0fce483c45d88af1e261aec32785e323e142968528e79240b459c90250a5807648a485292611e2542960058e1300923e3c0768f830c421aec14b810b00fa1f8c3f3883b115e0b6c8db864f04b23d4c2fc90a5065a3e4a930c00b1c260124914920f24bf042403e520f8016384c024803b01da3e0c7c787df1f5e483c773925d853a46e2914d1671ece002c709802100463b3c7a9861b242d487613983bca42f117c8a251679f1e03b47c186210016384c8b3810120c2006c90b51678016384c0278f8f01da3e0c3109229003600f401d80391ea63b3c75385fb0fee002c709804f243a1f9c8b3521d81da3e0c7c78f970d763c4c35a85fb103248ec811921d1e6548a60058e131f1e03b47c18621245239e490b810920c1483e0768f831b26363c13c822901d218649078f32a4533e3c0058e13009e03b47c18621245210d292bc4731f6548a6050800b1c26013c43a87e9242e01fc0ce81a71d8a3a9c7d4c0651f51485e0058e130042008c76781c19ea6186c255842e81db002c70981c11e260454076446f8c1a11d48a240ed81da07047898f8f0016384c6c98d8f242e3d9c0279257089211bc229844f1c963ddc7a9925d0fc21f7c8058faf141e3b9c31d806724523b3c91e8605217e3e4a92ed0ef1d4e002c7098e4b003a453292bcf8f242e3d9c0e08f1324ae47ec7735257a4ae3d4c7c792171ece18ac0058e1301da364c6c78067245241ec7675229808648a292dc0411f65495e7c792171ece18ac0058e132447008c8305217898203b2867c48f204d42f6231842c941f18b486740ed83823c4c7c7800b1c2639e414b810b01da3ccc5078faf0fe6495c77390f1242d283e0768f3324b6002c70981c11e26042c0248f8f0fbe1fac03e80792446392c04f8a0f1d4e44e40cb8f671d8a18ac87890bd1dcd) (ReplayFast.packedGroup 6 0x24799801f1cf2012407686971b1a36443f087df0fce1fb48058faf115e40ec8dc9187046a3b3c148829905363b1419e82f504b209e4725809f020602e40f5884d0fb2364c7b384550d7e193a6c9c0ed0c7e206c90949bf90e23c4c75381ef0016384c0048f33003e39e46c987df1f5e0bdc14889be9b27002c70980490212493a4dfc02d1dce002c7098e79009203b4424823290e33a9c0058e1300123ccc0d6802d1dce007c73c804901da042c03c87df1f5e43b4424c63306bd07be07686d30d963c4c0f78f82901f0a4417b400980123a9a3f2c3591cf100260058e131cf204240048f83005a3b9c313800b1c26481485290808e2717d42fe85f91d9e48a47c941ef805a3b9c0058e13003e39e402480ed021645bc41287e700f201f40cb81af08aa3b147bb8f670c7e206a004c00b1c26007c0168ee71cf201240768635001244e47b3863303de3c4c08590ed104a1f9c03e844f1ea6195e36590aa83df002c7098009035e3ddc07686cd241100260058e13003e39e4024800900f201fc08590b91e2500263ef8faf005a3b9c0058e1300123b3c00f8e79009207bc789810b21da03a43198f931ece182c92191d9242107be07686cd24a203b436687df208e00b477381ef06ff3dec7b341ef83de3ddc236865883df07bc3069226801303b4307800923be3c4a1acc00b0212384a004c60f01da18d40058e13003e00b47738e790092042c00491391ece18cc46c8657104a11243f3807c801339e40168ee70526002c709810b0c1e007c02480790fc21f7c7d787f321da18cc7b391d91eee00240058e13003e39e402487c7013e392c01d822b064a14047c940e98c0a0c5403c88130435039e01f9258805b039c7c1802d1e6643c4762800b1c2606741ac89a2805b0d640738f83005a002c7098e7901d23c4c08580ed0c8201243f28ecf0042493c3f1880f0e263b140d1837f06120c3c753884902c91c4e0058e13036201ac0738f830016384c0748f130fca3b3c0108e790092042c92787e120161b8c7c9860b06b200b4076864106fe0c241878ea7026619443898e4b247a181c23a8f528e271c4c01c8f530c0e467a3f2c0e71f0600b415980ec86b3039c7c1802d06b23d4c30681ee86b3064c0738f83005a002c7098e7901d23c4c085804901da008c3f28f930c060d6479982b31d9e01e43f0900b04360c5475381c909fa3dda1acc00b1c26008c076924f0fc2402c37183588fcb039c7c1802d0fc921260f1840304211f968f080ec8f03112432846f58dea0c1a389c039003210bc062816886ff002c70980210216012403c87e120161b8c7c9860b0fbe411c10d85e10c0e3d4c157c6510016384c02482ae86b33b3c159c60f209d0abe231844910e10a06827860b1f25039e0058e131cf203a4789810b01da19046c98d8f240a0a040c980010fbe1f944248713048a091c14882b3055e0cec0738ec50ffa0d6479983bd08060dfc18487071f2e1e047c94329865248ec7674713a40a002c70980e91e2639e40858281032600043ef9047009201bc8be8f668653186c30c90d11ea50a060058e1301d203b43208d931b1e0ca475387131d9e472c03587fd048a091c79982b3055e0d640d683bd0016384c73c8f130216240c095840300760a044df83d104491c4e902800b1c2639e402480e91e26042c1948ea7003e01f43f0900b01da190481d8f330ffa472a194d2050016384c0748f131cf2042c07686410092364c6c791cb00d604cc122824705660abc1ac83bd06523b3c01085fd240201f43f0900b233e086c7a9830920310ca601f8329044a0f7c38952058016384c22a9081a1023d9a900c00b1c2600e40208e4b1ea63e3c22d88190fce0c728e5cec50016384c0ce89a2a2ff00f4214510788c210b2870c10b20c1429600f9060a10312fc0764f8f8bfa48f2355c61b008610ba332c3f31fad00b673c80e91e2603b40168f830d923e5a12bc25b126d00b60058e13021603b4320802d2396002c709804900de01ac7b38ec508aa18940d19080805b002c70986b5021603b432080491b26363c799825704863fbc12382b3055e3d9c00a800d069e3b3c01683bd06360c1c2f5822a84af3ccc0058e130d6a042c07686ab04ad147641d82da805b002c7098049069e3b3c016851d1c950d3e31284550cc9095e1a5834f01da19040058e1300920914009800d00de3d9c22a862504ae3b3c332c0210bd317f48ab42579b26363c12b851d1c9600b490e451d8c4a002c70984552491095e1128229064217a412b83bc894f199412b41efa09e03b2074c0ed0552190473c81ef1f064384366806f04863d9c25380e90fc2402c82780ed0d9a002c70985f50bd2183c30586b31d9e3e4c2e783fb0042086410d83110f3a0964799840f05e1129e0058e130892113c91f865483df03b473c800b1c2607bc074847b88aa0d7e25f8f6681d3002c7098049063a392c0748ecf0042497a074c0ed055219040058e131b26363c13c803b048a08a4074806b0c363ccc7628f5303460cae011807e83df002c7098e79009207ba151c5f10bd21c520f7c00b1c261f7c82380ed05521904122806f1ece11548be40ed8016384c7c780ed1f0607bc72584a70a3a3b141518ecf0c963c4c852835f1dce11ec73c831d06561f7c799904722e2499223dc47b2402495a23dc00b1c26)) (q (ReplayFast.packedGroup 6 0x4a462cf928f8a96174a946c6190c2a1e22945c0cd1fd54a261fa82e9082d4a1e21884c8a50b0b9c7eb52838a961422940c24b0592099a93fc6730b5a1dea93ec3e31fe549ee2d688a4a4eb1c1c1e0927510ae10141cc839704ce0c64420882ca4eb20ac41f9274a4f310141cb8318a4ef14f4381875e8a2f13d429e8516a4eb099c1cd8318a4e71f7446e4e5591061422079c48d01e519fe11c8e548cf319fc33c85f2a427170c90951eb87e647aa840c8c70d7e15d484088c8a4570744018922aa4e31704789526f85da4502936c3df019607cc0a981591c26160c04280192106481c08e80a8a4d713d429e87210a1223c43c8513987c244e28d5c16d2355497e064925ea4cb093c17180f90d620ff415e52638d321e4a92fc0c1003103ce07980a8885b184c21652599f9a1dda92bc7dd1111493e17e87092401492e2d4875f1d8a1dda91fc5b7247d491e2e487a50bbd48fe40481f70072030c0a98018a4030f2490051398b6a44e291dc641048548a635483fd0572019c15e521187be4842405c80b1111489e42f88dca2731ebc89c52138e421e42908c5b71c25481e0659206a41f1a54785520783e60a2c1428159240b18541155201863221048ffc8e90eed47861fb83d30f4e105c8efcfe30b7a09fc7f94f6787a60b847b351cb81963f8a8cfc7070ebd461e2e2855d0bbd46160338018a2fb1a6446351698aba110c0c085329b1b17ac6c651478b8e177a89cc6831fe5441647690d1910e174a85ecf931e2542e6067828aa14b16a4430508f864e1a52463c8c70f2532065dc819d1901420643b849aa0f70f5c7bb505d8de61c527efcfdf0631415e47a8fa310c1413e1fb87ad082d3e762d487030eed3e5e3818fb49f271d7c7c1c7d711ed3dde1738f6787ea105a7a9c5b723913cce39687909e270fbc39187909dcf0f142d380b71d9f053c0f64ec58fae23a2753c85511d93a5630c82269cf33f3c38288e90fae1d8a725c8eb10f6126a709c0cb03f1364e02091949b23079474a4d8d8be21a2a4dfc3f307023e72438c03f0449213652080b713c921262db88b6905316dc0fc480f87e60e1420a4801809a114c319807f20ba10da3f2c60724791e663078713806a08a2366c471211d1aae024810b00f1178e0d6923b10260002258c133037a00e40b344a7807205a40ee81f10b351296319823288f71c5438782ff23090dfe91e811120cd0d7e09a830686b3129c1de42af804204448338f8e81db043c000400981da130c00441eb8c6641ea0e0c6cb0ca906660338198805b17c438a400b86822882004c00b1c26070473c804900123d4c01187e500fa1f7c823802d1dce03b425f837e838303b40058e1300123d4c227835e801300240168ee70016384c73c80491b1a36440e08e4b03d63ddc8778f83055e3b3c01082b306b201f4224832989561f22159c5fd0042189c02487e10fbe402c7d790230436239c8dc823505fa0f1414c829b109620a413342af8382392c25586aa83d7070472581eb08de3e0a0f5c00b1c2639e422e810903d6002c8828e1283d70abc7c181eb0e2647fa157c1c108de392a0f5c7e7115e1f7c7d781c11c960024020802d1dce002c7098e79009203b46c7862708ba46e432782910eb21d4c35a8f331f263e5c30b9169085e17bc2f884b1094a1acc3cc86f28383002402081c11f0607ac7d98f93055e1d4c7bb42af83823e0c004804103d63ecc7c985f90016384c73c8103013e007402480ed085a10a430d848f1d9e0abc3f0847b00f90abe0058e13003a1fb480580bb0dc6086c0f18f3305030c240f7c1c902c907ae0168ee70016384c0e08f830c4e39e42248103003a117c2f141c19cf2002c7098103003a00240168ee721de3ddc0e08f670c66114c83041c18012183402090bc801300b477380ed109239e40058e13009200b47738ea7003e002479981ad0382040403c87df1f5e43b478981eb1f0607bc7a980ed0d9a140c14041ef9d4e00b4773800b1c26007c73c80091e66070402481ad020201e43ef8faf21da3c4c0f58f8301da1b3430680ed0c6a1f7c82382ae83d700b477380091e66002c7098e7900923a9c00f81ad0382040403c87df1f5e43b478987e1201640ec76781eb1ea6002c709801f009206b408080790fc21fb40938e4b03ca027c05c82590bc107ae0168ee70016384c0048f331d4e007c73c8049035a0704080807903d6200476241eb8fbe1ffc82b41c18016384c73c81091d4e07bc0f5800b1c26002479981ad005a3b9c00f8e79009201e43ef81c11c96027c1948ecf0bc23d4c3e1812f1d8a03b440782b31f05203e0058e13003e189c400c45b1b26178e8308f668bc3186c021822886531f84805800b1c26007c076830f2076086c7c186070c6a42ac7a941c18fc2402c0058e13003e0704767830f2076086c7c1860708de3d4a0e0c03b03821f84805833d0bea0ca219ec03b045107ae0f58ea70016384c0048f33035a007c73c804904b20f4c4388f1306b201e43f0900b0bc63b3c13c880083d707ac2f08ea70016384c0048f33035a00b4773801f03de21c4789833d101e41422f1c30f04290cf675381ef03d617d40768449067a40fc7c1433d889217d42fd85fd1ea6178c76741eb9d4e002c70980091e6606b400f8e790092451c0168ee7137e3e0c31388711e263a9c0f7800b1c26) (q (ReplayFast.packedGroup 6 0x124c30586010c6a1b2c328844908d20dfc0278d20831f044412f883d074a0edc14588b9126e063c30591311961063e31a8599074a161c3c48ab319621b24558866d155a12d4271818e917320f41d283b7051616640ef858703c2405c30784b504be2ab489884931a7922d62498ff4914322e443384228dd71bac45048b38a062fc241eca01260a006c41e88b318be09743008219102222ec45a8bb3006e34c245ac291076e0eb432e86b90d3618ac45a8037200a348245ac3b7075a40145d148b3874a0edc1458291116a0eb415e85990b0e107425a88c325f6197435c930116fe237c45990051176443c5d15301806a044c5e552fb976600d465248c38bfe006c12e82191022205445d884511864c6c5f648c38cba1ae434d88df0c564bea45ac01b11861ae445a8b7f006e00d45ec9303179617fc16d8219191f402c41c48b58d72097c16d8839116a402c46f90a118bf317c0218037171d317e5cf80351925230e2cc858717da2ecc12f9312907b0edc1d68a0105720af41489305003620f49818c5f0c0208644088815117620ec46182db0d6a1af435c8d7517da18ec2608d4d009e0dfc229844f1aca227469848c3876e0eb4148811117da401432e86b90d3618ac5ee483d876e0eb450082b9057a0a4498283a5051616640ef858703c2405c25a883d02222fb499090050cba1ae45ee862b009e1a6c21a8873118520f601f81e103be405c148801b191e4c6435c93012642097c16d8839107a22d43f388df00f231040c98197035a31a4682932586a642d2990cbd9089e4bea980c6b903c2077c80b807d0fc620ec16d825f17b22f142ff84ff0a062f845f8930117ca18ec98fc47f217d4c665f68d3125ff097c98d4c8f83c2077c80b804f25f6323c2608d4c991f1ae412f82db107222d446f84c11a41317e00d85990b1e161c2ca93031796329408886b905b620e441e88b50fce237c64980411862280c03c804f098246f2501c1df032606b40cb8c8f18be0d4c0c34a0194024c645019321171e04441d283b705164c1497f86b926064c7a991d16100f94c7e55884dd126d280e9909319074a0edc145930514024bfc35c930303ba07848508815108a20ec46f931d263e2e7c5c1804101fe280c5c3531fa6420e941db828b260a280497f93030d72428440a884510764c7446f931903c24c8c606931f14814c8e0889303260a01041d283b705160784520931f074a0edc14581dd17fe04ac0f28910940713740f28a02a6430e941db828b260a280497f86b926060e941db828b03c22a94558829717864c7e26e80fea6330e941db828b260a280497f930326324c2c5e1829714654c2e0f0930aa633161c2cc9305006e12d41d283b70516280497f86b92606078498c90a1102a211441d88df263a4c2c606531d852e041c16d5319806e4c6c64952ffa6064bfa989c03726254bfe5f6859903ba161c4f592ff18aa0104989c4b5263634c297fc1e517d9280698283a5076e0a2c2cc81df03ba161c0f09017007e12d497f8d3117da3154249825f03ca280297fc5870b3207840ef9017096a4c1401a83a5076e0a2c32e86b926322f645bf85ff26262f3c122861f0c764bfc5f2531984be4c6498dc49315594c6612f86b9173e044498b8cbb048a191c31d8d211a5211545558ab109da24da98bc29515494c5628f8368a6270a54316804d118b23141195303a6264c0c5f4531384b6097c6505311a6220a5c1498ccea62316642c785870b2a3014987c29520214c360f084d101fd4c2e08f80fea61318948305225a44a408a983c05b089a40da982c1df03c20062981c25d17954c060f081df0c42006497fc1e103be405c5ec801b006a00fc5bf8bc508b6193c28188af17e21f9c30c92fd035a4be45eb52fd80fe1aac0278bc325f713045ee52f1841e4bc297cc325044d4bde7f1803925a54bae19692ea8e1b095415e470b8e161c342f9426b8bde179c38a426584d60e4c132518f8b96463c26452f58b822a02979c92925e308144ee40818d8e0202977c3e30f09146e28d859aa5db13d429f85089c9716b4725927ea4fb16f493e52d38b7a4b4a93ac37b24e94b9e1e082c525cd3ff63088ffd0d1943462d090d0a5d7186411652d78b7a4b5a974c5cb0886132215fc6b105770afc1d582baa5570f6c95548a58b42441445252e78496099a972c4d90f714b8e3d492dd8d524b7295ac73725694b860c081d29f071e447c1919f86f6467a96fc7210a2d4b761fe879e911b223496dcfa31f2d4b662db8fb8a5af056c96952d5819a3f8a969c3e303ed4b461f18fe3095e40b2967c0ab027e44ea966c3f70f5a4afa952c5b525494b2e2d188609fb3092c1638fd8a5930fd417952c783a24b160198096a5870f5c3d9880ea5830f5c7f952bf87a20e1c20a52bd80ce090295dc2c9049619c405b8266a57345548548366a56f1a6455e4e559caa23a295ac18306d14ace1fb87a708294ac62e69030a55f21dc440849b0aee4a0a246c48d01514ab61fa82e708214aae0ad81f2a5531854114528587ea4a12953c7b30f0a3fcc016c611005a1a3a952c7b31fe54a8e1c684c8a1a717bc86952a18b5a1de294fc1370dee13ea94ec2c922f94a6e37c835ea5331d7c7c18790a52702ac94952978c2a089a472d27f11ca07b294ac49b0aea174a949c13f03e50c5e17e8375062d) (ReplayFast.packedGroup 6 0x44cc4128873087111c60f08101020603fc604442599fa32d461c8c8b074a0eb41d98cdd065e0d9c187822386862b1a10ec1df075a0ecc0c4819103860d9a10ac041187200dc5cb801b19d206bc10a863b0c7218dc65a8ce519fa143c40042158dae42aa0c7c65502871b5468040ad8c1a11e48604075874a0edc145930500ea33c45e9814319c208540218041187200dc00d822319da322c85088190fce09845cb81dd08e6109410e8ce5009e11540c7807d13fe050405687cc843b206c10e442599da322c85088111f5e09845cb858f075a187c212845519ca12fc3238643196a33f43d0804d046a1c8c55a44259916098455542238086322c6788bd3214220643f388111f5e010461c8037172e006c111842519ca18ec31b804f196a33f489988c101060cec6318cdd038642d2212c60d191633c485088190fce20443008c390446339432b8cf10b32163c2c385951f3633d42f9865d0c561baa111d0b7043b13046318c09020620f210ac041187200dc5cb80431916006c67481af042a114c67284c11812012408190a1102601e210ac037172e010461c8ce9035e010c645818f8a0242820a1c07517a633c498283a5076e0a2c2ff849302860984645803f1872063c27f8ce8831f00fc61c818f044e18642818cf8831f00d45cb8223031e116c2278ced23b233920c7c03f187200d45cb801b0846219443487ef0fd2063c087807b000a46620c7c03f187200d40d38b968287161c2cc841d096a01d45e98cf1074a0edc145931a80eb4c141d283b7051616642c3818f17d2085425a8d2d00ea2ebc01a8033260631442128143090220e20a1cd49006600d40a18c1d03ba047c10e895713fe02cc586421d98a232841d283b3089611346b08d710672344c197830f154d050e6a480351942181c0198c510036077404f810700aa079448880b901161fac3f889a10f8620640a1821c884b12fc0c7930500ea2ebc01a8ca1074a0edc14582151a5a2fa43f288150fde006c9818d85084a130460e841f0d9511860899126884b192c6b88471144901d60c783a5076e0a2c98282151a5a2fa400d811100ea328401f84251ae22274230845b261122760c783a5076e0a2c98282151a5a006c5f48075194200fc2128d7108b631440888c1d063a13fc3ef87e71ac23ebc457916f199645b46c2889d097e41846a4489d8c4618946c78d490a3e119c854442598a234b40888425089e11646a48d610c7212fc260881b1b0a307463b809f052e012486e883c884b34b403a8ca10c1e314421287df208e22746a48f7b199618ec32986e11b2922763078639239e3144696883989fe3582212c111107220f403e8d6118ee013c85b8d4880eb04443f288190fce01d46a4804f089e01f203ac4250fca20643f388110fe601d418e84638982307203ac11100ea12fc2608d85183a027c14b80ea884b1f9440c87e701da1aac2278462842b2fa400d8043006e01049818ca1175e31440888425042a20e46b0883d18ee22746b8902310223ebc45980ed00f211540268d4924c2332a459c1df032606b485a81891a260cec29083531a9244cc665489d803620f463b90b71a92013c8a6483d8096065c03c4839835e03b4355845308c73074230c4c11a9108565f487e12016086410a8f8f0bea18141848d711b12118c6b0846124863522231c3a5084e09ac34a889d0dc240b2230c4531555109601b8baf0222010c650804118a2006c21284610fc21f7c8059047043208547c78605061235c46c4846308f235246b090e30e2a1bc46c744618892000403e81af009e35842308d488d97027c08380bc831f063c1d283b705164c1441e86cb04be16642c38839083a124c25a8a3a90730e941db828b260a20f40c788390d96097c0ee8b9f00822e1c08981e51222130c09548398d96097c0ee8037006620e462088b183ca27aa41cc5870b3200dc25a92fe8d97006c5bf8037006a00cc5ec9303179620e45f288b10c6a120c365925491632f144598bd8907317fc35e9023201622b425f8bdd089a1894327418f907a063c41c84bf17b920e60c7883d260a006c2618bc3021622d45f286351072113c2298bd917c21b2c44e48398036042c45a8be5009e01f43f0900b11622f2c30088389163077c0f09017007e2f645e284ff0a062f8498f8bf090734c0c10c8bca831f20f4982801b074a0edc1458111031e20e445888b50986306245ac04f0d7a17dc22a862522ad22c6027811104be006c04f88b1116a34a40218041193a31348508811102a20643e187ef0fce02e40a08078916b044422788b491631af42fb84550c4a22c418e4839803612fc088825f1a8a1af445c87e1103e20e416d82911186010462284c3182245bc3558cbf032e06b4320824918da28061a98d08918716642c384b51a42124c22d8959162213b458648b98bee16640ef858f0b0e16540f08ff1201642848de90171a421b26249845b0845140640c87e701d9063e0c78601247a20643f3883d260a006c25f850106fe0c7402784c31821140636586c90c6a14042278453117242ac69248b98d964822280c587074a1e2412f83b70516354428085990b0e227425a8d2109261c0c58945019aa2350422c8d210082140462246c98c0248f440a87ef0c6a044412f801b0c161b2405e800506fe11240e046c980361b2423a90ce8d93))))) (q (q (q (ReplayFast.packedGroup 6 0x12c0c48c0093ff044400e81e103be405c6a68d2122da22bc3f380ed00fa064c026804b13fe32fc6368c45030e06b450047f79172011421c81990c9604443fb84c3097e304404f8049063a1f7c7d787f311ce03ac65f829121b11fde45c804508720664325811119a5192e0f081df202e01145f08bd90fee192c5f647f783c2077c80b8bd9004617ec02286bb0c4245b465688ab17ba411c884464b80461fda0ccc0451172066435d864b17962fb401087f7897e2f743fb930894232f64460c61311811fde2618c348c97011445c8439003a0444325804518562c3a0cccca9008a22e421c80750fee00740888d1903322844587ccb1193128461d283b7050a07742338c7f14222c3c05b84d116c53466312804f069e01f464c87e7115e193c8db85f519263406239889c8fef2f845e585fd004232b45ee8625009e1fda656c045097e2fb463f86210202193c8b08cac99bb0624634464ba61206662cc858f0b0e16548de82af0c9601340248d4d197e06646084cd99a420d3c6494cb1855e192c0248d65098e3052656d2fd00fa064c0258189178d32a645c80451952045403a86c70d6a01142cc858f0b0e16546568cb119a646f43258d4c99a700749844cb197962f741a7c04f069d32b603a86c7008a077c0f09017195a2f645f68bdd004645b40279322995b07840ef90170d6a32c46988d4d0c4a32b2658c01d03c2077c80b86b50c4232b48308d20995b00748db88af0fce03b403e8193009e27fc0d38c44995301d436386b5008a22e421c81df03c232a45f08d650c42192c64c90170032349401f91b7189222bc3f381a701d932a626e8c7f8982119c0228941186b042c0888bc29857119c51248b991722fe626a8a24917301145bf8113008a22e45fc4c2780b640da611c4d714492fe65d986bb1292135c5754b118e8e2eda586c09f020e44b245cc075177e22e45cf8b7f008a00a425f8ba30c4a2c345dd86250d8a197c2fd84c317061d1c02a8bb7086a18443be886d0d163fc48f84b0d8d8a197c31e879509861acc5c18291013e041c02a912e91732dfc0228075076e077c1d281e1202e0a145c7864b1766197c45c86c5177d22e630984a90d1d10e60228075076e077c1d281e1087222e45bf8b9f0c26405c1428b8f0c962ecc32f8753176e2efc3be86c50d192ab625f8d20918312a404048b9808a01d40ef81e10eb21d4c3a688c1202e2ab445c8bf11a3232a4157864b009a01246cc8cd318460d548fc4aad97ea32b4157864b009e01246ce8d55098e309a45cc1e103be405c87a8bf919620abc325804d1171230669a8d3d21ea34e221cc0750ea61d3421c87f1976e2efc87a8bba8873011403a875908721d343a987e10fce3fc4457916d0a7a2c343f886250c4e23043628dab1172369a460c5fb11811fc63f388af22da2c343ef9047236e2aac35a8aad0fe12c366ce8da121ea3662556c63f0cbe1f9c457916d0fbe3ebc3f08ff10bf62304473804d04660a4426386b318561e546134aab809e10da21cc02309fe13f4555843917ad2aae556811101da01f40c98aab009a0774669911d18692aae5558aad83ba2f145f8832702ca064c0dd807f00962f1a555c1dd022203b403e8193034a013c555900102ca0c9c63f4aab988a45c461749ff83be077401f8162934312fc5d148c3865a05a2460c02309fa108c24787f1118212fc6cc48c18c2222e46ce91631b5522e630886f121ea368466c88698cbe41c23f8cd551ab243d46a841ef83be07740b1418f885a3382022c045031e33b403a874d19fa1d4c4344045831e33b498281ef19d22f4c03a804508921fc45cb845b19c2227625484268fe3077401b803319c230e42268ce503ca3ffc60481050fe2022c48747f183ba06246318195133d06260ef85210311011667487eb031e33b4982874303de006c6748bd300ea2e5c3f89233113a011466e47438bf617f46708043191501163f0900b117233f43a18ce1008a00fc61c850319f21bc41928714808b006c0ee8c8b008a0a0410d47438036010c0208c8b1872086c18483150e8633e245cc7e7115e188c32786b50e8e33e4680877d076e0e9482a86951167087c142489d913a1d3c67e489d8eaa21a667c90f51a011fc60ef804f009a012c6728cb518c614840c8836306a633f43a78cdc83df4c1400d8ce9031e2f4c03a83b7074a17d42f386130c2a1844670828519f21fc40228ced172e116c64581dd10d2206410d86e3061207bc66e486983ba1f9c433842310d201f4027804b19ca206c6314869a336200605989ea8fe333e467080330a0630e23f5c48114491fa630984730a0312a4215418f831e4c12242c04f08f306dc03f4471867644ca0c7c0750c122f4c1db83a5075a006c0c78ce108f22e5c2428ce908b21b5c28087eb0bda18d431d86390c6e1a3c65a82b919ca33f4142804d08e2438c01f887518721fa40d7807a8fd71b5c87f45018dae182428086eb89961952280c3b7075a18d431d863919ea32d415c8ce5009a11c49868c09013e0a7489e41438c12050c3294485884a01d223cc18f00ea11e467484850dae196223ccce1006613fc61c4439836603b2212c6d72411085630486d708fe19420c7c0750c12010c01b8041042a11e40c78c39172e187c31d86390c6e32d46728cfd009a2304631821d0a1a10940e190b50676) (ReplayFast.packedGroup 6 0x3e6c5d74655a07e11bc696865520d6332c1db81df074a0eb41d981e1098212fc31c8c1d1b0a0b0414e8019007600e485f8ca118a2362419b8315156d195681f846f1a5a0edc1d6863b048a42ac8028f8f0dca00e432a8c510c16140c6c450aba07e11bc696906b9fea3522833c44f0869417e0ee81e101b21344070503fa04201d2800c6e524113fd62278a249f3704948e34f8f83be078403780189ef70a1c0704dab8c0e00bc83382189b4f00ec0ee81e104f2048c06c4d9d8c1e47626ccc04d00f9360602081689acb1f446504d59a60609846454cd38bee193a458c1dd19a607744584d418b620f3c3bc4d3d99da11546724d39811a018c606844d1821346622d845d1a491dfe037877e99a72434103892e85b73e3c64782da98630a548918a0e931701144c58b8300ce2e4c5cb808118620a542618bb2986330c45c14cad9746114432587e9174d30c650e80f5123d2f661b289ed86822ae24c5c0e5172e04ac8d249838c962eaa496c52f12590206022808117a6043c0828b9700ba3022040c115022604345bf805d1785011603a8081011a0112458d2f3130514065ec8be5089a2f7212bc4571449041e12b8107089a115c6a042579a4234a42288d24820f095c6a2408d8c2600dc23b8500808b02040ee9305006a00cc0228bcb196230c2022c081260a0e941db8035050a286c0198045011a096c5e2408d874a0edc0409305006a0a14083804503ba22c45ec808d1316023c512844d17ba13048d28bc293172f6404d848109fe2f82046c107010201141db83ad023e02340458bc3144a113422b8bdd17c212fc0c48bed057a2f1c14b8195137522c612d88b0820f02044c58cad1a52041c4f6425788963572083ccad17ca011404084c31832041c12b81dd097e135c6a28a25089635748a58c4d196307944e949ed995a2f94040804513da32c408f811304af32b45f28081008a0edc0ef83a503c2006401a828504ae3272658c3b7075a0af404085990b1e4c2c3bf84c893db35d41db83ad198e0ae414a81df03ba07844f68019006607946264cad810201d42cc83b70b1e0eb430486d70906195431a863b0c720ae498584c899532f9412d8c9c987b30f45ec4c998066074263fc5990b1e161c2ca8bdd04b646f263dcc190526331a62acc890526300a4c5c1df03c200dc00c49579316246405b89569893243c4a180b7126d30f612d8c92986b0edc1d681e101fe131c15c4c2b83be07841bf901716c52c165df877d176d281e30486c3207d272662481b7187924e60d6830f13911f0e03e906b141d0666026915b141d02be2608c18810301140cc8a07175602bc1db8081075a130415e8be5183235d414b811102c304ac49c40af8332281c5d5804517ca044400e808100ea0edc0ef83a503c235140b08613202e12a400c8285008202bc0748d5d08a628046be90f51b0105866ba8d450c562eac088801d1a52113c830414183be077401f832303920582074c473084d02be6268c9d04b6013c088801d074a07741d98d79066e181418a80e9247a2c144fe8141102202bc3e14a07940e02042cc858f185618e42644c2b940e020403a86d70c1230045944b0d979e333c65f8b0d180930062348654940f01d436b9251076e01d436b860901020eb45128a0704920ae25b1c01d00462f62594c5990b1e13224a7c94f12ca2554164898492cb0b14166895c929f253c4b282d312c5281e0f084d701fd22e615e8244849318ec329408180ea1b1c45c808104911bae3758453089e3492375cd2108b235021bfc021003a2f2a040c609010218d4375424980ea22e44608199008a2f945d58d29003a092464e87e50c0e20643f388e706fe0c740278b2891cf113c50342498d8e1854124861511ce0202594cd45098e30624ffc03f25d5239e2658a24917301d40cc8045076e0e9414288b911ce2f943638615049227fa556c4871449281e25f8d449403013c82f90e293ff12fc6a28111003a013c03e87df0fe6130c8ce8c1892270edc1d686b309860ada473c63500ea1b1c1d283b7050a185432948b9833201d41d283b7050a2eac31a861523c909260f081df202e112425f8249207e2eaa124c4490492113c81f8d448493112481f8d28833301d41db81df074a07840cc8249113a405c14288c0913b12fc325845b08aa2ab2325cba3089a2e7a124c1990892011403a82490c96116c22a889d08722f6244ec7f7113a10e4698489d898210e435d8c93181a096c7c78c8f263920ee48984dd140d1fde21c8d208c9709240cc8449008a01d45bf8bb3171e1aec12d8f8f102a20ec98e8b8309822e8c2268b9f0873184c44e4249833201141db81df075a078480b824916fe2ecc5cf86bb089a2e8c2608b83057a041c14b8439158509260f081df202e01141db83ad08b611545ec8d311a42044435d84c1057a303412482970873137449c42499a620edc1d682bd181a0a5c5614199808a10e445c81990c96007408887f704924c244ff42498fee22e402284390332192c0f081df202e32a400c803f02220edc1d684c1200a28043ef87e71f5e1ffc4578b6308ce2ca460f804911ce333c32390a9103614341244b298d7645b459482971819092660f8c5518f6239c0978197199e05dc19d824896c735948b68d24961f01240258c1510363002500c01d01da0c7403e8193182a)) (q (ReplayFast.packedGroup 6 0x1e547f941e9815a01ec05d8d491a5a01d4650802f089207a40f58a011996400c6c741e9815a01cc03d80bb0a72121c0848c1d00ca07a403d8d49009e02b4224901d199618cc4ab41e980ea02b41db83a503ba0a1c02281478996037a03dc0bb1a5a01d4650802f015a11242338d6100f6051c0d9807e828f051c6288075194202b42348d71017634b4303802f08920eec2cc81df03ba163c2ca87e11fe2402c211821b20460c242538be9016a02dc48684d70159051e05684671ac202ec27f8d2c80f701242314075817634b40568147007e314403a8d4908ce20e203ac147006a2ebc05d8d2d015a013c03d8d6108fe35c4312807503cf0a643ef4075815a01ec6b0847f1ae201d40a38035175e013c00d80e9889201f203ac147006a2ebc006803b00ea2fa405d8d2d0202040c0748c1c80f7051c01a8baf009e00fc628803b17d2006c0568449035e079c087807a83cf051c006803b00ea02b401a8431017614e424386e50c1e2ebc3ef904721c644a46c74147815a051c6b8847f1ac2079c2c3860f074a08ac1928d130ea2363c31b86f10ca61c3c3708ff283cf02b40a38d71017634b423f8d6109fa36220a3c0ad028e2ebc2408d6103ce02b40a38baf090235848158130828f02ec69680ad03be07740f48d4908ce358427f8c5109fa051a0f4c62503d2189402780bb1a5a008c056844905361f7c919429b809e02ec6968299a08e419a0f4c0ad03ba07845f481e9183a046c26580da83d32fa405d8d2d015a11240ee81e12446040408580d904f233c205dc0ad08920edc0ef83a503ba078423a845f08e611dc6b88d491ac22ebc31280bb17d212ac81f803d01c2040408d8127183a33c414381b3202e00043ef8faf208e45bc8ba8ccb00d631da05dc0ad08ee2ebc2398d6103d231440d780bb1942186c02181e103be405c00e845f1a92013c23a8d710c4a112403f87df1f5e411c55591750ea6143463b8d8900d6332c899833b083207540c541e98176328402180ad08e6358423a8d7103be07743a981479186362205dc0ad08ee2ebc00e80bb18a201040568477175e007423a8d7108e635840a381e78ea636220a3c0bb18a202b423a8d7108e635840ef81dd02d20c9c098c7591a2502ee0568477175e11d46b885fd08be3524027862508e635842248b7b03ae45e43ef87530eb21d348238d891a26363c55591750a1a0c348048cca815b02ec00681471a5a28940568c1d00d201746a48baf08aa46fc6b840ad815a332c51281471a5a02ec00683b7074a0eb41d980e5026231dc02f806d175e352422a84531ae2358423790ef04fa31446c481e719420a3419b8315200233c415b829326062bea0f3c46f076e0e943e89001051504c60a38d2d0176003409881e7175e008400e8ca117d2186c8d741e78262051c69680bb001a0edc1d281e7024a04a45f4828b004e35920f3c1e703d104c607280ad1996051c69680bb001a0edc1d283ad02622ebc0f381e9024a04a467882b705160a4c3e89303146507a60b680ad1996051c69681dd075a0ecc81f809b17d224340f28c51038a344c1b28341124d079e0a38d2d020240fc0828be88263051c69681310202040c81f8be88263247c48c80ad1996051c69680bb008e2dec0eb83a503ba161c0938be9033a027c03c89d30fc21f7c0f381e503d21f1c8a78c5102620a6c14c925b10961e244718779145d246607280ad19960edc1d68cf1056e24561498a1c815b28940a38d2d017601bc0308d49175e11542298d71015a35820a3ca25028e2ebc22d844f08b235c46a48d611b3a32843039001017600347c78ccb194201a460e8047076e0e94678828702160a4c48a8be9013e48f48a78810922b02ec006905e8fc718c48374147817600342cc83b7074a163c02e806100c6017c60e8d49089a112c6b88d61028e183c91887e30516238647084c88fc704946d391a519e1051e63b8ccb075a0ecc0a38be9024a0ce4689865586ca002a0a3cca103be07740a391f318a1051e08281dd224e07946788129121902ee1d281dd076619546b88f7b17d201d461580bb1a5a4c140748c1d144a116c22b8baf1ac200cc01a90df18a23284689832f03ca0414187891481d3078426080ff1a920a9c312844d1996016c4ab40bb83c2077c00c8f7b17d207840ef90171942009c01b8041175e3144074848f028e35242608c1d013e040c02481a703ca01e405d87ef0fc5051e32a8d711ef62fa40138c2b00ea07743128455009e255c60e809f02060c7448c87e1028e1f1a4abc1e1216903a60f081df202e19546b88037175e0edc7bd83a5051a30ac03a8be903ba03a46a4862508aa013c4ab8103183a42d607f8291054e10d48758cca81d301046288037175e0edc7bd83a503c2077c80b828d194230ac5f486551ae207741d984c1183a040c4ab845d1ac203a430b8d89066e0c5448a8951016e25b2615cf7b00ea2fa432a8d7103be0784080812902422ebc60e8c2b144a027c024845b08ba34b46b09017194217f4982804118a2069c0f280790fc21fb480580bb0436123c18a8d892157185c0744f7b8caa35c41db81df074a07740f090ab024a049c5d78a2508b634b480b803d09563dea855c6551ae240fc696930500622ebc835c45b144940fe01e84ab1dd52ade1db83a503ba078406d80df00760a1a32ad03f0caa) (q (ReplayFast.packedGroup 6 0x12c0c98d21188a325465f8c6d0bf6178c9928d0881d701d480580eb1882336464986b50bfa086c34783150c2234d2075d00b00ea17ec9848c45192a140c10d8d510612052c30880010e2a1a3c3f386f10d6a22bc6aa8623236d02ee03a81dd03c23394027862501d6058403e87e10fce402c4578187095e038401e80390e86338461c864f0a061ad467c90550175061e03a82590506408c645416183ba07840b040eb809e01d40ee81e1020203ac00d802301b612cc67040eb820201d40f581010c4a077401d8c8b030e00f467087430c4a21ba001c0bd00ea000c08080eb19ca013c0f5801b0c4a01d40ee803b191612bc0c3c0df04b20c72075c10100ea0774075804f0c4a061c25781eb01be006c01d8259194a0c7681190490869061e312807503ba1aec0c384af1dd6037c00d803d0076096464985fd2449061e312804f0f8a45b2075c07503ba353425781eb207e037c00d803b1a42096464a916d201e408a001c0bd03be077407586c500064c246a686210d760c748b688af0fce01f400080470096064c636818706a634240d690e518890c7603a81df03c2348401e8019063a011c2f4473184b20382001c07503be078400d8003004600843e1831d225a461439847e985061f4625780e0863b16640ee858f0b0e16540f091bd063a34823e1c1dd03c234c418e8ca48e6307740f08c0d063a300a362c0bd00ea07740f08b7b02c3006c36240eb817a01d40ee81e101d6189c0b08ce5069e4184362c02300423384645831d89660a0c070416181d6189c05e81611a9a0c741a7c01b20c10c760b08b7d009a02ac03a81d703ba078425781eb01c2046c1418c1f194a0084159807c82c3189c02682950d7622fc50740eb817a01d465a8cbf199e1aec1a7830d191102f603a8045010200340238afb017a019c03281610fee0c740758cb5179e32fc630801d0c4a01f43ef87e7208e22bc8ba8be90fd2330a075c045017a019c0b0807515f61fdc18e8065008e020431386c516c6007400f8bd317ba2f1c0758bed178a309c83685f917ae45ac5f846c58c4e0114023808100fa1f7c7d791b90d8a0a548308ce48d8b189c04090611a990c760228047010233b45f28cc71aea00743e14161898602f2075cbe5178e2f3c5fa845511a502f657d8045008e020403a81610d8a35146728c1117ba027c00e87d1063a1f843ef87ed1f5e1fcc8b78cbf01d60a4414b80bd1a991bf637e82af02d51bf62c783ad0766165437e877d0f3902f603a8615008a197c8388641001a02041d98595045608a412182590d8e02f4869848f0e621a2c38586fc8fa3112422d8b0d1a411b16022804701021b1422a8625179601ac924862508aa2f0c43587d0979711540228047179600745e98bc3222e2f3a5e5c62508aa02048304b29891e28462fd84228d8b01d460c8be5008a00345948081008e007403e87df0fe64672157c65f0f2a1b14359416195f60114023808100ea0edc1d6907306fe1fdc03e87e1201631dc0b08291057a0abc6768c9d22862f92157c081008a011c1bf807d0fbe1fcc83982af1806468c5e542af81020114023807d0fbe1fcc1578c0923462f4a157c62500ea0abc9118a1098ef35146728c7f204632523fbc045001a2ca42248d4508b61fda594c45508a6113c6ae87e91a51058657d8161165130f6601910d19492dee69e8ce519da33d4310906082c32bec1bf808102c234f4672930919d9058603980750d8e02040b09073010201cc09589370592252257dc04500de2bec1d68069076e0adc023800d00ea12fc22f8b7b198e322465a8bcf187a32ea22fc45f08592dee022804716f633d46ba8ca517da34c461ec45b055d2dee1bf9073008a011c0408c2b104a1f9c03e8b7b053a2a946288c3d08b632a2628cced08b63382615c62d141e08cc60ec29d18112fa66638ccf22da32ea5bdcc1908b630323e8c001063a1f4257dcafb19da2f4c0228069181201bc65a804700ea2dec5d7d239097e33d25bdc44908b63384586c4a920192bee022806900de2bec25f931095f70eb40228069076e01bc15b808100e605824abcb0d19690c3601d830c9233182487d48c38efa229e20787b8909b1b648ee407b807e01ea41cc77d177d0cde0338121066d07be02081ee8fa306745e344a7909a2a32234c4c10581118e6a2844f1a5110660c181d0866f0784906430d8c2a0a0c114429b8c6e419214cc1dd25e222c20f5c4af1dd5047608b811d008907a62288a2483cf479c26441318c124762074c1dd11fa240205dc3a50b0e1a4434786110f0902b62258a2480f709ec9544075815a01d45d784831ae212046b080bb1a5a077c0ee84ff18a200cc0b181c5026101d605d8d2d00ea328401780ad089201ec6a481e7020203a423f93091ae103a605d8d2d015a03a43ef904703ce13b403d8d4900e6358424384fd21c636248958d8e81d3079c080807b1a92013c05d8d2d00ea328401780e90159079e03d8d49009e02ec6968075194200bc056844903ba07a46b081e700fe01f445385dd1b29079e05681e91ac211fc6b8807b1a92189402780bb03ce34b20f4c07b1a92013c05d8d2d00ea328401780ad0892163c2ca853903d231dc29781a500fe02b4039807b017614e42438d491a5a11241d285870fbe411c27e90e322ea36246c7862b0c161bc489f8d850e1e) (ReplayFast.packedGroup 6 0x443469842b5835e01d400086090cbe1b0c15a84af0d150ad607581af00ea308c0ee81e101b61a2406c41af80ea00048f3804f010201f43ef8faf028a01d40008609035e0ad431d90610c56194c36a8da0835f02040228067035d0ad62188957262212920d7d0f920c218ac667417788463f9c10c414580ea03ac0a28ce502ee013c000860903ba078436b818f19c206bc23f82b5095e07ac070810104b20a0c36242b599d2008c6728081140244a467e41af80ea03ac0a28ce502ee28920c7c475085905de224844f031d05160758075028a05dc674845908be33820bbc00102c304c403a4145828a01a460480eb1f1e32d4026800100ea05dc674846d140e33d491c8c2b17a620940b087e7063a01f20bbc14500d230240758f8f196a01340bb8baf17a505de0a2806d18c606940758f8f00d232d402680010c7201d40b0911500fe33843ef8faf09fa30ac67c8cf50d8610f492a414581d64c120a1c48f0e6103ae0008075001a011401e817719c203ac227845919ca04c467440eb82ee03ac05e8ce481d70034022817700ea00040278143196a051431a80eb032f0a440c44145996a33d40a28fe11811050e31d814282ef003400083b7075a05dc31d81971172003402280bd00ea00040bb81af023618ec1d283ad144a045426988b11232105a0ebc207133d06be31d800d008a00f410a86ea832f01d48f3800082ef05dc05e80750002065c0068045007a32ec65f844f0036333c0a2862b21c230120bbc0bd001a011401e800100ea08bc02681770dd6065c0a29311035e1f7c7d78a0f046618cc6a641af801a011401c801b00fa01fc08585e9035e30520cbc6d7001a011432f863512261ac40754177845e02f403a81770001062631991a882ef00342cc858f042a18d42648145876e0eb415c804503c2046c07f40eb8c120e942c3865f0d8617cc35986fd0d16035434640bd800202be31c80af00e902ee31c80af8c121b5c600400180e601d41db81dd075a02f4000844922263144057845508b634642578d210176003400d8039007622746208c931a62130415e85fd0d763034024810b052e20ec075807903321f843ef8cbb20161ffc32390a91ff2086c40d850d067605140bb8c6881d7064c0cb8cdc817701d40ee81e11f1e07ac0708cbb023609641418627181a324c46c80211f62408a057c001017a01d4224911318a20edc1d68d29089e35140578f8f03d6046c15b8c7b143902be22c8d5d089e35140118449076e0eb40068039015e239c6268d750982306415e8049017601e40cc87df198e1ffc32390a91ff2206c286833b223631ca05dc193032e06246394001800233b40eb8cc70176351407581150c660d3a075c00103ae331c02680bd00ea03ac1868c9c856700ec00c40bb817a075c0008cc719da013405d8d29004602bc03e87df1f5e283c25f8d7483af000405e8ced017634a40eb8f8f007200ec6268c9d0c0e02bc2f182b31a1e012c6399325038613fc6ae40af821602ba159c001017a33b405d8d2903ae3e3c01d8c9d0c0e00e4626802300ea077403e8dab0fc209647f8900b0846140c10d848f1af20c2406f86110e2a17c426e868e83af01d40ee81e11a8a075c64e828300761f420ebc04f017634a40758039189a0454303804f004601d403e85e30fc21f7c687900b208e140c27f821b1af2357418486110e2a1bc46be90c918e6070c99240eb817634a4303802300ea07740f0831d00fa36ac3f082591fe247c407040bb80ea000e309803d030d000605e8075000600040118021096602ea000c003097e02f4001800101d63e3c01e80390076338469886bb056a042c2608c0c81d702f4001800103ae01d42598cbb01d601346708c0d02160acc03e44b38c26485a159cce12622188a0ebc075095e02ac0eb81dd03c20034023806f00d2038477582830202117c649807d16f232ec1598c0c8003000c05e807503ba078420e8001096600340238069095e12fc0f580e102020964141807d1b56322c62a86228967000c25f80010bf6107400180bd076e0eb415c84b3196a33d49828039187213fc67484670982307455e46c59b56322a259c0eb262212cc0248623021601f2311c7df0fce3ebc45791b917d112ce60284b3009a40da075c11b1869000600180bd1f1e00e40008623021603ac2608bfe8c4713040848c0881d712fc7c7803b0c8e01bc2fd810b0c4622b4457900b0fce13fc075807f09822c3a2f4cc3902162ffa000c0031f1e02f401c803b0bf6000425f83b7075a17a415e877e8c4717a4259916d181117a621880e5096645b47ff44b38b32163c2c3859509824042000c00d115a22bc80587e700fa0004025819301d630bc9928189139103ae0758a02856b324c62085fd1a62188432788ad115e402c3f3903b000220f46828193264a31a2075c14b043502ee1868c92800702f403a80030cbe02ec075801b0046008403a81dd03c212bc070828323aa324a075c07501d60ad418ec10103d50ad6075930900ea07740f084af03d6046c0708c1104b20a0c0248c9500fa204c8114187896610ba075c0750cbe061c25780ea830f00ec00685990b1e161c2ca82590192061c8059023237a04549844187830e1f848b2418783c2013c0268049197e304415a80fe81d700ec01c803d03ba037c08080eb0fc201f4000804f009a)))) (q (q (ReplayFast.packedGroup 6 0x9c00f80eb13062eac5cf8457174e206c5c584c11706021c5d983b7075a0ecc006806f08362e4c1608b9b06ca0a741a0864d164504c63a78bbf11862e6a075c027089210e403a40bd888e1d1c05e4027810e2ecc0008075031203ac13f827b015e2dfc5c78811102e402c82387fb177e009c5db81310efa14d2013c01f17562efc01380010ea61d1c3aa8ba717762e6c879818702ee2e2c5c38193062a04bc8cb40eb810e2ecc0c4801f175601d40c78ff101761a440cb81eb176e17e45128473173e03ac5c781e7045107ae41c807483cf00fc08e40bb895202ea0c7c18f032f007c5d58075174e1d4c3a687f0831f21b40c78b9b177e00042078a2508ce2e8c8868b8302420be20c7c01f175601d43aa8bb720aa2efa0c3c86d030e00020c4c01f1756000403a85f50c2618543088b9f171e2edc2818b8701d621b43aa875317362e9c0c3c1c9177e05de0ee840f0bba421c51288b108ce04845d1910d170503ae0178503170e077480584fd0dc6086c5d382811735021e00f8bab00ea197c0438bbb177e03ac5888131800201d4308877d0d1a1a2c12c827b091e12a45c78131173d050e290821c823b140c5c340eb80ea007c5d584bf1746192c228861301c334045d34087897e021a05dcb9f091e12bc508802916fd02be00f8bab000201d412c827f04f62dfc5c780272045021e5d18bbf010e11240008075055e0a4415482b51725021e00f8bab000201d404382af05220aa425f8b931746189c02d82330312207c3258cad089a402c460801b18be0964811408780ea197c00f8bab144a12fc3258613074a161c0b584a90d15007e00080750c121b6404386350f0201d405d80870c6a02bc5d1801f1726016c0a181888177021c0578ba3003e2e4c31a80750cbe016c00086d90b1e0eb448c90b30f3a11240cb86b2810f007c5c980af174601d400086d90b32163c2648121010e2eec928805b03c2234c0c48b8b0522019407f40878002213403a401f815e01d400085990b1e0cdc0f3400181d6000404383b7075a02ec15e89a10002021c08e8bab01c2007c5d3898b08621144982803d1559047603a80eb076e0eb405d82bd0d8e197c0008087131612bc00f8ba70c1211bc3458b9f09fa2c1205dc0bb0002021c075801f174e262c03a8177030e2e8c7c784b30239061e2cc858f250d05de05d80e121b102ee000808701d62e0c00f8ba7172e01d45c9805301762e8c0bb8bab08a2445a0bbc001010e01d400f8ba701d62e0c5c9805301762e8c5cb898b08de2e7c225911681772e4c4c58b97096612fc5cf8bb302c202ec5d541618bf6115c81b40e18002021c4c58075095e007c5d38b9703ba0784006804701c209641418b8f02c211248898b9f0896115c0a28ba3175620447c78faf1726283c0c38bb282c3021c000898b00ea003461181ea82870a441578bbe81d703ac00f8001010e2e9c4c5807503d640fc08ec039173e13fc5c340eb8002021c08d898a810f050c043805d0239021e00f8075010e11240b0806302ee1074075810682ef01d400f8177011a34920bbc3ad076e01d40a1816100c20adc042805f011a33846068cbb18d20a4c0d089ba82c30c740b0408782860c7403a8161010e28920b0c18f0089050e18e80750286247a075ca0700c603aa098c60702ed007e098801f00c60c74022818f00e904c600f8001026205845d54131800204c44c5807502362e0c5cb801f076e0eb425f8bb3057a1aec14b8bbf0db6294a098c001131601d45cb801f03ba04c45d584af03d6037c00d803b04b212fc2608b8f20462ecc5c188150d760a5c086851c817b147c5dd401f800201d400f832d017a262c889864b144902f618e832d003e02f403a808d031e050c022837f069e3394670844d0fd50d3e030834f197e2f74313923486ff017469c8a24869f01843128a25089a140491a8cba865b02f4000807519da2eac6a2831d031e050c0228be500c201746638c190c6648d200fc481003d0c76006803100890ad602d818882ef00bc0bb41af80b63f8200fc01f0002262c2248473173e135c03a84af03ba07ac06f8039007609645c38b8f028a20642818867176e18445df877d035d007e24086b5089202f4000807503ba262c5d18bab0c4a13b481f84af003e2e7c06f803b236e09645c788ad2016051205ec47f017906be017924d091e43da05ec0bd0cb1063e09281ea828b00bc303821881d716642c7805d099102f636b8074803f07740f080d90d0a036a000c07501d6007c05e8001028a063c375414580ea10940004143820207ac040401f80ea000430486d7003e18e4600401f80ea000407582b5031e007c0a28d2102860114040804700fa1f7c7d781af00ce32fc50784c31a9906be00f8075000203ac0c78d2102860ad40408045008e01f43ef8faf0dae18248f38d4d1856092465f414380ea07740f084af03d6046c070810118220a0c0248c95004201f43f08ff103ba07846d581432499061e31c86090d8610f4328401f81d600040ef81dd035e007400f818716c60dfc5e290ef01ce2f845eb8169065a1d5c5f8418780ea000407581af0042008c304831d030e324a18ec30d00e90ad6010802303ba07840c78b630fd2324a0d7c04f01d6000403a81dd03c206bc15a818f095e07ac08d80e102020964141807d0fbe411c61e8dab181a) (ReplayFast.packedGroup 6 0x322630b871498ff18543454c7b8e4e14f43af46fb8df613e41834c1587c21a2460a8fd098ef1a0c60a878282f3005c00880da82eb1edc7b3400782f2001c0ba4c7387921bd2403c14f100d31b601880da98d3179c3594c6386060da2630c6270469317e39b915e91cf0fec4734c55829e1c1c18c4c518c7217ca626c4f50a0d311629e919e98831bc4135873c987b016c8dd84a487370e6c185826298730c0c1de4c35850e00ec617c60f045530ae7ed9212983f010c7e94c1d8c161c42403c8070631024e0088015012530662d89200982b0a2c1438c1180764712071c03f01c52d361ee8b9308292d266088b4916993046391872716dd30361fa82e9031d30263918f92980b17f410d4c03899210ec2784c018782099a5ffc82b04cd198633084c897eb00340b14bf18026003406e4be98062470a5f1c3db06792f2e5e58035065d0cf60ad833d25552e0e5c182c097c312bc34847418be217b43a04bdd8c221a325ebc6450e81123612a848c8e1b21bc3864bcb865e2efc1144bc78c2a1a32386c2bb0e1a08e400c4247848e0af25c9cb93069d196e378865b0e1d2f1627c859a978702d433885a7171d0cf65df833d065d2efe197861906652eee26a856a976f21dc44084970aee14123bdc3cd04ce429c3bd489387ee224a5d9c3f70f564afa351c64d0d8111d61e68475214e1a8a5d7c6430e792e8e322873c97371f6c47d48938f56224a5cbc573110214225c9c32725a52e3e16783f10d3242025c5d09d001a42125c3c5bd25a60c9c3c44b839fde13225bec05d00c20ada123c6af048e0ada5bdc7230ebd190632086b296f31ec404e4b6382b607325a4c72116912c46358915f0c8a019a587c2ff06c92c361ec815f01a207ca582c8e31f420a0257dc57f0b061322503c0a7213a0a2a501c0310129280631b873c93ff017490d80969393120c32c49bb87e2484a4d0c3f70829262e03080ee92cb01ac8c74957a31a3fe4120806b0a6524661808133065d244e1e1877691cf1cdc3d046eb87b21bac19748d387061062461c6350be52306326876291271a9c44946818d0240b245fc05d00ca073a45cc181087e14ca458c41f0931094e3b782530779227602e80969127173c3cf486f81fa45da435c1df06023f0210fc21f02ba0cd2426c7030aa6492a41ec213065d20ee84e800d213520e63878332902f055c0af80188fff186438747fb87d229423fbc15500311fce180801880cf0ae403382bc8a4b1dac814859b0c861bdc29287408fd307dc3f481f88fe300ec918406780ce091a3f4c03901b91f460fc81f70072426a3e7c5eb0bce1d023e3c06104811f1610f82888f870c6c1de46a38ce61a8a3c0c6970d7d1d0e41792e68e6300ec3e746fd8cda3e9437ac66d25411bae1d8828c8d4702d4133469f8d3e1a8c2f946dd87b607da36cc3f125391b1610e926c828711340a140eb8c6603aa361c62719a511e60268478890b114c242468588a62802325c59f250518161f89262810f18140434623859625922f4c04f20cd178e1fd92b4815f02bc325459987c2477a29ac04d24b9147602990ec85030fbc140413180c604c214cc5d105311406017924c855f18f415744a580b61292259c3d7256511d61e6927e88e70f7c709446d8b6a491a22fc041220d10f602c90c8886b0f0c7de442d8cba1a6a20dcf350e8e1d3c3a68f2a863f07744494135863e04d208ec61702390dfe1eb92a4869f16f4977433788fa4742196c06f21510c760fc92f701b90a062e18f32844f0f7c91f421d81964aaa0f5c7c11ff5079e5f18be10b35065e166904c831f1ec47f4418987d61a6416688c6830f0f0c7ce41778b7607e20a1c0230c4a154c03f87df208e14f45554135826a1bd20a0c04d237104c62358f9a823b010421740eba2ea435489240e583be078415940e18c2243da05ec77d017717743db40af88aa116c6904087862a086a02ac6131a01007e0008075003e1b745df402786121a5200fc0871746009c2f3801f175601d402a864b08a2038202ac0270002021c5d180550c3e02bc4368434815f009c2f685e7003e2eac03a8ff1201602ec057868e80ab016c02a8b93066e2e0a043c027088a009c3218bbb0c8e007c5d5808702861d345d34087804e18fc1d686431776191c1d98b8b06de021c2608b82810f2e4c1a38bb3076e0eb4072807b853a0b045244027803e2eac2c783ad010e2ecc013844901d62e7c4c1845709822e9c5c1881b171601ec5c7802f017a04740a084470a3e2eec3d081308283014400f8bab0c4201d40ee81e1001a01bc86d8b93170e0a740978233103e402c3e380af013e1f445bf411d804e007c075898317562e7c22b8ba710362e2c2608b83010e2ecc1db83ad07662e6c08e806f17260b041b2829d13d904765cd80eb173e009c00f89831756115c5d38449088e147c3a78bba817b007c5d58bb7017a1d545cd40bd976e03ac5cf80270892007c5d5898308ae2e9c08e81c903be07740b1800d017904765db811d173d01ee013801f175603ac5cf8457174e05dc5db807b0282047203dc17700ea000413d8615074a0ecc03d8333044d05de03a800104f61854013801f01d6260c5d58b9f08ae2e9c40d8b8b0892021c5d98621075a0ecc4ff8b8702ee111c286851f25f22e6c1b490b11fde2e4a098c01f17560004098807482ef)) (q (ReplayFast.packedGroup 6 0x330c49749b383ae26cc53d81ff13c5423668f874f1b59347668e908c96470ee41d782b9076a0d9c69d8cbd1a0e338c69983430d760a54591508da11a343286cd0d9089a114469350d99a86115c69150d59afe1d2c869c7ff1af5433e3ac8d42a1931d3c3a68d0ca1831dbc3b6861b0be542c63b783b9075e1dac8588cb91a0e189c8b691b71a2e1ad431f90050d6542c63b785970eda0eec2c68585216232842f9863f21821d3c69d50c1a2da42d63a78d9ea167361c8b68d2ea163185430c90b10c4e1d5466a50b1a0661d546c550a98c4a189c6604d1d8eb21d3468e508d8e9e35aa840c08d1a2941f60468d62a0f341e46098c07184e308283cd0471f5e45bc668910d198141ce6628ceb22de305a838cd471a56113c5d6506f8bf617e469b501187ae4042647c25d04310b7e10c8c8f05bd0e362ec838c932341bc4cd8673132141be338866f132541b61ea81f2a0cf0c8c38b50638c4e418a832c3d305da105a003c511000d41866968a2a937b12047cd41f18dfe26f40b2870903e21e244e24c11864a304282fc05f006644da82ac51d0d961fbc410481d861e0c4475442d980b60a54507881d05b11fc613c87f091bf18cc83c48a1892600a445088de9bb737642258ddaa06f08144f2502d99f24b1280ec89d0991405e030824497eb00545fa4ab38ce22aca808c7b30f093ed62db81fa8b6316c42e98fed1f69244e1eb87b3082d15f61fb87b68923235c48943958a961c0c2d6876509ea16fc9488895112e22047d185050eee1dcc1ca84910af9403e3ec889aa0130b4c202500387ae1ec43404e5586e6101267ac37b19e92fa63b3824b10a61812246d0a50e12395205ec6db0179050e0278142890b0084242412382462fa2043c02b010d03ee07d848c9fff0edc0008669074a0a2a7f3c5b5254d3f862e1926a9fa70f7c9034fd182da480a7e0c06d25713e0e1f58f829f7b27a410089b89f77268c7d8c20113a53eb62908f349f4b155c4d24f8f8662496c1974f7b879a1dda18dc4dd06353cae53482811501344e4dd8a1c860305541804bbb944249c45184afb8b8216fc54b431b8d9e0c6a41cc5c112690c6e18d88390ba22eea18dcd390ba20c6c1c38f2a86370c6c2e884d51d2a3ee40ad8d1315f50ffe1ff83bc9a43172c29748399b5634840ea815b1d2916262c488389e6b01b422340d98026003406c4eeb8c8e17ca725c53b152937d65f881f89a4334847754deb9e6637ac6fa8dfc9b0b179c2234017802e004406e4163826e058a690c3871b552d8e2de878886371b3c18d4a0787a241f218dc4cf1dd6392c17684d50db61b842608a070a960c6a503c3d9070e3bb40cd8a07171601945b1431b937e17442b5831b1dda348218dc9bf07b21024690824f1e6a0a1c0ee831a9a43365495e8429144a34846c28115123d0c6e1ec831b06461b740f985852439205e40b81f69e6f15545774eeb8ba234e43dd8eeb1a1d3cd61ec80fb049e48bc143803b01b53cce7998f3f089e3d626fac44d1be93cce22a845b1e6d35365118d4d123d1a4e30a8692860313e41804e4b899e392a74ace95123d392e6d58d390dce3ccc1e887b1070e3f5c1d4833d0a96392a799c5d11e571eec775d2d71aa12c3e0c18b0e920740bc4814d199a32248219ad00d084e1f2430b83349dbb16f47f180a106393806305860f066137562e088a49b0b37547008df51bd636146fe4903921e08044814da19b4210a25c3c3dd170d28263918a089d9f15344804e4b9c963a5610289d29c9724d42e0892b1c27248445289329b57247c6d3c20b134536861ed815f007a07ca375c0350dd51c4e30a871286030c049164d9d8b4616844c94d95801e003407f4d8f9446081c4e941d783ae26b410089dc83af08340eb4d89839615aa3fbc0330fee0262684cd09144536162fd93069af3018c01a80969aeb02d405889de9ae324ac05b890c8f8700d444e432186421f0a6b2c76b05fe476a6b0c6170e1d355622385ef09f535469788929040e24326a6c2d1143534c62d185a1151d2aee6988aba9a93168c2d08b568fe71fcc1de4d1383aa0734290856295772aec6898aa89a8b0a5c1498edc9a7b17bc2f3870e9a731eac26e8d2c82ef247c51182cb14390336066817695bf150456f4d3584961dee38186730ef534c66988a3305962482698c2c505a2248a696ca23041e247a690cf031bba115477d4d19a4f624ca689c2c7127d343e2e8908d120208344944d09943a0b1450d48398b221322378c3330de220e2682c2d105962a92680c5570ec120e65df883899fb19cc1e68e4a909b0f344264cf9802a00340b44cf587d63eb49094cf1851600fc9024ced870a0272674c71909e614da60cc705183133960bf823906d50d2e1de834b056d05ae2de816a99c319345124cdd8c321c4259fc7030e0e2cfa1acc01706060d621aec0d102b207ca09cc35d0271336600b801501fd334e2e784bf206104e609c83078df20c1a667c3c70b563b3a665c2410f8e01ac0e64cc785e6105a661ca7b0406278a65fcfbb209932ee0c0805d03a532d696484148f073a5494b87828eeb19bc3ba4319877e0c62656d159046109fe13f82f480e3110c0384ca987861de2652cddd1bbe11446ed4ca18c86414a64ec14b25d9325625b86f28eeb1c143ba4c038b96300a649d2d325ee059a645c3e10779) (q (ReplayFast.packedGroup 6 0x1db40bb40a9875e0ee415b8c13198224546734007804a01742c682970ede165c3b680070152351c0bbc60f044217ca054c02500be0a5c637806119820ebc1da81711a16072c054417186e21952003c025075e017c03083b5000e1144226817706e20d9411b800b074e0ed4638817118d508de1d383b5198a32f40b8c1c702e105de1d383b50152072c0e38d0702e3432c19940a9852e112485d90d8800f009404283af00ba163402f8061008e0a5c22483b90b0a1da43b580a902ee332463a84c905220b0436980071a22437c19183870dba1ee42ef89e2800f18cc0c98341046e208c401800702e2357c0e38c4e899331d466483af0b1a1dbc3b583b50b26132436986b305ee18f41c3836f1afe14dc6888515068629b2264c58d0b2e13220bbc02500ba0a5c22485970b1a183c47040a9804a021402e858d00be018414b8597015205dc110c635099105de1d783b9056e306c6778cc9052604b41c38176825b31d466483af076a2f6468840a9875e0ee4012805d00c20adc042876f0eda17cc307822119de3f5c55d4025889200d404b83b90b2e009404ccf9b023e02a2012c0350892026404b82970ede0ee42cb876d074e16341d78585076a164c00c812d21ea04a47cd811f22621fdc09e81bf02f62f2c5df8247051617cc665808d21b200946a18d5f19d6079c6938c17198a18d46a28029013e30f2012c0251a4613fc623402588962f6c6078cbd19c6310c012809f052630f214bc44921b62afc6bc812908920a5c86d8abf198600d403180991af20ee42cb83af076a164c09884bf023e0af4054877f003244c43fb8301027a43140df84d109ba4034591513187720e9c112822b0c2a0a2a87ad0c7229604f2661c603198634aa86dd0f50c060a5c86d8d2aa23b16343b4911d1b0543d614b844908ba42ec87a511d8bba1b9c8fe50f58eda1dac6938b85226234ea5c2c74f0e8e341c1928d36958b1d1c6cd46758cba1adc33a4abf852e436c5d044458e8e2ee214bc76f0eda43d42f984450eda1dbc87a85f30c7e16342c2859707763284775829708ae116c22483b9075e1dac88e8b95177a2ed422084c105822e1414e8abf0e422b1288ec76d0ede17cc31f8eeb07720ed42c980351af208a412c8053218e452c09e801924be03ca029c1011ace047c0948c1719d6331435d8053186143d614b845708b61124427c6190c2a17ec260884f008e01b40378063171a2e545d48bb117722e1431384bf176a197414e90f5227a2ef287ac6ed068e17944138236909f18644278035007e2ee42818b88909f179c22384c10c3218541a48ba91772147c3a38bbc8feb041449543498772165c1d38d790262026409480a9051600641808224852f180c22483b9074e0ebc1a48bad1af21fd430a8d73097e047c092812909ba35dc60d8be719de4014145825f0d720a5c58047f58c060d245d6844900c600d4314cd7904560ee42cb83b50b26047c09280a900321fdc09e8c4f218e13fc6af46038c1e1b7a1a4c459083a11246af911d064a35ec30187f5069218a2410c295157118a663a913d1afe3fbc664834707720ebc25f84c11aee0b0487a8c1a869344f41d783b506de130425f8c1b021235dc77586151ae6197489e8d7f0c52306c3bf829118ea0c946bd86ed0692213a3fad13d1afe0c946bd86ed0c0601b440d852122e246d430f84c1199235dc60d804d053a45d419d8237103e208445187f50cba35cc1868be70206468a8bac1c303154476039844907720ebc1da8d1121aa4474036881b0a4235fc8da86471f8213046bb8cc90582306c1a190f5853a2ae286acd110eda0ebc3b483b522d60d9486a876d0ed6190c87a516b9fde4c5419651658d9e356a8b1c04b03460caa887d10f1a361d4c6864eeb8ede1db477551618ede1da45e3868b0506123c5c080291421456e3a88d5ea2b317748abc411213110ce219807ea29f1db43b487fea29b1db43b586450e75450e01f9268a27b1db43b59130a26f1d1c66a4baf8eda1dac5d751318c86147c39d512f9a6e1d4c693512d9aa6448e3a98d42a23f189c0268ce3064a33ec88f88af0fce140c1958c3b032600fc19181670266067463243258eda1da4192511f8ed21dac2fc87530c9e33ac35a80bb1a0539de0328e7699bb1db43b48d570e8e354c192c32519b941d6026911f1a8e12fc2608d77183618b4507810b104a41d43f3917aa23f47ec88f91231aed449e35c8c30a247130c60d511d88924554838511b8eda1dac39d873d0a1a0cec62850ed889243b288bc7211b5931468d888de8dbf1dbc3b68c50823300ec13c8119213509ee36f827a831b04cc0de818ca22b1dbc2cb83bb0b1a161469d8ca11a45443e3ac87551ad144363b687690e1d44263b4876b01764322364c01d0bee1b22883c493084543ee2608c1a84f71dbc3b4827b178d43e625f8bb4a1b7112485d432b88b60caa860c76f0eda1dac86085f30c3243e486d87450a3e1db42c6876b0b261cf429850f98eda1dac6bf8d2b1af61d1428f90f789fa357a87ac51f0e8943be22a845b1a4543b685d9070a1d7357c22a8ba896430d1c28a8b20a1cb34fc2278bc0a1c710443dc50e1a1c22ea46a1844f1a4d43868708ba108a6348a870c44b08b22e92500c76d0ed6280286ecd0d08a2342a86dc7551b492c8614a8b209987186c23249e39aa2) (ReplayFast.packedGroup 6 0x2f4123c7591a35024e4618323012618540968870837b1d4c05e41ad80c2211c1a9811f0252091c3e340bd88e202f40d681bd0eaa34320dec1ad017a11c40de84710bba0e9c1d787690ed61edc84c86e7082106f63aa8d1e835b06b42648d7f1abe34ac23880070eda1dac0de85e70e7614342918c7508661fac5d6443380b234440038023034610ca364c6d3055106f60d684c91afe11c46af8d2b017a1dbc3b6872b037a19142f941bd9a22001c1d783b5199206f45d68481122a18be63a8365238106f602d8023223618f46bb81af183606f43ef9110837b3ebc82388cd2266237c63a833b0a1a06f473b40bd89921db43b480bd21a517a637380ba817b1dac2f485fb0bee41bc6938d2f017a34fa2f4c0070c5e22ac82386ed229e34dc2f487eb177117a631285e8852f165c2c685850b2609ec14b462f8dda18943b687690ffe001c3c64471835a1324003862f064a1b246bd8da50c4a41bc23888ab0f1b193c35a80bb1b5111c61aa8cd500b618943b58faf208e10dc28684710e7d1b2631781ad09921b246bf8d3b0dde2ef40118dad01761b9c36d8cff116a0022377c0070fd51b2631784c9000e1e341aa86c919921bbc4708c4e8ddf140c69546c986aa214465e87f110a20d5465e88c30646072443886c90c2a1bbc3738ccd172a32dc01188b486ab1db43b5864506aa1cf2428c32520de001c42886e70d9e23f4613911b1a66179c28188c318ad23f60038ce30a0630ec470c8c30bce446a428c3250d9223823f8c503186d1e3631780bb0d9218bc19280bb11c11cae4288d2a8d93001c46183230392179c1c583550d911bbe240812d01351b2688d8cda8c5f06b4218876d0b1a1dac2c98d271ad60c946b485031896230c2f3873b21121cf221ec70315d9024e01a8323038a024c0b341ad899210c40d68177087a357c3f88486887b05dc0d684c9064a120421e8445175910f647e81ad02ee2c84274862f0992001c011878d11860c8c0e488710bea1854377872b115a22ac7f89047087a450c63c86c9179209e463288b5822a22d2377c1c90e3210c42c685930dde14dc2b246ef864a35ec0e486ee8f1b23f40d68b21064a13243c68d7b10a3140c627478d809e18bc00385fb23221cae35a80070c9d1bbe2819143189d0a5e6b18731052d06b626481ad2192357a376d14f1ad106b62648b2311fa06b43678d82835b2c8c26488fd1642302c48a8bad177e001c6bb8cef1b061b6c6b985ff129a1e3432e85dd18163444317876909aa1bb455581ad10da2b4439588a28ddb18bc394885110e617a20d6caed15d2168c2e98897110219742ff862f15562b9c436818311461bb44e086ef035a1422605cd110e3210c42c683af076a164c63a853706d22f6628a834515a525363b58aef09da12044a6811517592efe3738d8296472c8447e86b50c5e001c8db88ab208e10f43a78c67122a17a45ce4b2189922e1469546ed8cba1bb445148fd91fa05da411c7470176208a55fc367208923f647e80bb099210c46af848721921fc681587f08c83332438c83af076a34441b3834315ad0aa63b7876b0552190248ac0350902431a47ec4c91b061c643fa8325211923866d48d3f0a063172461c03f24a5208e1928d6890071c64884908c8fef04a404d47f59b061d1c6d440bb8ed21dac05d47f18e8e35a2264c17708fe183c3f8910d0992349c6b485031896039c3a58d0c89931fc43a487f10c1e44343a88d371a36039c26447f182ee11fc3078007221a1fdc3f8876f0eda1fd23fbc4310eda16343b585931a7618dc845911b19791fd631b85f28fe335ac27e8da48dbb1d2400444c989fe3162249cc532432362a14bc49303cd088657792b715d505de0038a2482e30a5455e412d87720e9c0b8400788920a5c003812d0442403487084c902ee43922f0c76f0ed21b5c34544c9800e1124110900d052e04b487084b582ee356a110c449217604b40038297074e0ebc8708221096a132420b81778bba05da264c7690ed6356c37087b8896b04b4003829721c212d42729208896b001c096817721c9070631a81c0846f2e946a78ce71a96013435c8115186108862cb858504f61fc425a41778ed21dac37087b6825b04b4003829721d904b60038297089242ec054d0ef174a11345d0402591fa240c4974007852e11241dc83a7006a00940038c2f044a307c11586150152351c86c812d013605c60928129051504b6030805f18de33041d783b5039605c468540a9800e307c01a8c2f004a017402f8061089202a48988125013608841d783b9056e11342258cef183633246af8293039604b2054c297000e307c01a8c2f04561854112802500ba017c03085970b0a04a413c84b5015211346b98c1b17ce124c3fa40a988920ebc1da8d2b197a31ac86c90df02e2341a003c02500ba018414b844907720e9c003809b024a04a40548177089a08842f0808d051508861d783b9056e32f4607891519c505de14b802500ba018402f80070892026c09281290ede165c3b6858d044205dc63a42218b1a1dbc2cb876d044205dc664422181520ebc1dc82b70ede1db42c683b50b26088460d8c0b0c1e17cc31b863506de14dc6148b21184108863b7876d04420a4c14e8cef19ee183c4614221875e0ee415b8585074e07e44eb822117ce04b40f28323189d08862c6876f0b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x433a08cc119028302e487c4119864a024c5d28d530dde448a076c07d012603b46a781190126353c0398649000e0504243916515d505066a791650176356a08cc023000a024c003876f0ed61ad435e8d5b19ce1b2466090a90232342c3a78d570c7a1acc1489051036e02ec6a1411981260c9405d912c81db01f400380ed064a12fc6cd87690ea6359c233843c8217013483140ed80fa042c25f84670c92001c1d783b51a2e03b440d916b06ca31f456883452181042e03e84bf1ace1d6468b40ed8c8642d203ec0050bee001c32e86b70c4201f4076810b028204646718b9919be008c0de864f115e1f9c8b18c65029233ac3a984ff08f2050c67d41498ed6119c2908aef22aa2b9c451872919fd046603e8141021603b431080050d6e05240de8ff103e204642338176823300142fb8093000e089432788ab115e3ebc3f381191a6e1864775911520fe32f208cc5f7000e008c05e8a11023235a430c82968233001c0118a11091e06dc27f8479065601240a18bf3023230920a1c6192432050a112cd071a1a346c27f9219187d07c603e814103e21d5468384fd1a1907c603e81410eaa17a468f41bd8c421adc2fb8007243d05265ce8755229e2ee20a0c10b01da188400286b70cba17dc0038141115a22ac7f88faf117607c4192822502922e845dc80bd0a062e040de8b88844b44843bf4149864a3fc400285f7000e052429a8cbd19aa02f42818bd1186e06f613c906682930014310865d0292013411a833b000a17dc0de8325175e369438088a283e3001c5cc84c9223e32da0a0c005000e050426486c3196d05061928005000e06f40f88753028244f41aa86c3198907c66d286c306aa33520dec3250c921fd43a686e7104505066b585e91b59042e07680050d6e17dc04980071a46339c5d2810b02823fc445686c319820d5466e4141800e02f45ef827918221c5c6a983230a06311a085c0230c421adc2fb80071a1646dc45688af1fe21f9c05e8a1117be123c08c8c13009206c419540ed812602e4673812901c612046a180ed0eb2342a076c09320561d4c6a940e3806a1a5c2cb858d203902e6003822480fb001433480b900fa00d4031846b1af2047c09683491b0a08a203ec0b90586188400286b70bee001c1dc83af00fa2e8432788ab1f5e038c2388cbc81c70a540a0407d800a001c2fb88a1017245b445588bb00fa038c14882950efe2f42071c621000a1adc216407d800e45b445588bb0172188400286b70cba01f434d8291052a1dfc5ca407d800e001435b916d00461a5c05c88af0fce01f4076810b115622ec310865d01c505262608c0682873bac61b40e385860ee41d7869b0982401414a80e281db252426a894080fb0b0c1dc83af0202046c6cc807d057a0124071c77f180d02e600286970bee19a404980071a4622845ef916d115622bc3f380b9174a008c07680e30202046c03e8049182503b61d38c111aa61d4c2818d43188e0724191914303e2067463740e385860e9c1d78d0b0822100c08a893e8173024c69180050bee001c05c89bd1a86038c27f9219188d038e6a18d2309fa354a05cc05d00c241e2002c093037a348c0028d4a80531d1c6a94005861a2f7c01484931a8e09ec67380051a9e001c8b688ad1fe2284424781430db6356a002c005174a1c4c12c830d17be00a42498d4704f6339c00387690ed61b1c0a1848f142221943f786cb1826047c3e184df0f6e356a002c30d17be00a42498d4704f6339c30a80070eda0444002916d1a9e1b1c0a18869091e330450888631b3100161868bdf0052001c45688af1fe21fb43f386ed01da01f412c8193000a012c05c8c6f03c605240718c46892709ec673830d17be1854003876f0ed2178436b848f178e09644e48ba5092633042659024892704440268d990fc21f7c3f68faf0d96283c60984c31a9d06f6003876f0eda180c0de8d2b1ae60c3430a827b17ce3bac2f98cef0052332430f863f1aee0a542498bad006a018c2358628892704440269214837b12fc0de827b092609ec2f48d968927358c3a9914f1b1510ce23581291af108962358a24837b1a4c21981bd19e617ec7f286ec837b001c3b78769044a361c1868bc70e2606f45f78bb509c2139c0888940844b001c8b688ad115e3fc43f386ed092608a411285e70c32362c28184fd18a6358c191846710363454427916318f1124e00383a70b0a00d401f803b09262ec462981fb17d6119c076814913e51bb600392a9037a006c5944693812634bc30a8b85222910ce003876f0b2e0eec2c68585086617ec859916d0c2a3bac65090b11b3e0c9456245fb800e1dbc2cb83bb0b1a161467b8cf30c4218548db8ca10d6a33fc4018d030e9a208a219c007115a3fc42198cf3061a2f540148a11091e050c36d8d02886722ac7d784331b0e18547758cd122de13046104433915a3fc42fd80070d7610cc575846708d6124c30a814322c2123c01184228927358c27f8753092510ce4558faf086613261dc83af08e340143bf443387720e9c1d782b908661b6c1458ccd02620a540a08bb08867001c66d829502822af42358bc0837b1dbc3b4869282871dbc3b48c7e817b00a48834093a29e10cc05e8539225e02f42198143037a13f427f8bb9012631620dec1bd0865091e3a98246886702f42648d2b229e13f46bd41bd837a) (ReplayFast.packedGroup 6 0x1ee19d8d1f000a32cc0038bc100420ebc3b583b519b60d9c1b291551ab644cc40f882520161f9c37184851b5235bc0758523043644fc2fe8d8280d7347c0028cb3000e2f0401083af0ed60ed403d833b00d608fc66d8365030a01b46ad9133103e402c3718da9227e03ac6028d82847f01ec0038bc10ede1db4037823f1ab617cc13e8d83094b1154512427d9a3e00146598007074e0ed4305860d1c0236a48728311159501ae1d783b506ce01ac1b4407b9a3e16342c9807b00de01ac6ad8c8704fa36b429b8bd884fb1db43b58ba280f701ec6d6827d175e356a13ec07b1b5a336c68f800717821dbc3b5863304fa209425291250522321c0328c2d11b20a746818da30c7a1b4c359427d99b618cc03d8dad1a3e00146598007178200843b6876b0fce12146b7827d1b521b8c4088faf094a449464380650a4630b43a2829d0c7a368a13ec7690ed6196a03dccdb008e347c0028cb3000e2f0401083430106207c80586e31b5201ec0368d5b04fa439a03dcd1f000a32cc0038bc10042336c0238083103e402c3718da9104a1f9c1a18c87038209f403d8d5a84fb09f4872407b99b60ee41d78069185a12fc03d8da2800f347c1dc83af076a1954681800700ba018402f8c2d056e336c6438365052627b2003cd1f000e147400283a70ed20ed42118da906621c0c56744238eda1da4211451d800a32cc3b6876906120c4460e8da88847182c38740079a3e001c075c00519661da418483110d2a36a2003cd8301d6001c8d08d5b0c4a001465985fd0caa340c3b4851d219634fc017844d043620648058867115a108c3279033091e1ad40708d968a3b360c68f87551b5103ae68f8d6f0c6203ac66d851d0caa0ee41d7900501dd14766b78d5b144a104e3b7876d08a2112c6c18d3f0c7608a630685f281d735bc68f8229190e104c6ad88cd01d6207c80589bc88270ebc1da822f06ca2ebc643822f1ade347c2c685931b5a14c42898fd0845335bc68f822922aa18c2114cd1f0caa340c6b78229103e402c11783a7075e104c1dc8d5b0cae14746d182b9052a26f42018b24937b001465984510896360c69f846f011a2ff48508d968caf35bc68f86318ea236b228ec63d223618f4228844b1b06195c69f42298452356c319805b0a3a283c61684c31b4508a68aa8dad0c6208a428e8da3098e30b232ac9c119b6347c1d783b5137a017c32a8c86937b04a468f800519660e9c2c283b51f3626f404b49c18252347c0028cb3074e16141da8123238626f65fe803318ba0cbc0fd830f03ca27ba4c1c03300be06e404a494d8bce1cea48ac63d223523f61d783b50e322afa472c3cf016e239216dc25b05b52386063915c9187000c644878890d3185443440e581ca011245dc9d50402269245ac7211f0521e6441887891571c0c2d48fe0914f093c17182bc914317ec30248658b921e6a431c2cf07e245f23ffc3f30ffd21461c0901a909f1704302484787ea0b847ee482381960a1240dc5fb24e1200e3d390308fff0e048f447f19e1a4a423f7ccb501391fb61f88be88fd721842a091048f8f44140a447c387ea0ba4208479987aa47aa36cc6710db11c063808a248e270ee4389478d8b5213d40a5848c8ef30e147764731870e12d2231cdf308c637ea395c7a71fd1118e2268e0e815f02bc231472987a6413a389c005050d118e23189828e0302a483846f58f6e3dda2fbc4fd0bed1bbe1ea84108ddb0f0c37a462987fa18a2365d2911fda061a364cd391ff51b1e1c084148d8716ac340c7071f910c762de83e324fa1a04341831c8d271ec434192c08c531aa415e461f87c607ea30dc7030c330f0c92c460f87923f34852460385fe0e041f983648bf73c342e945f789fe3aa22c7c58f0bbd17b608281091b6517866df810f1c3d091e1238efa8a6b0eac20844e1870e281a25ac2ef0139124e2db85de890709740a2447987a649ba235cef3089e3bea216cf3308a6117422c8f388693112c2288dec868b115c6fb432b85de33b2192cc091e250c8e2e3859a861b0e0c587429785ce26fa13dc7030b6109e635d8c30848f3c1c28a8eac846b120c81042318bce17b4347422986860a54118422580c24522081c10300f1070602581c083e317f432741c18042068c03f41bd87aa4a220bbc177036f04540868dba82ef393c0848ddc82930f3433785a30ef1050e12f912682831934516412d9b1e28aa08cc4a90c22109a076c65f18d21a2a073c5b52021038e32190cc8173144464340439a3e1d646c14005800a010c30d901481271d541238d6880fb358c3ac8d14800f42346c1400581260014334807d000e038c6a380b91759038e3078603174a120c3cc81c1025a038c6a7400780fa024c0038d231a8e03b40738325188e140c6a940ed8126342c25a8d4301da18dc3a88d5681db183c3b7876d0be502f63b4876b00471b9c453400781da12fc03e86031a5600140038325004644f488e40239af643dc6954007804617fc30180071a22046466481411abe11e427e87e11af63fc430c9219017a13fc3988e208283180c00383af0ed60ed423390d515de14848aa8ae71f8235fc3968ad08233180c3238eeb0c3235ec27e8d5f08ce206c86a40ed8c0601f400383b9075e11c46779075199101f6049807d01da348c25f8d3281db01f40768093023205045d28d0b0dde)) (q (ReplayFast.packedGroup 6 0x16342c990fd0a620cb2090c5970b1a16142c98293261d04460028b9104ba2ec202cc00502220164651411184ba096c5f540b9800a0ee41d3828522261c4a03dc05d213901ae35e85ff005e09749124027804e086a02cc25f1799014600380438dc21962003c05900d6360c0218d5b0b1a1dac2c9800700a201ec6b7845317820cdc14d86591e6e1394296854516dd01ee0358d830086356c02c80510c1a16343b58593248a473431d8dad19b6044464385370a2a2bca028c00519660ee41d3876b1a7e112c6b79001084a340c1438d9704ba2ad2003c05900d6360c0218d5b000e0014659858d0b26014431b8355140201ec66d833b06ae44cc297881f20164734922860921ca365c19c90a1024a2ff2028c05900d6360c0218d5b000e0e9c2c683af0b0a164c02880b90a5a14dc66d81c30cb20444872833920be0494277900103f604ba088c05b248a464c31a8bc11b464004212846f1a06365c5fe81110285014600380431ab601ac6c18059024236b40b880511ade0ebc1da86590e462b4c1b7863b248a43940e5833909de15a2028cc871b5a0ebc1da841300a105c602c806b1b06010c6ad800721e2336c3919133103e402c0b88d6f08a626f45e04171a2e6001a090c06b1b06010c6ad80070a1a01ec6d6850f0a2a35bc8b98c8680f71db43b586370e7501663b580590a1a01ec66d914d222e2bba03dc06b1b0604846d1863500b214340218d5b000a32cc3b7876d0ed21dac5768aef217e17cc6d485f50c1a34fc03d881f22660cec39687451b5904860358d830086356c09081850569048634b822f07720ebc68182b902e101660358d830086356c0038ae70242368c315805910ea209c05c8cdb00b608cc5078d03030b0a443b586e5044102e62c685930171016646f843719b601648788c8682432b9c0358d830086356c003800519661dbc3b6858d0ed2164c31a8aed217e17cc6d485f50c1a34fc03d886d11be336c05cd0f106aa14da03dc02f20161c2410d406b80f635bc03580431ab601ec6b78451000e1dac1aa8cdb2236179c090873f06760d5c05c8c508243010c6ad81f11b4601ec6b78451035e30b40028cb30bfa309c68181210c4a001c2c685930a1a14bc46f828f030a00845e041f18086356c03d8d6f0eda16343b5859303e2336c845807b00d635ba0f8c06b08a2245203dc0431ab6001465985fd0c92001c3b6876b00f60d5466d81f11782072c10a844d1a7e432c3fb808d1b52340c6cb86bd04ba08a4465833b2266207c8058707042d08a60028cb31a06365c12e83b9074e0a1c66d83af1b460ae43748295160108560f88bc1000e01ec1aa8cdb000a32cc2fe80431ab6446c31e8da3184e06bc68191a7185907c602184a51ab506160028cb30ede1da44368873201622bc81181f104b21ad435b868d1b2d01ee0218d5b0b1a164c6d6807b178211540c28c870a6e145457341858086356c03d8bc108aa001465980211b5a18942fe86490ed21dac0c28cdb0fea08a419d8215226631446cb881f104e1c8438e900b0bca2d9c33590228453010c6ad8455000a32cc01086250bfa1dac114827d0e4e08fc5559049043109f66288721168d08fe12c86490fea11540028cb3004218942fe87690e4e1c7c555886d10e6402c45188af043619ac0f883091b2e1ad47fe42298ed21dac5b38723168908563b68769207906160218d5b000e1dac1a98455013f2bbc3918ad080f736b451280431ab61924226807b1a7d014666d836f068e2b4a021c76f0eda01440218d830c7208a203dd0cb0fe9010e03d8d6f00a2001465985fd030a317404f8815108a010c6d684bf1b4608fc255821517f908fe32490ab0fe908560028cb30bfa123c2548d9704c219d20c2c005196617f4028807b1ade117c30987c91b2e123c0c28bfd04c2428440a88450cea12fc6d1418586520142097c417136503ae30b8eea813f0014659802b0eda1da410d808706120d446d44051944a34fc03d8d6f000e001465980eb1b06116c5e08063039612fc6d181a517fa01443238cdb0fee340c35d829502260b6a028c06300f635bc00381cb034a2ff40028cb3005e3eb42608c87185a01440c28c5d025e027c3e688190fca1fdc68141a5824a280a0c2d149000d03ae0028cb31a7e00bc03d8d6f0c7242dc64380eb1782130410a9001185a365c681848310321f9c0ce86aa81d718e469f807b1ade018c8a590bf18ba140c6d4407b808636b43a68d830c721dbc3b685f30c161d246d4406b8e9a36b2021ca250086360c89e8d6f0c8601ac3b7876d00c601ea035c0431b0644f46b786430ede1db4035807b978211641148d3e80d7001c0218d83227a35bc3219103217e45242fb8d3e808745546438007227a35bc0218bc121fa336c3138057144a115c69f84bf011a13046d18d97185a197435b829d1189010e8aa8c87000e44f46b780051966008402581a508ba01fc3ef8faf06aa2ebc66d833b18c1001e0038d1f008628046d6874b084636a2021cd1f0ed21dac6c18755211a196c6d4400780f6001c6ad832d00d6360c021908d0a3e35ba035c07b000e356c775864700d60ebc1da860b0c1a36a469f84fd1ade407c7d68368800f01ec3b7876d000e360c31d827d0be5001e68f80051966001c5e0802108aa17f40c28c8703821f8480580eb0435061603d83632119) (ReplayFast.packedGroup 6 0xa40dc832f189e07dc187802b805613fc695402b989e001464f83b9074e00dc04684291ae612ac5f3828d03ca09844fe40299abe351c0028c9f1a220e9c2c683af076a164c63a852f03a2289428880330896470c69583651992496c1a083311af60c445974023800e1da43b58051005202640118d4700562eb404f805d023e06bc0e58d5f144a112c9108d2a813f33bc0158bad000a327c1dc83a70b0a306c04f812517ce0a140fc825b017a136c05440bd800a327c0df81c518ea1184627409f99de027c6a3802b175a16342c980bd037e072c63a892d1abd02f6015809b1759027e0868c1a8133001c3b4876b004600a4028800700562eb42608c1b097e35dc2648cc9026233bc316923717cd00ae3b4876b0056008c6774095821243ea015c005193e0084161802b06aa35fc2648d47012a357c05d85dd0d6a1b6c84c81151ae6100412e860105bd02560028c9f00420454342405b97ce444c6b9402b999201341618005193e00841dc83af022a00ac15c8d77052a18b40cc8abd0ab2357c05d85dd0d6a426420082dc8057332425f86cf1a8e02ec6af845320e900a600380bd005200ac5128073058600141dc83a708aa116c02d80bb0bba1ad436786db21320a1c2008095198204f411b4095a27a025404c8cd6812b189c04a84c102410256026811505b9016e22a845d058600141dc83af193633146a1804d022a12fc15c8d670d760a5413c8ac304ba1b6c6b1402b8056001c05e8029097e025402d8a24812b0b0c1dc83af057200141d38b95176a1aec14a8ac30db60a1c0888aa480b7001c25f80bd0eda16343b4859300c6025402d8171037e072c298844703e2179c04f83870e21027e00380bd0052025404f405b8d6a02ec02d4095800e02f416183a7175e07c48f58094813f050c03182c3097e00142c68593025e016c0b881bf0a62111c04f85e7103e1194805813100a644bc91e8457193505c603182c3000a0ee41d385850ed21dac0d2828503f205c40c290870f721b6c2778059124106163da84db212224c20b8c3b905860e9c00282850ed21dac3db80a90db60162097c063058600141dc83a70b0a02ec2ee81cb0db642640d2828700b222dc054c8bb147d027e03184470982179c839846508ae44ba04ac0070ed21dac04d84db042a1eda02dc6bb0d7a359c6c38457011a34ca029c5970b1a16142c981e708ae2f6a015c007017a0b0c51281ad005200141dc83af0056027c228812f0572014c5de8cd7195e35ac6cf81cb030a016c14a85dd0d7609e457f820f05b1014e003802b144a02f401482c3035a027c228812f00a21dac0b8873f042e148c87590d90152014c02f81bf006e025210bc58d0b2614bc05d85dd0d6a1b6c84c84011b12085a0b8c0070056289405e8029058606b404f8451025e01441d381710176177435a86db213210048f58215042f2e545da811105b1085626e809a82e30b0c1dc83af057211448758cc501524c5c6b3412f8eda16343b585930d9e02ec6b588cb2112460204fc76d0b1a1dac2c98d57013e1b3c46591810176422204fc13d19820b0c1dc83af05724c5c6a7402b800e02f41618a25035a00a4854800507720ebc3b5812f013e00ac64b85fd027a05c436786db0572353c6a5865d052a2c0c391871b195905c605d874d1a8504f60028c970ed2097412d8d4b17be1b6c5f0402b8e3202f4003858d0b26114401580a9017617740e581708153001464d825d027900ae2288007017a00a404f82c3035a42a400280a919361d1c01540a9800e02f4014809f058606b400280bb0bba1ad436790990152100416c8ca6835b0e9c38980b90db602ec86c41858b1a164c12e813d017617740b8c6db0ad2016429b805f034904f683e90d8815311342288007017a00a404f90a90c9a1d1c01580bb0bba1b3c84c840105b2366c0b88d328057165c1d3858d0b0a164c86c8d69006e185c92d8429228a07dc625848f03ce00ac82a811303ca305c08f8910813f33042268099997a05c489b4029817a001c04c82c309920d542c68593013e0d4c5128537015200a405c8bbd174a2e34228851517522abc05d86db0221027e1aa8fef013e2894014c4550152355c0b88028813f3fbc1aa8bbd013e04be05481710889027e3b5809e813306b4110812f076a08942c982c3044204f403081ad06aa0ee42cb858d075e1da43b5811f0132006404581850efe14dc51290d90bba15a20c2c2bd0d9e136c3db40bd800e02f40c28cb7042a2e6410b8221837e4c948d94217835a16142c9858d00c23e6c2cb8225200e30ec1da813d042e04be04d81cb025e289210bcc6500c23e6c5ea83b90b2e026400c81e5032a022c4cf41ad844a01841dc8597075e0ed42c98037244206b404c91f4842b0ee41d78a2508aa11c46734185842a2e640c28ceb038711745124185830a08545cc8021074e16142ee9099094a339c89e8cff042e070c0e491eb18ca07dc3f1834702023a5456a421799fe08bc1d783b50ad21484632836f0fc60d1c6d38ad4842b28940f88215042e362467542178ed2114422b874d0ea6339c6718cff19f62ebc1c08e58842b177426d8ceb08a2115c6738ce303f7018c91041f18ed21dac9729098835f047c04d40bd817a001a097c12f21b1061600287690ed6008c64641718eda1da46b04143800a17f42fc8caa825f))) (q (q (ReplayFast.packedGroup 6 0x36e1a48de8817b004c00680da81770bfc33f40b985fe0e0c199409f892e15dc28340998a9e025620f85a70a15024e1df8cf4811b0b1482640838e0e3f8203fd0a500fb3fb4948404980921e7203cc7070a1101ae39a872f0be5016e12788a705c60adc7df8869050901662e487ad07ee1e7202bc5cd0f35014e382837b0921014604780890031013e05080391f51012631e856f1fe50076024801d0205008e08d909a800700f4001842f0c2e1e22010c11f1139001e00380210bd2001c01085dd00460e9c1d79156809b30ac0c3402b89ea009e2d4848c8043009c011876f004200ac68e910f01c60142025c0ef06d20902015c02b0042009c0118007000a013464d8d0d1a4e0144775804f0fc222b468e915518e207045d4804b19d645b425f8d66809f001464d802f0bfa1da47f8900b0a02051410d80790c22358c12e86710ce6013c675404d8042009c011804d00a31db42c6876b0b26422c68e404f8dce2d92026c02700460014026875919210136010802b004e008c003804d1dd61d6468386e7005e013c2fa876916ca0aa468b86210ea646dc9208d1b115a18448058d150ce60512027c6b50552345c35b87531a2a184468d404d89920082015c023004e008401586ff221d00ae0158d0d21ba346c22b8eeb0c2e341a015c7590055012e1968fef0fee04a40c18c99238500ae025802b000a326c6b485fd009a436469386471dd612fc01786111ace358c31086b70cba013c45e900b2142323c029812319d5013e030869b05220912026c76f0eda185c2f986451a39012e22e845508b635a46a180eb1a4d00ae5d48bb908a2115c5d280eb174100860138023000a0ee41d383b500560134025804f0042015c5c88ba91772115c5d0861724b604648a2832f17122ec45c0828d00a1015e00283b90b2e0e9c2c68585076a164c22e845b193635a4693861724b604648a2832f1896358c14681e700a30c3c1308aa6809f343422e8b9c80972e5422e8cc4804300141da83a70dfe0cc41d7802117222ea4188845100962e948aa8365171a0d045634021800a0ed41d386ff0662117422a8c9b1a86008403c86e300a220448aa8faf23a631c2026c04f004e008c002802b0ed61da400383a7075e0ed468e910f00ae01348714057a4b60cbc72c404d8d6a0014026875919d6326c6628d270c4e01ac36d807c809b34740028d0d1922337c5ce8cb91a0e17f40858627009a058403582911a2e0abc03e404f800e1b9c00387690ed61edc013802300562bac027876915da1dbc2668ae50cda01f43458d930c22024c02d404f80460014041402b80fe001c3738023004e001c03f8a250056417c02f83af074e1044027805708061d64675404f800a0ed41d3832f009e2b2202bcd0d19be115c02c80372442139c214402b875e0e9c20883b9076a0d94510808d1a1a337c65c8c6721ba115c02b80631a0e3e6c36786db012a02e4840802b0572345c6829126811b02342018095800a0ee41d383af0d9e1b6c15c828715762aa4092802a811b32dc1a08c6481070e9c1da832f1596013e04c804e80ff009c0118005074e1da41da807f0106417c19786948107020c3b783af0ed20ed41b280951a1a3314638834123a6207c805903b1896496c693814504b22f740468d62812b1d6404a8005076a0e9c19780998ed21a5204ad25b04ae341a041c00519221d6464d407f8046443c01340799a1a0c446b44051876a0ebc1b38d0d198a088c6b5404b977a2e741d783b500962e52013c051004d016e3b48d1b087a34346838459173901662018d06809f00140278c9119560c4c619404fa0b60c4418a8c3e8057001402c8c8d17aa09846794029951e0f3451d40278046001c013802b1a5600a4512402b800a34441d383b5009e3e3c015404f800a327c188830f1af6496c62740298052351c1d383af089645646af404b86ce088a015ccef000a327c05c8aa704ba096c02d4029875e0ed401484c900960d9a014cd111fde012c6648d7f068633bc1dc83af045e00a43678d7705722082014cd110176456a013c005193e008c68880070ede0ee43b683af0ed60ed40148bad0042009c664804d0056027c0258d7f06ce0d0c0418adb103e402c3718d7b009e17cc31f8d770dce190434c84691571013e3b48ad9000a327c01085f50c2208646b9866f0dce2b5a025c76d075e1dac1da91550c860d9439e402b800e008c0148027199234441d783b511fa35fc01591550c5d00ae0118d11000e00a40138cc9000a327c5d6804d004243a46a34027944a2eb4013809f005634ac22c809880573bac6888c750346012c0028c9f0042185c6bd86e310321f9c04a8078804f34440139155065a14848ad8d7e804f001464f8bad004234443b48d47009e027c015819300fe1f8480586e31af602f46958607004d02f6002876d074e1da41da925b0c2e0cbc388402b813e2eb40158700813f351c5d68453013317a46af402b800a0e9c1da80990056496c19890188057001464f8d11074e0ed4197802a8133001464f8d11074e2464099802b9272313a014c7f7000e008c00283a7076a1b9c094802900c602ec04c802b065e057404b409980c604a40028c9f1a220c3c9628c4e811b29bc3378a708057357c09483a70b0a4b1c0dc8c4f03ee00aa014c6e7017604a40028c9f1a220e9c2c283b51abe) (ReplayFast.packedGroup 6 0x1e2c2e087bf252249f444b8669255d019e1ae83df00fe0b9469683f51ece11c43bc806682fb05f400c458b8b421c0c336904b11d223ac476888310f6221c2e985750ae6126c949864a864b0de4192439b8aae17ea03fc07f123d0e4e3838139a4e21c8c1ba8f9280ff34b403f8dab161a035c1ef85d11f724b5c0ad838706024aac2c0857f018610ec00c8181039a018c29b86f107523f5c17684f080ff082c69685d100fe269c09c89b7088e478484b858b137104e606b820b135e26a42d0886111da221c475887b041617442a592910aea15cc2e080271372224c09f909720da02ac1c9407f9a5a035c068807f1fc6047422391e1018604e45278a910b162a3209cd2d302a600640c0813f02720e6c5338a470b17170429cc7f1109d0e6e96981530736006221dc55f0b5d0e6e2d081811fc602ac9698153027e1c1c221839b110a220443d8897252215d424d84970cd2107c1228a250abe014445c912b090d0e6e2a585a10c96142c279841f0736348215bd0d111f504e65508a5314c60fc42e5858e80ff28bc06b8a27143e34b42cf807f0ed60fdc85288ed110e23a4441870901a20f7c0ee854b252215cc0138505027e107c8e48a250b02157c21d90af1a4204e40c0817d21060ef203fcd2d0b3e01fc52a8aa30a9617042e988951f42213c9388a9f14e20bb43cc407f81ae0adc5488a5f0b8201fa15bcd2d0b3e14e42e082b700fe291a29cca670a961c1c430829b11d223ac2ba8573110621ec0138505027e107c8368a2501560e4c26a8aa0856f05142e08d2d056e298c94882ed112a1e647d0927114b10ade2e0858b053614e415b45af8032014497042b78b96035c2e885c1028a0fc453190a50536238c2a48fa1144a1e443c9843b0e321a5c41b852d1172300c2c0909d056d16ae2af843f0a5d163e22185c125221c1c44a88971f4222043c88ce90c95162e2e0829b0a922fe22c3c573004d0e2e1c586ee854b0a942f2456f899a00b22b4c599013a171c0e483528ab30fcc23791010829147e00a800d02cd14762a787070ec506ce41581b282971c1c0a5864a8a0f02d433882668a031bdc09d84fa89fb1a1c33d85f289df2dc43918b4a89cf2e6c3c844e1840a27820f3c24f03cd0d6e1ad86f917ad13262ba92908953017c0c8435d87be0d72246c70914c112168538fc68907034c7f541458cda051223ecfdb214908ae3d592dc80cf093c36786db00ce0a1c2f3822a88e30b8427041e78d62079c42342779412285a136c26d04ee0ef222fc45f152d05660ad81d081a30564068906c88df1db477040d581aa21ba1c9c66d09350a8634c866d059e3e9c35f8393071e0a82234d17f0f9244ea232c55708c30df412d445f8e4629b2147c705051d115e1bd860e88a33d4c2db81dd0ed6172424f805909724a7c2cd444f87ee1caa12ec67904b9111e2de8692888b3e747ed9270887b1eb47fd41bd8f6a06f2132c0ab04c910de1fd8737072110d630b8426885f1f5444841198d3a04621c8c5cf072110967e58170884718dc1dc8652882712ac08e440381123f8c069c0c501a600621dcc60b0c1209121dac4431a410ebe0ad8301255623840c08085039d0e6e2af8a24834b16f40d2439787ee1eac1b043918f3a1e8435387c086e749ec1628cbe834b173c0d2436f82f605fc47043699102225c94843638b9e012208ec3e30b7a000c0978041023a10bc309824486c30bbc7fb43598b8e0d4a1abc64d0eb50d5624b88790a0d0d4e2da87b30bbd0d463d292d08697001c2cd43498f9245fc7da43418b6a0d021a3c54f14490d063d785de867710a4213800d1b090ce637f8244865f0bfc1c185e286530b2c826405b85c6016a190c3411dad0c563368d4086071eb42ef42b387a241da12ec24f07420c0c14382b304b90c4e1898f4f089e3d92189c45b08aa3cf2188c6830f4649f216fc5b50f110b760a988e085b700dc23e91be85b30f0480442bd8b46415c93842b987c63b72024c3f707ae16e402442b787be07e215ac3a91fa90abe32f866085530d843c240879026021a14ec3db0199002633880088537168c88290a4852b23a4477884110be49e2149c37b078610d482083971fbd0a3e1bd861884fb3b7c3be8ee284f71b6c13cc77d01c1097e2d5814f0a1109761728fbe84b7168c38288d710c109161f18b62847f0e1439f423783be497c7ff4233827e07b202dc3f9049e0adc11c876907c2016c92f81df1871016e1f0876907f2093c7ff8ee100b508a61fc870c844b08747e942238b5e2392110c14f0d85086e229834882331e8c08c40ef815603ba085c3fd021508661f98850842f0fe41a5421587ae3f9a0f8c1df06b1079e1fe8b1083830f6c40b41bf878a1dd20d9c391073506be0028320835b17340d2c3d707ee01263d380491005068e1f08689217106863b48c8a83330ff41de418587be208a0b8c37305fa0c620a2c5c110c5050e2c3858e827b172497141318f4a0d3a097c5bd0c3d04a6094812f033a069c73e412f8252371c0ca8dcc825306ac0d981a11b89048e47588ef105e217c6008399080904862f685e0823f12fc29941198cee04643cf857f0b163fcc1d1866682330e7c1d58ff30b06199a088c0c301a20062085c6a90f4102ce05a80b31409040e4c8895912ba19b44af40ef800219a46ac40eb8a9609ea071cfef108d)) (q (ReplayFast.packedGroup 6 0x153441892808737015c0748fb107aa162c1cb8a2c83130f3422241679256082c4d740e9944e062452b8189088206244d380e90312294c10089d702ce472c51986711fc602ac2e085a10a0e174c44b88770932135c29f41678312170452a81671466141c45241678312015c1758166831306241cd89b88ab31744245d09712610e6e2e085a10ab2062407489c2831303a40c4820b126a0e6c02b848b01d22a841cd91cb148a0b243388fe3015619442a688cf0d46308a2a6c5a1110e215494a448b95462a84192c3d50b1506262e0820b01d2062403389310db224820c4c3250b820e6c2d091cb0916213c34c88f911f61f6444381891f4a174a245c0e914590ace969876907aa07741f982b30c32324a192c20b01d20c9403389311266122c49043258b8216842ac80e9153e170402b839b0ba21edc2a68325114a2902192c2eb1fee0fcc381832515ad0e6e074839b137217042d089b50ab3188c427439b840216844f289e9109e17041cd448b8d32122a220c9a70416248a074c0e91439059e28385c114aa1c0c1928a49137e0a6c52340e980ae19743d885d10ab2059c481806701d20ae418e85bd24fa0d3c7f180a50cfa19dc1b9c7690b9618cc379859b06e61a7c22085888ab3015c32e87b10416059c48189351d9e0d3c37f8559124e0de460492708ab31ec4481927d0cfa3f8c18e80a325a60d3c0ee83d70ab1059e02b865d0f6217440b38fba8cbb1374330865d136e26947ec89008cc717047d28a370e060c92330c20b0cba137476788391c250ade2e082b724e1197626e806686c317042fd878e864f19cc5bb418587aa032c0c28cf120d9059e1a785bd0b960d8417784d523920fcc04e92f70ad60c9c0b3909f1882446232bc5bd0359195605a88008ca726d42c589b68ca3155c4dc464f8c722922322c20113cd18fe3368ab28a7f107c52645078aae269a059c0b3123a02dc4b0412f85aa141a01fc12f020200fa0acc38702b10ace1f982b288f714fc3c6430582020c120d7ceed049e0fd41708fff07a606ba091c3c1024505ae1f1816a886f0fa452743dd87d2294a1b9c3dd0e161e120f8c66d195107063b487bf24fa0d3c308868f0be2198c23d41898ce218fa02bc1c1041a343c0eb89af134e015c4db8189137217043654189936e174421b89ab06ee0dcc4d283df0b1607c202bc9af134e472c4d28057137217040c481f189ba26d20c4c6710311015e4d381f11356472c4d282c504960f047f180ab135e015c1bb87a3011a26d442b867117fd02361e0808c86e70f0c1b9448b879a0b247d341c18ba2070468781d70c8a10dc97a848b14ee29fc2ab88a5147218d4320448ba5ea35244e389d10a96174c44a8fa10c0a122a322c1c103ae343c0f892f50a96292c53b8a810b42174c44a8fa10c0a190626e8a7c83e3472c7f183e30ed2172c0ee83fb11ce07c48f68d65192507062e88d0f038226b44d985570c8213743e0464194ee29fc2e884dd14fa19b431a86911ef2135c2b5463587be162a245c4dd1399070631a8d0f0ba226b44d98fe32396292c53b8a81015628e42ab85a100ae1e8c53e86710592122c2e98575093621dc46481c08917226c3ec81c18d46135c53a40579fc602fc8e585bd24fa0d3c30880570d1e122c35682a3038203dc9744057a15a1cbc02b463f85921afa31ac6350b4229da31ac63d0c6a272a31eca690c77155c31cc5c1103518d62e092710c4723ec443928e845b2c643368b1a825f04bc59382d515f904be16782c7161100fe16b862305a22c0201dc22d007e00ec09746338b964172072c24f01c90a1600082851ffd18c620d8f6e8c5f0fcc363462787721942305c56b1a411316313853284bb172c262860a81cb08e412e80e507790c160008081050b19a455b425d860a08ec12e41af835e0a12315c183023d189e27b873c823f172c4738737023d189659e87231659165629984f7212914c661a828a82330ef408c83070a6101ae2ca806a8c4300dc849461f8bce47ba263c5950231038e26380e28c33077c3e942419ff24af491d8241231a259230accd91b2a059a129c28b0c2a0a1208cc5930df60ef2035c4f70df6094c2f94057823201ac2f986a100ad184e7e189748c171804437460987d60f9c5394607806e4652278c5d109e118060ef8bc48a9b15344da41998ed6093c0cc45ff87be07da2fcc67b054609122fbc7070e062cda2fac5811f8917b64948187126517a639c87330be517966178c1f090d118e381850886270c4c23145e389fa09122f0c5891a4105f60c0817c8b731a1c38a45af96ae429459945ab8abe22e2285c2ed16f1019e0338e9483cf0b843bc81e680ff4b6c47a40679b5601fc2e880670a160b847b387790bc216ba2c7c92b126224cc2c5c54b0b15142e2d5806706ba0f7c03f824f01ae0774494892b1262152c2c5893325a63f8c96b813f02a602ac061892500320dec383858f126a17341fe850b0342222417d87dd063116ae033807f0b563d9c3bc85b90bc31de42388eed07ea0d7412781dd25a63f8c0d081530376072494d80c30032110c29945b985c217442d7c1e70f6d16ae107806707be01fc12780d703ba29f453b854b0b1629fc9698fe325ae04fc0558a5b0e0e163c54083fd0342457c62f929a8a1706042a5859f0c96142c279841f0b5628922c7c59f0ba2) (q (ReplayFast.packedGroup 6 0x1a5e2e8869702591a7611b89b08d2f0a7434b469ba06a289234bcd0f24163542349c30125560ebc06388e10abe10a40428a250cb2110c18946518a921a4a1b7c54d11f50bfe17f83db02b64aac1b786508d27168c3e3468f85de3f5c1d4838707a20cf2346c067072a28a2136cfb90b0a056c0ee838707a20fcc17f879904da47da344c54114511a1e47686730a991a164eb820512451a0e17f81830ca1191e1c181830e720dac32385328cff174433dc29d136519d62a0863886670b24199466b8e4e25f2333c37916f50cc6390833086c3150439083608667170434c8671118d0cc634c836083e344140f8417b82f6318a008c011001a0642141c041085509060798018819303243e2421f83da04fc048c1d1039a02442b141558b9605f429b4071860201c4042925e80e30304180817d048201c492f40f787c21df410f833106660a0c0aa80f30032021407b812a8a3b18d4939851c8cc70bac8f546618f621cc232ec3cb257519465e581cc8c83088492b863480770f8c2de928d007518f63908f931375148e0e6852303a90896171824f044918ee07b80188c6b0f1c62a4633878e333c38388068c53333c40582208c4744ac8668f1e8c330bfc5f1407181ee01c22fdc2d324e9065e1bd819682bb05540ae801884a316f47dc927d005a0d3a079c25101e5145e2e187210a2e222c7ce45f18b861c844468516882f2124073837f0c221ecc2da83d70ed21fa4118868f014602942f8865f082d118e27a8462809b0fac02645578ce649ec3a188ea8a3716b438188b11d4e1dca230d21311e21182149c70505264b3c09145098e063f22246c41f0a9e3be42ee8ef28747169c0414127824e3c52150c5ad0cda0a840828b8e84ab0e8c12a87e888c314f46264417882e21240ee85c709b6166c249801710764a8c27d441783ba0fd47bb8417082a2fc43e8918b0581036e6f5842d01b511466ef8ef508b23c0a1cbc7ad00b2172424f876b03ba16dc22884930972146a1bec72704b508de02d8a26831f1edc1ea8f76807f00fc4a7405b841a082c1be8a2300b614fc1fb82370a86063c7d8846107a216fc44983970733229451743979486099e2c58a40831f016c7d881a50a7e016c11b85bf0a86224c13385430b7e16842e988a5112e2994440818e84cf16845218a3504ce290211bc3f7128a163c1cb83d5073208dc230c7a716990e6651e858f072e2a4c33881a5152a49ec47488ed1106155c44385a10ba615342b980ab20da04fc2468508871705bc493437d86fa24a429f81d7239629fc1ca8a7886fb016c23c8fbb23c20f4c517858b1459099e8828c72846f2a4c2c58a9481e30b8c3b583fd10d6093c1ec8629245203c411b925f11661fca0c7c707193906161e083bf160d016e1068dab1462288c02d85c10b4206142a185d3112a3e841c541858a7e1684133405b9f62061429f85d100b60f542e085a1145a28a42a185d3112a225c44c8fa110561f5c4278a1d05ce3ddc4df87b71fc6286c055818e84cf18ec536418f8ce2287c1e287212426227c1be8d0107321aec133405b87e6472c175805a830b288c7dd83d50a7e17440c78185181a1f0c1b88a290a86118439f818b0aca17ec5518a710e4205bc75e45fb8c3229cc2fd8a448c33198c390884c88c3303451782ef137e0f542a187c306e21184305c721146111860c28461109a28d20c7c18f145117ee393884c831f150c2e8818f0e7e062c2fd8a7302de1c9c300c5651d7917ee2df85430b4217ec2acc2810ab1063e17783f3137e063c3008aa308f6299a300c3f30dde0dc44df860111ea23dc44087d70c16299427a814a8c171c8493b46018c0226ec52a46018a861c844dd8461148d163e10089e08ad71c9c53945599376292229fc057144d11063388b5c857f0f041df895080af015c4d1422b8ba205d202dc7b71fed015e02d8057057e17341058d0f120608ac1ea86570b1d0c965208673153d0afe02d80670416248448188391a1e24d42d080571d9e18ec452892712663f8c97b80dd04aa0aca11ec3f920ed016e106805a838308f415d41ad883e297202dc05b035a29a415f85a100ae17442ab8379038229f431e8a8124ca07ac8af84d714723f8c38c8a250ce202ac326854d11b61d820e0c057035a016c2d0863d0d922a0202dc20d03820afc0d680570ba2155c19284dd00b50c962d085d109ba1f0481c92f50ba507061068897057e06b40e086b51f46015c2e8832500b629fa192d27b0c6a28e20e0c1ad0c81016e1fc81dd01f2317c02d81c081cb001407242bf83ae06b602b83f505ce3ec437784dd035a0afc7f186570156152c1928b870cd2153447d8bba871749c451042bf9f6213740d6805705ce0fd43778ff70ba21edc07c915f0d620afc39a84d71fde1ff42b585e0864b015c7d884dd035a0fd4173838a835b174402b82e707ea3fdc4df81ad0ed24bdc96985bd1926427c19241ad835a015a192c4f90b96180426b84b70c1506b62e88c5f0f6d0616173824f030a032c0d740e981f2016a02bca2700ae03a40d689030cae0f5419289b71126162c2ac432584160f54449858e835b03a402b8325035a16f47dd439b879602dc3388440864b015c074839b064a3eea283c6a31449126634a8f10864b0e5c4e2832513850e6e074805704020e6c0d685bd13a50e6e1cd8a2e8883) (ReplayFast.packedGroup 6 0xb24474888313a60794284407d9d2a056c04883870612174403e80570a1a056203ecfb90b0615fc0ad906d24161dc41c383d10ba20fd43e18a0704360cf430c83b1045e0a7c2a5807c853f16fc3588b8314520a9c81482c12186148a03ec07d114a2a3203ec07d029108be520858b1475024604892d7145d024650d838707a20c242e88e95250a287402b824b0a1a16fc2a5822f0cc22ecc25a82ef13ce2a8c8f581d907961d9c39083f113761cfc53888f511ee1f2c44792df02da0cfc0488f2d038e0c6a117c22f051628ba117ce950a96286c184928500ae16fc2868a1d070e174411789e515420f2c4dd88f511ee201444792df02da087c26884a6845f0acc33282c306124a1402b85bf143a092c11789e906020ada117c3f10c0a1a6447b88f9111e20d496f829f02da08bc30142b789a22a42159c2b3154218e453742b386124a1450e8057066228c2134c8d71ef5084e134929082b30acc1098159039a12042b142b3870e186210dc38707a21f0c942821b0fdd0a2e18483f709661e9c1c38b4d00b641ec4814269a01e1b02048c3870121099e44a88971f423e8c133927b14d62a241408a9084cf29c45518281152908b61168b1484830e0c17f42339f2e2772111c6551aea28ea10dc7bb04361eda0f5c5d10d9207aa10dc3d10f85084e955920b002e2fc40c8421185a624fa0f6c53f0a821a720e0c1c113722c144d541db85d245020e0c9af136e49ec4d240db9bd6036c216821b068905461688ab0828b1a940e040f7898a14ba02dc057143a268c105805b01ee076c0a88145137d076e11b805b090a174407b805b07a205441f98381082a1edc11b8903075e0acc7f592d307e209d409f859f06723f820a8c23700b61214286873f0316150c10585d1075e249c390816f0c0103de02d83d1041603dc8a0814585de247a07bc05b041608dc1b184850ba2122c481849701ae3fac264892080b708342e88d0f0cf6016c53b40c787a218ba05fc76b0b9e4542045c58f136101c6945869c80af28a41628a1d042601c4247805717660e1c1e88a1d018e198439882ef0cca10441f2808b091e015c1c380bf07a2032407b81450516290a0a2c76703b2123c02b83870b420f4412580b7079605440a2927a82a3152c15b8a7081ef07645518a450eca092c05b870304d204fc11140c981ee27a2063c48f00ae2ecc1c385a107a2287403380c9018e186c120876507e21a5c0ec8205079e248468c824b016e051611988ec818f0324033848f00ae2ecc2d08a1d028a05442a58639018e28da0a8ca1d091e015c5d98067019205141f88767255602ac0ad81e3070e064c2d083d10802092c0f6927b1fb219cc13488e911d608442bd857903b6220c43d8703101a127432587f9084205420f6c48f00ae2ecc03381450b42152c31c80c714e1051655189351fb22912064c48f00ae4b5c74a4071891e015c1c383d10ba2051403881ed05d603242be841083db01c40a2826703d908ce3ed823304d107b62478057070e02fc2e887b703da0272133c48f00ae0e1c05f83f71fae07b61618a1b0b42092c4e980b704ce1dec54f4071828a123c02b838707a207b433182eb019201c420841ed891e015c1c384b3017e195c18085c103da14e452041ed891e015c1c384b3017e195c18083f10b8216841e88333016e0f2c2a582b714de060c34187ff027e1c6427381ec86032a8452282678a960e6a0a2c48f00ae0e1c03381450c8a099c259861b0d2e0c5410288eb124220bc32e42678c8a195c102883912421b6449a414580ce123c02b85a125ae4aac055883b04ce051454f8aa3126618fc5c74267891e015c95580ab1f72160c96b806707a20fdc7eb82c30602099c1648fd912610c06033848f0ba22a7c2a5863f0a9a233c3c08c0284d349ec1e6867304d109064f482051269022e180831b01160214120428b879e111451b40f793aa279c0c489da81930f04033407187520eac07b80c900e20a2a34bc90d13aa3f644f3465793aa27a44f283f1066505160a28921059224c20a2cfd91482051452240c787a20fcc0c1880f061a1ffc4c5831a817f0c040ad92ab017e031c470817d010a07321e0c2eb0139084e1628a1d0782084c2688a2684c71f540a4421380ce0e1c1e88657125628ec10282c70496277c96b815b25562a3c01480ab1f3a0b244758a8d105e2ecc1318a91042611148fb8a6a8caf482c74a4645a06e24c230dc933040a279a027c04f03a5132605582c887830b1450e84c90781133e32289b68993133c29f43c1878214fc242d28b1f750f0648180670a7e0f442e885bb078207e4055849709160b244d2820b12410b2612582c9090a052224bc9b7041624ca1e0c657075e17041e0853912610f062e085d10a72425a1d7c935041626e2134c8e311d6212c41782fb107a09a2162c08d145109060388240811b288c34b8a1d041e0b1434f8d310ba204b429f83db02b607cc04683af0196019a1d7c3db02b607cc05583e906020ebc4708085030207341b88d090c350ebe55d8d35124102361ed815b03e60c044958187043a23844778a3b010a060442f81cd06e20232162c69f1a620fa429f8301151e081c10789e712660f6c0ad81f3075e087405588e10abe290c0428181150a0f0416281cd083e0dc4202885710ba21dc44384c9092d1a7e6c792d70a7d))))) (q (q (q (ReplayFast.packedGroup 6 0x22043eb807909e64b4c0a98fe325ee031406980c90c7205045168a210eb60ba41c2871919ca2872064caa10c9a0322075d2d3027e3f8c055809f02a615242cf8a6314ce297c16a864d0b820ba431c80d30426174c50e8a590cd2226411c838502fe09143eb836b0dfe1c641ab40c98eb61c642218154811700ac48f408580563a52027c36309e10126492820513b100be02781d48057152c0158339112600bc19c804925160f54025ca2d0b16289a024c02f0052287c4e992cb11d2220c382825f0ae616c2017c02f145d00ae19c802b05de01243cc802f0052042c0428188809300bc5178a310b8203ac4e9402b805e0ce401485d100564a2c1ea818f0f6e203c024804b010b0f140ac404b951e2a8c2e0821e805700bc0158339005217443db808b070a060c1f9880f19da0e8417383650096021467c81cc811700a4064810b079605640c4404994ca297c6ea8a66805f00ac19c810100520f5c024900305de30343d8914123d612d43c1808b25a6047493e834f039207140dd86ff18823afc4ab827d1e8e3b347038f7f005e1f8a045ca1f0116090438381391441022e548839314d5012619c802b0052012494581a525a63f8c2cf8243027e02ac16e8a27013e2a0c54385c1024d0126015833900520adc2e683f709661e9c024879d06e241ec38c832b144e1c1c3af808b11a90cae4ec8a6314be0e6c50e42b78b3e0ce41eb802904860cac15b82410b821c1c09c89db14de053c05b8126848327a41208a728657167c1c292ad1462287451682e98b82228215bc0290672167c1218a210e0e0dd417e8139152227a431a884310fa221c12f8573056d090e1eb8a6314ce090c31c8a58848717041c292ad114228720c4caa3072629c2085ca6514ce062452c402b821600ac1cc85bf1451087e5518a9f0db22952085c02b091e0ce4080802907ae042c1778c0d0f6245048f584b50f061cfc1b8821f25a6047493e834f039207140dd86ff04d63d1c7668f7f1c0e3afc121802f0fc609f210fc029143e1c1c1e0870707a227a431e89d682170ce4015802902163f8c05592d3027e069457d8a1f145a049e2d086710ba6225c43b8881093615dc03c410b805600a450f8a290b7e16842e988970117201477389d28057022c19c802b251600a452f8a8f151216fc14d408b867200ac969813f034a022c945859f15122a443838fe102720fc45358a4f05ce1e62045c02906724a2c52f402b867200a41d4802b0216049c2cf808b06561eac57d8a2906d20882093c9f700520ce41d4802b021616fc2cf87eb13cd042e2cf89d9079629842e88a6505d223a447688830fae1f6c23181e5021629641c2832b043e1eac0b685f114cd042e381844518f6299c1b887ab096900ae01483a9024e274c514814f005628ba045c14f01162a540858a6c8117053c045802b14e1049e52f84e3024d0ea61d4833907ae274c1ed838509664ab4514822110fe3e846898a3087b728a41e8c08b14410f065368139152d0ea60148a1e824f29845328a63024e29721bec41f176d099e53b85a106fa296c53c826725210df62df8a78868b19cc2204339943634b41a2833924f623b444388eb10f619cc1aac35518450ce619c8a2e86ab168420f90350aea125219ccd8f058a0ce41a28fe325a60b74055813f013e289216ed2d31fc60b74042811d0abe16ac276843f0846121a04fc5a1083e152404f88970ba615d42b98354813f21dc440809e868b0b14513433f884a0c5219cc2c5144e152c19c8a28867b19c42fd4339867216fc1cc43398b3e363c01492d3027e287c199c5bf04ce174a18dc3fb07210c561f38e54860319bc5b642ff8d02299a174cf9d14c90b162688d2c856f138c34d42b394c6299c4278a1c853f16942d089de852f02cc4ca428b87e2020a133d1890d0107ae38381ea829315040a44241816e0bf41ba8632845f1c843938a0a83d70dd463d414986ea0df2085c375249d022e17e808a805714ec015408d8a760a6a045c3750c8100a62cf80710052343c014821b005201c433f40298052022c0a4854b04ce3ee42bf824124164b5c038808d14ee2a3c53583770e06124438c872702160b12046c07102924b5c905808b0a96099c01485d109da28946d0841f011a158c69c8f46811b07ac046402981160524955854b0482482c96b8028824f16fc32840298d2202ac1ed8071045e049c53b8a8f005229ac54682d31f3a0ddc3378122824f17443e080ab024e1a1c93d4127953e29fc33882d3024d099e13384dd0115099e2a5807102924b5c2e887bd0116090490583db0d262bec11782670ba508be1178a428383070454041db8e4215aa0e0c20713d105260388d8e815329fc10389e6812329dc107892a811701c4696407d80fa2474103898880fb08141078a0c80e30c2403e805b07a2024414b808b181a076c0a4928b0a7e01c411b81c0811701f41e88091053e0a2c045928b046e194c4d7408b853e0a2c03e80910ba202a426782b3011616fc268823703da22944d742b389a214fa14fc30900fa016c1e880911eee17443db814925aa086e11b89a2829301f47dd40919b5601f6048807d0292056c83680ab250a1a3c9058a1d07a208bc1648a2c829301f4048877107a205245d982ef23d603241e78159944211145184149945a024403e8a1b06124a1402b8a1d0292) (ReplayFast.packedGroup 6 0xef202bc05300b6012c2e881cd00ae01c44f192d70052035c2cf85bf0a8202442e988971f4617b4107839514fd0736029804b0ba20734027867b0129073602980290096174403389e31a1e28a406b92d703ae16fc1078091126624c429d81cc83af17444f180291a1e4b5c06b83d90425014e0eb804f00a6076410689a883b3014c0258a5a83af014c0258a5b0383083c49241a592f61bb44bb41a390de457c35881a2811b16fc046419785a20b5c52040cf819e273a0a5c0d70055014e025814b009e174402989b28297014c0258d5080a7014c065805307c616f40fb813f0096343c2a5802b00ce027c514414985a6254a066c53f00ce00aa029c14900a6119438c81390326012c2e88d0f019a0e7c1c8414980a6012c06740538096052c029814901ae025468741498096075a029c04b009e052c033819714520c241e481a5041e1a242d1805302921c6402585d10636249a0d2c04f00ce28a42df85a315be17dc882877682170ff4354812b0216457a0cbc9b7032e013c1078932832f012c53f414b817e00ac687804b809602fe26880948097012c0c98daa8097012c4d181e70055012e02585d1017e013c0d28196817f012c0d28e948097052c0258139017e4a2c4e9414b8402012a05fc0bf0096064c02d820b124902fe02581c103b204e42dd81dd259623a444180bf09e6052a0ecc9330416012a0e0c04b0326240a025c1c103b206bc0338a290b7e012c02d89b70b461fac4d441d99f76012e0e081d9112628bc06b83d3009507660278e94838300ac44981c1134e00ac0d789b7134a26d448082c91fb202ac7f58166838300ac7dd41afa51602520d1c10b056905562e585e10d5e03da093d06505da0eac093414f845e09da0a6c2cf05aa2a92095c2e51fb903ce38b887103e903a6491820f1495033606689b281931c843938b428183107c51240718192030404a804f041a080407485a300e24a2c14e8a5a80e3025402785d113662764038805a81d303a494592d5019d03a62e884cf200626ca060c0c108f60322067c20d14fd032e96a80948183025402780cb0192083404a80c125aa29fa065d28b2006133a038c071019e06ba064c04f1345030602781d6812b086c027c4d7144a013c0159265009e025401583f705d63f5c50f855500560bac1e983f708220dc4227847901820324065864d1cf2113c51740cb81820f1c2aa802b05d60f4c1fb841106e2113c0aa847903b203cc53782fd07da2a7c3b287051f9e096c60c88e311d21c7c392814d109621043eb824d062e1d8c81185fd054903262aa80c114a6193473c8a5481531f5c46040958182081c511404f944a1374060802b009e0254054815508e22a8453980c914cd02a609580958056013c26e85d101520f4c37a802b049e0b8c0d1847102aa170406085a50aaa18e42e98a6b14b2225c44080948153170402780c10b4a15542e988971f46032c0f18207046602a2065c0c10b4a18e401580c1040e03a4534404f809e28c2064c64d06ea0bf428e404f8196137401581550aaa03042d2804f14de03242688a8c819704ac26e80c10aaa032a095c0c103c60702065c5a5040e29f41748a4a812b053c38380948183137406040c98b42155431c40c1819200ac1e982eb13a61b1406581f301a204ac0a980c10c750326162802b1b1e472c1ef80c9042729fc53b858b14f903266c7802b01960f7c0f9813f043a472c1628213043e2a7c2a580c8843f00ac8e5835d043a089410984730b3a174410f87c109ae289432c84290282107c7a7421f951e293c21b82cd051d084e52f8a6314ca19b437688eb11da21ec443835483e314f445a41cd8b5a07c20cbcfbb1455063e2d48462831316a4927410ba29a042a0bfc3bf062905661df819682ab0f4c33140f384b200aa02dc30900b5015e1848056818303040794139832608da093c3e118ed042e1d8835a81d71db415440d3877e0a52045c0511f560062042c0db1449013e2e088a10c9d00ae50d804f09aa28b419c8085011600a4381859f009e0f54069802b0d2a19bc075855f0a9603247ba813f0d2212b48e440eb9452152c2df87c681a7298c2c584cb14bd022e517802b80560ce404587b12006034c9698fe3063a0ae409f80a503ba0d3c2de802924fa19f433b8a1f0a96027c1b98a2881a700ac027808b01a60ce480180df0f6203ac6ba8bf717f6152c723855f078a1ec41eb820509c2303440789d713b6092c17e81eb07da1f5c1ce40eb8056013c04580d30672400c06f87b1121a35c42a58e470c52157c4a240d380520122045ca2d00520ce40278085143e06947f180ab25a604fc2cf854b013e28a451885c10c72049c2af92d302a6288451383850306100c0e940798f4e331a027ca250052013c34a8549067202141ea85d100f2022c38380d30f5645047be85630da64ac2069c70701a604fc8e4906d0b7602ac07585750b822a8c67e8a9081d715242cf85d30536225c1be8a8e81a715240648a2e811729941e68f9d11da221c81a85c11126299a03cc04f00f2022a064c5870535027e2cf833280f305045168a2f05aa098a027c339010a4b4c09f8fe30156027c0279003144d013e19c808525a604fc014808b0a92167c015804f01d628c42e085d3112e01e44408681145101e62cf854925a604fc7f180ab013e289c38388971132)) (q (ReplayFast.packedGroup 6 0x251a015c04f099a012c027802b000a2b0400283f10b76472409f8feb0156035c2e1892f153228fc16786050a7a1c1c04183c511ea18f42b881b30fd9013e025804f00ce2954015804b009e019c7a9813f07e20e8c547406786121ecc02d404f800a00ac57a800514a20014969813f07e20e8c545404b80961334014404b809e00ac184802900962d5c3c584d316a611a420f87b90d2a17dc7ab404ba5a604fc025405786be0ffa025ca771496169c145402b8056019c02b84cd0095015e06b83d500ae0fdc801807880cf00140158067099a2d62033c02b00ce00142668b5a80cf00141a88ae080b74b4c0a992f7069e16f48a388f3042a166404e404d869e49f430885bd03ba172413582a30e2a05ac37984b910c901260028a2a805700140158049009e016c449804c80b70f540ee87691fc64b4c97b87b101ba0d3c40780a3026a0ef41fb84d90095013e26c8028809300140248479088e013626c8b748093001402484d916b10126002913906222d6a015c02b009a013c0244057800a0e5c54d404f86124b4c09f804f042a00144cc8b7316d22cac58b85a7078a092c097882d11061a02027c7a704a1013601582f5007e0c24026869116ae2c2c1a285f70931013654080290f4a0942015c02b00924b4c8f0804b0f6615a2025c0051539012601d839715f100ee0028af4805729fc0028309023a29ec54084d314ea171c26985bd25a607743d2846d026249f40e3826b24aa13f464a831280532b84002c0bf1b560014107804f0056019c4a2804b126a00a4026893280530014027820f005610042e889e3009624d403389450b7e4b5c0f881c0800b00a40248004805300ec01583d300ae0bb48f58005040a013c01483cf009624d4222892680af013c01580290ee200140f1804b0ba2278c02b81750d09015e00281e3009e1914002802900960814027893500fe213a014c005005201260f18fba80530014015802900ae0814027802b00ce25142d281e30096174450e89e30c36012449a83870a16191434c836080530014015802900af00ec3bc8205009e00ac03389450b4a012c49a8675124d00ee002804f03c63542014c0050052013c01581e30c361a14065804b040a013c49a81e30c8a213c47a88810056019c1108944805300ac0278005040a258c0f1804b00fa019c4a289bb11ea22041104005800a3eec0028029035e36aa014c005017e343a002c029000a00ec027802b0096015c2388779009227a415e89da80af013c342804b13d200ac1e980671452168c29d83310c8a0bb48f5863913b500ee00280290076013c3b8802b00ce28a42a083d300b61f0c1b8805708e2035c2df85a30096174c44b88991f461f5c85283950c4a49da01dc005005200ac06b804f00ce28a42df85a3009600ec548853b011a174c52f889504da3e842ac403b8056013c3464005809e00a4002803b009e00ac0338a2901ae0f7c2df85a3009629dc29d84f5011a174c52d8895112e056c7d088811e5602e437f850509aa0302002c04f0052001401dd2f1122d0016027802b00ce28a42df85a3009600ec29d808d0ba6001444a8fa11e5500ee01580d7007603940278a7d14ee0a84074403b8056013c14c8067145216fc2d1804b1312261429d829b0ba625a444a8fb91f42161430282810c26258a014c0910052040401d80950c360244014803b012a40bc01d802b013e032e3d880ca813f00a4048803b25e202561058095013e26da066c255042d027e04a81010056019c53f82ed0f32167c725863914e1025610581011fc602ac04a809f200630343d880cd24fa28a433481ed02ce269c1b789ba813f04046878095a5a604fc080802b25ae111c0338adf1452027c52d403b8052024401d820b136e040401580670b3e28a453f805b153e29547258330807700a4048803b012a40bc080802b00ce19144f080cf0d0a1de4127847105c2276c60a829f0ce9033e080802b00ce278434c859f06c1025601d80290122369c9698fe30056054c088809507ea093c77682e10a962df40e480fd02ed025696992d7027e0404015806714521704025859f0a96174c44a8fa1013e0aca01dc0290202354401d81011a1d00ee969813f020200ac96b80d70056019c1334029812203c4014810b012203c4014803b20061ec409c809511fe00ac065c127070e142a01dc09101e203fc014c029007606bc499403b819e00a63b385d1019604ac2239003181a1ec4014802b007604e4066834f120e24244828a290dfe159448583f1078a092c31e8ecd1ada26ec18588528257032c494410b9236013c26740f1812203c4487804f1f7503fe2e88917009e26ca078c0f101fe06bc24b81af13361704015814b00b6019c6ce8967145214ec45040ff81e2033e4c3804f019d03c606580f11b55036e06d8aac81e300ac06580671452150496992d7027e027c492409180962a8c02589e90122040402580f1145203340a583ae81e30244105804b13724b4c09f92d70096152c04f8a6681cb012c5404091809603c4072809101e3012c49a40e596c206bc50c4091809e012c0658fbc800b093c1ef81dd00ae296c0ad838323ee001411e407185ca093c1fc846f025608ec0728679050d016e015804b0455015e170879880a7078407f404b8ed6012c0e6805300520f6402b83fd01e2093c14c80670216) (q (ReplayFast.packedGroup 6 0xf8c7f185b7005628a40ee85c50ed2000c97b84a30b3613dc461855d03a601c4293808480df01bc51240719fc64bdc9698153087602942af85bd0ed207740e984bd0826121a037cf0b1bc611747824017802e0374013c0a30231000e0158a29009215741138181000616dc06b85c50bbe1ed406884d3076a13cc22184291ea604fc1a9802700d71c0c3838ace804f196434a8a2500ce193457b80271599019e7b08f4b08963dba013c54f004d00fe08a810d1b81000e024822706ba0054001886f0006093c024802b145217142db855d0bbe089c0c0835d07be01ac0388007007e04f417286cf028a019c15d806f01ed00fe0158a29030200540ee87b9106600fc08c4071802a004c2e2855d0bbe13a42d5843b0f721cdc1c4406b800601240158a290aba089c0c0804d2272134c8b4844302aa1ce439985e3144a189c1ef8769049e07741a685f914460504035837b143d01ae794862308963c9202bc64d1291000e02484d9000500ee78281151c05000e02480030b6e00ac51485c50aba177c11387b9007600fc2e285b70aba177c3dc876b07be1a540fb813f1012089c0c080d703ba134c8b483b506921c643cb87350f2a4a6c2c884c700d64ba4137827504e632ec30e83710c92015c038807b00fa1c0c3ae407d963e2cec59c82cb091901ee46a8fa3030e2992038c707077e1d7446a88dd107e217c0b883291491015e1ef80d7069216dc0fb813f00ae2c745998b31166a0b3c24640578bee035c3ae88d511023e8c2d790a501322d4a01fc181023d00ee024802b145217142db855d0bbe000c3dc83df0d2a07dc09f82270302035c40484d322d20ed431583490e321e5c39a87950b22131c03592e904ea09cc65d861d06e2192401f803b20d21d7446a883f1f4605c40d28978807f25a44c3818912e9000e0158a290092089c0c083df0b6e07dc404855d03ba1da402685f922d20ed427b800300ae310413a82de800700ac514855d044e06042db83df01ae44e44048003076a1644221916909a617a41dc8e5725d20174042402b80564b64024403b901202ac4b8896d12de1bb433688eb10f6134c458896a805700ac50f402d816a146a015c03f005601240168f53027e00ec517402d837a1ecc1bf80e71ece4b44016403f944600fc015804900fa04f4518406783ba0f7c40480c300e100fe033807f00f6023401f808305ae024a046cad7124e0244539406780f601fc0648a8100ce29a2041c1eb244e05fa03fc07f00f602340c38ec5010501fe024807b011a1dc434a87b90bee0f242db807f150224a453e8a390e4200ec29e85a91f3a0b543378269027e23ac40e913b105e0992049c07d15410236511807b009202346a680931461023601583f90b6e07741ef824f01ae07dc09f808c81230b5c049408d86f61c1c04188d5107e220418c868105f6169c0d08a8e8107182c622407b812202340418049005601ec516837b05ae286c3378293037d0246571808d0e0a020c024804d0b6e00ac34a807b15520b540df88e90fae0be4079803b0a7a3b1c1878f050ec615843268adc811b01240268a2e81070124041893f011a24c4490837b0e0a06fc169866f02464b3c069408d809201344a54083809200ac03dc50d03ba0f7c113835d033200540d1406786ea1c1c29e85c32179016e1688673016a048c93d402b8056012496c8a47009200ac033805b1ea604fc1cb92d9011a299a02dc02b00924b64532804900ce016c26c804901ce0dfc96c856e80b7012496c80670f66035c223805a80cf020c02492d90056013403d8a6500ce0242041c0490056020c048809500924b640158a3514ce13642668a631786297a04ac049005616dc1ef81f7027e035c1f492d914be299c2d3846109a606b2048d2d914b5020e02492d900562492033c067099a297c7ec8a3480cf16dc1ef81f7027e14f4033818680f7012496c804d005625a403d84cd12d901ee02492d9005625c41e1807b12a216b42ab927b015623a489d8883027e41a47e4407b80924b6401589710b6e0f7c06b81f712da41a409f85ad0eee14f4033d059031d00fe03e8934805701ec26c807b0b6e019c01584d306f61c1401f81870a7a0fa41ee88e90152293201fc37b080200ec307813f0bfe00fa03dc00500ce00ac3fd8a51125e0b2c22b40798e4219aa033c07909b2019a03cc06700520014184802b00f61dc459f8a51125e28fc163824b08ea2a2c2dd8079239101ee00287710a1a11e41768b3f0d2a1e6439f80831e3224bc0868113022a39ec726807b1c35020e0028b4880cf00ac02480670106292a033c04900ce020c015408d87e222aa041c0791ea5019e0338049005629f40418a3904960b3c3828475099a29da041c5b700ff0f7c0fb8079827e00ea033c049005624a44918931072e24d42e1847d0c0900ee27a853d004d00ae02484d90056019c52a402b8056019c01d8a9f06f6056442c87d70e0e14f43b1864d09a62a12033c02b061201e4033804d00fa295a026c7a5009901e6015807900fb170c0f84079805601249698153027e4bdc1f18829080201e4165807d069e49f413f837b0a7a3bbc4798f0880fb0c243d28aa102b2215c44082ff0b4e13345484079861224d402687a5133a4b4c09f815910ae220434085a7099a2652015c04f0055019e0028ac0809f1364024404b800a) (ReplayFast.packedGroup 6 0x2b47b040f99c72041473140f599c228b2079cef51dfa02b478140f19de607a477840ef809200240e28125227503ae22c8a2481d3151c51240d38a8a2892066c453144902ce2268a248127024c06940a18a7a033202bc0b300ad027e050809e800b19a400240e582020022040c5290a0101c65128081204e01c203dc2f100f60bda06ec5511449036612385110a1e3aba049c0931d7614547b840d79d56091c2898efe81ab093c1e983f50779034e75b8f590a263d8a068c691004a048203bc0771449033e2668416819b22ac0c787030b520e3c44191fe80af015c58a40b5a10e02d449440cb826e04ec05cc1cf017101e603c894481930fbc1bc87230cce4a6446a856d172d030e0648f8b01863e62064c0c90e8e1d4c7bf40c99f1a1d247b940c38e9a3df205fc223189102e609489a2816b07fc48640af8e0e2b32055c55d039d02a60ce8dc8814b17ac4a640458b6612241914025808a009202bc25900ae0a5a050c1a7033a3a0204fcdcb032a374a04cce150d6e386204ac7851fe603ac2dc40938a1e1444760409183b6117a03dc4db00f64844024408d89b60122042c5c90605020e2e2855d06a502060408ddb1bb90206235845908a63bc2038cca500e23bec22e8efc80e3114c22a8f0280df103c6f34057816602c450a404b845a012c338830080970c9c5b540458c7e28ec3378a8e804b0c94546400582060dfc038806f0ce2001200dc057003603d408d80448037015c0ef801b050a03547ff401b80ae0004334801b03ba012c0228ab7099a0092025c01b00ae000433483a503ba0364025837f010602040008949126e19bc4a5405780360b9c02b89a303fa247a02bc1dd13a5012e0ee80248037012426080fd00ae006c1d280830cb22894042838703be078400c803d008a0b0c17382e1099a08540254085820e072c05740838f6a4a2202bc01b074a0fd495684c10f8610547768411058601242ee87b30cb22894083903f00970774025890f129224dc4a58057085d012e0ee804b13f227ec4f5864d079a1bf426689f48097286c0a080b117c9006e1d283f50036104407c801b000219a40ef81e1076e0e940ee804b003201a404182871cda020449b930301de2f4a041c38703be078402885e500ff1584024404b800219a4006804509962ada00dc1df05220b9c15382ab05c221bc0ef81e100a2064c0ee801b09a6012c041807f0996088a03fc44900fe2f3c5f6862d20a1020e0ee814680ff07740a38b7e80fb3d2c7b08ff51c1501ee175812c800b00144cb4071800a263a037c00512b5019e050811718d9016e05e8f9a801316dc7dc8008809b13343e4403f873e05ca016c03f00dd002683084d920c213340049061005628a42ae85c50b6e177c3dc807f00060774234862b0cb201ac0268695005a28940cb805b0c9a3c2c03382f5097e12dc292405b94de2a3454f8a4106ee016a016ca25005a19342a78f6e805b2d545ae8b09068a00b2026c6910d2a41a40818f811ea2095c7ba4017802e0132037cde302123942004d061099a0022026c63108363cbc3a88f88802f1bfc454841b1ee21d5c7984009800641840048fe317e24bdc2698096801300ac51481dd20c217142db876900063f8c97b84a30b3613dc2ae834107c600241dc871505be12bc11884d30c4d002603e807b00fe41847f185b707c6000c0158a2900120b7c25787e9014617142ae834104620ae4334807106e207743b492f70946166c27b88c325a604fc02680170e7a01bc161808d131901be304806f15ae289404a8b410e0e0262037c50711a2217c16c8405077e28d200bc34d05f2085c55d806f144a005c228407d80f601fc8308fe30b6e0f8c001802b1452002416f84af0fd2028c2e2855d068208c415c866900e207743b492f70946166c27b88c30156013403e873d0106024c042408d8a9e05da042ca250d4619344648877010a1c1c4588b32810b382c0848e7480fb0be410b8abb00de1c1c564407b80fe00ac51490610b8a15741a083e300120b7c0018fe30b6e12bc118866900e20dc40ee876925ee128c2cd84f7118602ac9698153027e013404282bf00f60fac046873d00fa101442d87d9144a1a8c04a8ad6811b00ac51484af04621574048865f011902164bf8969130a19342a787071edd005e3a987471cde04247024009a0c24b4c03881bb07c63f8c2db802b145207742e2876900064bdc251859b09ee230c09f855d068201342ef86ff04d60a8c03f8009002e1cf407b84c1010a024e161834702ed0216042809315ae289404a8099830a0cfc5a04093944a19342a78dfd021239a2042d1d7010a020e56b8b5f012a2d4200bd2d3005628a497b81530b8a15741a083e30ed20be404182f925ee08a455d80851459002603f9061054609ac0158a290aba17142db85df0efa1bfc969807103760dc41f18fe303ba1da400192f70946166c27b88c302a604fc1a0804d01221cf426680ab002e00241f282bf00f601f4202809310b21f5c512864d0a9e1d8a03ec98d00fa02562a787231c0a3dc422d8f4481272b5c19f896e810b02145124091805628a42ae82f90106023617c8229157625044a480858c9a1142041c5b703ba1acc266825d019901fe269906080f725844ca899d067a25ca004c955130a260403d800880fb05244bc407b93121c8c4ba4071a0c2)))) (q (q (ReplayFast.packedGroup 6 0x37fa01cc0490b2616142c683bb0b2e03f401c80b5000e01242ee85610902268c0b28bc1034e317205ac049007217743b6876b000e15842ad848109d6268c05a80c721ae02f45de807903fa053a05eca290ed6076c0d3819d18b602f46414039809200e496c858503ee268c02485dd0ed2001c240847f178206740d88c871a3e423c3fa90f31b5900e602485dd011a04942c281f903ee00e43b4851f213e44d434a80c5134503f62ef84d3025103a60888809009103160358c8081470fcc7cf91ea80e7187c87f401980a20064037804f134628a407480270202026c32c80f50ace37f2037c0510032268c0278027020201cc04d865901ea373c707819f00dd01ce080805100923d4c4c18019134616dc013804f0cb2171407a80ff0bbe37f420781b51bcd01c60b78a73014229c200cc0491ea6212401c80cf02020f540ee8003024a4b6401581530946134c34a85c5081e102c2ae804f025200fc15684c7014605f400c81d300c608d407e4027809201cc0808f53025a268c09285dd022e01c420481bb005616dc09285d70bba3d4c0a992d9000621241ea81dd099a134c3f48007004d01c609689a3020201cc01585b7024a177408b800d0bae21247a980390006128c96c83d503ba074c0be80c50146134c00381292026131c2058070825b134c03b411780560e1488540cf8202013c08b80cf0091045e07285bd07aa1e143b4810103ba01244248f53072e000c97b8599013a244c5c983f30b8e177c26984b1025a23cc2b38c41026e14da072c7b3009103167f591e3063e0314099909f0032060401540bb80a200fa03dc0e51291011e08b89de807f01242ae84cd011a060c0a28383065e4b6432388d3066a074c26c8033258a016c01086590886018405d85e10c060c3403d90a3007e2aec023414580921574266808d030605140e98419205a4b142db800900060f546fa4145809202341c28009020504ae09589370422252207ec0f500d603f20a0cf431eba02cc7b7413d838603ac7a740438086381a078cf2505b63c6a014c4db1bf6049401480f11e7a41ac7b2813d0cb100a60148109021e3c047338e3d007a3cf483590211ec904f60788f3d09ca04ee060894281e303c47b284cd204d03c6156843921763b2471e8f6904c224dc40480f10082410c74e40f18852139408e40b79326246c05b895e816b02d44d140138026025a001d2d9000503663d689a081af036406b40678276019c07881e91e7504ee7a08f6d01663d6a09ad0131e6904be0128de0825b459c2b341298bb60d2a066c0cd025207a42528dfe825337e40e18f5a819b38247b680cd1ebd046670a8f691fea3d5208ac1131bfe37bc12b8e088227044c7a081c31e91044e83580eb1ed903ce0798df91bfe02b46f740f381e63d040668f3a81e703ac7fa8f5a81e3019c7a440e3812235f206ac1331b01032609684ee817b2fd40c640a98152069c0ca8dd0815302a473f40a7809e1962033c257015a3d7a032c5530191017671b80ad1c7d011e07980f10166095c77d40439c1e095c6f9402f805e397c73180b31cd100be0178e5d04ae3992017c0ad03d2398200ac0f92455003600680470226043408a804909b2133426981010cb203d46de805b1c39003600680470226045402482c30052040445f85c709b2133418280510cb203d400a805d1c7e48842608134802b22fc0339085171600bc06f8179175a073c00883f5070e0f4c05380d501c6131c183852c801b011c08981150092040400680150086014496284d900bb196407a8db080a3134c02440438072133484240158092011c00684d30226043408a8049058600a408092c51b5e06dc00a91830cb2010c1c384e50dae04a406f40159b7a07a412b80f51b7236dc3da84bf22261ba2006c0470226043408a8049058600a40808015001a01740b48387259a454c04e87b300a2196472d865b1c61014600a801300a236bc26f80bc80bb011c014805d00ca074c1c38cf8808f043408a8049058600a408081dd07aa3d4c42481250b6e4b64015815300061ed43d9806b0b8a04bc34a83f5082203e40dd8bb90076370408c87d11dca0ac424184df0956375c70b8047008637c40b08e0a827304c471f81359c7602b471b4131826238d40598e38826307a412b8e32824f34f400b402980fe00a4024402b805628a2014c0290586049c0e585dd0139049e26c8126825341941e983ab0a61049e08a865901ea03fe2ee8e0e81cb049c53e403d807a12ac84240298052039407f4029825200a2097c14d15860b1c558412d8e4e1c845a7412b82560b5416b8aa88257054457141298406274c08080e520c1049e10189f8824b16dc01591871451048e1e783cd13d504861e9880e81f3012426980ef823e012407780f901060e1c0e28f5306e233844e98a1f145e3f3c38288e90fae0d1c3b1411f809e28b207cc049099a012426d80ef009e19640248385039628a407c87ad047e034c07a81db1ee10476670894881f3072c02480ef009e0d6432c8387038a1a5408f83590d2a1b447a9805b145219644ff811d01a639c407c894920d233847b740f981f2041471f80b31c69047e21e823f0185047634a8659218a030a08dc5f5230d045e495820314ed042e74b81e51c6d03be077808d0205041e6c88e348207247c07fca230406274a07ecf4b1ede) (ReplayFast.packedGroup 6 0x266041804f013102a600d8387010601aa04cc003004e0064348812e8077006c1c2815901b60e1c04181bb0a561a54043800d0076103c061409380a203d201dc69500d63a2401d84ff1ded021e046891e8037026400d80fd0126068200dc15903aa074c0c0809902ba078401c8051066a021c00d409982b2074c0ea8083017a1a5402887c9034a036a049c0bd02b207540e9818102ba078401c8051010f0cd406d81452025020605b80810caa02c45094081816e19545894039874e00e203ac4f90acd017e028865880bb36d472181c31c91011e218813100b901060f78040808b01140238d5d01d634a2023c1c320d63492022cbab174e095c5cf401d803a011c02f80cd028e3e142528f68808304b40ad87c9008212ac2509267069617ac022813702b213ea02fc05f003a03cc0a38118808f00740238075029a19640664075803a011c066902701e5011e0a38e14808b010409b8fb702c5007600e80a7083a04540228e09028e02f402784bf013203045784045a0d6011408484c11ce50116835808d083a02f40238942803b02f400e80451ae634bc30686de808b007403a84b7010210d419d8189204e3db402286dd1f010206027801d0cb23d2202fc60d008702f4213401d803a37bc0218e11017a10d2022c0bd22aa1f2405c404380861d4c6ff40438102148402187c90152014a021c0810a322ec403a8044803b010c02f801d010302f419d406182a612dc1a5401d803a148405e87c90151017e021801d038602f43e480b51d4100760e1805f21763b2c1568e41098202f40268e6b086a3a8400e80871ee9017e05e80539346056419d40438c92044c0a38f54806301fc0e84029828e3e3200fc031003e00a2018c01f1f0900a67c886bb1e29007e00f86b70d7a3c5a00fcf870d723c3a00dc043027a3dcc8358f46802b00a400a80b3094a37ca00ace0f1fea3d3a000c0250001001e36d808d00a6001c34880e505f1001e0298659002a051c21c80db00360514334800700620394207861f03a6004c09a8d291aba03ac00f4031828e10e432c801b000600c2029c659002a051c21c801b0042014c00181030036051c32c80150872008402983d323d6003448f40538d2203940954021818a3bd478180eb1bbd006e07a80150cb2051c04689a301ba37f403b891e802b023432c8147002a008404d80ef04f6020400b40158042260c0a3809b002a05c402f86070cb2045c13d80ed012612ec094805300360182049c6590c0e051c01080ed1306026c077827b022e0abc049814f01ca187c6c68017020e02ec39e40ed813603bc08b8431096e002c09483b3075a3f040784093813600540b8865900c1008604d80ef0c0e19640a3811703a200cc962802100c60abc0768d21145200ac00980930062041e0a780e5014a1a2a076c589020e053c07280ed1dda1a42083c009006103c602f8011012d012e390804a8113022479480ad1e3d022621880b3035501ee2ca8d2080c301ec1a38ce102823a7c2818f3e808f03047a4403180f6011c1a38ce101823cfa009c04f01e9002e01880f101f205640b0805f00c602240308d21007e16040a4800b00260d1c7ac400b820e042c12b8eb100163b42085c14b1441041e78d82571e4500c607880f902b20544047803100660744083810b1d163a3c05382571d21042e0b881af035a14ac0858f1d0e9a3c82085c4ff1c5a079408541af835e029c78f41af814e13fc794410782b203e40a8803303a200c40b8808f007e03c40d78fef0a56029c0da8107036606dc76d89f1068613fc7b841b783ca13fc71f41b389fe042c0f2874f1c89042e06080bd13e9041e0b8810b0eb23b4c08381b31e89042e0b88f4d021606cc76a41b5836e06f412b8e99036a3a0a0decea3036a3a120dbcea51d0e06d61a18a2083670d0c4f841af82b2023c01981af068e3a6a0d7c15901e200c401981af0366079427f8e38836700cc018817113a506be0b88e93196238ca0d6cf1b1e4613fc7464151811a014404b414b86423ad2078c159011a07ec20e80f902a23c8c07881ad029618843a98f26835b02340fd80f9006e227472982ad1c56041448f415185b602340fd803702a206b401f800f012e05f40308eb700163b620d6c08d011248820a8c75905b6056404681fb006e3d6423b8fb30eaa3d72009c6590a6618dc0b0815101ed003e007801283573c740f48f1a834f1d5c3aa8f3e80e71b5403941a58a56005a093c011085101263218126805300a402440d981b20122001c003009104a60948048815702ac0244125824a012208dc11b0091068e1ac8048810b02140244009801201220a1c1430091011602280488107020c02441a1a30e0122026c04d009106761cb80488333124c024419786a6012202cc0590091063e3948048831b3d4c02440e781ce01220c4c38d0091061e4898048830b4b0c0244183a59a01220bfc37f009105d6424804882e708540244171a27601220b5d0d7009105a63c3804882cf127c02441618b8a01220adc5d5009105662ae804882ab156c02441538b8e01220a8c7a90091053e3d68048829b1394024414b89be01220a4c5df0091051e2ee8048828b176c024412d8bb2012208bc5d7009104462db804881ff16d402440fd8b660122062c0c51de641ac6ee40c58386095c6ec40bd899a012205ac1ab034e)) (q (ReplayFast.packedGroup 6 0x3c00f8dc28007005c0098021004a067400380c70006002408f815519c2383a014c01513a500860288021002e029c7078ce10051005e0288193002d000e04880028053064c00d40138026288a013c0191fed0096013808680330064043402180ee021a00fc08d0c2900760bb80868037013c8488086802f023404d401583fa021a009c209010d00461018086801f0434043400d811a0e040538f29033e06c40d48ebb1bfa260c74f400b828e036a004c04f2411000604680010011000e001808d000a0654514816f071607f44ed80cf00e1000e000818b0e7e014400280dd1d7a051c00140058002268a001c0bd00a20014761800f1d7e000c75c80b3094a0032001c12d0006321464380610016459c03a80631aa9003e0028ec304ae070c006ceb30da2374a005cdd300a2070c8358ebf1d66002c05e809f00a5002e0018467008241ac759400782a60662001c08d000200240814001801a00040278003029e060c06c869500d60f4c05e8691004a3e52001c0070006003c000808d0016001c027814705e60272007c1470241000e003800300fe004a001c00700fe013c32c8003000e1cfc0488028801b001c03f800d0026000c0b4818501221cfc0728f8c80030234005800700fe000c0278387070a1964000840f080e1034179800f01fe05a40bf8271012a03d400b400f870e001c0278001081e01fc07a869500d619647c54001809e001c1c28003025a056c007823f0e8205ac3e7816702d2063c2f784b9017a0004829400f800e056c0a3812d009e01fc32c80ef070e016400780e702fe061c151826b0c2201541d685f30de612dc00a400f800e051c027807f0cb203bc1c283870016000c00d8e57003a00440078439003d0076046800700fe0e1c077801c80370234003804f00fe0e1c07786590036004400ec4c10d2a247c035802c8037001c03f804280170fd4027800b01ca3d9c95f80bd02e5005e39f80e2801702f400540118d2a01ac07a807c801f1cfc34a80c9015e3e2470d84a51ed50036003807f014d002e027800700fe002c3488025003a072c0a3809d046a004c7c2400b800e051c7b340078346014400380bd0015001e810800680170234001802b001a003c05f80070016023417089fe801f002c046800d0982000c015805b0da204e2006c00f00160234001802b000e016c0278087002e0034862806308660cb41b6861f000e002c07c808d0006013c04b92c503a200441f991ad06ce0b041d0828d05e5005e368800a801f002c04684c3097e000c015800700b6021c11a86d1001b00bc0828138800f023448f80bd000e000c005808d01f20274514814f005605e406f83d323d61cfc00684a901ae1b347744007801e000c005808d01f20274015804f002e023c01a80330cb2001c14481d1017e000c00580f9013a28a4018813907e647ac1d08fc0802f000c00580f9013a28a4072804f002e001c0cd801b01a60094720401b8006002c04680f9013a28a40a780e50056020402b8123014246ac28b40178016000c07c809d029e006c00b80370e7e00340104037801603e404e80e5009e26fc34a8e2f22520924051403181ca013c348814f00061cfc0068e290096389a00bc0030016023407c809d1452053c072802b009e00c41e9819b23d601cc13c873f002d00c604080570246028428b813f02da00c200dc00b0006023407c809d029e00ac052801b001a008405f83d30a6a094a010ce291c4a1d44711401b8006002c07c809d029e02942f383f302f6028c04580fb202d003e0058037000603e404e814f08ee10ac0528337006e11dc2158617002d002e007800b00360e144df879903aa03540e9401b817a003c00d81cf00a21f2200dc00f017a000c0288126801f002c002800301b6006c0a78117028a014425b8045065a003c1a581d30196455403680a30321006e028800b013a001406d8cd3001f013c002808d00160e14010800d023a000c11f80791e9a38340758f70801701440a9819700060014005832d001e052420781d503a604cc8aa806d1e6a06442f785e704321c4400b400f8006054c0cb8005097e05140b3800f03a6012479a400f800a054c0cb8003070e08fc34a80c28017000c05e800501b6002c0a28435084e01340ea83850f9e030a005c0bd000a036c0a98003010a052420781d50506496c0528016800b013c02f4003809e017c00d800b086202f40ac808d000a04440c683d5024a000c3e881b900a200fc03d85e0800b02ec028801b007203e40058431017a0564046805b008e0014082802f13fe3bb41114005803603e40ac808d0072002c00980bd00b60224041803d000a00ec09d81a6800b060c0ac801b011a003c01c80f9001610c402780bd0106058469e80e101ee019c0be905f0dd6001201dc431007500f6218869520d200ee7a580ad028100e605e84770da1006e043808300360e1c1c2800d007202a401d920e8073006c1c3808300d6020c00d83870d2a01bc08080390076382c08781091c9200f473a403b809e024a01cc039007602ac00d8083070a02f41c3808d06e2250c2d3813f1276252c927893c807302a401d80ab0036020c0ac80db070a02f41c3908f011a00e4027800d013202c420784070286046c94d84c1016a09bc02880f500ba041473a40b581be0342058c15900360e1400680510041) (q (ReplayFast.packedGroup 2 0x5400d8a3113ce3384381800d00ca276a004c5530026000c00c80170012051c00e4009817a004c001800702be055c0ba8017004603a403480511b42029c005400780a203740098007004a004c00180e5002e1a5403581471c05001e0c981648007064c00181650006005c0098193004a00640138de507ea) (ReplayFast.packedGroup 1 0xa288c00180070002268a003c01113a5001600280038026000c0c680288007000c0a3805101ba00240038013000603940a7813f0326)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34694 : (runProg 6 (evenMask 217) (s34694,get4 s34694 0) p34694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u42 := (R (R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84) u106 106)
  have good : Claims4 f s34694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3424,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z790 16),Z5093,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,Z6106,Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z6865,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3708,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1138,(R (R Z5267 u15 15) u79 79),Z1138,Z1138⟩,⟨(R u104 Z1862 104),Z6284,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2774,(R Z7187 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z353,(R (R Z4734 u15 15) u79 79),Z353,Z353⟩,⟨(R u93 Z1286 93),Z5427,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2152 42),(R Z6490 u64 64),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u60 (R u42 Z2949 42) 60),(R Z7659 u64 64),(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨Z547,Z4850,Z547,Z547⟩,⟨Z1440,Z5956,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R Z6670 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3197,Z7834,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84),Z927,Z927⟩,⟨(R u42 Z1730 42),Z6156,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2576 49),Z6911,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1172,(R (R Z5309 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u104 Z1951 104),Z6382,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2818,Z7273,Z2818,Z2818⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4769 u15 15) u79 79),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1344,Z5526,Z1344,Z1344⟩,⟨Z2224,Z6534,Z2224,Z2224⟩,⟨(R u60 Z3005 60),Z7695,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4906,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1485 93),Z5992,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),(R Z6698 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5218 u15 15) u79 79),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u103 Z1808 103),Z6194,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z7017,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,Z3823,Z276,Z276⟩,⟨Z1200,(R (R Z5335 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6416,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7386,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z460,(R (R Z4789 u20 20) u84 84),Z460,Z460⟩,⟨Z1368,Z5649,Z1368,Z1368⟩,⟨(R u60 Z2248 60),Z6574,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3049 u124 124),Z7749,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z600,(R (R Z4942 u20 20) u84 84),Z600,Z600⟩,⟨(R u29 Z1502 29),(R Z6028 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6745,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R (R Z5241 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1846,Z6242,Z1846,Z1846⟩,⟨(R u113 Z2713 113),Z7131,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z298,Z3868,Z298,Z298⟩,⟨Z1229,(R (R Z5368 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u104 Z2068 104),Z6454,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2883 104),Z7616,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z506,Z4812,Z506,Z506⟩,⟨Z1404,Z5752,Z1404,Z1404⟩,⟨Z2286,Z6634,Z2286,Z2286⟩,⟨(R (R u60 Z3077 60) u64 64),Z7784,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5067 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z6074,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6824,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z794 16),Z5132,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1639,Z6122,Z1639,Z1639⟩,⟨(R u113 Z2549 113),Z6869,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z3715,Z176,Z176⟩,⟨Z1144,(R (R Z5279 u15 15) u79 79),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6350,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2780,Z7235,Z2780,Z2780⟩⟩,⟨⟨(R u16 Z358 16),Z4738,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1307,Z5460,Z1307,Z1307⟩,⟨(R u42 Z2159 42),Z6498,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2965 42),(R Z7672 u64 64),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z560 u79 79),Z4858,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5964,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),Z6678,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7840,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6164,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2586 49),Z6980,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z244,Z3774,Z244,Z244⟩,⟨Z1181,(R (R Z5316 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u104 Z1962 104),Z6390,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2822,(R Z7291 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4773 u15 15) u79 79),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1350,Z5547,Z1350,Z1350⟩,⟨Z2231,Z6546,Z2231,Z2231⟩,⟨Z3011,Z7712,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4924 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1489 93),Z6004,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z6708 u64 64),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z988 u81 81),(R (R Z5223 u15 15) u79 79),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1818,Z6206,Z1818,Z1818⟩,⟨Z2628,Z7024,Z2628,Z2628⟩⟩,⟨⟨Z285,Z3827,Z285,Z285⟩,⟨Z1205,(R (R Z5341 u20 20) u84 84),Z1205,Z1205⟩,⟨(R u103 Z2029 103),Z6428,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2871,(R Z7538 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4795 u20 20) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1383,Z5693,Z1383,Z1383⟩,⟨(R u42 Z2253 42),Z6582,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u60 Z3055 60),Z7754,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z607,Z4981,Z607,Z607⟩,⟨(R u29 Z1507 29),Z6040,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),Z6759,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1120,(R (R Z5247 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u104 Z1850 104),Z6254,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2734,Z7152,Z2734,Z2734⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3876,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1236,(R (R Z5377 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u104 Z2073 104),Z6466,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2888,Z7636,Z2888,Z2888⟩⟩,⟨⟨(R Z510 u106 106),Z4827,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1409,Z5810,Z1409,Z1409⟩,⟨(R Z2293 u124 124),Z6644,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7790 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z5072 u15 15) u79 79),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u29 Z1555 29),Z6082,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6839,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 (R Z798 u15 15) 16),Z5153,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R Z1653 u80 80),Z6134,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),Z6875,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z3733,Z185,Z185⟩,⟨Z1148,(R (R Z5284 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1930,Z6360,Z1930,Z1930⟩,⟨Z2784,Z7242,Z2784,Z2784⟩⟩,⟨⟨Z365,Z4753,Z365,Z365⟩,⟨Z1322,Z5477,Z1322,Z1322⟩,⟨Z2198,Z6512,Z2198,Z2198⟩,⟨(R Z2994 u124 124),Z7679,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4872,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1469 29),Z5976,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6683,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),(R Z7845 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6989,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z261,Z3800,Z261,Z261⟩,⟨Z1190,(R (R Z5323 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1968,(R Z6398 u64 64),Z1968,Z1968⟩,⟨(R u103 Z2833 103),Z7353,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4780 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,Z5598,Z1355,Z1355⟩,⟨Z2238,Z6554,Z2238,Z2238⟩,⟨Z3038,Z7721,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4931 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1493 93),Z6012,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z6725,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,Z6214,Z1826,Z1826⟩,⟨(R Z2675 u124 124),Z7115,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z290,Z3832,Z290,Z290⟩,⟨Z1215,(R (R Z5353 u20 20) u84 84),Z1215,Z1215⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6436,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2875,Z7588,Z2875,Z2875⟩⟩,⟨⟨Z480,Z4800,Z480,Z480⟩,⟨Z1393,Z5713,Z1393,Z1393⟩,⟨(R u42 Z2257 42),Z6590,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u60 Z3062 60),Z7760,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z614 u80 80),Z5011,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),Z6052,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z6774,Z2435,Z2435⟩,Z3327⟩⟩,⟨⟨⟨Z139,Z3647,Z139,Z139⟩,⟨Z1125,(R (R Z5256 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1854,Z6268,Z1854,Z1854⟩,⟨Z2750,(R Z7157 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨(R Z1249 u84 84),(R (R Z5386 u20 20) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u104 Z2082 104),Z6474,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u113 Z2921 113),Z7643,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z533 u15 15),Z4836,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1413,Z5859,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6654,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,Z7821,Z3158,Z3158⟩⟩,⟨⟨Z715,(R (R Z5076 u20 20) u84 84),Z715,Z715⟩,⟨(R u29 Z1568 29),Z6090,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z6845,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3495,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z906 u17 17) u20 20),Z5192,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1657 u80 80),Z6146,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),(R Z6880 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3760,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1160,(R (R Z5303 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z1947 u40 40),Z6374,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2796,Z7255,Z2796,Z2796⟩⟩,⟨⟨Z382,Z4758,Z382,Z382⟩,⟨Z1330,Z5505,Z1330,Z1330⟩,⟨Z2217,Z6522,Z2217,Z2217⟩,⟨Z2999,Z7685,Z2999,Z2999⟩⟩,⟨⟨Z568,Z4897,Z568,Z568⟩,⟨(R u29 Z1474 29),Z5984,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6690,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3245,(R Z7852 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,(R (R Z5211 u15 15) u79 79),Z979,Z979⟩,⟨(R (R Z1791 u33 33) u39 39),Z6186,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2604 113),Z7002,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z268,Z3816,Z268,Z268⟩,⟨Z1196,(R (R Z5328 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6408,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2844,(R Z7369 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4785 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z5615,Z1359,Z1359⟩,⟨Z2242,Z6562,Z2242,Z2242⟩,⟨Z3045,Z7735,Z3045,Z3045⟩⟩,⟨⟨Z593,(R (R Z4936 u15 15) u79 79),Z593,Z593⟩,⟨(R u93 Z1497 93),Z6020,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6739,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R (R Z5235 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1833,Z6224,Z1833,Z1833⟩,⟨(R (R Z2679 u84 84) u124 124),Z7125,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z294,Z3861,Z294,Z294⟩,⟨(R Z1223 u20 20),(R (R Z5361 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z6446 u64 64),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2879,Z7599,Z2879,Z2879⟩⟩,⟨⟨Z496,Z4804,Z496,Z496⟩,⟨Z1400,Z5745,Z1400,Z1400⟩,⟨(R u60 Z2262 60),(R Z6598 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3072 60),Z7776,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5060 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z6062,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u104 Z2472 104),Z6819,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3335⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3674,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1133,(R (R Z5262 u15 15) u79 79),Z1133,Z1133⟩,⟨Z1858,Z6276,Z1858,Z1858⟩,⟨Z2764,Z7165,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z336 103),Z3884,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1253 u84 84),(R (R Z5417 u20 20) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2122 109),Z6482,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R Z7651 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z537 u15 15),Z4845,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u60 Z1423 60),Z5915,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2308 45),Z6662,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3182 u64 64),(R Z7826 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5084 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6098 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6851,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z791 16),Z5098,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u16 Z1623 16),Z6114,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2530 49),Z6866,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3710,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1140,(R (R Z5273 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u104 Z1863 104),Z6288,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2775,Z7217,Z2775,Z2775⟩⟩,⟨⟨Z354,(R (R Z4735 u20 20) u84 84),Z354,Z354⟩,⟨(R u93 Z1292 93),Z5430,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2156 42),(R Z6492 u64 64),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u60 (R u42 Z2958 42) 60),Z7667,(R u60 (R u42 Z2958 42) 60),(R u60 (R u42 Z2958 42) 60)⟩⟩,⟨⟨Z548,Z4854,Z548,Z548⟩,⟨Z1442,Z5958,Z1442,Z1442⟩,⟨(R u109 Z2315 109),(R Z6672 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z7835,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84),Z929,Z929⟩,⟨(R Z1735 u33 33),Z6158,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2577 49),Z6971,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1175,(R (R Z5312 u15 15) u79 79),Z1175,Z1175⟩,⟨(R u104 Z1954 104),Z6384,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u103 Z2819 103),Z7276,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z391,(R (R Z4770 u15 15) u79 79),Z391,Z391⟩,⟨Z1347,Z5528,Z1347,Z1347⟩,⟨Z2225,Z6536,Z2225,Z2225⟩,⟨(R u60 Z3006 60),Z7698,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z573,(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84),Z573,Z573⟩,⟨(R u93 Z1486 93),Z5994,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),(R Z6700 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5220 u15 15) u79 79),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u103 Z1809 103),Z6196,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),Z7019,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z281,Z3824,Z281,Z281⟩,⟨Z1201,(R (R Z5336 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6422,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2867,(R Z7387 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z462,(R (R Z4790 u20 20) u84 84),Z462,Z462⟩,⟨Z1369,Z5662,Z1369,Z1369⟩,⟨Z2249,Z6576,Z2249,Z2249⟩,⟨(R Z3050 u124 124),Z7751,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z601,(R (R Z4948 u20 20) u84 84),Z601,Z601⟩,⟨(R u29 Z1504 29),Z6030,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),(R Z6747 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1116,(R (R Z5243 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1847,Z6246,Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z7138,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z299,Z3873,Z299,Z299⟩,⟨Z1230,(R (R Z5369 u20 20) u84 84),Z1230,Z1230⟩,⟨(R u104 Z2069 104),Z6456,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2884,(R Z7617 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R Z507 u106 106),Z4815,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1406,Z5757,Z1406,Z1406⟩,⟨(R (R Z2289 u106 106) u124 124),Z6636,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7785,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z671,(R (R Z5068 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1536 93),Z6076,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),Z6826,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3458,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u16 Z795 16),Z5137,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1641,Z6124,Z1641,Z1641⟩,⟨(R u113 Z2550 113),Z6871,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,Z3716,Z178,Z178⟩,⟨Z1145,(R (R Z5280 u15 15) u79 79),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6354,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2781,Z7238,Z2781,Z2781⟩⟩,⟨⟨Z359,Z4745,Z359,Z359⟩,⟨Z1309,Z5462,Z1309,Z1309⟩,⟨(R u42 Z2162 42),Z6500,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2979,Z7675,Z2979,Z2979⟩⟩,⟨⟨(R Z561 u79 79),Z4859,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5966,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z6680,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,(R Z7841 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),(R Z6166 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2587 49),Z6983,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3793,Z247,Z247⟩,⟨Z1184,(R (R Z5317 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u104 Z1963 104),Z6392,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u103 Z2823 103),Z7334,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4775 u15 15) u79 79),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1351,Z5580,Z1351,Z1351⟩,⟨Z2235,Z6548,Z2235,Z2235⟩,⟨Z3012,Z7715,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4925 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1490 93),Z6006,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z6710 u64 64),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R Z5224 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z6208,Z1820,Z1820⟩,⟨(R u60 Z2636 60),Z7029,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z287,Z3829,Z287,Z287⟩,⟨Z1209,(R (R Z5342 u20 20) u84 84),Z1209,Z1209⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6430,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u104 Z2872 104),Z7547,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4797 u20 20) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1388,Z5694,Z1388,Z1388⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6584,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨(R u60 Z3056 60),Z7756,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z611,Z4991,Z611,Z611⟩,⟨(R u29 Z1508 29),Z6046,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6763 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1121,(R (R Z5249 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u104 Z1851 104),Z6256,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2743,Z7153,Z2743,Z2743⟩⟩,⟨⟨(R Z323 u39 39),Z3877,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1241,(R (R Z5378 u20 20) u84 84),Z1241,Z1241⟩,⟨(R u104 Z2074 104),Z6468,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2893,Z7637,Z2893,Z2893⟩⟩,⟨⟨(R Z511 u106 106),Z4828,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1410,Z5813,Z1410,Z1410⟩,⟨(R (R Z2294 u106 106) u124 124),Z6648,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7794,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z688,(R (R Z5073 u20 20) u84 84),Z688,Z688⟩,⟨(R u29 Z1557 29),Z6084,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6841,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z5163,Z883,Z883⟩,⟨Z1654,Z6136,Z1654,Z1654⟩,⟨(R u113 Z2554 113),Z6876,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3756,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1154,(R (R Z5299 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1943,Z6362,Z1943,Z1943⟩,⟨Z2785,Z7248,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z367 16),Z4754,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1323,Z5479,Z1323,Z1323⟩,⟨Z2199,Z6514,Z2199,Z2199⟩,⟨(R (R Z2995 u106 106) u124 124),Z7680,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z565,Z4874,Z565,Z565⟩,⟨(R u29 Z1470 29),Z5978,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z6684,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),Z7846,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5208 u15 15) u79 79),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6180,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2591 49),Z6992,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,Z3810,Z262,Z262⟩,⟨Z1192,(R (R Z5325 u20 20) u84 84),Z1192,Z1192⟩,⟨Z1969,(R Z6400 u64 64),Z1969,Z1969⟩,⟨Z2835,(R Z7361 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4782 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5599,Z1356,Z1356⟩,⟨Z2239,Z6556,Z2239,Z2239⟩,⟨Z3041,Z7725,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4932 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1494 93),Z6014,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6726,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R (R Z5231 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,Z6216,Z1827,Z1827⟩,⟨(R (R Z2676 u84 84) u124 124),Z7119,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z291,Z3854,Z291,Z291⟩,⟨Z1216,(R (R Z5357 u20 20) u84 84),Z1216,Z1216⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6438,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u104 Z2876 104),Z7590,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z486,Z4801,Z486,Z486⟩,⟨Z1394,Z5715,Z1394,Z1394⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6592,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R u60 Z3066 60),Z7761,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),Z6054,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6778 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨Z1127,(R (R Z5257 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u104 Z1855 104),Z6270,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2754,Z7158,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z330 103),Z3881,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1250 u84 84),(R (R Z5407 u20 20) u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2083,Z6476,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7645,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z534 u15 15),Z4837,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1414,Z5865,Z1414,Z1414⟩,⟨(R u45 Z2302 45),Z6656,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3179 u64 64),(R Z7822 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5078 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),Z6092,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6847 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3496,Z35,Z35⟩,⟨(R (R Z907 u17 17) u20 20),(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1658 u80 80),Z6148,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),Z6881,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3761,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1165,(R (R Z5305 u15 15) u79 79),Z1165,Z1165⟩,⟨(R Z1948 u40 40),Z6376,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2810 u39 39),Z7258,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u104 Z383 104),Z4766,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1335,Z5508,Z1335,Z1335⟩,⟨Z2218,Z6524,Z2218,Z2218⟩,⟨(R u60 Z3000 60),Z7688,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z569,Z4899,Z569,Z569⟩,⟨(R u29 Z1477 29),Z5986,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z6692,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,(R (R Z5213 u15 15) u79 79),Z980,Z980⟩,⟨(R u103 Z1796 103),Z6188,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),Z7003,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z269,Z3818,Z269,Z269⟩,⟨Z1197,(R (R Z5329 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6410,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2847,Z7377,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4786 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z5623,Z1360,Z1360⟩,⟨(R u42 Z2243 42),Z6564,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3046 u124 124),Z7736,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z594,(R (R Z4938 u20 20) u84 84),Z594,Z594⟩,⟨(R u93 Z1498 93),Z6022,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6741,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,(R (R Z5236 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1834,Z6228,Z1834,Z1834⟩,⟨(R (R Z2680 u84 84) u124 124),Z7126,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨(R Z1224 u20 20),(R (R Z5362 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z6448 u64 64),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u104 Z2880 104),Z7612,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z497,Z4808,Z497,Z497⟩,⟨Z1401,Z5746,Z1401,Z1401⟩,⟨Z2273,(R Z6600 u64 64),Z2273,Z2273⟩,⟨(R (R u60 Z3073 60) u64 64),Z7777,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5061 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1532 93),Z6064,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u104 Z2475 104),Z6820,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3337⟩⟩,⟨⟨⟨Z163,Z3675,Z163,Z163⟩,⟨Z1134,(R (R Z5263 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1859,Z6278,Z1859,Z1859⟩,⟨Z2769,Z7170,Z2769,Z2769⟩⟩,⟨⟨(R u103 Z342 103),Z3885,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1254,Z5418,Z1254,Z1254⟩,⟨(R (R Z2133 u97 97) u106 106),Z6484,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u113 Z2939 113),Z7653,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z541,Z4847,Z541,Z541⟩,⟨(R u60 Z1426 60),Z5935,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2310 45),Z6664,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3183,Z7830,Z3183,Z3183⟩⟩,⟨⟨Z722,(R (R Z5086 u20 20) u84 84),Z722,Z722⟩,⟨(R u93 Z1592 93),(R Z6099 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z6855 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z792 16),Z5101,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1628 u64 64),Z6118,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2531 49),Z6867,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z172,Z3712,Z172,Z172⟩,⟨Z1142,(R (R Z5275 u15 15) u79 79),Z1142,Z1142⟩,⟨Z1864,(R Z6290 u64 64),Z1864,Z1864⟩,⟨Z2776,Z7220,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z355 16),Z4736,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1293 93),Z5434,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u42 Z2157 42),Z6494,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u60 Z2959 60),Z7670,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z558,Z4855,Z558,Z558⟩,⟨Z1445,Z5960,Z1445,Z1445⟩,⟨(R u109 Z2316 109),Z6674,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,(R Z7836 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1754,Z6160,Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z6975,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1179,(R (R Z5313 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1957,Z6386,Z1957,Z1957⟩,⟨Z2820,Z7281,Z2820,Z2820⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4771 u15 15) u79 79),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1348,Z5532,Z1348,Z1348⟩,⟨Z2229,Z6542,Z2229,Z2229⟩,⟨(R u60 Z3008 60),Z7699,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z574,(R (R Z4922 u15 15) u79 79),Z574,Z574⟩,⟨(R u93 Z1487 93),Z5996,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6704,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3293⟩⟩,⟨⟨⟨Z87,Z3570,Z87,Z87⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5221 u15 15) u79 79),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u103 Z1810 103),Z6198,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2616 113),Z7020,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z282,Z3825,Z282,Z282⟩,⟨Z1203,(R (R Z5339 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u103 Z2019 103),Z6424,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2868,Z7390,Z2868,Z2868⟩⟩,⟨⟨Z465,(R (R Z4793 u20 20) u84 84),Z465,Z465⟩,⟨Z1370,Z5670,Z1370,Z1370⟩,⟨(R u60 Z2250 60),Z6578,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3051,Z7752,Z3051,Z3051⟩⟩,⟨⟨Z605,(R (R Z4950 u20 20) u84 84),Z605,Z605⟩,⟨(R u29 Z1505 29),Z6034,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6748,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1118,(R (R Z5245 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1848,Z6248,Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z7139,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1231,(R (R Z5373 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u104 Z2070 104),Z6458,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2885 104),Z7621,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R Z508 u106 106),Z4822,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1407,Z5784,Z1407,Z1407⟩,⟨(R (R Z2291 u106 106) u124 124),Z6638,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7786 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z5069 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1553,Z6078,Z1553,Z1553⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6828 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z796 16),Z5147,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1643,Z6130,Z1643,Z1643⟩,⟨(R u113 Z2551 113),Z6872,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z3718,Z180,Z180⟩,⟨Z1146,(R (R Z5281 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6356,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2782,Z7239,Z2782,Z2782⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4751 u15 15) u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1315,Z5464,Z1315,Z1315⟩,⟨Z2189,Z6508,Z2189,Z2189⟩,⟨Z2990,Z7676,Z2990,Z2990⟩⟩,⟨⟨Z562,Z4864,Z562,Z562⟩,⟨(R (R Z1465 u84 84) u124 124),Z5968,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),Z6681,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3228,(R Z7842 u64 64),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z934 u81 81),(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6168 u64 64),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2588 49),Z6985,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,Z3794,Z249,Z249⟩,⟨Z1186,(R (R Z5318 u20 20) u84 84),Z1186,Z1186⟩,⟨(R u104 Z1964 104),Z6394,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u103 Z2827 103),Z7336,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z406,(R (R Z4778 u15 15) u79 79),Z406,Z406⟩,⟨Z1353,Z5589,Z1353,Z1353⟩,⟨Z2236,Z6550,Z2236,Z2236⟩,⟨Z3018,Z7716,Z3018,Z3018⟩⟩,⟨⟨Z579,(R (R Z4926 u15 15) u79 79),Z579,Z579⟩,⟨(R u93 Z1491 93),Z6008,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),(R Z6712 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1057 29),(R (R Z5225 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1821,Z6210,Z1821,Z1821⟩,⟨(R u60 Z2645 60),Z7034,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z288,Z3830,Z288,Z288⟩,⟨Z1210,(R (R Z5348 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6432,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2873,(R Z7551 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z476,(R (R Z4798 u20 20) u84 84),Z476,Z476⟩,⟨Z1390,Z5701,Z1390,Z1390⟩,⟨(R u42 Z2255 42),Z6586,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u60 Z3060 60),Z7757,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z612 u80 80),Z5008,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),Z6048,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z6772,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1122,(R (R Z5252 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1852,Z6258,Z1852,Z1852⟩,⟨Z2748,Z7155,Z2748,Z2748⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3878,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1242,(R (R Z5380 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u104 Z2075 104),Z6470,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2895 49),Z7641,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4829,Z512,Z512⟩,⟨Z1411,Z5816,Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R Z6649 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7818,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,(R (R Z5074 u20 20) u84 84),Z696,Z696⟩,⟨(R u29 Z1564 29),Z6086,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6842,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z904 u17 17) u20 20),Z5164,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),Z6142,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R Z6877 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨Z1155,(R (R Z5301 u15 15) u79 79),Z1155,Z1155⟩,⟨(R Z1945 u40 40),Z6366,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2786,Z7250,Z2786,Z2786⟩⟩,⟨⟨(R u16 Z370 16),Z4755,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1327,Z5480,Z1327,Z1327⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7681 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4875,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1471 29),Z5980,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),(R Z6686 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,(R Z7847 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5209 u15 15) u79 79),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6182,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),Z6994,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,Z3811,Z263,Z263⟩,⟨Z1193,(R (R Z5326 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1975,Z6402,Z1975,Z1975⟩,⟨Z2840,Z7363,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4783 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z5604,Z1357,Z1357⟩,⟨Z2240,Z6558,Z2240,Z2240⟩,⟨Z3042,Z7730,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4933 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1495 93),Z6016,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z6728,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z6218,Z1828,Z1828⟩,⟨(R Z2677 u84 84),Z7121,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z292,Z3859,Z292,Z292⟩,⟨Z1217,(R (R Z5358 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6440,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2877,Z7591,Z2877,Z2877⟩⟩,⟨⟨Z488,Z4802,Z488,Z488⟩,⟨Z1395,Z5721,Z1395,Z1395⟩,⟨(R u60 Z2259 60),Z6594,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3067 60),(R Z7762 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5058 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1529 93),Z6056,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u104 Z2466 104),Z6811,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3331⟩⟩,⟨⟨⟨Z150,Z3651,Z150,Z150⟩,⟨Z1131,(R (R Z5258 u15 15) u79 79),Z1131,Z1131⟩,⟨(R u104 Z1856 104),Z6272,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2757,Z7160,Z2757,Z2757⟩⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,⟨Z1251,(R (R Z5410 u20 20) u84 84),Z1251,Z1251⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6478,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2928 113),Z7646,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z535 u15 15),Z4838,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u60 Z1417 60),Z5868,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),Z6658,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3180 u64 64),Z7824,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5079 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),Z6094,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6849,Z2522,Z2522⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3498,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z908 u17 17),(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1712,Z6150,Z1712,Z1712⟩,⟨Z2574,Z6895,Z2574,Z2574⟩⟩,⟨⟨(R Z193 u84 84),Z3762,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1167,(R (R Z5306 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1949,Z6378,Z1949,Z1949⟩,⟨Z2815,(R Z7264 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z385,Z4767,Z385,Z385⟩,⟨Z1342,Z5510,Z1342,Z1342⟩,⟨Z2220,Z6528,Z2220,Z2220⟩,⟨(R u60 Z3002 60),Z7690,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4900,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1483 29),Z5988,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6694,Z2329,Z2329⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z981,(R (R Z5216 u15 15) u79 79),Z981,Z981⟩,⟨(R u103 Z1798 103),Z6190,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2612 113),(R Z7008 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,Z3820,Z270,Z270⟩,⟨Z1198,(R (R Z5330 u20 20) u84 84),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6412,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2853,Z7381,Z2853,Z2853⟩⟩,⟨⟨Z455,(R (R Z4787 u20 20) u84 84),Z455,Z455⟩,⟨Z1362,Z5624,Z1362,Z1362⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6566 u64 64),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R Z3047 u124 124),(R Z7740 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z595,(R (R Z4939 u20 20) u84 84),Z595,Z595⟩,⟨(R u93 Z1499 93),Z6024,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z6742,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R (R Z5237 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1838,(R Z6232 u64 64),Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z7128,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨(R Z1226 u20 20),(R (R Z5363 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6450,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2881,Z7614,Z2881,Z2881⟩⟩,⟨⟨Z499,Z4809,Z499,Z499⟩,⟨Z1402,Z5748,Z1402,Z1402⟩,⟨Z2275,Z6630,Z2275,Z2275⟩,⟨(R (R u60 Z3074 60) u64 64),Z7779,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5062 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z6066,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u104 Z2478 104),Z6822,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3339⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3677,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1135,(R (R Z5264 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1860,Z6280,Z1860,Z1860⟩,⟨Z2771,Z7181,Z2771,Z2771⟩⟩,⟨⟨(R u103 Z345 103),Z3886,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1255 29),Z5420,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u42 Z2150 42),Z6486,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2942,Z7654,Z2942,Z2942⟩⟩,⟨⟨Z542,Z4848,Z542,Z542⟩,⟨(R u60 Z1429 60),Z5939,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2312 45),Z6666,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3195,(R Z7831 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z788 16),Z5089,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1594 93),(R Z6100 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6863,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z793 16),Z5111,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1637,Z6120,Z1637,Z1637⟩,⟨(R u49 Z2532 49),(R Z6868 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z174,Z3713,Z174,Z174⟩,⟨Z1143,(R (R Z5276 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1868,(R Z6292 u64 64),Z1868,Z1868⟩,⟨Z2778,Z7221,Z2778,Z2778⟩⟩,⟨⟨Z356,Z4737,Z356,Z356⟩,⟨(R Z1304 u81 81),Z5442,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u42 Z2158 42),Z6496,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u60 (R u42 Z2962 42) 60),Z7671,(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4857,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1451,Z5962,Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z6676,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,(R Z7839 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6162,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2579 49),Z6977,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1180,(R (R Z5314 u20 20) u84 84),Z1180,Z1180⟩,⟨(R u104 Z1961 104),Z6388,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u103 Z2821 103),Z7285,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u104 Z395 104),(R (R Z4772 u15 15) u79 79),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1349,Z5538,Z1349,Z1349⟩,⟨Z2230,Z6544,Z2230,Z2230⟩,⟨(R u60 Z3009 60),Z7702,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4923 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1488 93),Z6002,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z6706 u64 64),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3294⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5222 u15 15) u79 79),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z6200,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2617 113),(R Z7021 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z284,Z3826,Z284,Z284⟩,⟨Z1204,(R (R Z5340 u20 20) u84 84),Z1204,Z1204⟩,⟨(R u103 Z2022 103),Z6426,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u104 Z2869 104),Z7509,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4794 u20 20) u84 84),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1380,Z5671,Z1380,Z1380⟩,⟨Z2251,Z6580,Z2251,Z2251⟩,⟨(R u60 Z3054 60),(R Z7753 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z606,Z4968,Z606,Z606⟩,⟨(R u29 Z1506 29),Z6038,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6757,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1119,(R (R Z5246 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u104 Z1849 104),Z6252,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2731,(R Z7144 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z321 u15 15),Z3875,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1235,(R (R Z5376 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u104 Z2072 104),Z6460,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2886 104),Z7625,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R Z509 u106 106),Z4824,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1408,Z5788,Z1408,Z1408⟩,⟨(R (R Z2292 u106 106) u124 124),Z6640,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7789,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z5071 u15 15) u79 79),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1554 29),Z6080,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6833,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z797 16),Z5151,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1650,Z6132,Z1650,Z1650⟩,⟨(R u113 Z2552 113),(R Z6873 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z182,Z3719,Z182,Z182⟩,⟨Z1147,(R (R Z5283 u15 15) u79 79),Z1147,Z1147⟩,⟨Z1924,Z6358,Z1924,Z1924⟩,⟨Z2783,Z7241,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4752 u20 20) u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1321,Z5469,Z1321,Z1321⟩,⟨Z2197,Z6510,Z2197,Z2197⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7677 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4871,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1468 29),Z5974,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z6682,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),Z7844,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),Z936,Z936⟩,⟨(R (R Z1763 u97 97) u106 106),Z6170,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2589 49),Z6986,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z256,Z3799,Z256,Z256⟩,⟨Z1187,(R (R Z5321 u20 20) u84 84),Z1187,Z1187⟩,⟨(R u104 Z1966 104),Z6396,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u103 Z2832 103),Z7341,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4779 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5592,Z1354,Z1354⟩,⟨Z2237,Z6552,Z2237,Z2237⟩,⟨Z3037,Z7720,Z3037,Z3037⟩⟩,⟨⟨Z580,(R (R Z4928 u15 15) u79 79),Z580,Z580⟩,⟨(R u93 Z1492 93),Z6010,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6713,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R (R Z5226 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z6212,Z1822,Z1822⟩,⟨(R Z2651 u20 20),Z7111,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z289,Z3831,Z289,Z289⟩,⟨Z1211,(R (R Z5350 u20 20) u84 84),Z1211,Z1211⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6434,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u104 Z2874 104),Z7559,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u42 Z478 42),Z4799,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1391,Z5704,Z1391,Z1391⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6588,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R u60 Z3061 60),(R Z7758 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z613 u80 80),Z5010,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1510 29),Z6050,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6773,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1124,(R (R Z5254 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1853,Z6260,Z1853,Z1853⟩,⟨Z2749,Z7156,Z2749,Z2749⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3879,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1247,(R (R Z5381 u20 20) u84 84),Z1247,Z1247⟩,⟨(R u104 Z2076 104),Z6472,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2907 49),(R Z7642 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z522,Z4834,Z522,Z522⟩,⟨Z1412,Z5856,Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z6652 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7820,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z714,(R (R Z5075 u20 20) u84 84),Z714,Z714⟩,⟨(R u29 Z1566 29),Z6088,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6843,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z905 u17 17) u20 20),Z5182,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1656 u80 80),Z6144,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),Z6878,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3759,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1158,(R (R Z5302 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z1946 u40 40),Z6368,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2787,Z7251,Z2787,Z2787⟩⟩,⟨⟨Z380,Z4757,Z380,Z380⟩,⟨Z1329,Z5502,Z1329,Z1329⟩,⟨Z2212,Z6520,Z2212,Z2212⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7684 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z567,Z4894,Z567,Z567⟩,⟨(R u29 Z1473 29),Z5982,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R Z6688 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3244,(R Z7848 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z962 u17 17),(R (R Z5210 u15 15) u79 79),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1789 u33 33),Z6184,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2603 113),Z6995,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3813,Z267,Z267⟩,⟨Z1195,(R (R Z5327 u20 20) u84 84),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6404,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2841,Z7364,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4784 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z5606,Z1358,Z1358⟩,⟨Z2241,Z6560,Z2241,Z2241⟩,⟨Z3044,Z7734,Z3044,Z3044⟩⟩,⟨⟨Z585,(R (R Z4935 u15 15) u79 79),Z585,Z585⟩,⟨(R u93 Z1496 93),Z6018,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6738,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1091 u81 81),(R (R Z5234 u15 15) u79 79),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1832,Z6220,Z1832,Z1832⟩,⟨(R (R Z2678 u84 84) u124 124),Z7122,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨Z1221,(R (R Z5359 u20 20) u84 84),Z1221,Z1221⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6444,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u104 Z2878 104),Z7598,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z491,Z4803,Z491,Z491⟩,⟨Z1396,Z5723,Z1396,Z1396⟩,⟨(R u60 Z2261 60),Z6596,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3068 60),(R Z7767 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z618,(R (R Z5059 u15 15) u79 79),Z618,Z618⟩,⟨(R u93 Z1530 93),Z6058,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u104 Z2469 104),Z6815,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3333⟩⟩,⟨⟨⟨Z159,Z3672,Z159,Z159⟩,⟨Z1132,(R (R Z5259 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u104 Z1857 104),Z6274,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2762,Z7161,Z2762,Z2762⟩⟩,⟨⟨(R u103 Z333 103),Z3883,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1252 u84 84),(R (R Z5413 u20 20) u84 84),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u109 Z2121 109),Z6480,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z7649,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,Z4840,Z536,Z536⟩,⟨(R u60 Z1420 60),Z5871,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),Z6660,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),Z7825,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5082 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1583 93),(R Z6097 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),Z6850,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),Z926,Z926⟩,⟨(R u42 Z1723 42),Z6154,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2575,Z6896,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1170,(R (R Z5308 u15 15) u79 79),Z1170,Z1170⟩,⟨(R Z1950 u40 40),Z6380,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2816 103),Z7272,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R (R Z4768 u15 15) u20 20) u79 79) u84 84),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1343,Z5519,Z1343,Z1343⟩,⟨Z2223,(R Z6532 u64 64),Z2223,Z2223⟩,⟨(R u60 Z3003 60),Z7691,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4904 u15 15) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1484 93),Z5990,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6696,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R (R Z5217 u15 15) u79 79),Z982,Z982⟩,⟨Z1800,Z6192,Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z7016,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z275,Z3821,Z275,Z275⟩,⟨Z1199,(R (R Z5334 u20 20) u84 84),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6414,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7382 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4788 u20 20) u84 84),Z459,Z459⟩,⟨Z1363,Z5645,Z1363,Z1363⟩,⟨(R u42 Z2246 42),(R Z6568 u64 64),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3048 u124 124),Z7748,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z599,(R (R Z4941 u20 20) u84 84),Z599,Z599⟩,⟨(R u29 Z1501 29),(R Z6026 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6743,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,(R (R Z5238 u15 15) u79 79),Z1111,Z1111⟩,⟨(R u104 Z1845 104),Z6238,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2708 113),Z7130,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨(R Z1227 u20 20),(R (R Z5367 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 Z2067 104),Z6452,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 Z2882 104),Z7615,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z502,Z4811,Z502,Z502⟩,⟨Z1403,Z5749,Z1403,Z1403⟩,⟨Z2277,Z6632,Z2277,Z2277⟩,⟨(R (R u60 Z3075 60) u64 64),Z7782,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5064 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z6068,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2484 u80 80),Z6823,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3351⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3707,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1137,(R (R Z5266 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u104 Z1861 104),Z6282,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2773,Z7183,Z2773,Z2773⟩⟩,⟨⟨(R Z347 u79 79),Z4733,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1281 93),Z5426,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u42 Z2151 42),Z6488,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2946,Z7658,Z2946,Z2946⟩⟩,⟨⟨Z546,Z4849,Z546,Z546⟩,⟨(R Z1434 u20 20),Z5954,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2313 109),Z6668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3196,(R Z7832 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z789 16),Z5092,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1604 u79 79),Z6102,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2528 49),Z6864,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34694 ok34694)
