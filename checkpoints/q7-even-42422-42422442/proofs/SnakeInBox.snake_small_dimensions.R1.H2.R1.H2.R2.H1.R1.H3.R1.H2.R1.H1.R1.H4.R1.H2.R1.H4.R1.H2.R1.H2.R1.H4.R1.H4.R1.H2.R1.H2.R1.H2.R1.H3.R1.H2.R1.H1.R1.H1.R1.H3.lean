import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 990895282651873420) (lf 8855355984270085161004) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 1130494776941264932) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 140748629475366) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205138888510980100) (lf 7895891089861657165840) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432214152) (lf 112163071557696) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14430036103) (lf 1130533261996294212) (lf 14430036103) (lf 14430036103)) (node (lf 62129722466349) (lf 9076689893756261417008) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745239183) (lf 7379400274593406222360) (lf 11745239183) (lf 11745239183)) (node (lf 35737416605713) (lf 698136016963354636) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679505) (lf 134149546344456) (lf 1679505) (lf 1679505)) (lf 2007157)) (node (node (lf 7822230220957683957892) (lf 8855337961075482624028) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 1130500273425743892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549285556453179416) (lf 9445831922122285285390) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069726666756) (lf 7822284274044454305838) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575583) (lf 1130538757407031332) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 140749837434936) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 7822131135164449013776) (lf 13490135177) (lf 13490135177)) (node (lf 90671650296583557193433100) (lf 131954818023496) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 1107994370387132486) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 9076843027138708570180) (lf 1957999) (lf 1957999))) (node (node (lf 1225005488064806920) (lf 7822230218754297856024) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 16174686381) (lf 1130512367516958732) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 9445795890026731372552) (lf 14295916691) (lf 14295916691)) (lf 16577880279)) (node (node (lf 118207768879239) (lf 7084324430306089467934) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 1130493676490096662) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 7231916391796985692180) (lf 1728667) (lf 1728667)) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 100067638165556) (lf 12282355879) (lf 12282355879)) (node (lf 141300197695665) (lf 1130537658029604902) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911047) (lf 135255500439656) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 7822203192758487072784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 1130480481410842632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1130538762373087342) (lf 1679437) (lf 1679437)) (lf 62129856913457)) (node (node (lf 7748434236364146507923) (lf 1245208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 698140415144149006) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 108861046964236) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140753999134952)) (node (node (lf 1677910025) (lf 112160789856286) (lf 1677910025) (lf 1677910025)) (node (lf 1515701) (lf 1130537656955863062) (lf 1515701) (lf 1515701)) (node (lf 1008927826794610844) (lf 108861718052886) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3277175) (lf 10134560903) (lf 10134560903)) (node (lf 15637733513) (lf 7379562420672666271798) (lf 15637733513) (lf 15637733513)) (node (lf 125908377182341) (lf 1153018272033013808) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175145189) (lf 8707655927592038826022) (lf 16175145189) (lf 16175145189))) (node (node (lf 7526974222789667537028) (lf 7896071233846752313360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218744414351) (lf 882790748243132424) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 81372987424776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419347121)) (node (node (lf 117108525670547) (lf 7895990175650529263644) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996881045) (lf 1130531059349127182) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 82472901722126) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195139)) (node (node (lf 237595) (lf 98967589650476) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 13288824902) (lf 1564827) (lf 1564827)) (node (lf 942181) (lf 8707908120375079010326) (lf 942181) (lf 942181)) (lf 3277113)))) (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 10551960982613777399830) (lf 116559775957036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 882795697320525860) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 127555160834096) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432583) (lf 6420169578360718196752) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 116561118134336) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1130537660042870852) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057873101) (lf 9445777897618454413360) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911367) (lf 6346391613663047041048) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124826914795126800) (lf 10403020812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1974497) (lf 8707601867903835865096) (lf 1974497) (lf 1974497)) (lf 13724904574675183108148)) (node (node (lf 47830836387863) (lf 7896125283639350624284) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 1130511268542185492) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007691) (lf 91269397528596) (lf 1007691) (lf 1007691)) (lf 3408145))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 109962840309806) (lf 11611185285) (lf 11611185285)) (node (lf 864796144030826654) (lf 1130500274633703462) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274535) (lf 130855037943876) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 6641602564839673528336) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577771) (lf 131955086458956) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638012101) (lf 1130533264412213352) (lf 15638012101) (lf 15638012101)) (node (lf 132507192090799) (lf 9445831951809099235396) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731956877) (lf 7822284261949826400280) (lf 9731956877) (lf 9731956877)) (node (lf 16174817457) (lf 1062934733606715404) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 9445372553860781031436) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 118209782210711) (lf 94568603549726) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 1130500273559961622) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 8560172037099036901396) (lf 1810525) (lf 1810525)) (lf 3522847))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 7896107282434980642868) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 882802294390292528) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15503777959) (lf 135255903092846) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 95667175669776) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189316623) (lf 1130484879457419272) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 1153055655428358260) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 70926084186161)) (node (node (lf 46731190509587) (lf 86871887822876) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638464533) (lf 738675560569667598) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 134149814779916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753864818872)) (node (node (lf 3825410069) (lf 131951999451166) (lf 3825410069) (lf 3825410069)) (node (lf 12953526425) (lf 11007123492) (lf 12953526425) (lf 12953526425)) (node (lf 15101321431) (lf 140747555733526) (lf 15101321431) (lf 15101321431)) (lf 3506477))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 12416491657) (lf 105565330604086) (lf 12416491657) (lf 12416491657)) (node (lf 1026937276696404100) (lf 1130512370469748792) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16175145161) (lf 9445615762534310641702) (lf 16175145161) (lf 16175145161))) (node (node (lf 7527046286980976582788) (lf 7527172381168909221904) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715651750) (lf 1044920334828765192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827015) (lf 82472499068936) (lf 1827015) (lf 1827015)) (lf 17248952497)) (node (node (lf 117108525703317) (lf 7527082315773431414812) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 1098963530759962638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 96766553096206) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3285391)) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 15838961772) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 107763145932836) (lf 1892581) (lf 1892581)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 7822230230848925761582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 1044925283906158628) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 135251742343216) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004103) (lf 7379400270195359711248) (lf 13490004103) (lf 13490004103)) (node (lf 15771984011) (lf 131954281152576) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 1153059506470518852) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823917) (lf 9445831940813982957616) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6420178585566483398790) (lf 6420241640352802766872) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132503030849709) (lf 747682759690207244) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758963857) (lf 9445525674049088651272) (lf 13758963857) (lf 13758963857)) (lf 16443547861)) (node (node (lf 84023517546404981246148614) (lf 8855392004271011168284) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 1130533258775068692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 108861583835156) (lf 2056413) (lf 2056413)) (lf 3178773))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 112161863598126) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208975238779568176) (lf 891803996086911014) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 127556637229126) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 7822194185559232315408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 117661971955796) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044945627757707400) (lf 1130537662458789992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 9445804931310846591046) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456905) (lf 109961363914776) (lf 11879456905) (lf 11879456905)) (node (lf 7717953587) (lf 1098963530625744908) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 9445399575458545303564) (lf 64327135043605) (lf 64327135043605)) (lf 16577896633)) (node (node (lf 7896026202252887867526) (lf 100066161770526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 891797948437413910) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 8781695095570539806740) (lf 6241820701) (lf 6241820701)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3441009) (lf 4764803079) (lf 4764803079)) (node (lf 12416508069) (lf 7822338320538517733428) (lf 12416508069) (lf 12416508069)) (node (lf 46734412161093) (lf 1044931880975925296) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621357445551800420) (lf 140753998184566) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (node (lf 34637770711055) (lf 738675560167014408) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980237) (lf 6124949611188743929864) (lf 13758980237) (lf 13758980237)) (lf 132507192107241)) (node (node (lf 29139004465157) (lf 7084324429206577840156) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987297813) (lf 792718756098211854) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839052823) (lf 9445480640251838119948) (lf 5839052823) (lf 5839052823)) (lf 2105473)) (node (node (lf 101715094462601) (lf 7527055302971760164908) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558540946620442) (lf 11812429872) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 7231916392896497319958) (lf 14967038111) (lf 14967038111)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 5829855753602429288464) (lf 13356032135) (lf 13356032135)) (node (lf 15637881009) (lf 116560447045686) (lf 15637881009) (lf 15637881009)) (node (lf 1468220762355195910) (lf 1130534360702631992) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1925227) (lf 7305793455477668479024) (lf 1925227) (lf 1925227))) (node (node (lf 25840603766799) (lf 112159850332176) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 1130534357481406472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1958031) (lf 9445408580458776805384) (lf 1958031) (lf 1958031)) (lf 111830139851395719213236274)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 698140415546802196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167513) (lf 127552879132686) (lf 5839167513) (lf 5839167513)) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 8855301941074556616748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 16846323828) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 135250937036836) (lf 1990887) (lf 1990887)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 7896026214343152943150) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 1130534359360454692) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 127555697705016) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 6420178585559972954128) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 8855392028460266979400) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028745) (lf 1071965573368102982) (lf 7047028745) (lf 7047028745)) (node (lf 8855504637150434525356) (lf 9445615772429915291704) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 26939175854089) (lf 6715398552731947221016) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783057) (lf 1130504670935449612) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 8707754990291166740488) (lf 5839167571) (lf 5839167571)) (lf 2023543)) (node (node (lf 87421443301511) (lf 117658213859356) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 1130538756333289492) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 134150351650836) (lf 2056415) (lf 2056415)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3260777) (lf 13221568645) (lf 13221568645)) (node (lf 1324087980348203014) (lf 123156980039726) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11806492703664705568816) (lf 1130533259983028262) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16577798375) (lf 135253218738246) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 6715398548333900709904) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 1835104) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1130537662727225452) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946281) (lf 9445795942803289505896) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 116558433779736) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 1153006726154289164) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 90169349013516) (lf 134705007206597) (lf 134705007206597)) (lf 17248985321)) (node (node (lf 13745439023113) (lf 105563719991326) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 1130533258909286422) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 91269531746326) (lf 15101304989) (lf 15101304989)) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3195253) (lf 2617434119) (lf 2617434119)) (node (lf 11879637129) (lf 116560312827956) (lf 11879637129) (lf 11879637129)) (node (lf 117111747322053) (lf 1071953478740197424) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621357445551784008) (lf 9445615761434799013924) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 112710479093893) (lf 100065222246416) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318524510351) (lf 792718755695558664) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906611405) (lf 8781280757807751200776) (lf 15906611405) (lf 15906611405)) (lf 16175194289)) (node (node (lf 86321931657363) (lf 94568469331996) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859493557) (lf 1130511268139532302) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 9445624755439914237964) (lf 118211661586583) (lf 118211661586583)) (lf 17248821441)) (node (node (lf 828746454143238280) (lf 7379508371979579588652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 12349038648) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 7231952421693516349462) (lf 17248821471) (lf 17248821471)) (lf 3408183))) (node (node (node (lf 40133315338247) (lf 6715299469142098378768) (lf 40133315338247) (lf 40133315338247)) (node (lf 1044936280432230564) (lf 8855337980866691924032) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14430052551) (lf 891820488761327684) (lf 14430052551) (lf 14430052551)) (node (lf 15906726059) (lf 9445615768031868780592) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 116557896908816) (lf 9731956875) (lf 9731956875)) (node (lf 62125695688749) (lf 1130538755527983112) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 107761266884616) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16577880275)) (node (node (lf 6641530511650192507012) (lf 7822284264148849655836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 1130493676355878932) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510256201) (lf 140747018862606) (lf 6510256201) (lf 6510256201)) (lf 3260681)) (node (node (lf 121506572181645) (lf 8855337969871575646252) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 16846340214) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 107763280150566) (lf 7315726437) (lf 7315726437)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 8117414155484147122316) (lf 112161729380396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 792723704772952100) (lf 12953559213) (lf 12953559213)) (node (lf 7315693605) (lf 101166881374256) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205143286557491204) (lf 83572547584016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 7896161332227578953792) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789254) (lf 1071964473856475204) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 59930162339885) (lf 9445624775231123537968) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 96217938911371) (lf 8264843990133075312664) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446957) (lf 698139315498287116) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843401) (lf 135249057988616) (lf 1843401) (lf 1843401)) (lf 64329148440629)) (node (node (lf 7822230220957885309060) (lf 109961632350236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730988573316399126) (lf 828747553519894548) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054011318296) (lf 82473304375316) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 1315106070263537668) (lf 8855301942174068244526) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12819292335) (lf 1153011674963247140) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 108864805060676) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 86871082516496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651596) (lf 1638472) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012103) (lf 1130538759688732742) (lf 15638012103) (lf 15638012103)) (node (lf 13503521126143666995246) (lf 8781713136357328388164) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1225005488064790536) (lf 8264952076524132401176) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 106114751766673) (lf 1044920335097200652) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309215443) (lf 9445804897225986129928) (lf 16309215443) (lf 16309215443)) (lf 16577880247)) (node (node (lf 118209782161559) (lf 7379472335485979164702) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405154423445291032) (lf 747682760361295894) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056395) (lf 7305703368091958116372) (lf 2056395) (lf 2056395)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 100067638165556) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 1130538757541249062) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 140753058660456) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 7895990169053459496976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 698136016694919176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 1153052356893474926) (lf 59928551661581) (lf 59928551661581)) (lf 70926084202545)) (node (node (lf 1220629) (lf 6346391615862070296604) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 1130485979371716622) (lf 31339638579237) (lf 31339638579237)) (node (lf 990909030104334484) (lf 127552744914956) (lf 990909030104334484) (lf 990909030104334484)) (lf 140753999134904)) (node (node (lf 3825410071) (lf 116558836432926) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 1130538756467507222) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 127553416003606) (lf 6510338135) (lf 6510338135)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3342711) (lf 11208302727) (lf 11208302727)) (node (lf 12416589989) (lf 7527136373262611120182) (lf 12416589989) (lf 12416589989)) (node (lf 1026937276964864197) (lf 882806692436803640) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16175145189) (lf 7231952430489609371686) (lf 16175145189) (lf 16175145189))) (node (node (lf 7527046280383705464964) (lf 8265006115321614434320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 1130511267736879112) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663175) (lf 6493920521460625080328) (lf 1663175) (lf 1663175)) (lf 16175177905)) (node (node (lf 117110136283283) (lf 8855220867485170778140) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460757) (lf 1130533258372415502) (lf 134702859460757) (lf 134702859460757)) (node (lf 999917328870719638) (lf 9445408583757311688718) (lf 999917328870719638) (lf 999917328870719638)) (lf 3219847)) (node (node (lf 253979) (lf 98967589650476) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 16845946950) (lf 2056383) (lf 2056383)) (node (lf 942183) (lf 9445831926520331796502) (lf 942183) (lf 942183)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 10551960982613777399822) (lf 131952938975276) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 1130511269615927332) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 129754184122416) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731907719) (lf 6641530507245635469328) (lf 9731907719) (lf 9731907719)) (node (lf 15772000427) (lf 117660629778496) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1107993270875504708) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 8781713125362212110384) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480967) (lf 7084261376612771282968) (lf 10671480967) (lf 10671480967)) (node (lf 11879702701) (lf 16845471756) (lf 11879702701) (lf 11879702701)) (node (lf 1843345) (lf 9445471630853560107016) (lf 1843345) (lf 1843345)) (lf 1675403389523623988)) (node (node (lf 47832447000599) (lf 112160655638556) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 891797948303196180) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 96766955749396) (lf 1827037) (lf 1827037)) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 109962840309806) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 1130504672680280102) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 134153572876356) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 7084324422609508073488) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 131955086458956) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 1071984265065775208) (lf 13490495625) (lf 13490495625)) (node (lf 16175194343) (lf 8707908146763358076998) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956873) (lf 7896071238244798824472) (lf 9731956873) (lf 9731956873)) (node (lf 132504104607889) (lf 1130533258238197772) (lf 132504104607889) (lf 132504104607889)) (node (lf 7852433477) (lf 81373255860236) (lf 7852433477) (lf 7852433477)) (lf 1112522164304265398)) (node (node (lf 6715326495144419672198) (lf 7084333437505344225310) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 1130504671606538262) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 8560181044298291658772) (lf 6510321749) (lf 6510321749)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 8855337974269622157364) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231119024) (lf 1130511270421233712) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870068535266164902) (lf 140753461313646) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049483) (lf 7084360451406527102992) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060967) (lf 1130485978969063432) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601103884) (lf 5239505895649074839560) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 70926084153393)) (node (node (lf 29139004497941) (lf 6420241642551826022428) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 1130493675953225742) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 135249326424076) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1007731)) (node (node (lf 3825410057) (lf 1294366) (lf 3825410057) (lf 3825410057)) (node (lf 1515673) (lf 16845668388) (lf 1515673) (lf 1515673)) (node (lf 1843423) (lf 9445471638550141501462) (lf 1843423) (lf 1843423)) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 15637880997) (lf 109963377180726) (lf 15637880997) (lf 15637880997)) (node (lf 1026937276964839556) (lf 1130531062167699512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1974505) (lf 8707908129171172032550) (lf 1974505) (lf 1974505))) (node (node (lf 1171471) (lf 7896107262643771342864) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1130531058946473992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1958087) (lf 6124994647185017716744) (lf 1958087) (lf 1958087)) (lf 9445818464107210014896)) (node (node (lf 99516071190661) (lf 8264952078723155656732) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 1130537656418992142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 101164599672846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 1269899) (lf 100067101294636) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 16846258284) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 108862657576996) (lf 1925349) (lf 1925349)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 999886538786652302) (lf 8855247898978539700270) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 1062939682415673380) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 140749300564016) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432581) (lf 85771570872336) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053937981860438154) (lf 1572928) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7047028805) (lf 1044943975603830854) (lf 7047028805) (lf 7047028805)) (node (lf 130307497500845) (lf 7305793459875714990136) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 7527046284777389129752) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 1130494775330652172) (lf 12953460911) (lf 12953460911)) (node (lf 16175079629) (lf 9445561702846107680776) (lf 16175079629) (lf 16175079629)) (lf 16443547829)) (node (node (lf 87421443301523) (lf 116558702215196) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 1071941933398343700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 127553281785876) (lf 1810587) (lf 1810587)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 8855392014166615818286) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 1130512369261789222) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986798631) (lf 129755660517446) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 8855211853688846254096) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 131955623329876) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 1108013062084804712) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 9445831952908610863174) (lf 16040911023) (lf 16040911023))) (node (node (lf 792713258540826760) (lf 112160387203096) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691405331) (lf 1130537656284774412) (lf 3691405331) (lf 3691405331)) (node (lf 134704470319301) (lf 6493929530858903093260) (lf 134704470319301) (lf 134704470319301)) (lf 17249001705)) (node (node (lf 7896026205551489900678) (lf 100066161770526) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 1130512368188047382) (lf 12416639129) (lf 12416639129)) (node (lf 6241755165) (lf 9445777882225291624468) (lf 6241755165) (lf 6241755165)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3457393) (lf 1543626759) (lf 1543626759)) (node (lf 11208532105) (lf 112162266251316) (lf 11208532105) (lf 11208532105)) (node (lf 11953940561512800755716) (lf 1130531061630828592) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 13282160193960349040712) (lf 9445525689442251440164) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95117487743109) (lf 7084369458605781860368) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049777679) (lf 1130493675550572552) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 6789032397843495747592) (lf 14832738501) (lf 14832738501)) (lf 16175194349)) (node (node (lf 46731190509573) (lf 7527046286976412385308) (lf 46731190509573) (lf 46731190509573)) (node (lf 93089501971846011145191444) (lf 828747553117241358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7986667543) (lf 7231916387398939181068) (lf 7986667543) (lf 7986667543)) (lf 70926084087873)) (node (node (lf 828746454143238280) (lf 8855220876281263800364) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 16845766704) (lf 1564861) (lf 1564861)) (node (lf 1826975) (lf 7305703369191469744150) (lf 1826975) (lf 1826975)) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 6346364587667236257808) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637815433) (lf 131953610063926) (lf 15637815433) (lf 15637815433)) (node (lf 1468229558448218118) (lf 1130537659237564472) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7449976939) (lf 8560172052492199690288) (lf 7449976939) (lf 7449976939))) (node (node (lf 81604190059559036492267526) (lf 112159850332176) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 1098963530357309448) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 90169080578056) (lf 13624729743) (lf 13624729743)) (lf 16577896691)) (node (node (lf 117108525670533) (lf 7527091322972686172188) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 10403086356) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 129751902421006) (lf 6510272585) (lf 6510272585)) (lf 3178761)) (node (node (lf 10478164998020038606868) (lf 105564659515436) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 16509747227) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 140748495257636) (lf 1990891) (lf 1990891)) (lf 3473729)))) (node (node (node (node (lf 80273610948740) (lf 3539277) (lf 80273610948740) (lf 80273610948740)) (node (lf 1351717) (lf 8264961095818015064110) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 1098968479434702884) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 129754720993336) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004101) (lf 7084261372214724771856) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416805) (lf 116561655005256) (lf 59926672416805) (lf 59926672416805)) (node (lf 12101532526851584983048) (lf 1130534361642156102) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1080994218401956012) (lf 9076689898154307928120) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 26939175837705) (lf 95667712540696) (lf 26939175837705) (lf 26939175837705)) (node (lf 132504104607919) (lf 882790748511567884) (lf 132504104607919) (lf 132504104607919)) (node (lf 7718215763) (lf 9445624753240890982408) (lf 7718215763) (lf 7718215763)) (lf 1684411689229664342)) (node (node (lf 100615985504407) (lf 131951865233436) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 1153006726691160084) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 135249863294996) (lf 1826971) (lf 1826971)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 1324114369164197927) (lf 131953073193006) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 11806492703664571351088) (lf 1071947981182058534) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638257863) (lf 140750776959046) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 7084333429808762830864) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 1966192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1925323) (lf 1099009161364930670) (lf 1925323) (lf 1925323)) (node (lf 70926084202605) (lf 9445804950002544263272) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1153059502712422412) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 96766418878476) (lf 121510330671253) (lf 121510330671253)) (lf 17248985273)) (node (node (lf 31337759301653) (lf 109961766567966) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 1071941933532561430) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832804045) (lf 96767089967126) (lf 14832804045) (lf 14832804045)) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (node (lf 15637815463) (lf 116560312827956) (lf 15637815463) (lf 15637815463)) (node (lf 117111478853765) (lf 1130534360165761072) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145191) (lf 8560181053094384680996) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835717) (lf 7379562399781945344016) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318524477583) (lf 1130500272620437512) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738445) (lf 9445363544462503018504) (lf 14832738445) (lf 14832738445)) (lf 141303419347177)) (node (node (lf 99516071190675) (lf 94568469331996) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 891797947900542990) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 8707908114877520871436) (lf 135804116164759) (lf 135804116164759)) (lf 141303352131776)) (node (node (lf 101165338640520) (lf 7527082324569524437036) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056381) (lf 16845832248) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 7305739397988488773654) (lf 17248821469) (lf 17248821469)) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 7084234350616960499728) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044931881714614408) (lf 109964048269376) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13490512007) (lf 1130512371275055172) (lf 13490512007) (lf 13490512007)) (node (lf 9224444023324234301610) (lf 8560181059691454447664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365063) (lf 131951059927056) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622097) (lf 1152996279987691528) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679561) (lf 108860778528776) (lf 1679561) (lf 1679561)) (lf 16577880243)) (node (node (lf 7822122132367603810436) (lf 7896071240443822080028) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 747682760227078164) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256153) (lf 9445471634152094990350) (lf 6510256153) (lf 6510256153)) (lf 3293449)) (node (node (lf 846763051944411276) (lf 109962706092076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 17181139072) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 108862791794726) (lf 7852597349) (lf 7852597349)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 10551816850382935736334) (lf 8855392013067104190508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 828752501791981604) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 107763951239216) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143287027277830) (lf 83572547584016) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10994736874783114616842) (lf 8855392024062220468288) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1646665) (lf 1130534361507938372) (lf 1646665) (lf 1646665)) (node (lf 13429734148749317144620) (lf 8707908134668730171440) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671480971) (lf 85772107743256) (lf 10671480971) (lf 10671480971)) (node (lf 62125695672337) (lf 1130484879725854732) (lf 62125695672337) (lf 62125695672337)) (node (lf 1974473) (lf 140746616209416) (lf 1974473) (lf 1974473)) (lf 1675403390463148084)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1130504671472320532) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 6493929535256949604372) (lf 761931) (lf 761931)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608644) (lf 105564793733166) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12819292319) (lf 1153059504323035172) (lf 12819292319) (lf 12819292319)) (node (lf 7986815079) (lf 127556503011396) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 86871082516496) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 116561923440716) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 1153030366660919366) (lf 13490512009) (lf 13490512009)) (node (lf 13503521126143666995246) (lf 9445795923012080205892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724190736521) (lf 98966247473176) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607917) (lf 1044912087619141644) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 9445831918823750402056) (lf 14430134419) (lf 14430134419)) (lf 16577781975)) (node (node (lf 118208171532435) (lf 7527046288075924013086) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405158271937331224) (lf 1130494776001740822) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1663131) (lf 8707655917696434176020) (lf 1663131) (lf 1663131)) (lf 3408159))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 7822284277342989189172) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 1153012774474874918) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577781959) (lf 135255768875116) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136196747268) (lf 8855220860888101011472) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488437388) (lf 1130481580922486792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249052438445024641036) (lf 1153059509289091182) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 70926084186217)) (node (node (lf 15944596496403) (lf 7526983236581629083676) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987412517) (lf 10403037198) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364884) (lf 129751768203276) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 135256306679992)) (node (node (lf 31337759285257) (lf 116558836432926) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 1153006726825377814) (lf 12953526425) (lf 12953526425)) (node (lf 6510338079) (lf 134150485868566) (lf 6510338079) (lf 6510338079)) (lf 3375405))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 11879620745) (lf 7822284278442500816950) (lf 11879620745) (lf 11879620745)) (node (lf 954875284611965060) (lf 1130511270958104632) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638241481) (lf 7305793449980110340134) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046286980976582794) (lf 8855301925681393827856) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 891797947497889800) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958091) (lf 8707529810309797806088) (lf 1958091) (lf 1958091)) (lf 17248952553)) (node (node (lf 86321931657349) (lf 95667980976156) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 1071941932995690510) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 90169483231246) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227907)) (node (node (lf 1286299) (lf 7527091331768779194412) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 15570526312) (lf 1466539) (lf 1466539)) (node (lf 942187) (lf 96768029491236) (lf 942187) (lf 942187)) (lf 3391803)))) (node (node (node (node (lf 1161938600137375748) (lf 3293511) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 105014031999119) (lf 131952938975276) (lf 105014031999119) (lf 105014031999119)) (node (lf 864795044384964764) (lf 891802896575283236) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16443580645) (lf 130853695766576) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268778631) (lf 6715317483540607893520) (lf 10268778631) (lf 10268778631)) (node (lf 11745452171) (lf 123158187999296) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 1130538759554515012) (lf 7047028807) (lf 7047028807)) (node (lf 130307900154029) (lf 9445795912016963928112) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 86871619387416) (lf 11745222791) (lf 11745222791)) (node (lf 106114751783085) (lf 738675560435449868) (lf 106114751783085) (lf 106114751783085)) (node (lf 1974417) (lf 7305658325498614562824) (lf 1974417) (lf 1974417)) (lf 16443662549)) (node (node (lf 30238650327059) (lf 112160655638556) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 1130512368053829652) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 101165002326036) (lf 1810643) (lf 1810643)) (lf 3490065))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 8855355985369596788782) (lf 12148056197) (lf 12148056197)) (node (lf 35738222010417) (lf 882796796832153638) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449927751) (lf 135253084520516) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 7379472327789397770256) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 1671244) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 1130534363923857512) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192058031) (lf 8781713137456840015942) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940489) (lf 105563317338136) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 1071941932861472780) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704818709) (lf 6493920523659648335884) (lf 5704818709) (lf 5704818709)) (lf 17249001717)) (node (node (lf 7895918115861830975622) (lf 95668115193886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 882790749182656534) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 9445624759837960749076) (lf 6510321741) (lf 6510321741)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981531652230) (lf 109963242962996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1153027620096901296) (lf 891809493645049904) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1908841) (lf 135256305746036) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093899) (lf 7527082309176361648144) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060943) (lf 10402988040) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980293) (lf 5460866824533992112136) (lf 13758980293) (lf 13758980293)) (lf 13577380161132323242032)) (node (node (lf 46731190542357) (lf 6641602571436743295004) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 747682759824424974) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 140746884644876) (lf 1761367) (lf 1761367)) (lf 2056435)) (node (node (lf 84122774184073) (lf 7084333445201925619756) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 11141341222) (lf 516157) (lf 516157)) (node (lf 15101321375) (lf 7305658333195195957270) (lf 15101321375) (lf 15101321375)) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 15637717129) (lf 109963377180726) (lf 15637717129) (lf 15637717129)) (node (lf 1630279) (lf 1130533261190987832) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 7231952435987167510576) (lf 16175145161) (lf 16175145161))) (node (node (lf 25839664226315) (lf 8855337954478412857360) (lf 25839664226315) (lf 25839664226315)) (node (lf 8781505959783715651726) (lf 1130533257969762312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1630351) (lf 7305586267904576503816) (lf 1630351) (lf 1630351)) (lf 1990771)) (node (node (lf 117108257235077) (lf 8855247889082935050268) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 1130538755930636302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272597) (lf 107761669537806) (lf 6510272597) (lf 6510272597)) (lf 3482023)) (node (node (lf 1286173) (lf 7379562415175108132908) (lf 1286173) (lf 1286173)) (node (lf 2056363) (lf 15973179502) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 127554355527716) (lf 1990885) (lf 1990885)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 999903581552459926) (lf 7379517380278345973806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 1130533259848810532) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 107764488110136) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731907717) (lf 85771570872336) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 112163608428616) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 1130531063107223622) (lf 4899512329) (lf 4899512329)) (node (lf 1080994218402152652) (lf 8560172056890246201400) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9346855575561) (lf 8855211858086892765208) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702673) (lf 792718755963994124) (lf 11879702673) (lf 11879702673)) (node (lf 16174882961) (lf 8707745983091911983112) (lf 16174882961) (lf 16174882961)) (lf 16443416757)) (node (node (lf 100615582834835) (lf 116558702215196) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1130534358286712852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 129752305074196) (lf 1827027) (lf 1827027)) (lf 3162391))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049348) (lf 116559910174766) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11806492703664705601592) (lf 1044926383417786406) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 130855172161606) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 94567664025616) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304007577741) (lf 1736788) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679563) (lf 1130538761970434152) (lf 1679563) (lf 1679563)) (node (lf 1080995317913796782) (lf 8781713156148537688168) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 8265096191712208519192) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 1107970729880502284) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 8707538819708075819020) (lf 117112149942421) (lf 117112149942421)) (lf 17249001657)) (node (node (lf 7896026205551422750854) (lf 7379562407478526738462) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515703) (lf 1044920335768289302) (lf 1515703) (lf 1515703)) (node (lf 15101305045) (lf 9445831925420820168724) (lf 15101305045) (lf 15101305045)) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 15637733541) (lf 112162266251316) (lf 15637733541) (lf 15637733541)) (node (lf 11953940565910847266820) (lf 1062946279485440048) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1621353597059760200) (lf 7305793448880598712356) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293082253) (lf 7527091316375616405520) (lf 95118293082253) (lf 95118293082253)) (node (lf 91276186993368266130636814) (lf 747682759421771784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906480325) (lf 7231754255613330292744) (lf 15906480325) (lf 15906480325)) (lf 16175194345)) (node (node (lf 46732801187861) (lf 7895981168451274506268) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 1130504671069667342) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 9445525676248111906828) (lf 65426780905495) (lf 65426780905495)) (lf 17248952545)) (node (node (lf 84122707067016) (lf 95669054717996) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548467) (lf 12348489755) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 9076590800270807924758) (lf 1843297) (lf 1843297)) (lf 3309873))) (node (node (node (lf 1122313) (lf 6420151563962208682000) (lf 1122313) (lf 1122313)) (node (lf 15637880969) (lf 131953610063926) (lf 15637880969) (lf 15637880969)) (node (lf 12027736550504451858438) (lf 1130538758749208632) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040960235) (lf 8707746005082144538672) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 8855391997673941401616) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737416622125) (lf 1130537656016338952) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 96766150443016) (lf 14966907023) (lf 14966907023)) (lf 16443662547)) (node (node (lf 117110136348821) (lf 100066027552796) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 16845537300) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272537) (lf 130851414065166) (lf 6510272537) (lf 6510272537)) (lf 3211529)) (node (node (lf 10478164998020038606860) (lf 105564659515436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 16510050422) (lf 4362575925) (lf 4362575925)) (node (lf 133056612319460) (lf 96768163708966) (lf 133056612319460) (lf 133056612319460)) (lf 3506497)))) (node (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 1315079681447600132) (lf 8855256906177794457646) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12953575607) (lf 1130537657895387172) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 130854232637496) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268844169) (lf 7379409277394614468624) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416781) (lf 116561655005256) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512069) (lf 1098987171132375110) (lf 13490512069) (lf 13490512069)) (node (lf 1067481769849749676) (lf 9076689904751377694788) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1224988445433233416) (lf 7084360455804573614104) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953460909) (lf 1130511268005314572) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 8707908112678497615880) (lf 14430150867) (lf 14430150867)) (lf 1684411689229664310)) (node (node (lf 118208171548823) (lf 1277980) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 16845553686) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 140747421515796) (lf 1728715) (lf 1728715)) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 1324114368627269638) (lf 131953073193006) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 141300197744817) (lf 1130534359494672422) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257831) (lf 130857453863016) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888517) (lf 7379481334988652527632) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488486564) (lf 107762542403652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 1130537662861443182) (lf 1663115) (lf 1663115)) (node (lf 62129856946225) (lf 9445804952201567518828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013723795) (lf 117657945423896) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 698139315632504846) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206549) (lf 101164465455116) (lf 134705007206549) (lf 134705007206549)) (lf 16443580601)) (node (node (lf 1677910037) (lf 109961766567966) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 1130534358420930582) (lf 12953526453) (lf 12953526453)) (node (lf 14832803997) (lf 101165136543766) (lf 14832803997) (lf 14832803997)) (lf 3260711))) (node (node (node (lf 4765048839) (lf 3162487) (lf 4765048839) (lf 4765048839)) (node (lf 12416508041) (lf 131953475846196) (lf 12416508041) (lf 12416508041)) (node (lf 125907571875973) (lf 1130537658700693552) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257865) (lf 9445624768634053771300) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552966797) (lf 7527136352371890192400) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403519221927) (lf 828747552714588168) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480269) (lf 78074452492296) (lf 15906480269) (lf 15906480269)) (lf 16175177961)) (node (node (lf 117108257235091) (lf 6641611578635998052380) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025317) (lf 1130512367651176462) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 9445795892225754628108) (lf 135804653068487) (lf 135804653068487)) (lf 3162371)) (node (node (lf 101165338624136) (lf 7822230229749414133804) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 13154607172) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 9076626829067826954262) (lf 140752589668572) (lf 140752589668572)) (lf 3178809))) (node (node (node (lf 9739988966106397196292) (lf 7379382255796850196496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936279761125512) (lf 109964048269376) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 118210990497927) (lf 1044942876092203076) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 8707755012281399296048) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 1179664) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446959) (lf 1153006725885853704) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843405) (lf 127552476479496) (lf 1843405) (lf 1843405)) (lf 16309182643)) (node (node (lf 7822230220957885309074) (lf 7527172387765978988572) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 1130494775867523092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5704851481) (lf 9445615749340171108366) (lf 5704851481) (lf 5704851481)) (lf 3326217)) (node (node (lf 990878240020267148) (lf 109962706092076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 17181925504) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 130853024677926) (lf 7047258181) (lf 7047258181)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 90119) (lf 90119)) (node (lf 10551960965571011592206) (lf 116559775957036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 1130504672546062372) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 108863462883376) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205143287027277828) (lf 5829873768000938803216) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11745468587) (lf 116561118134336) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 1098986071620747332) (lf 4899528773) (lf 4899528773)) (node (lf 110016382146554406048989228) (lf 8781695110963702595632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 85772107743256) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446929) (lf 698140415009931276) (lf 62126769446929) (lf 62126769446929)) (node (lf 1646737) (lf 7231862342004387381256) (lf 1646737) (lf 1646737)) (lf 13724904574675183108148)) (node (node (lf 30238650343447) (lf 7822338307344378200092) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 882790749048438804) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 90169885884436) (lf 778315) (lf 778315)) (lf 3244303))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 8855337970971087274030) (lf 12148121765) (lf 12148121765)) (node (lf 12819226783) (lf 792724804284579878) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 129755526299716) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 6420241635954756255760) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 116561923440716) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 1153059506604736582) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194347) (lf 9445804930211334963268) (lf 16175194347) (lf 16175194347))) (node (node (lf 97316511015053) (lf 100065759117336) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460881) (lf 1130531059214909452) (lf 12953460881) (lf 12953460881)) (node (lf 1089988771796639890) (lf 78074720927756) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577781943)) (node (node (lf 118208171532423) (lf 94568603549726) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405158271937314840) (lf 792718756635082774) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9224371956932425629850) (lf 7305793440084505690132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473695))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 7822320306140008218676) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231151800) (lf 1130504673351368752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 140753327095916) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 95667175669776) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 698139315229851656) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 1130538762775740532) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 62129722695729)) (node (node (lf 29139004465171) (lf 86871887822876) (lf 29139004465171) (lf 29139004465171)) (node (lf 33538930286629) (lf 16845488142) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098995421161226388) (lf 130851279847436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140753999036600)) (node (node (lf 1677893641) (lf 131951999451166) (lf 1677893641) (lf 1677893641)) (node (lf 1581241) (lf 1153059503383511062) (lf 1581241) (lf 1581241)) (node (lf 6376054815) (lf 135249997512726) (lf 6376054815) (lf 6376054815)) (lf 3457325))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 15637815461) (lf 105565330604086) (lf 15637815461) (lf 15637815461)) (node (lf 1026932878649892996) (lf 891813891691561016) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908965) (lf 8560172046994641551398) (lf 1908965) (lf 1908965))) (node (node (lf 7527046286980775231620) (lf 105562780467216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 1130512367248523272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663119) (lf 9445399573259522048008) (lf 1663119) (lf 1663119)) (lf 16175145137)) (node (node (lf 99516339658901) (lf 7379508363183486566428) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 1130534357884059662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 91268994875406) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260675)) (node (node (lf 1302683) (lf 7896026213243641315372) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 16846225512) (lf 1466523) (lf 1466523)) (node (lf 1594336947366314084) (lf 101166076067876) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 122606218043535) (lf 1409068) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 1130512369127571492) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 134152230699056) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370119) (lf 7084252365015470014480) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772016811) (lf 131954281152576) (lf 15772016811) (lf 15772016811)) (node (lf 4899528713) (lf 1153029267149291588) (lf 4899528713) (lf 4899528713)) (node (lf 132507057823949) (lf 9445804919216218685488) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745353871) (lf 86871619387416) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526737) (lf 1130493675819008012) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174915785) (lf 6789194527430081380360) (lf 16174915785) (lf 16174915785)) (lf 16443662517)) (node (node (lf 47832447049751) (lf 8265096193911231774748) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1044920335634071572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 107762072190996) (lf 1810635) (lf 1810635)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 112161863598126) (lf 15369412773) (lf 15369412773)) (node (lf 70922862534705) (lf 1130511269750145062) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449927719) (lf 140750642741316) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 7527046280379342618640) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 117661971955796) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012041) (lf 1099005862830047336) (lf 15638012041) (lf 15638012041)) (node (lf 16175194287) (lf 9445795924111591833670) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 7822320290746845429784) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1130534357749841932) (lf 3691421747) (lf 3691421747)) (node (lf 7852433429) (lf 8707529812508821061644) (lf 7852433429) (lf 7852433429)) (lf 16577896681)) (node (node (lf 7896026205551489900690) (lf 95668115193886) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526455) (lf 1130511268676403222) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 8707908119275567382548) (lf 6510321693) (lf 6510321693)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (node (lf 11879637157) (lf 109963242962996) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 1130512369932877872) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 140753863966836) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552835723) (lf 8264952072126085890064) (lf 112711552835723) (lf 112711552835723)) (node (lf 25841409253391) (lf 16845438984) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480331) (lf 76974940848136) (lf 15906480331) (lf 15906480331)) (lf 13577380161132188991536)) (node (node (lf 46732801155093) (lf 6715389547731715719196) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299813) (lf 1130494775464869902) (lf 64325524299813) (lf 64325524299813)) (node (lf 7986667591) (lf 9445471633052583362572) (lf 7986667591) (lf 7986667591)) (lf 2056427)) (node (node (lf 101715094462613) (lf 7379481350381815316524) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 16845684774) (lf 516139) (lf 516139)) (node (lf 1827031) (lf 6789194535126662774806) (lf 1827031) (lf 1827031)) (lf 3178801))) (node (node (node (lf 13355901063) (lf 5756068777307456864272) (lf 13355901063) (lf 13355901063)) (node (lf 12416589961) (lf 116560447045686) (lf 12416589961) (lf 12416589961)) (node (lf 1468229559387750471) (lf 1071957876786708536) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1908937) (lf 7305739412282139934768) (lf 1908937) (lf 1908937))) (node (node (lf 25839664226311) (lf 109960827043856) (lf 25839664226311) (lf 25839664226311)) (node (lf 8781505959783715618958) (lf 1071941932593037320) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1826959) (lf 8707538817509052563464) (lf 1826959) (lf 1826959)) (lf 7986913395)) (node (node (lf 117110136316053) (lf 98966515908636) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 1153006726288506894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167561) (lf 108861181181966) (lf 5839167561) (lf 5839167561)) (lf 3514795)) (node (node (lf 10478020865789331144716) (lf 7527136367765052981292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 16846274670) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 129753378816036) (lf 1925351) (lf 1925351)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 999903581552459918) (lf 7822239238048180518958) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 1071946881670430756) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 108863999754296) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778629) (lf 6346391609265000529936) (lf 10268778629) (lf 10268778629)) (node (lf 59926403964965) (lf 112163608428616) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 1130533262130511942) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080994218402152620) (lf 9076680890955053170744) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 26939175854093) (lf 94568200896536) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686383) (lf 828747552983023628) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069563076752) (lf 9445615746041636225032) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 1103514964915290292)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1130537656821645332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 130851816718356) (lf 1827019) (lf 1827019)) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3228009) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601584) (lf 1130531060959739942) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040927463) (lf 134153707094086) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 94567664025616) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 1753174) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1130534364192292972) (lf 15772262603) (lf 15772262603)) (node (lf 1974385) (lf 9003074085033454960744) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1130538755796418572) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319253) (lf 9445408582657800060940) (lf 134704470319253) (lf 134704470319253)) (lf 16577798329)) (node (node (lf 1253401) (lf 105563719991326) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 1130531059885998102) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 90170020102166) (lf 15101305037) (lf 15101305037)) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (node (lf 12416589991) (lf 8265096207105371308084) (lf 12416589991) (lf 12416589991)) (node (lf 11953940565911115702276) (lf 1130533260654116912) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1621357445551800392) (lf 8560172045895129923620) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 95118293049477) (lf 8264961079325340647440) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957943850287122169894) (lf 1130494775062216712) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758931085) (lf 7305541231908302716936) (lf 13758931085) (lf 13758931085)) (lf 17248952559)) (node (node (lf 83418980840614172431630340) (lf 8855211860285916020764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573461) (lf 882790748645785614) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 8707691942095406694412) (lf 135804116164807) (lf 135804116164807)) (lf 17248952513)) (node (node (lf 101165338640532) (lf 95669054717996) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548459) (lf 12349300792) (lf 1548459) (lf 1548459)) (node (lf 1585337444088922204) (lf 9445525681745670045718) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3424565))) (node (node (node (lf 13745036271623) (lf 6641512492847125954576) (lf 13745036271623) (lf 13745036271623)) (node (lf 828759099600830600) (lf 1490998) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1468229559387742214) (lf 1153022670079524920) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906726091) (lf 8781532981377116962864) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 116557896908816) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189365777) (lf 1107970729612066824) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040648847) (lf 101164197019656) (lf 16040648847) (lf 16040648847)) (lf 16443662515)) (node (node (lf 117110136283269) (lf 7527136358968959959068) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 738675560972320788) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839069209) (lf 135249460641806) (lf 5839069209) (lf 5839069209)) (lf 3227913)) (node (node (lf 103914386137229) (lf 7527172396562072010796) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 16509788278) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 101166210285606) (lf 1876069) (lf 1876069)) (lf 3522881)))) (node (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 1315106070263595045) (lf 100067235512366) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12953575599) (lf 1107975678689460260) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 135252279214136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187435657) (lf 7526983229984559317008) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 117661166649416) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 1130537660177088582) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994217999302828) (lf 9445624786226239815748) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1225005488064806924) (lf 7379508360984463310872) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11879686289) (lf 891797947766325260) (lf 11879686289) (lf 11879686289)) (node (lf 16309199059) (lf 9003074032256896827400) (lf 16309199059) (lf 16309199059)) (lf 13798700558169410289718)) (node (node (lf 100615582834823) (lf 6420241643651337650206) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 738675561106538518) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056403) (lf 6789194534027151147028) (lf 2056403) (lf 2056403)) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 1324114369164140550) (lf 1425454) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 106115557171377) (lf 1098969578946330662) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577847527) (lf 134155988795496) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 7527055287578597376016) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 698134917183275016) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772246155) (lf 1108016360619688046) (lf 15772246155) (lf 15772246155)) (lf 70926084202601)) (node (node (lf 14161207443) (lf 131951596797976) (lf 14161207443) (lf 14161207443)) (node (lf 1089971177462849682) (lf 1130484879860072462) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704470204565) (lf 107761535320076) (lf 134704470204565) (lf 134704470204565)) (lf 17248886969)) (node (node (lf 31337759301641) (lf 112160789856286) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 1098963531296833558) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 107762206408726) (lf 14832738461) (lf 14832738461)) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 15637880999) (lf 1474612) (lf 15637880999) (lf 15637880999)) (node (lf 117111747289221) (lf 1130538758212337712) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908967) (lf 8707908128071660404772) (lf 1908967) (lf 1908967))) (node (node (lf 6346382602072256233604) (lf 7822284257551779889168) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458762415) (lf 1130504670667014152) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 9445372551661757775880) (lf 130305886822541) (lf 130305886822541)) (lf 17248952557)) (node (node (lf 99516339626131) (lf 6715398554930970476572) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025301) (lf 1044920335231418382) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 9445831921022773657612) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 1269787) (lf 8855247897879028072492) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 16845930564) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 9445624760937472376854) (lf 843877) (lf 843877)) (lf 3211577))) (node (node (node (lf 79791760533807327459983364) (lf 7822104113566684741648) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044936280432230536) (lf 112163071557696) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15503909063) (lf 1130531062973005892) (lf 15503909063) (lf 15503909063)) (node (lf 59930564993069) (lf 8781541988576371720240) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10671497359) (lf 7084252369413516525592) (lf 10671497359) (lf 10671497359)) (node (lf 62125695688721) (lf 1152996279988477960) (lf 62125695688721) (lf 62125695688721)) (node (lf 1974477) (lf 129751499767816) (lf 1974477) (lf 1974477)) (lf 9224480056519836713138)) (node (node (lf 7822230218758660702340) (lf 7822320292945868685340) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855654) (lf 792718756500865044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510157849) (lf 8707908115977032499214) (lf 6510157849) (lf 6510157849)) (lf 3195149)) (node (node (lf 990895282651873428) (lf 7822338316140471222316) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 747687708499165220) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 135251071254566) (lf 7047258149) (lf 7047258149)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p28922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac35a4fb18fd620f27d7c62900ba3eb632a875f8ebe20ca7d5c029053e08827d4c13702fd3e9e05481109f4b173c2d34fa38152038a77fc1e71dfe169a7cdc1611f353e86323824c9f3f0c747cec3c708951fa61e887f90fd11f6e43287da9f3716f421c4f99857a0b1414480e09e4b109c792420183ca08027cbc3c708853e5605480e09f2707ac0f280e09f23147c37f485990d221627c7c28900353dbe0288f6e9f1b0ddc11f4f8b883e110a402c7730ebf1d7c40284729f1318d42394f8780ba11d2384c7091f0b1ec442dc84b10b53e0e1ec83eb05753e0632185f49eff08fc7becee50ee53dee02f84ca9ef302043d6c7ad1eef21a43ba4837906e1f4e42f87d29eeb194c7b9c23d1ee33b9441947cf90ce1f3a7b7c4731edb02047b5c80510ce1dca7b4cc7306922e5a7b1c03908d13d662fa874d0df2169a219c41308653c2e1fc84349dd71eac6b9c867100935be00380c29acb018405146f58e9a1bd2414c7810f5d1bd637a85a68fc30d242ff802d04451da62fe84930ca916161d187b710ce1f72265c287015a0442074c13702f50396072801101d1131e2128eea830f078c20c8187041111362eb8437105220ac3fa421583ce08520c1c4c70b0a132a0bec17d0026060a225c44d07a6112a3b1c04308c91d8629284ed0ac518ae00687630ec1134605584d101c515661868f0a85b7183c23140798d82188c32b4077809a013c028804b022601e403b811b0c5615646b78dc11c0e37ec16d87e10c421da26b0c5ff04411da612d8e310002093c12b8deb1c2e17fc3b447e18092096c718800104ae093470b824f071a37ac71c85ff0c4a1da632a883510721d8c3b487ad0fc208841d28295053e10ac71986e306591566026804b0ab213b46b045598ab2012c27684eb1ae91ed637087468ab3013c0258f590ab235cc12d84ed1ae115667ac862b00ee01e4027804b1ed235cc311864d009219247918385071a13b45a38b451ad635dc3da848309c613a42a685590b4e3d8c1d2874708561ba46b24f699eb218ac03b8079009e012c6b9825705b62d145a386490c4619340248d6b0f6a120c27184e90a9a157c2ac85a71aee3d8c1d2842b062e1d1c6b2c5db0eb51ed624e8d6d0f6a093c6b24f678726159419a851d030114e629985390b4d3d9631186bf0cad0b8605682e102213d8e3ee87e10ebe1da442e88390e3e178432a4f4180023d027b0c33d07e13d7e38a87449ebb128c7adc63b09053d5619a83909e77010c0bf4f399e8a1f7a40fc769103e160271ac295065936ee09b81b09b73212c3f0462b82360134027804b00920dcc71a862b1ac236e46dd82db1e4538d61b9811b00f2013c028804b009200046b78e071bf60b6c12685e90bde1884321863d049e38d47188deb0bfe1ed432a8f39106a1d8c3d68221052a0a7c7aa8e328c57013c025862b1ae713b46b3462b80920dcc79182c70c92046c03c804f00a2012c7ad8f3b093a120c2e7855f0ab23c9c27184ed09d635dc12d831706162d1c5a28d751ae2169c269862b1ae6185434f4f5b86e60124791807900963d6416e82db04b6093c6ba8d710f6a35927acc11b00a2012c7934f57808a006a7aac4d50dc61a627a9c5e908d613ec2344f518a5216027a7c5bb0b4d3d367a38654908f219c4234f4b89c613a42ac85a69e932d9c5b285a69e8f3d1441a46a38c3a0114233462b8c5617e435c86730caa20cc3af88470d45200641088009e8b21a43d64f438a5a24ba78ac04106ca05fa3dac6230bfa000478a8655017620f4110876b8ed61ed2058c1eb01613d062fe86551e7f3c4422a4f3d9096207a797c22900351ea627684eb05d91dc63d485d70ee220b23d1cf2f0f453cee6b68e0505b637e279cce231e4637e279bc13d03553cd609b81aa9d9716e47654f33821e0bb2798c40b03fd3cbe43688229e5b05cc0b0801a9e5705740b6801a83ff16f40ff4f298b76150a793cd6909da381a792c5d303ce043c10b4f238c9209323ffc7ff0f03217c3c04f158c463c5278ec1e51e391e4e42587929087217c4214f2190d21ff278fc78d10493c7620282009e370c4c2224f19900220843d94ecd8b7e3b3278bc3c70cde1d1a78ac0010bfa3c4e22986551e231ff443488349e1f0c1c17e88bc9e1b0c4c7844853850e0ba23b6c76d10a53c2e20184429e130f142214ed387763b4a783c3e505e13c1606c82009e070a1c1604ef783460752778cef711da0c044fc47c388223bc23cdc7ef0f1b21ac3cd476f8ede1e32142c75f0f860a12780c227080e0aea77fc13f04293bf606d823105853bee18384369df30cd4143840707e13bde181830711593bd6204816708713bce10081fd081205fa778c32f07013bbe1d981da9ddb05bc0ee4eeb83ce066c10a4ee98c3211a2773c7ab1dcb219c3db47f78ee21fda417c75f105e179a3e6c8550f991f2e43687ca9dc704dc00d4ee183ce085a76fc51d0a893b76116827c9db71fb476cc86d0f453b5e1ea83909dab0ee4769c40108853b4620382bc9d9f179c4198867105d3b360f280dd1d97102c1004ec988260fe40f082f5086e02dc3fa81f50f431dbc3d04ec783c202dc0fa8789823e10ee3cd886b0f1107fe0f2816903fd10e60f281fe879b10ec1e684389d8b07842d783f903e53b0e0f185c5082a0822760c0a103b93afe33d83eb0b4d) (ReplayFast.packedGroup 6 0x15446db4ee98a7e3ba285cc0651eb512e625c80b0a16f303460785a6a16b14fc3a250b18ba6084a0d6c06103593cfe85885fd005e3cfa82fc05520bd42ce314823ca16317f432950af8c82120a76bced7088942b63a486f30e8d411602b9044a01f403c7c450ab8bf61962849c61508cd423609b81aca10b12f400d5071818e006a830c759089541662e68ee0a0a716e40fe4fe181ea3f8411e50459f1218d4164900ea06f1d5c225400d8f2600320d6c1ad03621094815c5d31dc1400e32484829fcb019c7f24fe38c523f8a7edc04f1fb53fb62488fec9de707947794ec787fe3b1a782c62921193afe2fc905290db18a47b9486b8c524182434c6292109219e316907090bf013c42f486580ba400a430c74f1d7d215e246905890ab012c82f484b8d7a21b2415c04f2021208602c903690330174815420580ba41120f9c1e103e5078e0f182048417078c10548178b7e3c120fac1e103e907be0f081ee83e307840f847c387361f0a104c1e30411081e0f182068ff3124c849478f8ff21e3a3f5c82b10311df63f5877c901b2084406478390421e0a40ac855102d1e2e42a878a9027219440947d790ca1f5a3b3c86b0ecd1f9e43588148fcb212c430477f90d21dfa3aec8670eb91bc642b86f087a31f9c1e847678fca0f42006c76700191d963b2800c8ebb1d74006503b83ca40ea16cc05705b1404e02e901290c7123c4314f918e9a3e427d5c6031f553e2602e8f888ab3107c2ac42e180d20b82765c1e51d9505060f481408dff1d3437f41fb83ca07ea0fec1e503f9080e0f282028cf71d3c33d421383ce084a10cc1e7043108460f38210a0a319148284f2380e23c8a854c4d708cd429e1f283df07213ff63138ffd08dd429628e8560a147064c00d50878926421a850c64d0e89427e3149083047d42761ab83f0858b12f42d342bf857e0f5c162509b8286075a83ec49320f942663608650a12f1ca42b25095814e03d2849c02f20f940a630a90289df3108c77c5091868205fa847c58d0ac13dce03c82cb1ee5423616586c11ee93fd63138ff4a11710ac1d350898c4e1d7a843c02f0ed23c4483e50859f1a420e7b88654a10317f43138fac8ad716742b5507f8b9e159234fc5bf0d3d41f62fe8190a0f7013c32a9079a0aa419a83bc79b086141d609d85a69f8314ec7e0507385a608f233cc62920690aa633c82a8a0e30b64169900ea0df189c402506d822a0202835c06d071a3e82834c62708e5419e01081c701054196083801aa0c7154423a50618d96195a82fc629202102ae05585a6a0bb17f431186c10ca5416e08d8080a0b317ec7e350578cea1a527d8c77d1f62194a82acfb10ef9414e3638652a04f3df403e455d8aba409a27ac4f50b4d4146037855f09051e5e02c8796a09f16ec2a2504d90c2212c3de8f8ca09710bc1d2484190d22102817c4b50b4d217e1bb85851f191e1643387849093217c424486d853a1804261902e909f1a943e0c7c10fd6213a3f1c86d0fc60f42824c6670be9400e2a89002a08f182c33a86d10d31400e31a9003208b0dd48095043806a028a820c37320170174805901290631c7c41887c08a971ca41ca45478a8e16342a5503180ba40c2805d00b0f8140fe3948566a007400c23a503d81ea1e1c404503b8b7a07f23e7c59d0b2e15823dbc7cf0f6d40e61eb82e68f2b219c3ca50378bbe40d61ba823ea06716742b05029807e40a2818d00720063e32806c051201a020a817c6730d0d40b61af817ca0570dec2aa90132007400c406502989be119a813c5570b4d409631686a485b318b423942a985b20aa4149c0ad0525408e0d181da90c7014480348318fd6218a2f3c8691062179a42ec86710b940860278f8d8c663e32043c6750d3102160428001010d407e0128454a03b073c6dd501b8c6a3dba80cc78d0f493dde14783f08ffb3ddc3fe5017804a3fda80ac63306f608fa809c635047d3dfe0df83751efe0212808c2c90479403e4069003047940363be900b8fd6203c7c45009807603a2803c6310a9e11d27ecc83b0ca920f641e87c0856316147ec42a785620a9c1f850059e42201a7facff50f81400e41087bea00317cc35a4fff8bf219527fec6551ff735cc4194ff9859608f27fbc6050a5611527fac7eb101e11ca2b4c4a11ec5159e2b385950ad13fce28e85649fe31bcc30c85f4832314b422a4005809a064400280829fdf0dec7ec483d8fd620f432845558c62155423a4fed9f8e014441d8feb81061dee410877a9fd319141cbc06509050e561ca83dd072d3f9e01981251f453f960d881af002603fc0514fe386ee08fc7b886569fc31eec3c3c85f0f0d3f7e009800f03553f7600781ac9fb708f47be80829fb318a402c823e8f2f04d40dd8375047e06443de837190961e5a0bbc22d02ee0db61b883d506d93f5e2e784790ac13f560ce85d10ac93f4e0b485bd0a893f461fa83f713c106ce0e581c71b1906be0d98017035d3f3e7278df306a236727e6cce11a020d446794fcb9f9636340e18d829f9707240de8dbc9f9304dc0bc469f80320334779469b8d3e17ac34d47c790aa1f1a7e3c6270ca93f1630e82349f870a7c4ee4fc18a6a169a7dfc6750d693ef605480de842f0f641e985cd042d3eee082801a9f731094213824c9f6f187411a815f02ea006c066846a9f6b108c1c74fb38bd2)) (q (ReplayFast.packedGroup 6 0x2afc58184970ca620ec3bd922b038a094458b522b810645fc0288b01245313b458f481f8a9e207c8035227817e07d2347c6890d1e17d2912c8c10af222f23f8c5d10e5206a42b2437d88220df421a87db8fb61fc2911c5af234948860d281a70035487e1b29204a40f0a3417646838d0619fc903521d884a17440d48214a43716bc9055219884a066c10852178ba2067410952158ba2067410a52138b5e482c908cf1f0bad483e06c8202a41b16742cb85648ad7173c2b584f8a4170ffc05b81f4a41312d427040878da6021a903cecf0ca517ce2f98716a40b186c11a42ef8b9e120427c42eb85de0f7c17552038b9e065c2b2520182d240ea8f5c40923d50e561208394a3ff05a42a151fd8342076a8fdc5b91de940de1e29036a3f314940a05037865240da786c41f1e1947de3ac9198a3eb107c20283c923e947861e491e0a3eb1d6422351f388020eec22351f185f20a0c34080bf054547be25e80b0a3db107c18c8442a3d7059c0fd4ed3883e3b4a800c5f120011f1614187c4a3d30e140368f34a3cf107c8f2c3bd088d464e1e39192a3c716d48cc51e1880a111a8efc3130891477620f831b08913b4e18c8ed2a3b70a0c17c82a290371fdc40d40f9897a03e28ecc2491f69475e348868b0be941861e49060875f0ebc221509b830a426a064c0d30191475611383668193032400d40f981f202c28e9c31f044e09da8e8c61508d1473e0c081dca39b05bc2a251cb8b723b2c21c803b0196056400d51c98c32119a8e3c5b9087146462059190a38b14840a051918b7246428e1c5b9235947061e291bf811a076a8dec22706d146ee28e8562a3730c948dbc757236b0f2422551b382de0daa8d8c069003507e629381f8a31317b48c451af8b721d648d6c5cb0bb946ae3ab8448a353173426351a7883a0ec422351a5829607ca8d1c3e50579468628e8540a33f0f7c15e519d82ea10e28cdc759232d46662e485dca32f16d42ee5195878a464e193844aa3230354100518f857646361458694a317010c84951898be61a528c3c24105cd46162dc82009b9b02ec07882f70416343608f8ced8f161e9a675cdcd19da017402d8cea99db3734686805919d93736026804f00a237327b5c04f091e18d40418f6b08e9460e3049124a173129c85c5181a26a0d2c898517f8096046403e517d838a448c3d68084a2f700c489a8f191fed07e601d818103ca07e42d34ee380ce3b8a8bcc635047945de892811b1ef145d63bd8084a1f701a487d51738046046c7bc9156a2e3174410a507d839601de041807701091ff601090670ffa41f2865c531219545be0128feca2db18a432a516b8c521da20c6c0a7047203ce079818d0c550b3e2ff80230c52012c3ba87731e8a3b946b0822310aa42cc11f832f07f60b3c16887c58fc61f141515169804212540c85167869208728a1c61d22854596303835100fa458e3d68222a123182484851618ba23b8237bc6f7067d457e3bc915d9b720e8a8adc03f08c9456608c8f6ea2af17fc89251558c3a011423551538c4e124401191518bfe45028a7c01f1edd45360128082a2971adc32b51498276149a8a3c5ff0c461b043279124a0db007c025906ca28b04dc1ad817ea287011423451419f620202883d10704453f663bd8fd89f6f0b4c85940df9f6e037a89fc49d215144f60dc8082a277183c25490a89dd3010c77450a9807e42a227ac60f225113ce27984f49ff318bc7fc51398c5e20aa89ac34b226944de3048452a25b18bc00f8115225944d63038222896f12dc33d5133866a0e4a898cf390745441e8838156913b14b444e512f8c5e08f2896c2d3225702047be823ca253127c233407f80960b647b5807ea00b1304239900508a5449e8728452a2430154890512580520a641105123805e0d24111503580b240d2890c0a7022e3f827d6c05d0c5217f42448faca23700c4244911b044544268848834906f0c2441b8656a23f162c2b2511d832e0502327cf450c9d446e7a288351f8d446628e8fa4a0ff147483f476b806218240c8834910061dac11143a786921f8479c83a6a22f36e41d35115806e0afa44ec60904423c6422a418991d621f40c4889ca227100c221911187be0b02887d0630aa2207e40f880aa21b18a47a6c7e10bfe3d32885c5cf0ac144267a28222a20f1e4c3d8510586ea4342881c167081216fc21c5101806217fc32988351e423d14229822109820a547f350ff8c524352848c03108aa088c294909087031d9c3ec8380a1fb013c833500f8c6a0174165900ea1f70b9487cc64304994386870846ea0c7016c83150f7883a111281ec05705b20b3481e50f5866a0d9a338c6710d4943ce14785f4a1e3188c84350ef9e22195a327c8350c9d43b616686a4a1d7182c82b50e98a7e11aa873c5ef0d294396788864e8fff1804053802b053a030c3ff8452a1c715040bf502b884240aa870cf3d101519e602c8678a1bf16d42a150dda1b2195a86dc5d50eb5436641990d79ae63e2286ac5fd0ca9160e79e8582a1a719d47f850d18bfa427a867c163028143362fd8654a197181422a418b831611d2864c5fd1e091d963b280f4a18f00e4862c60f08cd3f861648fe0a187101421c50c1884a084285fc33702811d963c38764a17b0edc1ca465988ce119430c85448caf19642ef8656a17717341094db79bd6) (ReplayFast.packedGroup 6 0x22ba342cbe109122f92331c01d157e00e401b803516362ca458686851646198c5818b1b0b26168425786d509d62c7c39c8b390a861b24243852d1531198e5818b0d16360f642c983e70b422cc41b785490cc51a1630086c71ac23d1441a84eb163e1224313865281832c2422b9231003a0f641f582c102361a943e880c1028a13c45af414580a21b1c2fc84910c4e4502060c05102360a7400e80a7108a1a1463e8045008630445c78fab0f561ebc3d9875d0f021dec060814500f91a1608d848b0d09211636385f90922189c7d8906c8fa30074275811b053a324c36388450eea1ee43e88309058e212c0218b8b09e22d6c82f917f186206e40e28643049a2ec41c28c66909716942c984e118f2130c24b88af140214544fb48458bf216940f4859b0b2616840f58f211e8a3eac85b8f5718f220fe261849708a51cf63d9877b00ed1a963528603224a1ecc3bd845724620074275873d22ee41b402884f116b51cf639e848f107d21061a589e0907f0f6414e83eb0582327410d83d90b260f9c2d0849518f2010c1b78b8b0a8a0d4429789dc8e7b180c89287b30ef61ebc3c0811b053a007441f80c3000e029c8bb807d0e7a123c0e58c6709ee2d4a41fc3d907d60b0441f804309520a743ffc4c105b60f641f086d50e721cf438a844513c21ffc63b86c914151ffe3ff8349173520fe261829d07b20f8436a87390e7a11146478c630fff1b243eac42f13e11a9622b811b053a48c400e83d907d60b042d281e90b2607ac35287d51eae0104116826b09c21ffc41f84c318c630b45c381c5009e01f43b98ee51f1a1cbc645483f83ca254c4ed85930b4220fc0aa854313fd20fe5c3866f092a27da3ffc5930b4a138450184c318c6321c5c3834d13c11f5614e807507b20fac16085930b4209dc39e87d50982130c604866f0086151416d47d58b4a164c36a8a0309c2010c5bb83cb0e7e308c0e386c912291a96352845702360a74918801d0b26168412a84f116921f5405387ff0eea1dfc06184c109863024021860f09520b6c7c0870d0a891f5635284570c6e48c45a480a70faa1ac412647ff803a304a3eac11b053a00741b9884f0eea1de43bf8db90186130c604804316ee27441d1904b069a308c39c8c1a8d4b095412f8c048d0b130c3ff46638a620d444ee44578cc648c400e868508ae1ddc14d860304421eac42386a515de00e464146a5858e0fac1f086730d7a1a9431687d500721ea463c47d587d60f843d48ae488af0f641f582c1058e0f8417685a50b26113c27084570faa19cc35e8841157e212c41f87a9108e40945724841806e2f223eacaef006e305a22bc601003a079414d82210f561ebc3d98847108620043ea8b2d15de130c01a8953108a115a3eac6730d7a1a94425862d24511f4e7a287d08eef1ddc022803915a11dde570803718111a161f583e10cc60ba417682c7246200743bb8b290d0a180c11087ab0f5e211c3e987d506121af459684ed1932014424791768fab0fac1f082c702362cb43d486730d7a1a943168b1e8eef0fac1f0866305d20bb4163923103d207ac7ab877702362cb491787a90ce61af458f862d00a21a94239880d10991dde02081eb03d23d5c163801d03ce48b491c86bd0eee48bc14e83090fa21f54420877b109601f45c381b7037207145d68c6324830e147ef522f9636122c91447778d7a07ac0f48f5701021dd43bb8f210fa648ba91cc2c7165a320c14e825519561b1c24b8836a45b07ac0f48f57245948be184829d16362c0c3009168a45b0144914922d09da3262916c6bd053a0c243e88841109613b463c4685803a16942cd85930b422ca45868c1702361af418487d10faa21043bd884b1812010c5bb89d10d0a01f24e8c1e903ce06dc0e281b9180a2e7c3dbc3850355198e3db86631791213e08d801d0b4a166c2c985a1039645fc03e8b490d0b014427690b68cc7198c3db8bed0ce62ca435e86031f561ebc42186848cc7213c1ec83eb058248c43db8bed1652164c2cd85a50b42218400e8b0d157e180c11087ab1dca198c58886ed809e3fe2331c6730d7a2c34301801d04423d1441a87b30ef61eac1ec83e713a22c8c31e825f162e48b441786ed0bea18343318b3106d20d2c4ef522d8c5a2c7c2768b011827072c8bf49d18c461264329484f909e2c22489c1eb03ce48e2427c5930b4a48c401c84e107b20fac16087b717da1af459481eb03ce213c7d587af10861f4c425891324722d5a489c2cd022e0c22427c03903d6079c60484c313a20b3404a81111691211604b8b93029a244a3dbcbed0b2616940f581e91eae138491883d907d60b0435e8041006e07ac0f48f57003a08b4427829d108a2b845c3811b182630b4165862f009e0c243db823c982707ac0f48f5704a209546318c7d038a188c24c8ebf20aa01da422c29d03ca130c300884b13a2254c4ed884505962004229845702aa2dec5638255092e2e3a427c6bd0ce600dc0f581e91eae2c6c55f8601109e2c4412a8b230c4648b2427c2cb0c5e013c427823c9653304c9178b2898270a6414e8c12a47f48fc16682c9187548fe2d2859b0b2616845a682cb1e9148f60f581e70a02044291dc415086948e60958110a46f189c7b752358c9e3582919cf45106a1942918c1e903d6006a917c29b161948b60f581e91eae2c6c00e80370082))) (q (q (ReplayFast.packedGroup 6 0x1cf48b34ad585761a6a568c1cb18c527fe394839293db072c5c148e58692247a462c0811efa3fe2444c04f204e3fe2298c1c70109001e003853117c920a65888c3b1862011c5a6453183d607a41ec83eb0a623cbc15d464f803e009458d453181822f44327853113fe2224060864f0a622b4427d86dd17a20fac1f088c505d20bb412a84ed161a097c4728829070e28445e48b0917f60a6421789ec90531ccc41448e587b20f8422148c5918a0f641f08f96918b2b4491e80c10dba2f4409988bb917622cc45582f911c922ce17a82fd116522ee45388bb11892b460608ac78dba1a6a45dc30311752b0e64e8cbb05b22da255fc62d1edd284658b8c6718c63014028860922ed210659a8c8b2306307a414c4ed070e20a477889ed14f20c1446d482982262fd45728be08a6322245778abf01821b745e883eb07c21a6c2988ad505d218bc91e912115851f5602a8fe08a632f4444480c10dba2afc34d81eb03d2006c2988aef04be2afc5e8825515a20a6439c87d48a9320a406145318a62097c12a8add15e60f641f38ad106d20a64420453195c22bcc3028aef07d60f641f0859307ce168456a82e9059648f45618055142201041358ac70a920dac2988adc94232b5456891251dce3fe2298c531069a28423eacadd07b20f8457e84450d861f52444c0c10cea1b4c4448b030c161a5a586c023003e2c32581c00717c92bde020921e95cb01447b68862945b15341af488987b20fac15d81eb03d23cba1c3c495091e31e2003c0c107d607a41ec81eb000e22241c38f5705761bca1c3c4eb145a125c2488386945b2b942448ae09113001c24c8888917f16942cd85930b4242dc45f8c98911322245e88abf15de2b4445fc6c10c4617fc91991569113001c5e883eb03d20f840f58f5709322afc5778ae10d82122457284ed15860bb408b82cd03d607a400d81e5111223144b1822913a602fc2808a2c911307ac0f4801b03ca143427f8889117e08a405f88a68de718543794ad998f220dc6044a999076452a4ffc11b161120de0289152900301747824047814e045c81e400797a207a40f58047000e2afc5708f5715a2455c8a38f4515de20d40f581e91eae2b442ff8fc713fd001e0038bdc870f13ac63c400797a203041f581e907b207940f58f570576001c58685ff00460e1c41a883b1e8a1dec111922b068206dc0e081c7160e2c0c3dbc0431f910e1e0f581e91eae2c342ff80791f8e2cb42758b1e800f1854003811b03d607a47ab8615070e1dec41d8079182e1bce26a8086870f007c0f481e700ee02040db81cb0382013c6028b9f0f6e2ffa003c11b003e0a648ab9173228e1ebc3d98f45000e01443c0877b106a030c32b84c10d6e1a6441b86751931011e5e8804701810d7e0288474808f011c3ba877b1e4220ec32b86f30ed1011e4008a990bfa011c790883520ba1da44278fc70c520d7c41b8b1f19323284618906d070e43ec5ad483789d613b4596906d16c90d7e63784eb18cd011e01285fd089e1fe422a8ff70a522f5c1af811b00ee02040db8047009e079461f902d16f5011e1af8077038206dc0f481eb04a220dc023801a906f07940f3883686bf07945818b3106be05f40db81cf010601345834837a3d205f41af8bbe90032a6455f8add15b2188431186250c522bbc57b8ad5070e093487d8251058e2b0c56881170532455c41b87b310021bca56cc02b0bfa07a40f28655210e20d45638f211e8a11547fb91830a522bcc568835f0082060254cc5fd03d2079454c8655210e20d441d8f211e8a1dec56c8abf158e00ac8c184551fee2b442948af300822ba61b281809533188c3138ae90eea2a6456c89fe95d307a40f58f211e8a1fe4379865710761dec56c8abf158e460c568804100352b6601281cb00ee48aa54ccaef165a009483e46f38c52189c31286230bfa1adc36586f315de27fe2758ae48de7009480b8453098227fc37984eb19751bce30986f320ae32fa379c6130de61cb46618c45140319d47c049ff994232943968c9c922b185442648af8bfa17fc62480451805213e3128654909b1354233484580a21ffe0e580828d4b17bc34e464f8dba135434d40c1a462030462a8b150c9e1a9462447778d721942352c04316fe00e456c8045180600740e386a5091e31342768b51009604547d5873d8f5a01f2352c03915b2010c5bf81c7008a300c00e86638e7a3eaa327c0c1162a3154918801d0c02193c14f8c03006e010456c8b7f092a071c8b488030efa01da327c5930b4a113c27080c1162a315426183d907d60b0450140c181822fa20dcc04d037201f222bc3bf06cd030691883d907d60b0422b80c10c9e026c2d08593007200d42a185a509c2198c14e8777098627fc29686a509d62e2a3bbc03917b9193e1ec83eb058248c422b80c10cc60a7432784eb15ca2114261877715c2180c0218fab1e8a20d43ff8ae90d8e212e313848d0ca51ffe26085930b420b6c3ff8544908b030422b923107b20fac16086630c9e13ac572829d003a1a943bb8fab0f5e1e043e884f115851f46053811701851a962d28593089e121c27089f68c9f48c422b80c107b20fac16086630b4a164c327844f09861384352464f890a1ddc5708603095212745748ae50d8e189c3278faa8d4b48c422b80c107b20fac1608663053a13c456181170266) (ReplayFast.packedGroup 6 0x3dc442b40d397d2034c1728113183d0b96069923717d207940f584dd183e04a40738b5b052a0ae40258c0d01021eb46b040d397d219d406984dd1009034e01e800f052a034c1728f451ac22f22172c2e5100e41a45f042e583d6079c028804f009630c45ad82e50221201601e803b007e07940f380e5022620143ba8081010a0144027804d036e31e45c58c0d18622ec42fe917d2482319a402cbe91e8a20145c38ad918121adc2ff82230d320d443098c86900b3c8491b87f91715091e5f481e503d631340288247100a02043ba877b1e8a20ec41b84dd01ce22bc7e3483797d20a5415c8d61180520160f281eb1009091e0288be903ca07ac0898247003a009407084df1891091e0898be9183e044c31381e5007a300c41b803f189222bc31390048007011c5f480030226091c6268051183e00743138be903ca00f460184dd106f039414a8b06848f044c5f481e5048e0144313883709ba307c072801d007a0a5460b8b079ac23bac23948378c4e2fa40f286c1106e13747c980e5003a00fc01e8295181217fc91a48378c4e01443af905c848f2fa40f28c9909ba307c5c180e5003a00f463c8295181a41747a38d608007011c0f481e503ce091c41b8003246e326431186c1160e41742fe883510763c843bd8455010202142948049009a06dc5d881ab070a319c0e2900917152c1e5f481e903d631e401f801b117e01248a84ae189ba07940f58ae102520382001cbe903d207ac00e8003004a008c58388bf207a46c457048bf8b4a07942cd85930b4207ac85b88bf18f12c1e0f281eb190622fc60b4ae183ca07ac5ab88bf169120de0238be903ca07ac62c8805803a2b82123c04717d207940f582470c52201462688371ede2b8601280231892300c45fc4df10ab0ae40734805900a091a41bc01d1edd20165f68629009e3dca123c04717d207940f58c27186230ec360883717fe0ae401e84dd01cd011e5f48007012a012442a804700d2019c5708805117e091c5888c311746007c313808116031dcc462cd7320c5091e003804700d22b845f48855100a22fc0338049012a18a4462801f162a2c7c5838247165a20047bf85fb162e1cc459848c58c52001c024809501021dcc77290b3118a0b2c7b78c4c918b18a404a8f6f193122fe0038049012a31445918c351956007c4624805917e20142478c92900b12444024ae189e2011a123cb23160e2c4459a84911031011e42a8007009202545f48247008e324c6268b5b163e029c402906d0ee63b943c2905f186203d416382cd1932190c5864805890a125c63b8c78808f001c0248095008e1244313914f0c4e12445808805161120ae2fe8452808f001c024809518a22c8c5af801f091e02043b98ee5008e2ed40368c3500e718d4415404797d231445af8b23000e123c0238cab012a215403a818500e6190c57082c7161b1b4c7df4ae1891e012400f80810ee61e1484a424790aa001c024809517d22c3445f80810eea3d141238ae095df090c1734ae1992631345778d611819091e04a8b0d17d2215445f9237000e01d413d824700da02540248b0d17d2215445f80810ee635cc3ba8f4518a230445918b5f176a460c8bb80470aaa31f43038cab1966434c65748bf9f062b842478c93163e125c63c86f3117d32965a482d9182d31665708c4d18a231643118f6e90ab001c03a807110aa09ea647c49d12292d463178ff9047a0b4c5a84855800e01ac038804917d213ac64e885518b231246138b5118a22c5424b912c90ab323c42a8b6516be2d348648b5690ab2c243b9877b1dca20ec6508855227232aa650cc35187641746164c9d893a31da647cbe9090a31dc24c8c8b892a31f2584d06d161131de26a86a2905320a461349218a5e0d344904c55856a13740724b9f8c2a12642d281e90b36164c2d081eb00862d1400d90b700da189c5cf81c10aa2418c4058f3d1ea213542354c3f8346075a60fc4dd1f25200e401877d01092ba629f8ae89827071c7f64c058c0e0d448834bbf859206fc1ba917f1efa08e2454c8a9017e23325c7cee704412e0e01f84d71f252dee1f583d903ca07ac07080e5007a0af25b4c48b08e52d160f481eb00e2006a594c60900622c0e7bc822095e717e43294ae198a212446264ad58f8e1fca3e9d15706131f4c1844913a0aa3afa006c00d02ad1a162478864818307042a88f6a812b001c5e88b09022e046c5a2805f1599001e00381e903d62b840608007109a2f745e880070182213404a8b09122613041f583e100562f2414c91830f5e1e043e88684922713045e48bdd0062182458191828d0b2d1448984f109da0ba41308684812b03041ec83eb000e48c401b82bb15aa021c4268bd107c22c245f6809505da0ba4276826116362ca204ac03717920a644898b45022e0b3404a4ad58182001c918803717a2182c56a86d315e62ca65f28b091792451c5f64af381822b5436983d9000e48c401b860b07d60aec4268bd107c22c6c27687a916122f245f68b450532045c1668af295ab03041ec83eb000e48c401b8ad4909b185401c84ab10992c6e3428bdc96073c6422949ff834627fa579c09524612bbe2d2859b0b26168458f8299216d23a65ff82c91691229e5ff905f1821025604a88a6912323a444880bf11592b8601b801a95bb0fac1f081eb03ce044427b82e88e7b)) (q (ReplayFast.packedGroup 6 0x1a0e340868290df16cc43749ed884e043c10c49d18816472a4bec1a9218124561058ced024123a620481fe801b029c013800c91cb174c461c0ff1dc122fe2119186917b1c548e648af87ca0f5411382bc913b101c44e48a7880e0f04113889da34646f2444c0691f4121d60218fc123a121be05c81f490cf00f415c823490ab184c5004571804a17f47f686270bfa3f1c012883510663c846b984550ae20d7a420cfb9042920a601185ff1fd91bde297835102ad04e609c86f6900b013c85947f98bfa439480b464f9e423d148484637808643a2253d0b90b9e129c3078569218e16ec28e902e8b4b00c430484548a63183c24f912900e211a47ad83eb8b7612d488c43d980c204dc0e681b0870f07a40f580d2848f0d4411141df84c60daa0c4c375213d03ce26a8694812b019c0da408b92fa02dc4fb40478bfa124c782400380062b34023824703d207ac045801a808f091c918809117d2166c2d080f3000e025403280610ac6011c0c48c4d174e0e1c2a888ea831303cc003809507c2018c1f5805f05ce077c02380650b361684030856317d2079c1c383d9011a06221eccba305922d021c3c84d1635077e032859b0b4201842b188bd118602342bb8874808f03cc0038be903be019402340f3848e03cc5f44247801e00cc003418d80ba219a079c12d183d039e01886090441011e2d2859b00be13e2001cbe90006011c07380f300fe0e1a079c047168a2fa400180e700fe03cc24a8c2c81e7000c5e880e7008e2d140798095000e01ac5f483e107d60b9c31b807f0a621b740c6826b078e3e0c34d85011175063624a8c8315a22222079c0e7090a2fa4814849517b9039e5e8804717d2000c1f581e903ca0f840f586dd00fe14c41238b45094613b417384eb247e289c00d804900de03cc26e8c1f01ce044c14a82b907b103ce1f083eb05ce48fc1f3809501021dd43b98ee50f0a06345a886c316222d345d18c4501e61cfc1c78a14831b16942cd85930b422cb461d8f49031a2eea123c24717c118de31d86750da21ad2123c04700062fa41238531804600940f281eb00fe193c60484dd10a9091e028804700062fa40f281eb048e14c403f84dd183e04a40738113052a0ae404087731ae632945948b5705b2320a298c24717d2000c30586750da2137434a43d997ba2ca45e440f3814e03ca123cbe90006001c0ef8051012a02043b98ee517a2011c03f824707b2014404087731ae6095465287751e8a11b412f8a11226a2b0c3978ae510810f662368829247e45e2123c051012a02043b98ee5000e01a45f68ff91799077e1f583e10cea1b4431b86b509e22bba03fc4a91229011e5e8800f000e00f401d803f003a000c02381df048e0f643fc825f100a014444e8531038a01fc041886f0ee635cc652407f99062d5c08c807e8a63003c003803b003a2e4c2988abe913b31bc5a9862d22b121be17281c51fd61eca402cc79171630345ad8c670c1204648be47f983ca003c003803f0076011c5f483d9025213740728295007a00745b98bc9113a2f721ecc00f000e00fc1c3424797d21fe400141df87b2011c007800717d2000c123800f000e00fc6168c310916007461d81df0c5a45645a647f9801e091c00343d9801e001c01f8047070e2fa40018247046e007400781df07b22d6c8078b6487b3013c08c80810ee63b946b98ff91f1232620efc3eb07c20ba400381eb03ce04a40884047800601d4023823703bd091e30586750da21a5406d8696808f000c0078007007a00ec01f83eb07b2166c1f0859307ce16840238bcd09463d743d48f2304be1ca41b385650a86068c12387f91812318c56888e48ff3071c7a142e58c12448a167c2cf10ee053444542cf82aa053c4374247801e001c01d8b7283bf003c003803d03d2166c2d081e71eba09dc1e58737076a06ac2b24047892a003c003803b007e2e1c61681c7001e001c01e803f181200ec5c38003003a0fac1f0825f09da1ea46318b571e460d248bf837322bd000e00184990006011c5f484852052322a069c03d0035000e5f2804700ea2fa400181df003a00940118021168a201406941df800613ac0238003048e077c5a2803f007600f46248c830d820b9408c84ed16ad077e0238003048e077c5f48805185a1fe40278c4916ae04641678080900b185489f42cf989248fc40241df97d2137405981df03ca07ac007804900e201ac0738f930572044c6478c0901022af461682cf16ad091e001804717d207940f5844f048e229c007804900d613742758c1f01ce044c14a82b901022ca460188e91009229e123804700ea48c401e827a906f046404048058ee61dec772883b216632823fcc12915b9091e0018047168a00ec1238bd102321fe42768b3c8ff313ac08c88050c461b042968f3e8a632dfc08c8b3c848f011c0018b45007a00ec2fe82470a622dfc82e84eb172514c629887751e421fe2402c5a50b36164c2d084ed1e91091e00781e7106a20ec7908f450ef611540408085009a06dc1238b71248227b2123c24713a10b960f38c09170e17fc64186230ca620d441d8f450ef61f8404281b918c606dc9208bac848f053c11140d398122e1c30b82b9046a0d6c13f4003808e2fa4001824701a600740128023004222fc5f481e503d6137457080e7057230245bb861508d614fc5cf8c1b114e) (ReplayFast.packedGroup 6 0x1bd637a8716a48f101421087db878e111a1bfc32f082245f43ed837ea48b0e6c5e647c387361f0a921c6bf1c1149061158278a47f0f2c335827ea47b0aec33a86170d290d4e1fe814b06a62d2237ec6fd0a4a0cfa91cc33d072148de35786eaa45f0c2c120842310a548b625280a286fb0cbc1be47f98c461fe21bec39b06f948ae00c801301c148a600c80e0875f10741d74cbb87f232ea913c4f10dd5263e0a7898ea12b0e8484a8b48a43f08a4907c0970501480e2788210a3ff1ca43a351e98452036c15f51df80660382784c4211e1146c613c91b104fd476613981dca3a3107c8ef4c3b8c7617d256cd1db18762b6276dcedb0fad473619491cb8ea23e72508c8bf07ca28428dec097240927de20889f6a36300dc902438987120b9a8d1c1a320fd1f0e8d187c2a34b183438b51a38fb610c28cec7110e91461e1fe85b102aa07ca8bec41108692e9e01a81788faf10645d3479d8c721caa1a9c79d0fae0d4a222c31b083e1112385c7110be91c1638585e10e09077e0ef836ea2f313e48b4c4790a2d459e33b84f8a2cb003c0bd515f86d601041b45159802a003c07151539fbe35928a8c28d019a12e28a7c4110861450628e8f2988b23ca289cc28d23dd44de25d9118a25b185c34b5129848a0baa891c3350e261c3c5c94f778e9e3dda88dc6b10d6617d2883c51d0b7611642a050fd8d3619ea87cc0b323dd43a601d803d06d943962c784bd17fd31362df840918993cfe29285a69717174c79f481787ee10da3facb15081207942df9103102e1a7c3fa8b8a872710941c941758e2a16f40ba50d386ce186c1b550d18d36382a0bac1751dbd432e13c828100c609323f5c7eb09910a8e61d82a2a1930e7c21850c780ce06aa3f1cbd90fc5430614182a0a16719a43a450a388423b82263c5d3098d312661d82a0856b032c15a8c49003542563cd8434a10b0a1c18582bca1030664858507d8b620fe40a681f2833f067c8ec4f7f880e08c47bf50658842111a82ac6430d69412e2cb903d819602c2817cc67216140b629187210e1e3042813d1d7181a17d2812c335071d40462e9900f842a019c7705009880e05c406b81faa00b37d46b482d31c19400e2c5858f09f13fae84284f89fc312d427c4fc580c206aa7ddc4cb1f4e0b027dcc3e505753ede01980a29f6b00440884fb18a4e169a006c52f00193e5e1aa83f09f270a2c6064ced8ba608546768ee09f0719bc13e4f7f80660aea7bcc23311393dce21084429ee3107c18e8ed49edb0c742254f5d890a19527abc28104f2018c7d04f5180c643e2799c03506d92dfe18882871e651a463488b7e9e67109c7994f4981ae0aea1c9c72903520e4a5ddc5bd17753cbe19a876f1df21d347974f4383620cdc09b836685e30bc412782ec9e671abc7994f3f98ce3b82643c253190d3cbe19a8ef908461d3c5c94f19833a075a778c5cf15dd3bae03a82809b9b1c540b7836c8e4f101c393836699db064c6334cc38e2608bc1b64cbf851e303265dcc2710dd32ce05c8788995f0f7c1614cab87f221ba652c05f00ce0752650c66f0e91326604b81dc88fb068423e8566992711440c144e18b1a16742704c8b8f1a0c043f78436961306745844c8787ba0d9a641c5a91de931f63a7828b07e11dbe20382330e260da2090c76f024131e60cc90a2980703746014c6f83264712633c10b1f75316628e8fd298ab106c1054c518e2617d2084c10d20c9040e0848102989b05c49074c4984f2018c1404bad81e2106c5d64c3b8f8e1e7a61ac2311f2930c67d3800f1f4530b62e085a6970f057c0b8801a8cdb19b45c34c278f3610da60fcedb086d2ed633683171769306e1f283d706d1040e081801a982f056c00d4c1186721bfa606c4bb0cf5302619b801a980716fc10147f582be006a3b7c76f0fe92ffe21c82010076038a5f6c201087200ec7d14be58f360f325f0c72706dd2f461f8828b0be92f3676d8430979300fc23546f98df217d25dfc32d1c252eee0ba8202957f16f455f4bb58482028413f4bb1851612da5d6c5c704152c562048b14974f063c2e38208974705bc2a34b9f845e0a02453c321114d2e4e2fa872304960e42393c3e505851c8e39187270be91a9e35386ab0be92e1e1908b869717102421c4b8781422e0e113828096ff101c1888233050e0af25bbc4790acd1aa635486ad0be92dc620d8dcc96d300b48b240df808a037a2b8c4890ae11bde01686f68ff312643fc4b65809e2efa579c62915e51ffe02787fe908b123c42246638052198a3fec4930ff92d7e304911a96b7124c8684b458912420234fc0110d3d14c65a2853096af17ec42742478c0e091a459c2fb11652d4e0288b6896a314949014b4d8a3a47fa0dcc02103712d261fe91a480ef007c03b4b41880e46f259ec49921f92cd601691668323013c7db402f805e06423a5c05520211bc63a586f096630ffc56c4b2d825e3152594c031226d2c8e02e9178963f125480b4b1b805e432a58bc1cf23d12c562de919c8aab016c2aa4b118842416240bc1e5102d2c3620281fe9613174c4f648678c2e219a09cc357027118de30c8636960f12b48634aef80e2400a572c0451f892b86210921495bb16b42eb4ad98b66489a568c5cd0bb92b0e2d984350f36489a55fc439040202a47964abd82e6080a508c2411f6927de1fb83010861)))) (q (q (q (ReplayFast.packedGroup 6 0x18d47c352bd8e0e178c81a52bb806214ac382c34b0e0a44d28b2c0310449309e6138ec49d3317248dd4d1b802e4592689cd130396125474c4d139a2e344c24381c31a3641446784f8588022eec22347059f0a1c1295ace5d090e396294ec5b904054a3e2da8edea4ff0c0c40b51b3866a0eac8d95225879632825dac3b31769211601188448d3f079434f5223880a4192637c15d18dd44e62da8ad0848f00b4123511d87fa488a872c107227132fe3588cbe9ef318347bc50cf8826104450f50339dd20d9a7f5c3ff03e92abe5578a9f0ada2a6a557c5730af22aba170c50d05c137361e18dcc9e4f056c88e4f0b8c3211aa62ac5c511492f2667a84971c09266620a8f0a91c303c462a42e185c20c841e082e10dca2e0a1aac5cf0ac50b863ab8355078207740b384ff01ca3bb428286e50dae1ba40ad816b03b60b843a885d50b822f2447085cf03423faa470c1dd02ce03945cf81db256a3bb40ee816702b605ac0a1801b11c203949529139244a104c7938998979301bc5e4801b000e47bc1f68f4a9bfb165493f4d6980de120a3d1c7a30bad349e32485f491c3237c2b688e095172a1c2b68a8a90ff171490843558dae0f04170887f0e2a2c543358f5f09fe141437480e5173e0d5428e87291a4e400c94e82809a4f2e7c1aa851d09c6414417790cf1bfa3e8489c8177003521fe1e082e109fe141437486df0dca21cc43f80e5173f35a49478cdd0236349a43fc40921ca2e7c43f84f893fb245c2bf89fc973f10248728bc9205a0bbc23f903305022e7c11685f50522038a819cbc908fe10240fd8b9f20662e1a5e4caef04fd23ae01f846690fb137c5e4435586aa21f42ba88ea85230a4433d52b98e264ae244dc89b08c94ae6119861ea04f17d41459026a56f0fe422652b580da09fa959c48d1ff94a362f48482a06717d414891ee93334a3421b844d0fde170c3c68ec513313c9e9538c3585f60c044eb4bbb87ba0f4c1b44911a06613e244cc0190026038a440c13b02f521c620382bd186a0b02170c6d705c11b6e2a78ffc85c30b841e088710db61b845c1487190e21c5445382e086ab15fc44042e197760f0443880eb0ea21adc27f85050dd21b943ab871512122b0c950891111320434003827f05020b8417186a30a8e4ad41aa836107e12266075889905021a8c7934f8b88023e2a874c5af11252eee438810b021e174c1e086e90dca09fc4208f5e958710245dd49b58a42433a4cfc3ff158521c6438832110e20f043358b8292570fe40fa48718dd221c41e187570a0a03ac3a884ff0dca4a04958892b12223c9c44c928903b924ae1e18105050208b463c92b29217059c0ee487189fe21c243fc5cf127521ce477857f0af221fa438c7570a0a03ac3a892810cd60f0495886e904fe0a0411688731e4e2444438890b0afe26d2488d283152521ce03492b1020a043c27780eb1e4e24ac4cf891110e615fc456492b9256006c91087609e4f33d47028e090ae23c9a484d0e91f4521c6941890910e122062b98880a56b2fbc5f38acf17be1fe45f852b397c2074a88ec52522394ac635184630ec618641b652af8c1e11a2956c22d00860db2541c413147d24ae49589290aea2a0a495c57b0ada24aa49dc93b126e15d4557493b8af615b449d52ab92824aa62bd8ab4a54f22dc46482f511cd4a962d785ad0b56261a44dc045113521c6438857b11414a8e83585609347268c44b48418c8e41ac42049a3910e2cc444f49438172250a484d283060224242bf89a292230c0417d89109bfb09ec6fe827ea19f0cdc867511d866e4472352c5e90d494a76351929c9bfb0d6c6fe52a18b5e16b44c5529f8b5a23c294ec54306ca150294dc011001e04425e8c40717a14a660cb81d6a52f16bc2d58992982f00ec60b52958f1a2cc2949cde7053e386a948c61508c52f2630a8bc8a51f046408b8cce96f72dec003528d87f20fdc4ac47a38f4608224a2c0bb016e2512945c05903112f860b5815b18cd226e203803f00862f8244cc89911354a260ad816b02114a1e0ce856292a302e44a852858a3a446427185629bfb1a8c1ae8546935730241f849a1859a0b246fe489b934226ac17b889a933f0bd41809224913322644cf82fb112d226617a830111314a0e2e28415139f175c3d1820a9223273c2bf8910a50316b42d58aa4a4ff167427c4d0f9a1e071c6cf527d87ee22d2090c121079949ee07f92168e171c34385479b96621e6c40b5279884a239256cc0bf0d022b6293bcf2b03b9230e2e98421118517ce30985f30d292d362de8b4ca4eb020c3d68220a14f16f41004fb580be3ed405148bf876a090485388bea4e701b412652718cbe1d1a04ad26d0129431e93690c699870f046614f4984523d22937c0d7071705940fd413d871604f23e1c4110f8535a669d8cf5022a35a2936c019002e044237cc6f90b4d49ae30c8716a4d308d402081dc827b04f4933c6fb067d499608682eaa4c70f2c0ed4f6d878a3db2930c6130e2d49662df816524b1497e38a91b2a4bb068402f81da9807102c6014abd8b7a102c06b8abc922b03c448a51a78806469a4c7c14b131d496e0759178a4b303640fe52578e2e495639085230ac1494e390872523ad49462de9118a103319c840801aa49f19147ac524d85060fec3b3524b8bd2185c86551798b9e45e2924c0d70405) (ReplayFast.packedGroup 6 0x1caa59ccd731dca3fe411f83730e9a2ce4395863f1f12326a59cc54d08ea2f8a57fc8b91dca3fe41348aff16aa31c427b90d718d12bfe45c8ee51ff235cc7c68b6d198213dc57ecf8919452bee1298bce942b094c01b874f0e9a16442cf88590bea30bc30d822f18822c6c5be81cd026e438a490c25304ca09a445c8919104220d47908ee50e9e168c3a683ef0b3216440008921142a19142af924f10b21cac30d837315f630bc7fb8c4095f7417c11d82cb15f62d647fb8b6a95f713c45f74a1584a62852490c253124228565f1805d179d2486129826912422f3c5ed837717f124861f483e304a609a41c882651172246477283ed12420b9c50a8afb20be0b2c2758b6695f72d3c1668a1789d630f250ac4a51429248612988b91dca248411d8bce9243094c5e7825304ca09a445c891905960fa41f183910b3e24842508fd709ee0f64642908717292486136825304d20b1c1f483e3072200dc3a7874d0e8a186c2fa847f1fca0274676809492333b941f183e91852311c31486791752246441a8f2112420e4462f83771f1a404c6278a17189612845364a17800200dc8438f411fee2e042948c5d06ca07347d449219dca311c33c8ba91ae63e2462784a520a122e6132825304da20cc45c8c531852246631486551ffe17f462b884d189522e6419826904ca094c136882117cd21663a7874d0c3a17d2421c2c909ee2d82410c0370e9e1d3441088430c3a17d431086411d7e01e46478cb690871d3c3a688430bea188432090d500f23212421c6170c36210c3148c3918821b1c85548439d7e433465c482187da0f8c410884310b213c4173485990b231a461584f1208a2d52455c6270c5230ca42cc74f10b218fc8a586b490b32164455916b191922ae1bb916d0bfa402c63d485998661be461748438e9e1d3430e85f50c4218fc4218ebf109a30e2421c8431d7e2164818885b909a325a42cc84d1c89210e63a884f0bf21f72410c82100f2326a410c62700f23afc65b86f90fbf213464247dd909a31b23eccc9518fe122c57547d18bfa17ec64447af8c6a1d2c3c9cee701cd1e0614d82208ecf015416485e48e0f186494744458eae0ef4222470591f61a0447846f98bfa12247e346f7880a07ea343c54f0c621c7a2f2c6291ee90e261f283888bc710542e2844c8b2b173421082148b0b12d47a74225805a181c1124557853649d2004c7330aae00241308e008013002424287370e66344c399872f257e00242ab86f90b0a125468245859d5239a468b8e9f04aa096c2768e591cf235f4011917f0f5a44d22abc733001238bc3998485090e155c8288e3a8aaf1ccc24a85850aae09b468245858e661cbc95f866b090e125411b8eb31bc63494276837500b2070c13990b91b023a44275872905920bac11c8a1d12321ef404e8db911720c1c1d245578e664afc00484870a56155c95a8ddf069616122abc733257e14ac30284950aae00c41a591350b0a1eac3d88cf11dca216c27682730e0e358c6eb85e30e95155e39992bf0cd608dc6128dcb1846342c1ba81c309da13a413990b91af6394c27587290aae0b2427182eb142e169c48c83eb0b6a02748bc4585838610b61ba83a30fba10b47728820885b1f7c3ee88591dca4af2004c6670c7200241c1c74d0e9e17d2004c42d001213b4242905122764afc39b872f0e660e0c6648bc516de070c2c28531188a165457e827300ca001a2cac375003e2d948c08c6104ce308a2c2cbc5038633242c985a1255a010c01c81d9173615144904383890a002482892bf0e6e1cbc39984a707064ab40218045258e07647e78924870714c41c1442d801213b4242905122764afc39787331676357c59c8d371a52129c0e1805319b610b46a8825504b614c46a78d55008604645b48d30885b44ec39992bf090a00248288d3703862ce43978d5f167608dc1ba8383003a01148c08d4e870713a482886670e6e1cbc31c846908ce01fc2668fc109d61652004d13b0cd6121495f86670e6e1cbc3998009070600e41368273109a2c1c23482bf098214a42168d5f1ab2353c6aa8d5d1aa20d2c30386350536087c3d587af0f623b94421885b16461d2c3838d290bca04ac343844b11660bfc455442d870609b4399842d005237ca216c667090a0e0c01c84690e661cbc95f842d1c9e14a4382442d84da1ccc6f9438387061ccc2478e3a87071ccc68242858e961f443c087ba801716148094009a2761214130825504b639749648009008611a4233807f0a52130400581cb1a09002e0058023226a1ebc3d987810ef6123c0118e831ab2046c14c8d6f00f9002e1a586071a22336c6908fab053200a43d787b12302210c3c0885b06e61f443838cdf0bca43ec34386bd1a4500269638db50012339c66d8027048e46043d8800b222d002601180092269002e20887b110b61e4c3d58607046e1c640048afb15fe34446738cdb085a14bc37b82990e0e002c09a83330bca33c41c1906b0fb20b1c142876680131ecc3bd87b10f2621147418dad1ab21bdc08d800916d14b26692848f1d654b1e0e581c919cd3976685848f1cb936d61a4834b1b691f06166862f047a1f0487646f9890e123c68b45958b76413c76f85950b3e147c37c84b707ca0f7c1c7872aa58b017c051505b803e416a961c02301014b060268082a57f1ccc39b8e209f0f)) (q (ReplayFast.packedGroup 6 0x164492786410aaa330435c8e448aab21643208555196e30f42fc804f0e3b126443445558c3a113c35c8a1b204244fc3df8b2b0ef6007c1c7c4990ffd001611c879704ce001456f8c2b18d62eac0278629071e31d42aa871d18ca435441d877b0382231238ec23915be099c6358555009e1d3c2d183ef0b32164430e924f18d242242cc85910e9e168c1f7861d249e31a411c8adf04ce31ac2aa862910ae31cc38e82af1ffe31b238ec5990b221d3c2d183ef0c3a493c6348af7170a15a601080c08aab125c2488c6518d2191442c438f8472001456f8c2b009e2eac3cb826718d63fbc3df8ee50ef620cc1c7849916ae31cc57b8b85004244f21c7c79704ce00146358c2b17563fbc77288330c5208e456f82af18da0e3c2488c6909d61ddc638438f8bf230ac5d58fef1dca20cc38c86290ad2194c27586b918e10dc600f85f9107d00163cb826704721d3c3a683710e320e3c0028c37176e013c81081bf0f721efc3bd871d18fe0094041807d0fb2217c1a08795159608ac2aa85f4959718cc9028235196217dc30b86ef1952179c33984eb19591e5601e8b27022a13b45b0471d84ce30dc81087bf0ef606fc38c88590aaa2b941a0885e8aab099c61b804f055a2c9c00f807d022a2d8427684f10c9500163cb8371071e155438e87c10f2a30e42fc86b9093200123cac71d0c4a0e3c8108ee510661ddc3e08bea8e3b18941c786b706421e5432b8651092e12442f085f914360ddc81087bd0fca1c7250dcc2f1866327461c4795906620e441d8ee51b721dec8108ba5009a0de40df83a3118a0d045728c2e8aab0dc43cb838f0f2a155436c8c3c8aab155440cc04f09323f8a3cac5550f821e542fc8bb9103230e23cac6250ca220cc772800520422bfc61e40058c4a1944002804f10d1001641d877b10661e545d28379037e154c00245558c4a1adc3e08a1b18722e9461e85f915fe19544198d730aaa2b2a57fc491159713ac6194a1b8d6e1f04312804f1f1a3b944198819177a2ee47ff849109d62eca3e0c74f0f8120660278f8d1dca20cc3df877b0c4a06fc42f8341093221a404180771ffe17dc00e8235055e0ab4595438f84ce08e45758ad715960e3c50d882115e21904573848d1031286e7f78ee510661ef43f283770c5219442f085530e3d20863a786b70d722bb43e0c2af22590e3e7f78ee5106618a411c874f0e9a216457185fd0df2194457385f50c2e2bb435c84eb15e10dc63cb826704720dc41c78aeb15ae2b2c57c86290cf21914772885910661da4571438f8e9e168c1f785990b220e3c61b8ba5188601340df8645249e216430d8c2f18821f04462438f809e0e3c3108645196a2f0c33c81bf0f7e3b943bd883309322082462c49722990e3e027874f0e9a21642fa85f70c360e3c4628629009e062432a8baf1782144e2898834918b0e3c5db8c7f196206fc01280830f831dd4289cf21163d0e3e24c849518fd0dc63cb826707d20f8c1c782390f8221642898ceb14360dc45758ad7220a2b8a1b8ca1b06e2231250dc74d176e2f0c5d98baf11561cac2a684751ff61be21b8c375037e0dc4102867919290dc63a687bd0f7e0dc43bd800501061534012872b1919231661b8ba5186630bc0df85fd22dd1f0611c8ceb0f2e099c31087c1186e2b5c5d28c3309222c040df849100ee020c5898021055a2df457b8c41219a231441947c18c4208e4675879704ce1f0431f8cb515f22f0c65184910cf206fc3df8ee50ef620cc410c0770106433459b8021198e0ab457b8b988f83188411c8ceb0f2e099c1f483e3071e192c53b837515962edc5d9849121121f023bbc5f90eed1f065658bb7177a12447b290cd178e1cb45e04797847209fc32f823904fe18441c1456998562eac634881918e9144e2898ae3091e31ea289c487092a2b9a11cc74f0b460fbc2cc859104a609941348239104215a43cb85130c8a493c42c861709d6124c5d78c2f1896320464280590d8e19cc27687c116b1144e1f483e3071e121401b83ed0e9a16642cf856312321cac30e84670c7e0ba457d848d189e30cc5d98c9b06ea1b041658a1d1432144c2b98a1a95f7123463447978ad2208411c826904a609b457d88ab090a2464246914318d230cc5d98ca30aa61e5c85a8b8c95f7094c13485690472121413285990b3e01942b290af07da0f8c17485990b3e15941f4838f17a62f6c5fc8b9d179e2fbc1bb8553059628622b4c569047220842498bde8ad30fb41328afb0472121401b861d0ad209a4828826d07b6213485482c11ebe08d257dc2391242208250ac7250ac124862468be2923312342498c7a9173213465c48438d961b04662482184da2f9a11cc26d1042210c11c8c949087208413688b904a6435c61b4239904209b445c8ee504d231ac1298c3704ca314c4218bb70e9a13b45b082c900aa1d2c11c8f8d0c420dcc59d8cb49087016410283751ff2325411c88431959208645c8d731dca09a4132825307c60fa448c8821071e2bec314905f1242016481a8ff916aa31c483184f718d124863a685990b3e2eac5a18921178613b45d9856300ba1cac7fc863f177924861bb903104762ecc16584f717792086129826504d222e448c8821106a3c8449086210c522852490c25304ca09a445c89191dca1d344908afb20be08fc1b98aff16722d9e3228b3b8abe) (ReplayFast.packedGroup 6 0x185c03c818d04a209542f2461189d632f22f2c5e508e61b1c36084eb196d17960128c6b1962072c4018ff688e700942f28c7321de3fda03ccbdf00f211cc00245e58cae20ec3bd81cb0109144e03c8be288e718745f183718e9e1d3469342af8a26195a03cc239159e01e4002825517cd01e6002824f0e9e1d34313849106e218747c082af0e9e3ffc32b86b708e601e40798cb688e71d3c0798c5686e31244028800504a2093c1b88473188e319463985e5045a089c37c8025106a20ec790877b1056020426081130236046458c8fa316a911ce0288b4508e5179630d874d0e2e14a437c8f110bc911ce0e58371191200141278c4b0922189c0288473101e20343be883b010601dc75f8021163a32045c4836510cd14fe3a68647071a1caa1b8c4910c4e01443af435d8082451216cd08910ad00165e78005031b08e45674005831a0dc40028491009e3fd2002c3711dca20cc3df877b0f723c840c6800504c60b641ae87d1093245b21aec74d06ba186c38b85290e76179429f8c4a8bcb17f424b901e8a7f324424c886a85b30b642f2853f0e76184424c865685b318a416c853f0e76184432842d98c52190416c863f093a313a320cf5d18ed18fe16c8485093a144464b42d98c3a0fb41ed85910b3e450c854854505820b621b8c18d09320dc2310c4eb19091846365884309d6329a2f2c5f90bf632e464e8c9e86e30634002826306e22f4c308873b0bca18fc4358c908bcb00942f24611831a0dc4308863f0c422fc231fc04f000a098c0c6837117a620cc7fc905f190a2d6427b90d718f518860c683710c2220d479090168c231f448b645e58bfa1d341ae861b0e2e14a422a8f1122d90dc6002826306e22f4a29fc61d0e9a0d7438b853f167a2e022aac0671b750dc60278ff9031a417c42c8371106620ec3bd905b0aaa19042f284f116b917960c6804f21120dc22aac61d165e44fc86b8c9a86e3013c7fc88590c3a0634002826b0e9e168c1f785990b220dc431f924f1936215c3988cbc86e314440278ff920be216430e874f0aaa19041b88e450da603ca2aac8590c96327465b45118d8e2bca1b8cb5710b20114027864b1ea613c42948b6b0a7e2cfc5ae81c7103d0b661ad8ae4831b00141358be6800b06340028be6831b184432f838281bf1d3c3a68c3a800b2f6c002823901be063456b8ae31f5a2b9c16c805509da2b1201ec03d055a049e0938fa285b308e47d68ae70c521d348b588331dca3e3411f8af906e62d9a0c6c0df0472193413f818d00a22d142488627055e0b6432b42af89220144844418d81be08e4326827f17b600141578c2f18f6013c314818d20423b9441984eb190a1ddc2aa8c8085b33ffc35b87c11901063663d874d191a06342af864520a217dc395848506e6427a157c5fd092e0abc79088350caa45b43118a1711550abe5ed82af092e17f41b8877b107645b416c438f839623121b8c02517b60abc1c782d9963e3102157c4970bfa00943a7874d0c360abc3128655106a20cc41d8f211dca1dec80f8453204214a42608717045a089c1b2869d16fa30e40e2837101060214589804b02263e8c5a742af8c36125c2fe874f0b461d341f785990b220b642fa924f0c42195441a883b1e421dec80f82af0a520d9438b42d9892e17f40128c3322da20ec3bd838e855f310c5cc804f038a23120c6c74f0b460fbc2cc8591191a493c63d40df97b608e4326827f01be1794288818d09220abc16c801f0e3a17e42fd8cb90dc21ffa38ec01f03963fb2288c18d0a7e144216cc2390c9a09fc16c88590bf217ec5998cb9055a137c35242d997b608e4326827f01be17940c682af09223eba157c49110b2072c157801f16260ab45728af71882215c419883b1ae61dec43180851886044c31f8c3d05b22d3c26b8908855f072c3ca8fed055e17ec57b8c40831b1244028818d16fa008483387950dc31dec54c87c0831b072c2488859008a1c7401086e1025e0ab426b90311f462e6459f863f031a2e52288c49100a22164310861d008a1d3423591430e2e143c1a0822706ca135c26a85110dc21e540e580831fb61de41638db921160cb23cacc39039617e47f6475f8ebe433238ec49120191b8600f80211609179606f82390c9a09fc5ed8ad704722164246903115f218fc578882121b906460228ae881bf216430e82390c9a09fc5ed874f0b460fbc2cc83e30b220fa406f8ad715ce493c320839115f22bc41bb88210322428453a88590c4208e419086e115ca2bdc576834115921ddc0e4915d107106462cc861d0b221d3c2d183ef249e1d1a06fc2390c9a09fc06f8191192e155637187c08323037c5ed82390c9a09fc2aa861d0e9e168c1f785990b22493c0c887b50f81064661c88191c89037e5ed82390c9a09fc2aa80050322216432085990c3a16443a785a307de493c03785f90c42037c38e8bce81bf17e442c862118863304027849903963ffc2f2883b05a61dec5b68b3d00ee02145cc80df166d06462fc8bdb0472193413f855510b218840028c330e3a328c31f8c9b0f2a20cc41d8ee50ef606445ae80670932072c59e8077010a2e3459080df82260ab405480de8f2b216431085f90e3a328c31f877719351c7641e90208aab216435b87c10aaa30cc64b804f0bf21ae464d863f0e3a328a2aac8590c3a1d3c2d183ef0b32))) (q (q (ReplayFast.packedGroup 6 0xac60028c07180221945d081c306ea0ac2432c005183a0fa41ed83690c9a168c2cc85910b3e11042a28b790a5e291c246874520a242da3eec0f3159219343ee8441069a1d148288864888300d40e6844090cb2b2407987dd000a0fa41ed8369149a00141f483db06d20fb42c8859f1232123401c8c9f088221340e68c970a8a19645c684d70a5e2c841618fc28fbb03cc564886517b61f746148bcf25162e723eec0650b320f8c09884eb042a124c4908c2b18e231945d587dd0c5201643bb883510663d147728fab047a2c6416382d31f4e2d52490c3e9000a0f6c1b48921188230f4617834b109a30e435c8a5c92432e7431481c306ea40d43de8ee51b7220cc1d18b0b0696213465e8777197121960798ac912422f8c5ed8bcf10ca2e72587c48d14a52b3e5678bda94a7327c1a58c6893c3294c4f0868114b9037e30780de95932b245f34b0b98ca0d2c6444ac98e9a1d3c5644acf86962fc21a6c005159e301c60e834d16f12b3e7b4834b06a22e12564c65f209122ae0028c2106922e62431c005050111060308131014503ce61d886301e60bcc0028baf088201d413d45e7809e4b0a220c86301e62ebc5fe8441176e179c57e84eb1615179e27580050e761cd46148bb715fa1f7c2f38b371886308c61045e789d61f7c61480050c4a194441a85e71e8a2b2460047df8d821b1c65b84930fbd179e3128065185213ac41a88331e8a3b9482f8fef159e2c3c45585e722ae088459780011ff1179e0028c19183a19cc37785e6959f00144268acf224a13b45a54afd80ca0f2c5d24acf89262c72455c005177230540e89157174a2caa220c0f310c60bcc5fe8acf15fa1cec6148441123222ac0028039109a12346078c33192e1b1c328883510663d14772915720be2c845ae812d09ae3e8a57ecb0512312b3e0798863175e2ff439d8735185230944198d73159e2bf46214acf976e0014612883510663d147728acf181e30cc8ab905f1fde2c845ae8bb3025a00cc02f81d101452b3e6b980050a9e401c7c38049079630045d28ac9a2ae2c4a431c0f305e62ff4002873504ba2b244318ad315f22b9c2ff862508823f1c419854f1ae611ba431c0f305e62b2424c886295930fb41f187a91785218e5fe8735000a2f2c5fc8be30bfe218c7fd884e8883123457340f397a62ff45e28c4508821ba439d873518a62b3c24c826f0c522ff4374874f15ea2be4377848d09262b9c57184eb15e22b247a288350eee2bb430a80f2959318a41238ac90086323c57686731d9e1dda567c6290caa20d4419883b1e8a3b943bd8c5704de2b3a62bc04f004620149618d61058e044c71a4c5384ae2f3a622c73b185130ee5d78be6986f49343f74c29800a17fc2fd8c1c984b45b432a86251885308e8ab862924652c2e0028bcb17de2f9c8a38b0a8cb316442cf8658978f189c3e04b0f800a2f1c5878c14978f0a6c14c8b2a978701c43248bc2960b00141f683db057640a45824bc5800a2f2a5e1c3b504992ede179800504f51806363860100620a6c91a4baf8e7e2ff2587c29d161d2a7e2a78a9e975318641b84ba5825a3eda5d1c1170fa52e6e0028278972b00d403081cd014504ee09d8eff07a610e243fc3f90b5e21fc0fa444d860e11325c4c3e507ae0d9a3e9c2990fa52dbe0689070870f031c0bc4007870e001a5b6c0131fb9245e504857b122d2dae0b391d496d30c0440b46cf860e1b3a5b3c3f5074210d25b1c72915fd268607589a096c3100c18e8f0896af37fc72482d31aed2d4e2018f0c934326848024b4f86262c0a5a1c31323692cfe20f8f1a960b0fb458246978d2e1a523dac7570f692cee3a89192875310041d44b39846a0a02593c41524fd2c7e2098436960b001415e41f1828602cc0f84ad987fe2b62581c40508852c0620a83f91df52bfe1da839495e716bc1fc85e295d74a54412491588362452574c71517450ea61d490f695af385c67b84911c312b2e2458cfc9533174494348af915e2d0253ac42123c9081e0758206921738bc2968d9c813f027c4854a1b830a3b0a2cdc59b0bb9285e3408d448d2f3b3434b49098e2e1d2245fc42122c121ae1dd8f8a90d3110c1ef82ba86570cac8db485f9c2a10bc70248598b9a210e2dc85dc907f0a6c073483d8b1610e2410c6230eed207e18a8101117d002e1bb800a8f47121c67c44198b8a10643d1481990ca387a222c4010889200e18f8227057d1f6633780a10961112620084488aaf180c2ab407d822a01f20dfc04d037d062e7728d73031608fa3e8c05100462c0a3e0c5ff0ca506fe01181bf01051ed620291dc8f2f1e5c6e085531c711e5e2a8854f1b8d1e563ca8d8f0a5636623cac52f0a5a38aa3c0c543239215123bcc6030f011d7e01884548e3b418c5d546e18236013c89546d99fee3c443b4469d8386443a1ecc3730a9a0f62320c8331ae6144a31fc6d9055d144e3138b5288e7014401081c501050abe3a782dd20a908e63fd818d9ae62d4a03cc83d20bd001611c800504aa01e4289864910b20634249849515d50636571849918fd01e62898079031a0014127825506e2185c30d82af08e5179602681bf11890abe5f382af0bca18fc62b45e582321b1c2768b62855f0abc5f84473800a0dc430d861700f20634128824f04aa17946298c5708e618fe35c84eb18b5179600283710c36) (ReplayFast.packedGroup 6 0x416477182148c9f02740ee46478046013c5c7823e8c4b44d437787ab10ba1c7a047c099011e006a2c2c7290346159a04ac533012a083c2c240c3853a030a310c0a900763b8a308cee107a60802302c5ef075a0cd42f885e9172518061808be52415179602588368a7f417c7be917e88eb172485243e98c0a039c11187030d050e1e2fe86230d72130c893412982523e8a1b8c629009e17fc0118371047e0e1c041839d221245b21c3c5ff1fb10dc631485ff21050d361d68f54856306343b942af855e1e8c67d42af892a123c711418980721192079c0f3055e06241a683710c3200141f483db06d20ac452683710c322b3c5e2435f80464b021a6c2af05620624564864d01e600143a785a30e9a16642c8859f070e42dc313853f0bca0d0430086470bea3fc42fb834d1f8e010c4198d7320c60d7c23a8ba115a6012402b906b071a04dc0e68b4b02063cd2300c59f0b4600142cc8591216e14fc603874d0e8a1864774871716f214a40e490e10b0117960c483870b3e168c00285990b2242dc29f80f315920abc158864d07b60fa42f287190ac2292481987448bcb06241c3859f0b4600142cc8591216e14fc56482b10e9e1d3461086470bea17dc7fe453f800a15342a78551184214fc5d0438781e60abc158800507b60fa41c38ee906ce293c56485ff01e60624158874d0e9e0abc1c386190bea3ba432385e50db631a41a48b8c8bcb22ac63a4387959203cc0c482af0c9a1d3c3a683870c2a17d43238744870f03cc56485ff03120ac4326838718da325c65c86271f8e0d2c41a88331e8a35cc3a2822320c600045dc84750a9a14fa1c3c00507d20f6c0798369159217fc0c482af05621794529834d0c4e3f1c0218835106620ec7a28d730ef63eac8318bdb069621145998bc115ea01b409b81cd00360e1c05145e5800a0fa41ed80f306d20ac452642af8562062456480f317fa0abc5e28bdf0bca31a431385ff0ae23f1c8438adf106a20cc5c284411ae61c722f2c5ff22f617943108571193e180401885ff0e9a3c847a2875f1652039c111852906821c5c3098c9705361a043088c4e8c4316642cf8ae715ea1cb42b08a9f15f117962f28be28c0320d4427872d194517963b5917b0bfe1d343138b5f1f8e0d0441a88331e4235cc3af90630a5217945cb872d0e2e096430986248bcb2e74220c137039a00d432742af978a06241b882b1159203cc5fe844104b2180430886b7055e2f7c2fb803122f6188407387b31e8a1dec41a8769109e188c5788cc10bca41445de46218d6e17dc14a86210c261a6c65e84c10c463c4a310cbef0d722faa308c6e91541180663286e900622a8435b82af18e2188c35c86d918da184c639444183120ac456480f317fa1d3c2208c470c22188430086b70d8241546384601988e319432886d718e2188c36f860118d919463a79055144e31c41668623228e2d548808b188c430fb41f187a88c231934431444195921934079800505022b240c483710bee2bbc32482b117fa11045ef80310ca2088c7a288350ed2188c30887130c41194656482b103120dc42208bdf15de19245fe834117e218863b586130e9e16642cf872d0e1615943108625006a3ea2312cb9117022e6431286008c43167c2cc8565039a2dd2220d17b17bd0ac60c48ac90c9a03cc5fe800507da0f6c1f183e90ca21c041b4844105622464275837109da187c36f849909262b8c605862116b209641a58c4b0f521f7c1668a1285632ff40798ac90562062231fc6231e8e1dda158c6510e0200141f483db06d217ec24c848d0562303c5878ae7109a325c31f8c9b0c461ddc41a8f45043e0a6c12c8c4e8c7f0014607863f0dae313c582829b0d8e277a158c4990c9a19640388aef0c9200141f483db07da0f8c27582b115e119661b8861500e22bbc3248499000a0fa41ed864d07da0f8c3398aed056300e412c87a905621962339c623093211043288701000a0fa41ed83690bf61ae433987dd15a613b41a58ac50eee20d44198f45108e3eac10f90ed15820a5456d84d70dd22782220c64d000a0fb41ed83e307d22bec220849300ca1924577825918ca1ea415880390cb3196486546518ca22bec639849306e2186463246518932194424684931242219445c89ff06e2216c48c49ff8c32184c64048b991723222490c493091a24841b886210c321842490c74f0e9a246464f8c9b0c323e02432c48d000a188c4328919193e303c7748b8d0eee3d1c3f04865893219443eec2590ce61ae431184ed0eee20cc4238bd321da2d1a32cc9ff01450ac628682b08ca32bd4246849315ce2ea45714189959219340798005031209f2220c49915bd0e9e26a918a83132ff40c486e9159219340798b9a874b0e6c8be4189959219340798005031209e2158c4430a161d6a0c4cac901e62ff40c48bc50562110439683a5188630ac5be86250392421c1d38c2f085600e432c84fd0eb50e965ed82b108822f145ba86290bfe1f840e48349210e1ec47a28db9106a0e8c8b68377091a1cb46518c8d109a13ac722877719810ac65e78bdb173a070c1ba80590cf22d6c3de8db9074a10ac3ad8bdf00723ba427e865883132b2407980050b4616642c8859f18521f746038c010c520ac41a6844117420dd402c867916b606247728c0b091a20cc85b865109d6213460c86b91829)) (q (ReplayFast.packedGroup 6 0x13ac71c42858d8e1de414d8308828b00e41428d4b205205147228e390ef23d1441a84eb07b3208472442858bfe045c0538ba30532152436384c1212639120a2c6270bfe40a472286c724661de2061cd9b0c3a030c01380211a96340c25590a8818705146818253028a340c30e80711c8237fc82f87b90efe12ac42686a3215239142608d4b022e029c061414580e239046cd81c7028a0a1414ec49d1c710a160a2848522fe1dcc6b9804b20d1051629f8dff02322fd45fc91430d460a1471c814509aa3912142c3eb15dd01c66cd8bf517f20f646bb85691c220a1471c84a71a0600840388dff008e37c436a806f1b8e2d941358e1e80e32fe45fa84a71a06008403885310daa00fc6f88d4b0532097c70f81cb166a1eb48bf42858ad238441ec8d771b3644ec2548d4b004e0a146ff829d0d461a646f8429d850a37fc89d8d4b014e045c26084d51c8a030c3c187b304aa3eac6f84285a276352c2548635008e37c463b86a31c8a130414e82848ad315a41398d028ad30f646cd8021038e09c4133825b1c3e37c41a4807d9bfe35dc025913b1a9601f43ba87731e8a3b9410e82231f560a542ef8e45047a1bcc5ab43d99b360f64033805f00d601a46e38d031c7215a46ff43d997f22fd43388df10daa0f6471c473d84ce384236ac045093e3d6c27a83eb22850f663388df104da340c12a8dff1b36071c01083d88ce3366c3388dff04b6384489d84ed1a9638e434cc299005a0984681811b00a2097c70f81cb0e7919c640280471c2209cc681802d038e0f66247900c844304d46024079839a366a023c3d91a062fe41108e3917ea011c71684a71c8218a42ff84eb1c921b0440c80791aed0b2627b8e38808f011c40c8d76808f00c41108e390592015436a8d4b0e9613ac724862f1ff21ee43dd8f4510921de40738e45052a0c1426e8671008e3902338c60b0dba19c434c474b80620f6468186d51a9600cc02a82211c7213ac0968e490c5e3fe43dc8f450ef2039c722829509ba038c05287d48dab01541108e390daa460a1ecc3d91c5a12541ec8e2d0c12008c02782211c722c846a5874b123313b46bb474b82321d2a3d7cf05095d0f6602782211c720f6472086290f5e3fe482f8e4909ee35da3d7c0230f723b947a287af22ae1de424288ad9a9640a47224819844220162768e388e970b241108e390e961de40738e45052a137440288191c8120160278629092e201477287ae9033411c7248495171d1d2e02786d58f563b947fc84ae87b3088471c84ed1aee44ec6a583d9095f13ac72443d98c5e4482110c22107b2123c68143d984420f642438e2c87b31d2c58384c10c6a0174179821b109a44ec7228d4b12323eac01482850f5635dc7728ff9047f13c472442218e9618d402e82f30436088468183d9095e08fc716884d2276391415f8d4b12323eac45687ab1dca3fe411e8e4905fe1b544fc423f8e960884681846d103208fc13a8e1e8443008c1108d4b0236406a110c0230e9644ec716860921ae1eac3fd877904422ca4722829509822b1a3a5ce410e96123472047af804617fc3b987ab1066020411083050ca51d2e2ff8fae87b318d4096812b1a9635dc14c80290e960a143d787b9098238b47a28b071ac2390211fcb910c6a017422087b9100e08fc1ec8f86903338e413a88191b8d2e4e27682ea97231dac6cd4b8f8bce3df43764b8d9ae63e1a5c2c5fd04de099412c8e1f1be237fc945876b22d6371c5c0cd9b088220d25bec1c70382366c3108dc696f3387c7088e51089610bc53c4b758cce46725b8c3111e052da6009800f03612d7638a90b310c50dfe1fa837e966f0eb459b47a3883e1e8a57ec4a515f929d62008a7487130f741c44b5b809e416a5acc5c516e1152e1db854a8eef17443bb4b558b6a46821aec1cf06b92d3e3049164844b0d441124b4b8d1a2ec215ac0d705692d1e2118b9286ff0e6c1bf4b378846448a44dd29111352cce35390268f870fd43e1437d87ea0df2597c60b24952cae1d68f2e964300a48bb4b1d8c163de258cc3c324bd2c4e19491aa96230edc8ff4b0f87c20faa585c16918052c1620a8b688b370bdc2cd4afb87a6239257cc48d1c8515260148549044126864d090051aea0b2c6b34af5882a49143eb4af18172166a574c3f9184d2b9e17d859a95c70ff44374adf996632aa56dcd3f0926350a2cdc76901e234322c9c5930b3524864908d451233246469c829b1a752b4e17a8430959f0f1c6504ac98ea2470a562cf4b12212b062e591968c9f0f2c3274a9f9b1e121c6c8454b8346152a529c3fd21292936250856094930d243f081c92261284e08a8d0493ff02847c149df838633a2490c9191bde0a647054919853e0a746f248b9812e08a413b48ab817602e44ad47058e0a22d2173c2ed14020b9a122c0050e9e1d3413c82450be9219600a800f01c1218e57486a31b99217619a83ab06d5216e8cd8716909f104c17a879a908f105417d8c1f11c120de2d685e28fbf03fc85847dd8eb6384a328c4270ca110ce17a84328f6f107c1898ed48b2b10142dc91850b2a10e23d4cee1201e2afa3d1c3c7169d1dde29281a50ac916562ca862116211da62e288e08ebf02dc151921a8e3b0fe405b8c8b1fd51c0e23c83548e030a1c065810723dd1b6e1e181d68ce715143db85408cb33b6476146518b9a) (ReplayFast.packedGroup 6 0x14a4216834115ca3b340bc407d804201c4720860f00862fd45fc80c300fe38e424f84690a7614d40428dc7038213cc03e40858c760fac6b4407d8042010c0388e4117f201fc71c85311bfe011c708849f1dd23934011807d04e20d2c70f407f80fe37fc01080711c82097c70f80851c9a12a4774407f804201c4720848f0186008c307804317ea2fe406086351b8e44ec254807f099a352c2348e451f82180c7d5829f0cc61eac32387d1036e3b941b98113022a2c8c6bb82c7041e431a061c02100e2390430780430952119a042c607004621141a5916280e300840228485018637fc0388e390c4e04bc31b8e4d010a37c44148857039607044198e1f1b8e35cc0368385145a4072097c045090a008426b84d51a9639140428df10cc606dc0e081451b8d021606180851bfd030e0228485004218a4061812f0eea1dcc7a28d730322116424e84d709aa38e46a58e4520c63eac6e3835d1be10646097877b1076011424280210c6e39342fd916c825f013c0228485004204bc6f88023010606dc24e8e390382371c0a2863705b239320a2c1370086116426b84d31de603a2097c0c3008a12141318e1116b6352c01080c306b6219c72285f9008a12141318e110d8e1d9c6bb86211b8e14444198d730c52418c14e40c3808a121470f80c306e238446f88191028a352c1568ae509ae04bc8aa8b1501c906463148045090a00843b9877b1dca20ec33c90cd1b8e393409b863715ee3b340c84145803e12143ff40c381860bcc326807504fd046e6e386211aed030e04282f30c9a3baa042c0c31c2201c471c8627008a12141288e1f010a352c00f811b1edd021671c8627008a12140428dc709ae1a742949154810b00843108d77023238e43138045090a00840e5808509ae1dec31b883b219a3932061c0711c7206e40e58829049e37c2038c49d008901361298df0808b01141cc864d00423ba43a2404580423ba472685fb1c3e01146f891430a52098c13482511c22340c6ff8499009e45b47828833107220ec7248ee51e7a1dec82f8b5b1aee352c27b862116fa1e5c2c040459c3e01c46ff825d1a06008c12b8e11008a00845fa8bf90186371c02681c122e6155c45640c3808604dc58b81cf00da0e140d8801b0ba2030c25e8fc08187010c3b1869f01d101c670f804500423ba472685fb17e62fdc31480471c2209bc6818023009e45b484f8835106620ec7a28ee50ef63584111823d01060d141a78417050607041c0404580e237fc0238e1104de0112038c25d008b1264681403f84b237fa010c0211c22011470f80c300e239040108e11008a387c0a2803f1a0612646cd85ff050a41ec6ff42858042384402281b984ae387a0a2c6290253095c6ff4045808a38e40388e41007e340c24c80211c22366c0948df106e23d345248dff0c460dcc72482dd1e4504a60388e41007e340c0228e39093200847088d9b049e37fc3148b3d0ef620ec7ff8c9d1c8901166cd803f1a0601c4720849900a2011470f906f08e501160388e411b3600fc68180211c220114061c2631be101160e38828807f00fc6f88045004238440388e411b3609641378dff221a387a022c0211c2201c47208d9b091a38e442684eb1c8a39241378e1f0c7e1f8201fc02104ca3842010c02109560a1471c80711c821234022854d004200fc6f88d9b228614a41348e1f03921604129881d171a37fa022c0210956011204acf891bfd01161428e3900e239042468627004200fc6f8861d018635dc6cd8bf517f2450c35185290b7601142a282691c3e072434e8dc704a637fc02e886d1c9204a45728747028a24c404e9041012905163868529091a0b1c2ac86a916461d6c3de85d50b0504a67af9142808b00fc6f8914300e2008429982690e8900860618d77100a340c0388e41092201146cd802100e2304c720404580e239040618d77007e37c46cd8021028a37fc0228e490c3a17e472284d50da6415a022c629009e01141658f050dc217e46a58e4509be0ae4094414580e239046cd81451c8a17e436381b91c92188c1428e390922014483c8652850b030c48c41b9828a39140388e41007e37c40618d771b36094470f82c90922189c4898472828b030c6bb823f00e2390401f8df10d8205143bd883b18ee121432b4145807e37c46cd8c9d18ee38e4242805120cd00fe0618d7700e239046cd802d028a0a1472281b9106a3d148ab8d611a960a5401f84df025106e66818e4109da38e40dc86c1047d0a166818e41005a1b1c3bc8f45106a20140dcc491178d051672081451e8a20d44268e450d8e06e414d8e388373391472084f707b105168ab8d610ef2352c14a8e4509be3f9a061c145018612ac68140c3828a12140618df100e239046cd802d009617948b982850eea1dec6a58e451e8a20ec30a84df1ac20a540438e490c461b043e04145818637c40238dff00e239046cd802d028a0b1c1668e490372391414c82851a050a6612e8f5106e60a6214dc5ff10950a6670f80711c8229246cd428580e239040618df11b3600b43bc87b30ef612642f241b9818637c40238dff00e239046cd802d028a0b347248643058e17fc17986152052352c08b80a722ae0a642a487b309821dec233800f00720934681828103720e146e34145828a340c0258119050a39148148d4b174645cc36084911c92))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa02023c3170cd63c9428e85cf1fe615847eb8481008e1d3c2f58cbf0d161a2425d828f0cfa143400185a7009e1b7c3a3404f8b7a039433e800307820f2c1e383b5081a3f7c79b83f1014608d413d82e3009b2e7c47e40479e4a173c7f9851d0ac2120423f866b0e16011c3a28f9107960ed479b40478a3a173c2b0847f09023fcc0c28fd7062e19ac792870b0bea1d143a083c107960f1c1da87510eaa3f7c79a81ab1dbe151c82780190b5216f430a861d0a1a038415f80a309da09ec5cf8237008e31542eb8823104a3b643c689a31d861064534404791c6235c1be88ce808b1d548cc4025a10e009412c82531c0a37a42ff87e11e8a13ac41a90991c51009670a90871b19008602980a70ec9007e0228e41003e38b424980211a06007c71680451c8217f401287730ef635cc41d8513009d00960108d03004a0114720801f1c5a011c276847908f635dc02587fd118a366c0db81c1211a371a023c01f1c5a0084681804500ee390201fc83d042900860228e41003e38b40108dff22d600942528e39004243646ff4021804a011472080210c4e129471c4021807e384400f8e2d008a39042fe804700e21b0472484eb009a0082038c01f1c5a011472080470bfa194c026c01f1c5a011472085fd106a3c8422a8529106635cc01284a51c721b6401790631c9a366c6e381cd088204dc78a8df0808f007c7168031009900fe0228e41003e2e14716402580e200fc68188331dca01e471c8073004a384402384ed09d6095c042402590761dec03c8e39003e00947164079803e38b401f8d03008a15c472040778ae238e2039ce1f003e38b401f8d03008a3904038883b0c8238e43bd84ed1aee012c1c74071803e38b40228e410bfa3f1c027c655009e38e2012c03f1a06009403e404f808a390431184ae808f013c094403f808a390401f8e390c4e011c6ff801f1c5a094c12e8df11c3e01c437c8f4d170101c66e3805b008a390400f8b451c5900fe01f8e11008e37fc0228e4104a637c40388d4b228e12ba038c01f1c5a011c6ff82531be2097470f876b1b3600fc7088ef115de018c03881cd174901c600f8e2d04a637c412e8e1f22f639340228e41006217f47f985650a4601c441a8f450ef2088c722834124c101c60228e41003e38b482e86571c921b1c42a8e44807f00fc023c0471be2099470880711c7201cc8228d7680e70114720801f1c5a17f40238df104ca38440388e39100208fa038c0471be20994708807300e235da039c01f1c5a011472085fd00aa1eba038c065008e37c41328e11006e0114720801f1c5a17f427b8e491e0a417402c88351b8e3c84095802f00f2028a023c0451c82011c41a8070808f007c7168031008a39047908f4510563584260829500e6011c34d8e44808f01cc0228e41003e38b42fe80311e8a088c6b08f210b4a20ac0238e110c5201d434184c30d020fa428d83310de204c43c7812311d901ce0228e41003e38b40188f451ac217f41118f210b4a20ac0238e110c5201d40398e450d06130c1f4851b06621bc4098878f024623ba039c0470dc63842038c01f21fe38b2022c0731a0601140388dfe80e701cc70f807704d637c203bc0451bfe01cc70f804704e23842039c0451bfe007c716802500ee01cc3df877b0ffd01ce0228dff009e01fc0398e3909d6021203fc0731c7201fc6f880451bfe13dc72486ed0e7901ce03f8df1008a37fc027801f1c5a00941028b232026371c1638373010e203c3be8073010602046cd81b70226010409b809518ce431a04ac07f1be235dc08c873c810f011404a407f808a37fc027801f1c5a0094304807700fe1dd43b98f211e8a35cc0738223226a0d0c1a3808709da3e2471c40879c9a183414a801f1c5a2ca426085a51ae63b940228dff0c122fcc5fb8d77010a021c72282970cfe13ac71c863516463e1c41782d10a321fa437840859bfe39245ab912e80ff01146ff801f1c5a01dc01287fe80ef007c24a8e2c808b007c71682611a06125403b8d9b003e38b412a8df10c120984681825f1c3e096c70880451c7201445908d4b010a1dd47a2807e810b007c71680250bca06fc08d407f803e38b412a8df10c12096c70882611a06011471c80511642352c012877901ce391414a84dd158d011600f8e2d04c2340c012825f1c3e096c70882551be201fc3ba8f211e8a2ca43bc80e7226a130472282951c9a1ce48238e511c921b0c251804516f101fe00f8e2d04c2340c012825b1c2201f62f2891880ef007c71682611a06009412f8e1f04b6384412a8df1038a0b943d9877b22fe35dc4028073891611ca022c01f1c5a1b9c36e8e11107e391200fc01f1a060114720807304c237fa039c0451c82007c681807184e609b470880471be1011600f8d0309560112010cfc71c71007e5fa8bf900e2390403e8df100fe371c00f8e3900de1b5200fc02100e2390403e8df104d6387c5fa804300fe371c12a8dff026e072c5fc848f00e635dc03386211dc6352c057801f00ee3dac3b9854d1dca404c1b981b5041e3f04254914280e701f46f880711c8209546ff848f04d6387c0e5873d00e604648ba87be80ff01c4720807d1be209ac70f807f1c721a1412a8dfe80ff00840388e4100fa37c41358075030a076c70f81cb0c1e010c5fa8bf9093e1b5429884f51dd211a400b8dff1c9a) (ReplayFast.packedGroup 6 0x5fa289c065245912ae24f8a93082a12ac220840b03fe1714766928114be2ab41fa8837108e11341798a3f15761c041e58103099a006a24fc49f139602ae05592aa894b0a1c18582ba82bf17440af82e7205e12941ef900f1f1d127e24f89ca8a2306848e044f58a3a16ec45e44af8902159a23ec01b08fa1cd425744df80ca159a26ec197003513360cb815903ad12ae80484aa89873e3c1f844af8036023c8fe44ab82ce3c9c8f580cb0036068436d44a785760afc305918c8157102c2de8129015610e2252c38b24410b9e0af82e6893f110424e406b8882485c0ce85670eee3f54035858d003602a4094449da42a0f7490b819d020a420412a91f888f7102c5b54473a42a0f740ce8c6f205d11a60ce83cb03b6025c90b819d0ba204143b0908088c317143b8876888bf02e457342d181ae006a0b0c52102c1090e09f85268207090c046923e807f109c143840b088200fc168810318f2412c770403f8326056401f41f587fa07d222cc5b90882102c4e88439002a0952220c40b24dd10be065858d210231e40a0442d861a21aa1bec321248104c62e992590b7e04c4858837d0c21083e20381e7066a066c212921918fa2f8410742aba032486a152c2a505560fc21f4c16501ae1bda1f1c0e50d36285a1ecc74d1ec109ae2dc826a872701ec091438fa2b61d8c829438b897a40f21c2d0110fe90e0643f8af3022e4a0a069d1d701a502068048ef523d6059c2c680cb18f202041ee814121010dfe3aa8ad086fb033463c42ed8d520bb20b0c1611e510dc65758adc86bf2dbc1c5429b853617d21aec61908c50d6e38a910686a719ac38a874886131c9439085f48537148c6084235882608d2110c5bb053505ce21085d1061222fa055c1f702e602ac3108abf00d6088210cc5d12442086206cc0cd01b2006a1a7c48106a90d1e57d81fe868b02a40ea8ca50066006a1a1c1671e4e47ac5b781a101120752055c5d10a3a16f40f282131dc2184491083e3015504c60828130866312042b543098c420852173d00918cd0b960ce81670db5057e29281a502be42fa171c09d03a503de07d80f700350b662108cec85a3109c0818210859b3cb481d42cb880a10843d442c9875a44ca158c48101450a763ac8842853712d488c851d03d607a414d81a1090246ea14dcf2b0036117c2a14299a44242ea14bc0f30b4d0a3e2338b54850b206c0c142718732426a135c40b1d96032c21c80d70ca1098e2328463001e4a3212bc03900ca028a12ac159210109461fc83a120ee2d22127c307197509162dc840b1d96188421c423f866a0e4a11ec58d06a908d617d8cba844317448dd420f866a0eb486987232265034e14383d506760af40698b70840b0bf43a98af283fb3c7c57141cf8642089c7ab41c5a05a1c548eb88a680e3011c2de81e508f201c20dfc0470b9e16f40f2851d0ac23f5c038c48101e6446425d84bd00e106e670a8e190912385a0d8cbbb204905ee01d922902f5064632f82271da22c7444e828b0e1e17d20a2c63505620d7a09dc4d5252104de2e289c48263174c25a85bf18ce04c41f183db042a3b8c21c413183ca04ec2d3412f8b663b1a096c5530a9e376a095c01b02f205fc06590a68253102c100411b87ba3c1a08ccddb0a9e3772061cd8d015f02bc061890102aa24ba061c14b029e25fa057c967123e053452340a78cea459a04ac12d0066017c7ca89d11749021e1a887090445016602c9014810b07ec0fe83d30103162c10a407f837a07246e7407d8a5e00b4110407987ea2bd2039c22b210901c63858072809f35e45098d4c809b3f042309230808f14742e7847f142900963578317004a090c9324025862e1abc02380250e621ca4792804d00e601f408383e3240d013618b866b0d5e011c01287350dd61c8439291d707963c94286872909fe1cc4282867d00061adc28e85cf01ca01c42fa90f30e9e12ec2d3804f0ac613b4175825d009901c6072851d0b9e0b1c30a86170a8e3cd42b184ed05d609745cf807100f2350c69f8ccf1a921fe46a34079912201e4712849519f901e63e98bc880e303946f48ded1a72124c44840258d5e0c5c03882eb048619ac02387290e4a3c940128cbf0dd61414385875101e601e403ec51d0b9e07942de8fd31dbe3cd49424079862e19ac35780250dd61d5c3a880470e4a32fc38587210bea1434282807105d6090c27f80790c3a118414080a300fa439490380e507a6421203ecf2b2532006a03cc2370e521c6428e85410c3e16a4801821b04a608bc115855f03b603945cf807900fa232c44788d3065e0e741a9407d91b20e7c1bf8e151a7a386c26188cc80f321ec43c837f10ed0096357831700e20bac2e784ff0cd6011c39287210a3a19f48eb80030a1a1b7c3a48b750e16091487982e70a0a12ec2d38539083e13e42de853d0abe03947e581d7004a392c7218d9d21e238ba012c93115b6009470c8d711c1210bc08b887a804b12642498d8f19f238a4311802480e30c5c33580470e4a1c8428e85cf00e2489c3a48b750cfa475c3858715048a13b427380032362169c8dd82e30b7a04f47bb844b081901de556886f133901ce2de8f2d1dbd01c6023872d021a041c18b866b0e521c943908f250b9e1b7c65f850509da17d48dd80711fbe025c93b4071821a041c08081091dc6065c2a380a30c3a)) (q (ReplayFast.packedGroup 6 0x18ac5bf862b004e08fc86780270bee127c27f83f90bc218a43f7843705f615ec2bc891b0c4628aa315cf25004e08fc86785f707f218ac32884368c5718ac3f7878d0bee3b140a185af125602cc013902d0ca60f0c0ce85410bbe089c39346538ca641f44a0465389f624e42bf8a9c8c57009c11f90cf0bee0fe4328862b086d1946183864385f628f2315c5f70fde18a63c68cab155917de24f899c89a70bec58f437d8b5e0e0208bc6672481009e01384ff09a6011c01380250a3a0df424f853f022e10d47ea872116660f2c5ba45818a0a13821bec027093e134c1be84ff0a7f009429f88e7254226e42308a248a7f23f40128471a54226741c089c1046a26ba1bec4d3004e079c28280f307d6009c26985050a3a1fc402380250b9e127c21a819d08e23f548dd87350e423c8c1be44358a3a1fc421a853f11b615fc43d453fa542433c442889514a6234221ac51d0fe210d453e857f125910d686785f70a7e160421a862787f226722c0c7ef0f1a15fc499892515c6241a270c5791545134e01384978a0a1246551857915690df61be8b3288e306742a087330cc23f542918b3288df18a4551438d928215fc55143878072424a083c4791c7612141b98fd70e060e348058e00804f009c28e8529093e153486d808f090a11e47eb87030e52045c71d814910163cf42c081b71fbe041c7e48d9c829311c47c4846f00ae38043168d7921f6392a083c80b101a3cf441d85810392041a08bc51d1fae1ca43818479090a011c294854d153206940d38f251c7609347008f891016203479e883b0b02041c0e481cb1b3a2e9c68241079c424afc39880c59c86215c727408f8baa03cc5fd83eb0a2d009e01388fc80bb17142eb841910461964469404f809e01742448aca80bb38c424b8cfa809f388c712849119f100be01b861e804f009c86d804f005e06dc2e7849f0a82017492a85670ac6177c2928dc91c76023c0c08d9d03ae1cc439b8e4f1c8614bc2468627221d023e06d809909c101760138541009e436c25a802f0b9e127c23c80f300ba023c5a8863f0e42177c26d8e471a9a190c08b81151c26341427584d304e6392c7178e43005700ac2498386811f06041e581d680bb036c27680991a9a35e47178117022a13ac7098d051c9609cc01a8e4321e23672013d0db093e00bc0cb804f0a9a194471d808f093e00bc86d81970ca606046ce804f0956033c6a68027034212e408380a50346194471d84c1052a153432b88891c02017431a8477100e1dfc31580c5028e052452d46579c76173c92a86551a0a07443a191a50e8d194e02784fb005e436c02786511c76194c32ac48f1545194e04b8d048ca306840cb865109da12e2328c0db1a9a025c68281150c8713b46bc463f83d23cfa2a4c5f90aca482429185de813300e402181d4811f12140db80a11a0a0144238880f0efa020c833801d03023672027d0db0c6211e4017849f052a1534047870316ee149424281b71c76372402d8471100e202c79e8581009e393c39881db03ae02640c0404f809e14ac6ce8e2f00860602047c6310b9e436c017849f0baa2fec5fe863f0ab630b40cb84790b9e495425d84bd0612152404784ab08ba12c231fc02f0c62028426e866f0796077431b87448c63175428b45f794fa28ac54b8235130917865538995151208d451b4225949e26140aa8a9c805f127c2ea817d005e1942027cf211e8a2c6c1128e2f22aa37ca017c49f0baa00bc31f847902fa173c2a6872924aa190c00f8373090a436c71d863108de201c4058f210fca1784343402f8c7e13ec24f85d50eb605f46ce802f1b9206f44a0402f893e17542e0863f08f21d6c71d8bfb17fa173c92a84850a9a013c01781ab0a4a15842d384bb061215242fb8ffd1c8500be24f85d50b8218fc23c875b1c762fec5fe817d1b3a12142e7854d1e4a194c728906b0ab638042d38f89097612f4403830924423c842fb845d005e38ba329c63108de201c4058f210fca178438d404f90ca019c030804e8bc31784377802f1c9e49ac7174651859e190e3ad8d9c8c7f127c0be85d50eb618fc6ce464195ae00e40dc44b98972033c00d42cf859e23da31fc0af0c5315e42bf89368c470efc336461585160b022ddc5c5139d155e92a8557067e16ea24fc49f11f908fe1d6823e8bfb023c0ec45fb910615ec47b45eb8bd62d322fcc58d223d17ae8e48c588bcb14741aa45df8d261a342fa44b98972006a2ddcc7d0a9116961b7873106cd160e63e86948ae300147cb456b8af228a22b4c75b0e9114ee065853a8a7f14fc493839b124913ce633852509e60d522abcf3b006a12c22a4c65d0cca17d22a0c47f0e4a159a29fc39f0742290a29ec005058512e67c784b88a77035c91045358b3e1582299c58f01611466143830b0a31146e29186fe8a33102c7a444dd88f21f621d2c3f5074901c628e807106a912ae0d084dc85a3032c168449f893e3b342558a930a322c544a0851b0a4316b4556451b8a3a171428d4519893e12ac54985210b8a3b340f292811282175c4118ed91d861da40c385188a63475c5998661257114660c28519207e29da28cc4790a31148676681290b8a4a044a0851b8b9e175c20a85c5104620b476c87f71d86061c5b38185212e290a28cc519165615fc53545198afe28a2094c40b0b1a1494094843901ae) (ReplayFast.packedGroup 6 0x1c6038801d0eae0c94127844a861b42b448442dd89ca169a0afc61b061101c6038875105bd02ae17382c1014e1a52038c2dd003a01c41de844b1d9a175400e807105ba0c341de840308860f741ef83af1ee240240af8227168202ac3968066861b100c1de844307be3c02033cfa700ce12ba173c2c10c2e0aea038c07105bf0b747ce801c85bb0c7400e40719d9a01c2052d0010d6a177c30a407183ca007420180a500e20a1c186841f0ab20ebc39a83c901af04a42e78fd701ae03cc1f841298b3e1bf41f84071803a04a42018f9b0b7a3c741688071037e01b403087330e6a0c7413f42b180360b44058417185120e2a094c01d080604a418e83ae8253173c0b8801d146a0794201812907920fa4266856b08f211f492a80cb05120e2c19f82010dee16342c887031fae0fc40e68733111210f413f412982e2029494089ad0252093c2e285d710463b642e7801d0806175418e8443081e08240c291690ac50ab638182b106a902ae2e780ab057a3c8c59780a70d2d093e1e3801c82571d1430d812a8467148c37e8c7d0be90876184926718f90716051806109bd05c6052928108c2272a095d2570e89035e37e85610aca120479b40c59e461ccc31e92730acd02ae13c866f0a2d029600e84210ba2085429d86f70806403c57081a502560b2c770921d03ca1754201851709da155a00ec8fd1526029427f801d014a1d4405589cb018a297c55680d702ea00944ce845f147d035e55a857b038a0f0c4a040c5803a02ac4e58aad014a1d441fa80d7133a01dc05c879915ce3b6451f80c51d8600940c28ab516ee138206bc01d0156272c0528751018a160455a851d157a3f5c2f5838c818b0fd439492530e4a1c8453b8b33073619840628a3f062248da062c415018902ae00e8aad014a1d445bf8a3f05f6104c0558a5f01ae26741fc8cab0f1a1fbc21883990389035e0af8175205a101c06b8171040608cc10e847f05ce400a10ec531043a2cca119c6ab0d4e14c410ec45d070102ae5bf8a3f08260bec55683f50156267403b80b90f3e1e343c587ef023e10c4075839b12fa29da055cb7f147e0bec3a8840b01561c6439492530e4a1c8453b8b330f8619840c2832104561bac8cf9202815701ac05541498a0a2a8a062c2fb0189023e0478a92814b029454940c5979a1da2052c01d011f1d4c55d4057834a0cfa00ec01d152501265328a6308a22982013c6a124b5007623880c5011e009c00e8025038a0f0c2828872803b007402b80c508e2009c8168bfd17f6127c04790e90b9e0fac052847117fa00745fd83eb00920314013902d050e023c20385d5057a0b0411980cf22360522024c01d00ae03142388027205a2ff45fd849f011e43a42e783eb0092029634985df223611fc27d8fe110e603ac94484d52506242c450404988e22ff400e8bfb07d60314013902d011e17540248233055a446c87281488093009c0628287003a02942388bfd17f60fac0478407052a17546f982c3019e01240a4c14909f621ca0a4c287014a32fc79384ab08b6006c084833080932ff45fd83410a9a0b7c16e89ab1c0201242408e3b0c6a11dc26b8807049e38ba052c4071df9015e79280c4803b0314238802717fa2fec77c8287058e127c04790e90a9a1754318848508f2173c7928e3b0292201c4048f450f0e14d402b801d2376061402e401d850e00742e78bfd080e0d042e080a504661a5433b8357014d029614a8df305762d3c43e8e2e803b0d0414a801d046208746f94057880e0af41608871046203846bc80a500ae03d229ac2f3112a2bcc4524471818a436c013849f0d2240b43548311050e17542e7802505c213fc59985c11efe1c9423f85350f9e13e41abc63f0211093e7a28b4e839f05bc8a041c5838a40b423881ce838b1c4c3308748818b175401380c5038a13fc3ad8bfb17fa093c3ad83c306ae10a4588854b034609840ed4357844e0f0c816840706ae1c9422d85df051631f416180cf01b612ac8df8c0886af0f0c3a187470e26197c2ef8bd103220d5c8ec424f833a485c5f086da838b031427f80c5011e17543ad8bfb17fa0fac2fd410782d63262062c0c5004e40b41e18107038a093c33490b30e8e1c4c238c7251665093e1e1902d10c64ac412787250a61093e1e1902d039f1d0c3a387130cb62cca0e2c1070a0a041c01380c50786218c958902d080e173c29885410d5611fc50a819d034237f436f86e91f75041e01380c50786436c31884dd244a18dc760405d80ba2292062c027039e093c28e8715018a041c39281c4820f1c548168470818b1534318848508f2041c71d8149101a20ec062424f811e17ea0e7c24f0e6a1ccc39481cf004d093e01386230a3a436c7eb902d0b9e0b841278ff3172a330a311c08f10e6178628290da818b19bc06241cf839e436a238c7410cc2093a22dc3c30eb60c2438986670e910e0623186191135093e0238b32811f1784013845b0baa127c04785e1004e188c23892a10eb62fec595899d070227042fb824f1391188e2ea875b0c4511c6047849f08e1023e2f08027011e116e02381c4811f3c9424f8027047e17842ea875b0c4626741fc92a1219e1c5428e8651184e10dc04781430fde1c0c2a3878d034a069c22d892b1f1e006c63390f88c47009c38a9107011d17de20889b28bc317dc2d783811396))) (q (q (ReplayFast.packedGroup 6 0x16b400e88fd08c20a444a08abb13962b642e8899d05964aa224fc421162511be05d89428423141c1088a3e875f0c9c1d74211803a08444618356842316b42e2841b0bae208c76c8209030a11bc2e78ff30e5225042e2857f04210d5e487857f1379036e11380c91006036c1ab44858d02269a23ec9a9166225221afc8ab112a02fc45b42b185ee0bfc50642559f1e0ac2119c01306bd025604a8fe6825f0c04097419182ca09520c5c3c10321016e02d818a80c708cc089806286c30d842b8447b877e11ea23cc3cb1d81040e18b810288ef023c55c4471882a17da22fc019156d095e250825688bb108c30242b98b9e2b120c5c63503150ad615c82b4887b0ffc3af4435882623221e6c4131461007600e808f0703250402ec57f0291007651f85211526250402e8381139617142eb882d0fee0cfc507850d00390876394821c8703104c4e585c50bae208c412882d1db21e343fb818704120cfc0dd899d141e2d9c52f8409003a035455d82fd079a29dc1cc8335044e0c7c3b7838083770fe476281bb247510ce0c38a6688631434047405d8716017447e439f955a213c4ce438b928215fc2838aa280bb487402e433f88260bd440b433d92be0e944ae42e1829a291216fc3f708650176549805d0032433c5568a0f128229dc18083f701760e7c21887f30f160b061c9814885230064507405d803201741488233065a023c7094291811e006402e8063177d08ce1198a23060a2732119c2ff05ee27c2088cee107be14cc308410b8e7646c2071d02d18a102b625f829080c70c1c459830113a501762f0805d0b9e018c05690db05c2454c7da811080c70174160801901c6042c86d82e100c63f9c12682530d4a011c490891681c702b402e82c10b9e436c07181118ac61b5c6fe40e385c2173c0d3806320d63d4448840ad85820174791848121b6018e33583c104fd01762f0875101e60b7c16085cf0032017486d80e3186249b494d90c70852158c198858d0b42147437e8ef3081a0fc405681110dca018a071c05d09ce079c3a880f32556494421a405d85be0b042e78751003208cc31886d709f237f425e8563030a454c7ef80e3173e4a7c02e423385be0b042e785d521621d6c0d386e50dae13e46fe82e7046609fa198c7350acd0b9e39a87ce85bf120423c8f2305820b7c2ea875b0cd609fa16fc5d50eb611e43a88735255606fc16f427f84f209fc01b80a285bf10d429f42c180321ba41964007850e001a119c5cf1e4608cc1aa428b807211aa127d267098508ce79192a284531d3c89b4019803223f2110c7250c95034e1e2827e800f0924069800707e108460c38a6c81a70cf412580d2838b089c5c48f0082f314740d58179014506ce14480b0835700e401a854282f3018403291ba82bf173c110412b8e5a1512094c5cf042a0694633401980320b7a06dc6130701035e2c6858b142902963a3815f0e91024601c8f0a80c701a402f827e8033007403180190122107c7b88287080615643a883b10e6a0f247eb85a101ad024600c810f0121026e0d98ce1039233da048c8bf003901c668781cb0392338a00cc063003a006418e866f078e028406d4019803a0c740318071080600641d7801d0252026c0488403063a0f1c052831d0cde0f1c1928279000e08ac113800501d61d4420185cf08f21c0c2a091bb0b1a2204119929709e6103c7e585bb121904a6201831d078e0294337827f00d20ebc192401980c6007403881290136100c18e83af0cde0f1c3ab84fb0032432c7cc80ab8bd2439a00cc01d00e2018c27d92a108f2173c92a812901360244201831d075e0f1c3ab8751000a089c003812b08860f7c05591df003205e40d58fcb049d04ae20184210422069419f84c2825319bc1e3831d01b709fc14085cf08f213ec25891550a3a46ec8358fd6819f168409440a588860ebc21090c680c700741e38559003a0c741e3875101e6100c19880a500c6017c0678ae11ef63eec7d385cf04420b9c78082bb0d1a09b418484ed0255033e18e83c708063dcc7da406380c6029404b8331011a12e43a880cf01e6173c25a84db0c7d033e0528063012e0cc404684b90a4a07a400e831d078e1d44079911309b2133c7d24063814a0cc400e831d0806018c39c87330cbe09b406780db0389033e15f82bb0bbe0f9428d4063814a0cc400e831d078e1d4407980710806033c06d80a3002e018c0308443117e09e41f0822702f23f2c1f59297049d033e18e83c7019e444c346869309aa173c2a083090a91033e18e83c708060184051822910d10296198801d063a0f1c3a880f300e202940678ae124da4a6c2e7822105161ce4399806706ae473a145cae1253649b418e83c71706473a067c31d078e100c1c587390e66199c32f843d0bea177c1458b4b23d20b0427b80cf00ce48842b3443d8a461bfc1ee844287170c741e3840304fe01a422183af0842431c19240a58662007418e83c70eae100c21e838b0e66029406d80cf0956159c5a884810971029632f86670e661ce40528b4b096a2d442fa82ef0a461bfc19e84b9018a22e21c5c31d078e487c1c580cf0956076a22dc2af154510f6198801d063a0f1c3a880f3080611bc587844287170c745cf4381a31e0afa1abc22718363c02198c01d0eae18c2192cf231f42159a190c3c724e1093e48784611235) (ReplayFast.packedGroup 6 0x178a16cc4e105b10b8e04681d885b32bcc4c942b185fa17543ad850100322efa0e7c6670e89057e0e780f302bd083e0c2814307320b8a100c09d23a505ce0b783c309ea3b0443141538fda1fbc1818ed90f1a2ba4761820b02a624aa083c94b0606258a01ec03d147d020605c80b713b500f652f803d020e020454941078776041c16c403d8102083c5498401077a0ac448281730402108458184010ba6428c10a900f020a2e1c37b803d21ea3d0a158c20708420e144ce420188420e120b9c1bb0b7e430c0b98200841f083c04081ec841f083c47e89410aea117c27f82b1141e486c3cf878b016e08ce091807b046313ec551419987d613ec079419381fe174c47287df07a6064c0cc8b6f0466044484040818102297a0b1c40705c904fe4da8163027e413a040c081147d03de17a835681930fdc17a90c0810303dc040838b080e239406483dd02d608c422b438b841e0c3e187894081ef0204215843101ed0d6e1e1809d1dd90c3e2bf85750af62a8c1ad8ab681ef0204187838b1dea47ac06880c701ed0e2e0408a0f0a020e7a199c84f15590c3e1c58080841f081c4a040ed80663ef2040c4db01da297c187845f0032101c10780810b861adc21585d50eb6433c172929711fa1d4c313844c861f1adc2158063065a1d4c2ea87dc81db28fc0768a5e85cb0f0c38a8b1923661d243a183390f3903b647e84db01da0b9455d8751080e117c00c80ef07861c5458c91b30e861d2419c865b0e550b9626d80ed0102117c55d82fb08260b5c4ce8cbb15590b5e2b9812f8a1e2a8a076c8fd14be136c17d842b0baa03b4047832d0fb903b61e184ff01da0b942048ab703fe03be2b68ab481db283c55680bb05060c3c17d841301ca267403b81e1096610f409787990f3e1e8410d860301d603b407787cb0f1648640918a7700ea008c111866b04fa1eac7a282370eba20d416b833310422c941e844db928223f426d85d50d6e10ac3ad83070ea6384c19684df8aea117a26dc941157613fc103435b86b62ad2069c3c501a609dc3339268842733fc0e38d948283360c0e08ce081f7010c23340f798f216342c5821504260f7407d80f7182e050219dc33b02ba471226cc09d1ddd133e1db902287ff0ffc8f842f985f21f1218ac65f0be90b7e1e58bd882a704d40a98020843312f410c428987ee0b7a049c0c90126136207ec315099d03e618f8133051203f400d40c991ca1f7c1ef8193033231e406480f889b31f7c07f819303320324099422b8cce08ac140418b87860c7c04e818b170513560ad816b0035133e1d98a1085130a2407c44c99db62c9a261c5b923ed12fe75384931d7501162dc804485bf476c56a82de897317348cd44b5884609041da872324710a361eb828d17fd12ce05f8c49166110ce209839b065e30dc21944a189421b0c92144a19c1a1b2c71e449f9c12124c702447d8d6619245c9447791fe24a40aa891c810f181c0434449889225a40a789868893052c0a68a50888b235405b89e488670fdc2098ad2879f3c9451f4395a39a2a4a1c4c2fd05f623ea1b5c3f70606178a031c06311750d5e17e895686370bec51f431993d60cfc50f430f87ee283a165c3e507ae0daa151c8930f1a2cc445a4207837615d455b41ed91862a4a0ddc01d155904de05e8020804f1a041818136803b00747928026826f0fdc3cd83cf0545011e023870a804f009c4a0405d86020fdc41b4027804e175409b805d08ed061e18b86ad225104de013801d0626472a013c9cb0b8a04dc0dd80190b5a00742eb8823105a3b643fb88fd004e07b42e2818713d60b2c4fa4027803a23f42d685c50bae209c3b6878b104a1f9c2ea82070176009c55d4207803216b42e285d7083e208c76c818713d61ca41d88313040d009e34083050992047c36684b3004d081e1208395072206141038388826f272c2d685c50bae04dc0dd8019003a20b43fb87b511fa283c0f6cb05152504de2d6801d03da175c2bd8025026d0b2644380bf112d07b60f681bb00320b220f6c5ad0b8a07b42eb4211911a02ec4a741ed803a06ec00c81ed06be2a4c43f899c83db17144118ed9030e16b418d84450eae07b422583b112e906ee18c81bb0a0e0d5a0ddc5ad0b8a175c23e84490b8a06ec00e8823105a3b643fb818714e6084420a8b2716ce27a42e288231db2061c06a830f050e3c04520421188fa08442e288231db210ca165c2cb1d8511f600e8729103d112600e857b004a2ad2003c005000d06ee0dd8319842210c2165c18516c50b26412878d08f90b06593894e8377272c108801d0b8a16b42eb81bb0e520b020ddc5c5104620944168ed90f1a1fdc0c38a671d8606ec4ba42c18846208c412882d1db21e343fb8a93082a3b0c5b3818503760b244b84211803a1e8c00e82111396267418c85c5083e1d442248a5f223a15fc3cc8aa31db2061c53b87291e2d084600e89cb133a17142d6837115ba283c4128f710f1a2d2452f41ed904a4a54412878d1692278a00eca3f155a0e2c00c82110ea200740f688fd0522272c50782c1248e2672160cad915750a465ac8a0e83db250400e84a103da101424f89ca83db26741c5801903da0d7c165879f0f160a4447e82f705810a461c5829089430e2c00c84a10a0a27f2250cb5911f90b2e5988a0e85472cc405f82a284232ab451f83810422)) (q (ReplayFast.packedGroup 6 0x41e01e89ca81fb00f44a4409f813e03f41608a7281ef06040f49074807b03dc01e8ab70a3a06741a79217020a3cac0ea809708e502fe0b485bd1fa6150c38888ea807b041c07b813f007a48048ac81ff07aa31bc1e98b8b002200cc05f413f8262041a09bc1fd0bad041e50781070b86047e909899c820f00f447e40c986be23ca05fc3cb24ed00f601e80c914ed00f650780f7079e1404083803d06560ccc549403d858e00f41fd832f082e140408f88c30b5e07845408a91017e1a041ff82f90f9216243f5411f83c20e6c16f8432820f0d1c4ce40f781ee2ad2042d217033a12740098165068a021207bc13701ee041c0138fd10ada2adc90b9215161203ac20788fd186a10dc3f9878b023e283c05d8aac81ef04c407b4107832603de083813f0b5e055c5708f2501ee054c5444157827e041c07b8ab11412170c909415394123b2451b40f7820e03dc47c413f932a041e08381378ada2adc5708a92820f267407b8f25007a461c3c687ef02aa0fe408384d3147d041e2158435254e2ba207bd279026e3c9407b88c3007a14040838a88826f03dc4ca4107941229c455384110736267a07bcf25007a03dc8c3878d0fde07b42b6803d026e03240834137a43a00f41d28318820f0e9450c833f13cd03de4618f250a0249ec2b6897b12c2255410089888193066c26c409f81ee041a013c09f0682009c0ba409f941e04fc1a0838b026e0f0c013801d0a9a28fc064809f02a503266e68ac3043602cc0648a9282a715b42a688f7175a3b643f6833f151504fe1a0838b026e009c00e8b0d01dd04de09b85af133904de1a08027003a15b4507838b147e2ad41ad8357020623f2064c33f15aa0322081c2ab175902f607290e4804f0e2c0138dcd045e1c541e1816f1e4a05cc05e810308f2075c431813f209e06d428f828a817b17541c580271b9a1c541e180bd1dda09b42b440bd8716373411783c302de1c5416581770802107c58c8339066e02f206cc00521e9033665f85f4817b446c08482f0804f3c944e580270a1a0362013c02701de2ada013c02707160f0c05e80cd250102f601380d9030e02f4792838b205a054c0ab8ed90fda0c3c09b88d882af0e2c1e184150b8a059c2048ec302ae082a0c3c38b01b2009c81b838b078603340b38cc3062e19ac0c3846b1906054c26e813714c215e4532413787160f0c18b866b030e3c9c0848136830f08b49074137a05a0e2c0b383c3026d02f61cf838b004e054c4f480d9017a40b41c5903713ea061c0759282830f0e2c013816701b20f0c05e8137881204dc0ec81850831055e075818503b204de18b8cc3030e43cc35482d9190e0baa06cc38b004e0f0c09b80d9013e0e2a06cc38b004e054c09b80d9156e055c0e985ab0562132453741d3882a17142b681d314e60bbc47a41d387ee113447b4157826e0e7a0a9c1670812079419a842303a6217209bc0d90716009c1e18343026e033494083f70bc60c0418188fa826f036401380bd07160d0c1e18167019a17142ea85d710463b64761818503b2028428b40d98f6e2a4a066cf2702ce102462685bf0406033406c80f589560b8a05ec5ab140d02d644a85071309014e1be85af082a1714181927f15d21fb43f78ed90f1a3b0c1058feb00a604d405e80b502ae03d43c28790804f283c7928137128e04dc1c28f25004e228c4e185790a2a26ea013c137070a3c941c589c711463b4c4db80270a0226fa09bc99d070a04dc28688fc826f17141c29297058e0eb40a98a871566105459383030fda1fbc5748ed90f1a3b0c1058feb026a04da0a9c5c5058e15e455d8371077610540a98b26877729fc27d8a7a875b0e142e2838b1da623dc2bc837111de13ec4784385870a283a1cfcab70ada281a1c2c99d070a171490943859e4a272a187c30108e2205a177cedb16090bb6237894513490b961b1909c85b30c5c17642a381721112145c6a9066a0eb422e8b470d1e43cc25b422b83322ada0e9cf77166d057e1f283d722bd036e1168f32818f10048f340898bda17a439540698cde0a0200ecab701b6031c03484c1206e0072034c0db018e130400e83bb147e05d4034875101124654115408985b20062034ca3f02ea036c06384c1003a00f40448019064601a2044c4c1003a0eec0af80891576267456c8a0e82bf130434d85ad08c2171400e83bb0baa1c140af8ef5161a059c8f5858f1b2a30c48bc8fb303ba0a2c713852d11f1057e00c82a3104a2b72068caad22062672063c2e502ea036c51f80c701a21d448ca40d1955a00642e2910311fa238450787a50f1a486c4ce40c782be140455640899e4e059c8f580c701a22dbc255808903a5057e1728175147e0c3c0af92a105dd057e51f817505ca0c3c0af929708c223f21abc46111250c3e77a91030b520bbe23088f285cb0c3c0dd42d98646112a148c5ab1569036e06d8ab6813f23a404f8aae8403213c4cb40db8402036c51f803d155a272c286801904570a4447e420189fe036a0c5c3ad23fd05d601e89ca81b7023c0ba8ab680d3101c1e18f27205a02740c5820101b608ac34a8a0100d212ec177417582ea2aea158c5ab156505d651f803d15260bf415881bb139605d4950846105ca0b64283886285b3141c16c42e580320cb438290d085b30bf416c4175939606ec17e834302ea0064940846124fa) (ReplayFast.packedGroup 6 0x2d44a040c7818e01c40988940818f007406a801900e2031c49d407180e203be00e809301aa034627d838c816b00740684071939628fc47e80b5003a11842d785ab00e2117c0108291003a03bc0f2822a81df241c2bf815280e315d4038894101de2672038c01d127201c44ca40ef803a2c2c01040b591fa02d451f403d87ea00f205ac01d016a2ab2068cf310041031e0888020811f0074038cecd0041009601288f506022812012c307060622c200cc01d03760064010401d803a023c3a8802514be0e2c0388145092d01c60128a5f071601c455b84f5156a15e40974071804a297c1c583c3004a297c3a88146803b01c43a8801d14ea272a00ec07102ba1d441c5801d0032117c0b180ee803b01c43a88a0f018e057403888fd0716007451f810316b20342038ca5f004b0094047816f02ba250403884df141d01c60388751078e488c4e5840523a228fc20d815d11fa0bdc3b487a70f9a03c414182d5046e0a542e2816f1282021c2df89150b3601d403d80b31546080c337817504f901c6012815d11fa1d447cf8a0f00e20c1455d407182de25044ce815d11fa44743cf878b0ea23e7c50780b707262a8c3378173147e0c4c1e3812300ea0a04038817595ee2b3a0b9c15d11fa26743a8816f12823e7c50780b7223a1e7c3c5808705ee08ca0b7c15d0ea223f41e4816f161a47848da9223156a103c20f89cb147e1da407887a70f9a15e455181731eda283a0b9c2f307920a5414182d508f22b3c11b8af713fd05be3a88b430ea246d4179899d07fa057447e83c9147e05bc2108ae120ca2adc2018a0f050602dc90d87990f3e131c2e987cb0f8e29dc77082a10ae6105c075821b15460b5411b89fe82df272c2e2815d11fa28fc47087a50f1a2b8c90d8aad141e117c0b0c573046104460b081590322044400a82d082c3110467683dd081607ec21784388223174c0b281590322319c088414992a227ba034c5c3127900961c0802502c20d043a881490cd20c5c1e580a1244a01a41864149804a1242034c61b00d100960b080250ae60522012c025156d058651f8161128205d40ae84de82c305740ba845f02c23cc4077416182e60e540ae817508be0b5c4ce85af05f60fd4556807701722bc43c6816f13961fbc0758161243229da0bac175147d05861cd816082eb283c1c0839508260a0c1fd817309fe2ab45ac89cb098e29dc197839b13ee1fb41e58bd50fc505ce0ae88fc82df1e240fa413f827e05ba0b6c31110a505861fa914e82bb2cec218415788ee04cc170414786a603ba0a2c3c316b904ce0a5814f12f101e64e5807914ed02fe05f920081ab021c04fc9410127027404985c501aa16bc04f80210646175c412878d08060f24221840f0b7603ac0ee81f10265027e54980930b8a03542d7809f0bad024e010831f0042024c4e540f9944a105c53440d5933a008422080d5081607ec0ac809d01f2008209fc1130545001600282a4823f17b425a4107860e2b7a00ec3410039021e0db820680db122c0a2403d8ea61132016c02d010d008650781070b8a04fc90988fd0042041c2e2811f007a009c03683f30c9e050c09f85af02ad04fe08f8021161a2672069cae503ba46f42a3406d828e465419383c5013a0ebc069813f0c9e01b40b6815d036a093406285e91671047e5078ab5023e041c0b088fd004216ac2308172823f041c0ba85c5023d05d60b088fc82e71e8c51f416f842225ca0b0c5070921055e90881f282a30f240ed4147879247b202ec681192500865498a0f020e051c010805d11f9051e01081070b5a17142eb88231db2286c09fc09d24c504060b4851d017e40ea010caad1526283c0808ab7004207940cc84fb0921040608385c502022c143f683f7108e03bc76c85c5082a082c0758ec3030a00840b487d70ae62a8c53b8a3f02c20edc8a885fc8203140447e402180422a4a05ac5ad08c1008605a85af004203ac941810681fb065419d40b5804203ac05a80fd0b8a10541058ed90fda256c5828894816b008407e85c501d610541058ed90fda04044ac833f12c90086549899d00420df401e89a906fa16bc05b920b06021c74300879f08220e643c592130b86048c55b807503b6068c4d84021804223f204fc823104a20b476c878d0fee3b0c76282711331008628680211525014e0d0834e8043014c505802100a6266c2808a3d109e2aaa029c021020e2674029820513ad014e08381771339008608380210b5e04fa010c99b058e041c04f899d036e283c2d784150b8a14a4089805306062c9c57487ed0fde05440a38ed90f1a3b0c10580211255027e5498107013e283c05a8157156a10548c381550f1a2ba43f782f5074a28fc2488bb514ed055e0138a5e816b264c08985790169027e0838157013e4a9409fc5c502de175a04fd2a50b8a05cc1fa813f12a62b74411882d0bc63b643fb8ec3074a027a09fd2a502e604fc95285c50bad05ce013896d06d625320abc10702ae05cc0c38175140d061e083815702e605d4559817786062bca0bac5af0b8a48448c34173804e05cc4ee857909f627620b9c02714b61054013857902e60c0c57484fb044905ce2bc802709f6292a0b7c3f90b5e208c412882d1db21e343fb8ec303e6083c91d4157932615e40a9c4fb130504fe20a8823105a3b643fb8ec3074a205c04fc185013d)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac41a08941045a049c011836d0e5e027e04f8d910392385a04fc09f0392361c6c78b5f1b25027e6c68e1d1c2a38643169086804725040a1817b0272410c13b832d058619f404f80231c2d027e0e5809f19e645ec6804127a5622504093812da0860aba093c36d0e5e06e40e48d91091a364a02bc1e700ae0fc2091c0191112093412f825d08ea17a4231804e80af174410a92550782015a08fccf31a0233ec67e86072565046e84785dc822f15f451040578352015a08ac40b249102160a6808482231d8c232803903b104366f6802d1b25040e0968e9a82030f4c65740f58282071c0de8ce881df0acc2c140d994ba053c4c840d58a3a14940bf40d38ea24662068c75914e9032e091843b03dd011e189804701a60344193831d06520c4c27e91af01960f8c51740d3863a0c4c4ea40d186520c4c51d40cb918e259405b89d4818f283c55d86811559030624289be817f165400c40bb845e0a6a05ac3d51f7102a62568f6280030ddc37786250e3e0004826409f99c233fc1d38cf8812715447184007800e263a047c0071269021e0038922810b001c52b4083800e240a03cc00712d501c6211840b050e07941ec830b245e09041da8117223501b6054812523bd0136143923d1e0500862dc8ef50041005600a84bd00990176089813e80a30f4c8884047800e28e2022c067003a0efc23d8167156e0cdc8f58441019603d4168402399ee379c0118df704ee09f431a80471c2a01146b58051091e3dba022cbd717b612a402284e709de21d402dc09b03ba2502028c115227634f2023c6350916011c11c8b28808f016c6b58635031a122c304805100461dcc3d587fb0bce020c073822308aa02ec14a814f1a7a011c6c6405b89161824028802300b6115422984c100ba1dcc3d585e7010641b40738223022606dc69e8295029e22646c6803b2121017624590d680b718d411c40478076122c0938621098236f4594806d00b61fea022cde71c36180c31a8cf7004644ec69e92931f56191c3d587b306e635cc3bd80c1091e36f43318f8720da06dc04d854d0aaa35aa01fc8fd004300fc27e805d004100fe00e8ab703ca00fc2de804718b100fe02e801d156e00fc0228020807f001c033805d1572140c1c7869b14fe2a1c01f807114f5017600c8503003a2adc27e8101071e02142e485b90bba1d54033805d0d3626fc4e189c713761214038405d80ce283c00e8ab7003217242dc85dd0ea22c143aa84fd0a061fbc3f38aad15762a8c55a80bb00b9011e114804680ef38ac2498e3e80d7135c8ad4067803a2adc00283c9099a46e41f48ecd161a3db418e85110eb2019c8aa84dd0a2d019e2058f8f05a20aea002c01d156e110400280190b9216e44e885dd0342019c39a91be80cf1c045a884ab095e006a002c111003a2adc0338729085201ac92987210e4a1104766840b03fe0794599807724da499c03c925d0a0a11940024079a4da132c04340778796110400e8ab702e212ac033872903ae076c046807880d7007455b80670816079400c85b913a2005c10e8fb30342173c2ee8481069e1cd42ce925d09f1019e003801d156e01ac03b80671d962ae203bc01d156e110420581710956159c90685f90872120403b40879f4e14f412740058cce1cd43989227000a187a03cc40b03ca05940ac80770b46093a03bc16502b20952013c389118d007600e91fb0031007652f8019003a47d400c8509003213f41e5802680e311447134027803a3c940388027152623f4507830100f101c600c89d1011a00644e881db00de3cc4034838f08b501a62818018804f006401391c2807f2a3c4f9868114fd009e00c8751076e00748d4850309fa03cc01380b3007e05a479881ff017e1a6c1ea851f197e2d1c06986670e22187c2278abb13962a4c47e8a0f155a2c143408284807f007400c83b7004e13f42e5854d007e1a6c65f8068804f414c8c290e502ca05640134069803216e400e828d076e108c2a681e5113201a40ee816503ee13441ec81f880d300cc268811f1f6100fe2e584230b720794205828713a20f641f880170492043429382dd0235009e00d83d5033d007600c91fb14be28fc47e801d003246a42ca85b915a20dfc3a88a9308b204c455d8a0f14ee2ab405d839b0d020a2200eca3f139623f400e83f50032171c56488468043001c546401d800e2a4c8d78ab880332ae4003c0691e4a008400e80070716024c0138069085a23f44e5837d1525001e52f80ef000e034400c4007800e0584038400780420ff42d780710b86001c00e88fd242201da00cc007010e006201ec51d0ce641fa010c99d000f00f4003808703ca00740cc8021156d00f69548006804315d4003c941000e01a400e8021007e272a003c08f013e1484034801d004201c401e80b508160794003403d80e2007401e80b594ee063c20c403d816a01a400e80210816079401e8a5f02ce3be41d580d8807b105403885c3007a2aea003c7010d5e0c44143842307b205b4125800723ae0af205ac069152600745a98020813f007404f88fc80e30074010809308bd01a651f80b500d2021c03881e7003a08ac2ba8068816b4aa4034c0b512820074010809308be170c034841311fa0bec4ce85af256d01a60638a9280334a8400e80d50032241c499888500d204da063c071003a2d8401040b5818e) (ReplayFast.packedGroup 6 0x114455140db8b62094206bd28906d9023e1338f84810f222c455896881030204454408585da0b2444f408381ea250203cc5970bb9001e0038083010e05540474007800e021403c40c38aa238da002d19123f6001205fc4670e0e119205dc5b920a610e47db805f042d00ae69e8e191c3a386c0158e14815f038c05d8368813f01244a0408ba32e05f2024c17d013500ee06c828e804718bc83940098032002428485030a16400c2e884f90116003c0088023084a108421383d307ba11a427e8941216200ec8cc82e70f9e034c39680d922be027c0be809b1f6e012201dd1850a762ffa004c0090032008c106846906aa16348d6894106623f2a004c0190046140c10680ff01161094210842707a613f401a8043007646142b383550b1a46b43a880af0012013a057c0190a120d542c691ad0ea2027a045c08b0032174427c84bd0531022e011820d18ce01fe29283548047008c09480230ba2086427c407780fe36140e18d9e80af34b40de8d32805f22ac0a480b712ed008e90e8f250032008c2e8821520b2142428188e5020a11a427e802f00ae01dc2dc824501a61a6c087407783ce006401185090a06239490e8f2507aa13f4234809f154201dc203817d015e365c35f86bb0d86364c6ca8d8b0cce03ba03bc063065a1a6c70586bb1c19015e05f8401080605f4057869b01ca015c69580770115015e0728705112234ba017d21d001e3c9406b824d0032008c2e885090a0604141eb846909fa250406180bf0802100c0be869b181a00bc35182db0072026c21f827a805f142434d817d1282015c92a85f50cce00bc0274057a4aa1d6442d811b0c1a1cc408380568187003c06b80190046174410a905909ce142428188e5020a11a427e8941021a2e547db803920a6495406180db0e2e1034930860d027e015c13781078392190206dc3d701c6101c87e40c388d2006427e85030a122e540078fb720a600e44a080c301b60f0409840db8ea201d40758941153e112416780c501b625bc083815681b704cc18383a10241030e23480191e4a140c2848b95001e3edc82980391282036c3a4805704de0f0406284a10185036e01c894104e609d406d8a9f059e045c70284871c0d043600780190ba2140c472810508d213f44a0854d021a046c42c8123023e1cdc04d8041024e05f208fc941009e1a8c02184631986047a091c72f0e62048a086c4691282043439d87390247026c021804e821b48740078f2501ae09340f3801900460f6c2e8821520b2139c284850311ca04141eb83d509fa11a42a685db0b4e49542ad810d0bea118c33d804f0d3603bc15b873f04ed04364a081cf0e7e013c1c7804302ba330c0b040d783ce006401183db0ba2085482c84e70a12140c472921d1e4a003c27e810d01ae169c096855b0ea21d64055810f003213f432f822102461d12087c09f048a018c1968e0b15422a5434089fa821b035c08280190a0613f42f4846303ce008c1ed85d120b2139c1eb8469128204b437a82e506b204c2082c02307b600640f3815309ce416206ccb5500864a3a011c01900464162062ca5d0296036202bc0571b4e124c6d540779156224202bc48d090e36a2011c0190a12140c2859171034e06940d4802307da0f9427e84690ba2079c2a68105021e319c273805702a601dc08d8889018a0434097894101361cc439b804f0d46169408fc161023d043608784690fb622244a0809f15420434097c17d07823b74397815e821b0f9404d87310e6e128415481df042602bc35d8d96818b2e547db8039006e16943ed80c5013e02bc5508d97153a1afc3ca872f1b25031606282750091031601c8141009209bc24f40c395f238ea03bc1e700320fb4273815309fa142c0828057034a319c08785090a06069c0d484690ba215343a885db0eb2169c2ad8077049a03142f485ef0156118c149809f009e096409f409f91de2a540a18a7b1e1e433c65d898280ef140c28583e509fa056428485030a1613f45ca8fb7007200dc061803700721d644a0801f00ee04c4024c037007225042be810d0c82027c0e4839d074201246c7410d84e6129c34d8063025e04f469d407784ea1cec03b857d0dde043424684931c45030e54d801f01861cec3ca40c386ce030c0578d91206236220acc3e5154625040ac809b0e761cfc02786a306de05740b0c07b059e123c6c8415d81361cfc02786a30e76047a0acc04302fa013c39c873f22bd054e2da91188287260453c8235144d05064a08141097e15f40a18145028f190c542414585fe0c1c510414391f60b3c3608db28283250408b88fb059e1b0c3658db0822f194408b82ff0afa2a1209fcfb7222904f64558aa4826f22ac696412f8e0a0b3c6d240238046006428180f30b22034a011c01909fa239482c85d1042a041402b802303ce0fc409785db088e046c1dc813c825f006427e88e520b2174410a810500ae008c3ac812d803217442ee40578b7209145ff4023803241642e880570252140c80788e5243a3c940f383f108d213f44a08509025e11d42b0811b019e4ac4011812d02610006319800082630d04098402388ea4ac41a08941004604c604d803701b61ce404f402388ea0d8409c8745018a008a097c1e70032174410a905909ce142402b81290a06403c472921d1e4a0fc423484fd027a156c42085a70b6a)) (q (ReplayFast.packedGroup 6 0x369a102c1411d25009e0138a9283bf14ac0b3c14514660bec0b340bd861602f20bdc023052a1e4a01dc17b039614740d180530e063cac07980150075075628e8202838307040ea86bb03bd059e54280f5155101de2f2851d039a059a00cc077003106e60dc801882e705cc00c417182e200620b7c16f0031059e0b380188407437c00c416182c20062098c131003101e603c80188403164c00c40c18182006206cc0d9003102fe05f8018807700ec00c408b811600620a9c153003107fe25c801881a3034400c40d381a60062010c021003107f61c7801883f70a7400c41f99086006204ac095003107de23a801883eb216400c41cb96aa00620e1d19b003106f689c8018835f465c00c41aba0c200620d1c5c9003106762e58018832b16d400c417f8eaa00620bac5cd003105963ac80188247177400c41158bb60062081c5d9003103762dc801881ab16dc00c40738032167c2c8859907de168c03940cd89c61f3a039c5dd0a0606e2038c60b0c261d12033c55f009d01362758b92802f00648c88067081607942e5807107321464185850900d24b1405182eb002e1acc27e804d019a0ad408a807302fe42b428f84e5037103361368113210901c600c919100ce146403880610a06028a038c01900e214648c88067055a035408a4071803214648c880670a2601c2039c073019901c600c826b00e2464403381af156e0c2c28c840b020609a428484a5210a0374091905701121e5a091c01902460baa081c0190a32464403380710616040c091c5032589040e00c9191156e09ac03381af0206172c2dc81e505d6022435886b309ca3d6208ccdbd0aa2385a08ac0190816471a088cf4b2119013e258804e81fb3d6c00790c48023004400780330599039e2618018817701d40e58174804f1944013401d8032068c00280fd0a3a468c8f18e990b6a0d3c3a884e301e615740f5801b1e5606ac77b400580320ecc61f84cf012e068c27e8111032a173c0db83730b0a152c3948b510a1206748cc80bb0a822bfc1298261241a1d643a284eb000a06047b3834101c60f7c33d869b052a039c70c8e25003a37b2073c155007338546f483a31e7200e200ed13101cd00160028063003902ee12c854a80ef0ec43ac84010e2a0cd41d4874904ce0da202bc1411a8100fe2848018807317fc10f401d8a1600e4583801d128202ec13a81bd0392070c01f8b951ba204946e9403f9b4604946d0401d803a00cc0b29052803b142c03385b90a12172c2ee869b00721d440798b07003a00fc275875903aa0084382401d8a1600740c685b90b96177439f8119003612ac03281f4807f06342dc85cb03ca12f405685a70cce148c18a40398a16015c0c6803f031200e42f5403f8a16015c2dc85090b9617748fd803f031a2d34033869b0eb2008438288dd11be03d473a40578a1616e42e581e5128204840a48ab702f206240af80652086028c7db8115006e4a746f283db0a123d2c271869b00ee015c2ae825d0246281a033d1fb00cd02ee03290b91282410c05d80a31f6e09d4130929d00ee0f541e98fdf0abe0e420fac50b0b7206342b387332331043629b914881df0b0c30980ee820f043408341f38caa05040928cf51c122c1c70241f19a6a070c6ab41ef9c4e049471941ed9e9635a20f4cd6d02ae33720c9c27304c20f5c1e982e909e2064a0f0c6bd1d62049475341df9cf2049474141d99d5a049475141d59cea049473e41d399ee055c70a41cf86ee007a0e0ce7f024a39da0dece6d024a39ba02cc63300b106ee73a8d531cee0a7c35d8a0a83731d442ed8296836b37941398d068367466400c41a9a3c600620cfc04f2126067a0d3cbdd02ae06420cfc19f028203b468c419f9a3a1954755414b9326052c0a6ca59029a25ba003c1b7000e142c2318619036e067c0c4915b0c3a11240be82cf199e3f3405c896e834b050467d419f836e001c03d850b059d06460c88cfc833b162c2c69096833734fc0aa8d4283331ca41a64195834613620b0c5b715a1057e0b0815502bd048e14f812283270f4c81c419182aa33e20c7ccd5024a335a0c6c01d156d061e0a081251d4105ee947801882ef0f2c4a04119899a2ada02cc05906f620c2081c1190aa2040a0b9c5c90b6a177428e928f0a86186439d872d00b629340b9417599ee07046de417388ce3ba40d5805a82e316e400e9199156d05be2fc9198810b039404240c3818637120b4c1691c620494712416d9c5e055472141698282055471141678b6a1e020b1ce5b024a395a03cc58f00f1058673981251cf5057e0a08e708127024c6e1415d8f2e2ada0acc49b1545055e24a8aa282ab124c55141498aee2a8a0a1c56f154505062468aa2827f12245514125890e2a8a076c499154500fe215803e80ab0494076402380aa008a09ec50b0031044e36890ea8043044c01040f9a19e03e2054c60f015104ce021810f08cd04c62dc9053006a3bca097c60f01f504b65b68fc88253151c58381dc824f0c9413b41239b4a39147308e851cea18cc84341218afa2a8a07fc0ff0031047e8d6801882371d4408bcac10031043e27e8018821b15442a78dd4820f374c2a98e808183172408d407b80f62a8a042c69b010a3514043c0c1138d020604080868107075404141058b3a14940d9801a81ff019427181530905013e0278aa281eb) (ReplayFast.packedGroup 6 0x8e5f4807d0d4613b42758aef04c603f403b8022801b2fa403e86a309da138c0a9806b0ec60b6c6ad8daf1cbe35fc75b8de1026a071c02583510019020e0ed87370e7e05ba011ce5f1afe3ad47358eb71b5e008c7738246801f00b45f48d151a3a2bb4307810f08c6119c0ca800f1eb6138c88c402d97d203b468a8aed005a347c087807d86ba06742718538805b2bb45f4802d1c8a13a48288cef021e1a8c68484e30102098c7e08ab719ca052403e4081821e138c828815300eb1d8c041402d8dde043c5768be90d46342403a8529005a339403bc19d09c63f0203ac6a31a121d8c672852f005900de271803680e301dc038807480ff070403f80810d860762040ceaf024a3a9203fc6c903c101de03b80711d0901de0388eb90d863ad203ac0751d7a1b0474640758d961afc745407180e201d435c86c71d1d01d60388ebb0d7a3a22038c6bb0d921b14743406f8346065428e803680830d5481f91bb1102346c02081268087118c07d84670106016c0b983b516d100de0dc8122804f144c5d28013026100060bf8000803f2db46b2401d80c60cb40af400b80de13b408840098d3609b413984a68003007c1c38043000205a4002c733004e0572001c5670e6605a2000c043027a007c05580610002074405183b500262da47e28f251f7e0022000c01f00c204f45ca804302060e1c8c480010006028c0098b6d035a079c27381b90a4e151c39c81688007000409e801f172a040c8c4867d000a182c39c827302521a540018677048606e2002c01f00860e1c0b44001827a007c0218115020605943a88037172a05cc0028197070e000434d80451e3206dc030818500ea02ac07980971f1e01fc0388695014e03ac04a8109049a01dc13982650016007203bc0f90852442c0b9869b0cfa07142f980cf0e8a0fcc32687951386078c3d38ed90f161db43f681b511ee047405c8a8709a60cf201bc01f00860e1c01b826102d100de00f8061174a04f405180370d360e1c0218077016a004c13f84a70e66044c1e9800907223f1203bc27302d1010e08a813d0206007c1c380ab0cfa1d44079846d09da0e5c27180010c7e00bc01c905103da079c1f383e100063f141378259072100e60329043128213ac7e5873b04de09743ca804d134228d200fc01f00b6462c055875101e604540e9845b007207b40ed89410176277a01ccbdd02ae2b3200fc735003e1cec39f80ab0ea203cc08a80430072462c02cc19101da055c71240438cfa013c0cf813b01b22adc01d854f1c6100ee07681a48073020c0f68d69034e05cc09d402f834606540bc402ba55e02a402181dc803b09bc139801d024a3a52005c1870282049423681631b52399c1a4800a803b11b409f8204803700040508097021e02fc2328637039a06a43a8803a800311a4087803f00b200041e580a1011a025c0d1809d036e00ac14a8045003a034c079802f09c618fc00d81eb1e9615740eb80f70682089c01c801f02aa370c6f68b4f0f6236e470c8379074500e670a8e251b7e007c1bc8038805f0004060401d805e00040158059010a0f2c050801d022a1d1c0b484eb09da157c03b808102da02cc4e58aad094203c407a830b1469020655480f5156501de03b816d1b7e35b470a89cb01e22a3c42f8259061637e41ba8a1c80ef05b471286bf1c510166050809700b201da03fc1a30956156c02ec1eb058900be04e88fc80570274042802b004223f2015c69b013a028404283cb003a039401581eb097a4394196806302be13ac276847f1e4602b48f790cb07ca0f5c1f680a5022a15743a280af021500ae04e80a1003a023404b84ab00363c9c03f84eb01ca1a6c0cd802b010223f4017839b00b9021605081a3013a07ec81b816503560c7402381b301aa030407284ed016602140cd80f10191038e00d8181015a038a060c0a102d102ce6b681551ae10166050808d034606a428e82030ea2073479580f31fe607ac32280fe804f159c1aa87330b1a06ca000c05904e606ac335826104ea09b404e80011c2e380c6fb8de709d613b402680631c3a05ec6b5400180b20984136827300020b1c0268deb016637ec013801e81671cbc95d8e36804f153438c83770c6608ec3de87e50e3e1bbc06087391c6d000613981ab0cd60984136854d01661ccc39c801f0002027401340019bca37d40008e0e816706cc06a81a900b209cc0d5866b0142027405988fd02ce03d455640b3820a09cc70384ed016504160d980d50b1a06a402c8273035619ac05081a3013a13ac2b08e070e5e23f40ef8e368167098413989a1147d0166139826104ea028400e80590e5e1ce406084eb09da013470a81cf1342287a02cce2b04e606ac13a8059016638bc42f8a928167068c139867d000602840468733019a06e404b875100ea19340ac881310a220443f381ab0cd60274087869b036a060c059810509da388a0dac8f115521b3c54940598cce197c1c1826104ea09b4050808d012e15340da81150e66083474b8e931cc6318c377805903da37620dac273035619ac13a826d0cce027403a817103661d0c06a8309197e083c0568f9323be018c73c81bb0369083e2758e22841b0e0c0d1854d022a1ccc066863f003607ac0dc85230bea02b42758e551cca000474e420b82ca1d1a0e7c1cf1bf1081e103812502aa36aa103cda90282))) (q (q (ReplayFast.packedGroup 6 0x1c0348000800f06740b281af00d2067409e801d02ca07e40068007003200540be8d1b080203440b28b3f005206740b2866703f2003c0878aad010a01ec275807c801f06740b2800f001a3cd40fc8041063a043c0ce816503f22ab400f808480330594003801d013609cc225400782ca00640038169027a0674105816503f2003400c8025002a41447e5801c804b05940038058803306740b2805a801f00344a0819d02ca006439487430416469c3358321001e0654385851d03ee033408784eb0d362182007c00f02ca0064394820b04e6098404a400f833a00340b281f90032003c0244019821e009401f8018804b067409e816503f2469c072401982ca469c0ce8025003200740b281f90d36009c06381f0804f04f403b4025833a04f400e841d02ca07e4006902b006607fc0688447013e022c201805500ee029200cc0690031007e03d808c803304f4006801f003a026c0ce800d16da05940fc812d003203a2002c00503b5005e01f8aa8800f000416d835d0e91000609e8001005a00fc01383cb04de0f1c1e0825d02ee05240908ab7005e005c0af80070069005e09e8027079605dc0a48ab7005e043c0c44007827a052455b802f024200fc0af8017150e04f40178307000d005e09e8149156e00bc0908a85004a005c00a80c5040d00d601a814711f500d609e814511820bf446f403382ca0582013c001005a00ea000c0010796006e55b81491281001e09e88f680030004100813d0796043c00d806b000e01cc040401b800e1cc41e58941039600aa003c001034607e4003802d00021d0423f810f07820f2c00d80270c32010a013c94103aa00aa00dcee902fa069c0ca82290e15001e01680010e820f2c08784eb09020f041e3826f04d22bf412e804d027a410c017803f004e17cc15f807100c62aa447d801b026d000609e84eb09da120408783c1079600b43a887350e76045400080f30066001c137825716f60ae401c4033837e00f2003c1a309c618fc087894108fe01640fe80331e76001c5b981ec806741fc03a402d879600b2018c1951e9607da016c73f033a25040d7802b82422ad2014c149156d007600689408027004c01981308037031449f40159a36410a007c3a9083a062c12d8198801306740fc40058142027400780090ea203cc002846d00ca006c0c68aef072e3d6c7f485f10bd2067408790bd07961d140eb80352462043400a8717032a00da00ac139001a00fc0ad836506c6135413c80bd065a10a47c782a701dd00160048005002a159c0ae40158012043c0ce875101e602740db81690132119435184670bca186455b818d0186024c6db83cb0112075c08c8373002a4604070802900ad003e3ef810f216205d410a83d3001e03740228bec801f42c403680a1001200fc006817513da08540008469156e003c19682650201003e00480010796075c858805f02ea27b410a84c7001a00fc0288063001e3c8c4208106801f00fc00680630a9a003c39990b9020d003e1e5800d007e09e43518af7003a3fa43a2400980d2043c015800f001206740d7818902d20e5c7f4847d04de1d1a004c03f033a048c583802b21722adc00787970e5e199c39b826d0326030c08c8db706960024801911b20ae1bec84283690059002601590b9027a2adc1368db70232030c1a58b0702e2003c01f806d01ae1294004802d93c207ba007c13d001e00ae00d81b308da08f2007c00f0766075c55b80a1005a3fa40158ab7001e0ecc050802d1fd204640eb8373012e05c40db86670e5e09b413080c31b6e06c40ce810f026646040d78031005206049158d3e801f2adc1e5800f005b1d1c85c8796801f043c007402b82d23ba43a4400f801a2adc1e580a11fd2046401f81d7011203ec0b486390e5e09cc136872b018600b46db90012312018c1a588af00fe2972006c069001e043c006400f835609cc007400d801e00341e2802b02d23fa4105402b833a003c0e18188801f01a4087800f02ca0f24105874903ba076c31b9051009d003e015800f00d2116a007c4a90792043c007402b894618ec0068d6902a1003601f8ae100ba01a40338165079206ac0d9802b01aa0214139808300a601e4276855f0e863db402385f3001a021c07881e880f301740d5827300d2019c1e4802b08b5014e0b291f307be3c9c0d9858d00a601e407381ab0792017403381dd09aa05ac047872f012213ac885408f82ca023a048c72f221613b431d80b1165a038a042c13d11f9019e0d181c280bb01740b28ae1021e019c1e2874901220212033c01b08da068c0ca851d035242942f281cd025501761e481db03ba043c02e806904161d8c033405d83b6068403981a3032a147402e9276807700ec67e86551c6102960118d2a812b107476b407d827a02540b2844b04b601f204ac66702ca02944a080950895029626081db03ba047c00790030c42063c7b688aa812b0c74046c4c1027a03944558cd3031e072407d8ccc80fb1304276831d008e03944558cd119960b4c66c4077819201dc45580b7131501de06488ab140501ae017818880b70354091404b88224322016c1f31c0d008e0a68341029e052a006c00d19fe1954719400f825e016a006c00d02ae33fa006c10f005a003465480df19010036007802d17d2138c713807d004611fc0a9800d05b602040f681150e81) (ReplayFast.packedGroup 3 0xe0038003007e2aea001c00b00060354556400b800603745498085060e002c00784151395002e79280108007002c0038003001a2a4c008801586360212008ca83001f021465d899c801b001c5498f25133a272c0428cab0f1a1fbc042803f16022aea002c1850009002e0878aac800701a4042800d1282000c014813d010a003403981e5035201bc017801109c61ccc01d4003833a04f4042800d002a01a408781fd0246002c007851301460184001400b810a01a4087800d128201ec0fe807303ca000404d845b19ee002c4ef401580d20214006801a8027008c4a04011806241fa007c011002500360068020800f)) (q (ReplayFast.packedGroup 2 0x1a4005401188d20072005c9410022005c1e6800b14aa263406d8aa6802300644ce8015002600341fc801080373c9400d801d956e1d440de806902862ad200dc751021e2ab40fa8469047e25044ce800f07f21e343f78015009629da00cc07b010900460658084801f32ac042400d81720212005c3070109) (q (ReplayFast.packedGroup 1 0x43c008800113962ab44ce8ab5082a16cc006800f01ea1e643cf8ed9102a13142c380050411004601589408017000c3a8810f03ea3c9400d811b0022) (ReplayFast.packedGroup 0 0x8007152500060018751001600243a8811700d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28922 : (runProg 6 (evenMask 217) (s28922,get4 s28922 0) p28922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h44 h62 h63 h80 h84 h103 h104 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have good : Claims4 f s28922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z721 u80 80),Z5477,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),Z6352,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z164 u20 20),Z4745,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1041 84),(R (R Z5724 u63 63) u127 127),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u103 Z1809 103),Z6552,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2750,Z7658,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z336 103),Z4911,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1215,Z6030,Z1215,Z1215⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z6790 u16 16) u80 80),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,Z2946⟩,⟨⟨Z510,Z5153,Z510,Z510⟩,⟨Z1383,Z6188,Z1383,Z1383⟩,⟨(R (R u44 Z2266 44) u60 60),Z7171,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z5535,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1582 93),Z6396,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,(R (R Z7443 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z187 84),Z4777,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1116,(R (R Z5784 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1848,Z6594,Z1848,Z1848⟩,⟨Z2787,Z7757,Z2787,Z2787⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4984,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u84 Z1240 84),Z6068,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2116 109),Z6877,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3028 124)⟩,⟨⟨Z547,Z5211,Z547,Z547⟩,⟨Z1425,Z6240,Z1425,Z1425⟩,⟨(R u109 Z2324 109),Z7228,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z967 84),(R (R Z5596 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1650,Z6440,Z1650,Z1650⟩,⟨(R u113 Z2613 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,Z4819,Z268,Z268⟩,⟨Z1145,Z5956,Z1145,Z1145⟩,⟨Z1924,Z6696,Z1924,Z1924⟩,Z2847⟩,⟨⟨Z455,(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),Z455,Z455⟩,⟨Z1307,Z6106,Z1307,Z1307⟩,⟨(R Z2183 u108 108),(R (R Z6937 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u44 Z574 44),(R (R Z5284 u63 63) u127 127),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6284,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2381 u126 126),(R (R Z7298 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),Z5653,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1758,Z6490,Z1758,Z1758⟩,⟨(R u124 Z2665 124),Z7573,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z295,Z4853,Z295,Z295⟩,⟨Z1186,Z5990,Z1186,Z1186⟩,⟨Z1975,(R (R Z6749 u16 16) u80 80),Z1975,Z1975⟩,Z2881⟩,⟨⟨Z492,Z5109,Z492,Z492⟩,⟨Z1350,Z6148,Z1350,Z1350⟩,⟨(R Z2236 u108 108),(R (R Z7053 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3319⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5441 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2492 49),Z7383,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z747 u16 16),(R (R Z5493 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z6362,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),(R (R Z7428 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z172,Z4754,Z172,Z172⟩,⟨(R u93 Z1076 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z6560,Z1821,Z1821⟩,⟨Z2763,Z7677,Z2763,Z2763⟩⟩,⟨⟨Z343,Z4922,Z343,Z343⟩,⟨(R Z1224 u20 20),(R (R Z6042 u16 16) u80 80),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6801,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R Z2971 u62 62)⟩,⟨⟨Z519,Z5159,Z519,Z519⟩,⟨Z1400,Z6196,Z1400,Z1400⟩,⟨(R u45 Z2309 45),(R (R Z7189 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z921 84),(R (R Z5549 u62 62) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1604 u127 127),Z6404,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2579 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1125,(R (R Z5812 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u104 Z1856 104),Z6656,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2817,Z7767,Z2817,Z2817⟩⟩,⟨⟨(R u104 Z383 104),Z5005,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u84 Z1245 84),Z6082,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2136,Z6900,Z2136,Z2136⟩,(R u124 Z3035 124)⟩,⟨⟨Z557,(R (R Z5221 u63 63) u127 127),Z557,Z557⟩,⟨Z1440,Z6248,Z1440,Z1440⟩,⟨Z2329,Z7251,Z2329,Z2329⟩,Z3467⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨Z979,Z5611,Z979,Z979⟩,⟨(R Z1656 u80 80),Z6454,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2617 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,(R (R Z4825 u63 63) u127 127),Z276,Z276⟩,⟨Z1154,Z5964,Z1154,Z1154⟩,⟨(R Z1948 u40 40),Z6706,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2855⟩,⟨⟨Z466,(R (R Z5072 u63 63) u127 127),Z466,Z466⟩,⟨Z1321,Z6114,Z1321,Z1321⟩,⟨Z2187,(R (R Z6943 u16 16) u80 80),Z2187,Z2187⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u44 Z581 44),(R (R Z5309 u63 63) u127 127),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1458 124),(R (R Z6294 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2409 109),(R (R Z7306 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1029 84),(R (R Z5662 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1762 u97 97),Z6500,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u124 Z2671 124),Z7596,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z299,Z4859,Z299,Z299⟩,⟨Z1196,Z6006,Z1196,Z1196⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z6764 u16 16) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R u104 Z2886 104)⟩,⟨⟨Z498,Z5118,Z498,Z498⟩,⟨Z1355,Z6158,Z1355,Z1355⟩,⟨(R Z2240 u108 108),(R (R Z7070 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3324⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5452 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z5514,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z6378,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4758,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1088 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z6568,Z1828,Z1828⟩,⟨Z2773,Z7686,Z2773,Z2773⟩⟩,⟨⟨Z347,Z4952,Z347,Z347⟩,⟨Z1231,Z6050,Z1231,Z1231⟩,⟨(R u104 Z2069 104),Z6828,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u124 Z2986 124)⟩,⟨⟨Z536,Z5174,Z536,Z536⟩,⟨Z1408,Z6216,Z1408,Z1408⟩,⟨(R u109 Z2316 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R (R Z5558 u63 63) u127 127),Z926,Z926⟩,⟨(R Z1627 u16 16),Z6414,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2589 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z4806,Z244,Z244⟩,⟨Z1135,(R (R Z5842 u63 63) u127 127),Z1135,Z1135⟩,⟨(R Z1868 u108 108),Z6664,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2829 103),Z7793,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z5019 u62 62) u126 126),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u29 Z1261 29),Z6090,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,Z6916,Z2156,Z2156⟩,(R u124 Z3082 124)⟩,⟨⟨Z562,(R (R Z5256 u62 62) u126 126),Z562,Z562⟩,⟨(R u124 Z1446 124),Z6258,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2336 45),Z7279,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1017 84),Z5618,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1723,Z6470,Z1723,Z1723⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7488 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z284,(R (R Z4837 u63 63) u127 127),Z284,Z284⟩,⟨Z1165,Z5974,Z1165,Z1165⟩,⟨(R u104 Z1954 104),Z6718,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2867⟩,⟨⟨Z476,Z5091,Z476,Z476⟩,⟨Z1327,Z6122,Z1327,Z1327⟩,⟨(R u44 Z2198 44),Z6970,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3264⟩,⟨⟨Z599,Z5422,Z599,Z599⟩,⟨(R u29 Z1483 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),Z7333,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4734,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1033 84),(R (R Z5692 u63 63) u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6520,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2681,Z7643,Z2681,Z2681⟩⟩,⟨⟨Z308,(R (R Z4874 u62 62) u126 126),Z308,Z308⟩,⟨Z1200,Z6016,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6778,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z2916⟩,⟨⟨Z502,(R (R Z5126 u63 63) u127 127),Z502,Z502⟩,⟨Z1359,Z6170,Z1359,Z1359⟩,⟨(R u44 Z2246 44),(R (R Z7076 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3339⟩,⟨⟨(R Z693 u16 16),Z5460,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z776,Z5526,Z776,Z776⟩,⟨(R u29 Z1565 29),Z6388,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,Z4770,Z182,Z182⟩,⟨Z1107,Z5770,Z1107,Z1107⟩,⟨(R u44 Z1838 44),Z6586,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2783,Z7696,Z2783,Z2783⟩⟩,⟨⟨Z359,Z4967,Z359,Z359⟩,⟨Z1235,Z6060,Z1235,Z1235⟩,⟨(R u45 Z2084 45),Z6851,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999⟩,⟨⟨Z543,(R (R Z5182 u63 63) u127 127),Z543,Z543⟩,⟨Z1413,Z6228,Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5579 u62 62) u126 126),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1631 u16 16),Z6432,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2603 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,Z4814,Z262,Z262⟩,⟨Z1140,(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z6680,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2841,Z7836,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5041 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z6098,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,(R (R Z6932 u16 16) u80 80),Z2179,Z2179⟩,(R u124 Z3089 124)⟩,⟨⟨Z567,(R (R Z5267 u63 63) u127 127),Z567,Z567⟩,⟨(R u84 Z1450 84),Z6276,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2359 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),(R (R Z5636 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1749,Z6478,Z1749,Z1749⟩,⟨(R (R Z2654 u20 20) u60 60),Z7530,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z291,(R (R Z4847 u62 62) u126 126),Z291,Z291⟩,⟨Z1177,Z5982,Z1177,Z1177⟩,⟨(R u104 Z1964 104),Z6727,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u104 Z2876 104)⟩,⟨⟨Z486,(R (R Z5100 u62 62) u126 126),Z486,Z486⟩,⟨Z1346,Z6132,Z1346,Z1346⟩,⟨Z2230,Z7008,Z2230,Z2230⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z615 u108 108),Z5433,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1487 93),(R (R Z6307 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u104 Z2469 104),Z7343,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3574⟩⟩,⟨⟨⟨Z148,Z4739,Z148,Z148⟩,⟨(R u84 Z1037 84),Z5713,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u103 Z1796 103),Z6534,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2714 113),Z7651,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4888 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1205,Z6024,Z1205,Z1205⟩,⟨(R u103 Z2029 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z506,Z5141,Z506,Z506⟩,⟨Z1370,Z6180,Z1370,Z1370⟩,⟨(R u44 Z2253 44),(R (R Z7081 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3355⟩,⟨⟨Z715,Z5469,Z715,Z715⟩,⟨(R u29 Z1503 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z722,(R (R Z5479 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1528 93),Z6354,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2529 49),(R (R Z7423 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4749 u62 62) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1044 29),Z5732,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1815 u97 97),Z6554,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2753,Z7659,Z2753,Z2753⟩⟩,⟨⟨Z340,Z4916,Z340,Z340⟩,⟨Z1216,Z6034,Z1216,Z1216⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z6791 u16 16) u80 80),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z2956⟩,⟨⟨Z511,(R (R Z5155 u62 62) u126 126),Z511,Z511⟩,⟨Z1386,Z6190,Z1386,Z1386⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z7173 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5538,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1590 93),Z6398,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,(R (R Z4782 u62 62) u126 126),Z189,Z189⟩,⟨Z1119,(R (R (R (R Z5788 u62 62) u63 63) u126 126) u127 127),Z1119,Z1119⟩,⟨(R u104 Z1850 104),Z6596,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2809 u63 63),Z7759,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4986,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1241,Z6078,Z1241,Z1241⟩,⟨(R u109 Z2121 109),Z6880,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z548,Z5212,Z548,Z548⟩,⟨(R (R Z1437 u20 20) u60 60),Z6242,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2325 109),Z7229,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z968 84),(R (R Z5597 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1653 u80 80),Z6444,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z4820,Z270,Z270⟩,⟨Z1146,Z5958,Z1146,Z1146⟩,⟨Z1943,Z6698,Z1943,Z1943⟩,Z2849⟩,⟨⟨Z459,Z5058,Z459,Z459⟩,⟨Z1309,Z6108,Z1309,Z1309⟩,⟨(R Z2184 u108 108),(R (R Z6940 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u44 Z575 44),(R (R Z5296 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1455 124),Z6288,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2383 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3857,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1026 84),Z5654,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1759 u97 97),Z6494,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u84 Z2667 84),Z7578,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z296,Z4854,Z296,Z296⟩,⟨Z1191,Z5992,Z1191,Z1191⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6752,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u104 Z2882 104)⟩,⟨⟨Z495,Z5111,Z495,Z495⟩,⟨Z1352,Z6152,Z1352,Z1352⟩,⟨(R Z2237 u108 108),Z7067,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3320⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5442 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2496 49),Z7396,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z748 u16 16),(R (R Z5504 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z6364,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4755,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1077 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z6562,Z1822,Z1822⟩,⟨Z2764,Z7678,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z344 103),Z4926,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1228 84),(R (R Z6044 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6805,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z522,(R (R Z5163 u62 62) u126 126),Z522,Z522⟩,⟨Z1402,Z6198,Z1402,Z1402⟩,⟨(R u109 Z2313 109),(R (R Z7190 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z922 84),(R (R Z5550 u63 63) u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,Z6408,Z1606,Z1606⟩,⟨(R u49 Z2586 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4802,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1132,(R (R Z5813 u63 63) u127 127),Z1132,Z1132⟩,⟨(R u104 Z1857 104),Z6658,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u103 Z2819 103),Z7782,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u104 Z386 104),Z5006,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1247,Z6084,Z1247,Z1247⟩,⟨(R u44 Z2150 44),(R (R Z6902 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3051 u127 127)⟩,⟨⟨Z559,Z5224,Z559,Z559⟩,⟨Z1442,Z6252,Z1442,Z1442⟩,⟨(R u45 Z2330 45),Z7259,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,Z5613,Z980,Z980⟩,⟨(R Z1657 u80 80),Z6456,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2626,(R (R Z7485 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z281,Z4827,Z281,Z281⟩,⟨Z1155,Z5968,Z1155,Z1155⟩,⟨(R Z1950 u40 40),Z6713,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2858⟩,⟨⟨Z471,Z5088,Z471,Z471⟩,⟨Z1322,Z6116,Z1322,Z1322⟩,⟨(R Z2188 u108 108),(R (R Z6944 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u44 Z585 44),(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z6296 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7319,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1030 84),(R (R Z5670 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1763 u97 97),Z6512,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7618,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z300,Z4862,Z300,Z300⟩,⟨Z1197,Z6008,Z1197,Z1197⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6766,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z2888⟩,⟨⟨Z499,Z5122,Z499,Z499⟩,⟨Z1356,Z6160,Z1356,Z1356⟩,⟨Z2241,(R (R Z7071 u16 16) u80 80),Z2241,Z2241⟩,Z3328⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5453 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),Z5517,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),Z6382,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R (R Z7433 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z178,(R (R Z4766 u62 62) u126 126),Z178,Z178⟩,⟨(R Z1091 u81 81),(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u44 Z1832 44),Z6578,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2779,Z7688,Z2779,Z2779⟩⟩,⟨⟨Z353,Z4957,Z353,Z353⟩,⟨(R u84 Z1232 84),Z6052,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 Z2070 104),Z6838,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u124 Z2987 124)⟩,⟨⟨Z539,(R (R Z5176 u62 62) u126 126),Z539,Z539⟩,⟨Z1409,Z6218,Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,Z5568,Z927,Z927⟩,⟨Z1628,Z6416,Z1628,Z1628⟩,⟨(R u49 Z2590 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z4809,Z247,Z247⟩,⟨Z1136,(R (R Z5848 u62 62) u126 126),Z1136,Z1136⟩,⟨Z1871,Z6666,Z1871,Z1871⟩,⟨(R u103 Z2832 103),Z7795,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z5028 u63 63) u127 127),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1266 29),Z6092,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2170,Z6920,Z2170,Z2170⟩,(R u124 Z3083 124)⟩,⟨⟨Z563,(R (R Z5257 u63 63) u127 127),Z563,Z563⟩,⟨(R u84 Z1447 84),Z6260,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2338 45),Z7282,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1018 84),(R (R Z5623 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1735 u33 33),Z6472,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2651 u20 20),Z7511,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z285,Z4838,Z285,Z285⟩,⟨Z1167,Z5976,Z1167,Z1167⟩,⟨(R u104 Z1961 104),Z6720,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u104 Z2869 104)⟩,⟨⟨Z477,Z5093,Z477,Z477⟩,⟨Z1328,Z6126,Z1328,Z1328⟩,⟨(R u44 Z2199 44),Z6972,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3284⟩,⟨⟨(R Z612 u80 80),Z5427,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z6304 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7334,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3547⟩⟩,⟨⟨⟨Z139,Z4736,Z139,Z139⟩,⟨(R u84 Z1034 84),(R (R Z5703 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6524,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2682 49),Z7646,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z321,(R (R Z4875 u63 63) u127 127),Z321,Z321⟩,⟨Z1201,Z6018,Z1201,Z1201⟩,⟨(R u103 Z2016 103),(R (R Z6779 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z503,Z5129,Z503,Z503⟩,⟨Z1360,(R (R Z6174 u16 16) u80 80),Z1360,Z1360⟩,⟨(R u44 Z2247 44),(R (R Z7077 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3351⟩,⟨⟨(R Z694 u16 16),(R (R Z5462 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,(R (R Z6341 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u113 Z2515 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3679,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z883,Z5527,Z883,Z883⟩,⟨(R u29 Z1567 29),Z6390,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4773,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1108,(R (R Z5772 u62 62) u126 126),Z1108,Z1108⟩,⟨(R Z1841 u40 40),Z6588,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R Z2784 u126 126),Z7703,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z365,(R (R Z4978 u63 63) u127 127),Z365,Z365⟩,⟨Z1236,Z6062,Z1236,Z1236⟩,⟨(R u45 Z2089 45),Z6855,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z544,(R (R Z5188 u62 62) u126 126),Z544,Z544⟩,⟨Z1414,Z6230,Z1414,Z1414⟩,⟨(R u109 Z2321 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5582 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1632 u16 16),Z6434,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2604 113),(R (R Z7460 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,Z4815,Z263,Z263⟩,⟨Z1142,(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6690,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2842,Z7839,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5045 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z6100,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,(R (R Z6934 u16 16) u80 80),Z2180,Z2180⟩,(R u124 Z3091 124)⟩,⟨⟨Z568,(R (R Z5275 u62 62) u126 126),Z568,Z568⟩,⟨Z1451,Z6278,Z1451,Z1451⟩,⟨(R u109 Z2360 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1022 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1753,Z6480,Z1753,Z1753⟩,⟨(R u124 Z2659 124),Z7533,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z292,Z4849,Z292,Z292⟩,⟨Z1180,Z5984,Z1180,Z1180⟩,⟨(R u104 Z1965 104),Z6730,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2877⟩,⟨⟨Z488,(R (R Z5101 u63 63) u127 127),Z488,Z488⟩,⟨Z1347,Z6134,Z1347,Z1347⟩,⟨Z2231,Z7022,Z2231,Z2231⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5434,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u104 Z2475 104),Z7344,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3575⟩⟩,⟨⟨⟨Z159,Z4740,Z159,Z159⟩,⟨(R u84 Z1038 84),(R (R Z5715 u62 62) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u103 Z1798 103),Z6536,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2731,Z7654,Z2731,Z2731⟩⟩,⟨⟨Z331,(R (R Z4899 u62 62) u126 126),Z331,Z331⟩,⟨Z1209,Z6025,Z1209,Z1209⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z6784 u16 16) u80 80),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z507,Z5142,Z507,Z507⟩,⟨Z1380,Z6182,Z1380,Z1380⟩,⟨(R u44 Z2255 44),Z7094,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3357⟩,⟨⟨(R Z718 u80 80),(R (R Z5471 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z6346 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z745 u16 16),Z5490,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),Z6358,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2530 49),(R (R Z7424 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4750 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1065 u17 17),Z5734,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1818,Z6556,Z1818,Z1818⟩,⟨(R Z2756 u62 62),Z7673,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4919 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1217,Z6036,Z1217,Z1217⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z6792 u16 16) u80 80),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z512,(R (R Z5156 u63 63) u127 127),Z512,Z512⟩,⟨Z1394,Z6192,Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z7176,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z908 u17 17),(R (R Z5541 u63 63) u127 127),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1591 93),Z6400,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2577 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,(R (R Z4783 u63 63) u127 127),Z194,Z194⟩,⟨Z1122,(R (R Z5800 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u104 Z1851 104),Z6598,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2810 u39 39),Z7762,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z380,(R (R Z4990 u63 63) u127 127),Z380,Z380⟩,⟨Z1242,Z6079,Z1242,Z1242⟩,⟨(R u109 Z2122 109),Z6882,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z551,Z5213,Z551,Z551⟩,⟨(R (R Z1438 u20 20) u60 60),Z6244,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2326 109),Z7233,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z969 84),Z5601,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1654,Z6446,Z1654,Z1654⟩,⟨(R u113 Z2615 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z272,Z4822,Z272,Z272⟩,⟨Z1147,Z5960,Z1147,Z1147⟩,⟨(R Z1946 u40 40),Z6700,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2851⟩,⟨⟨Z460,Z5064,Z460,Z460⟩,⟨Z1316,(R (R Z6110 u16 16) u80 80),Z1316,Z1316⟩,⟨(R Z2185 u108 108),(R (R Z6941 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z579,(R (R Z5297 u63 63) u127 127),Z579,Z579⟩,⟨(R u84 Z1456 84),Z6290,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2386 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1027 84),Z5656,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1760 u97 97),Z6496,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u124 Z2668 124),Z7588,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z297,Z4855,Z297,Z297⟩,⟨Z1193,Z5994,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6759,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u104 Z2883 104)⟩,⟨⟨Z496,(R (R Z5113 u62 62) u126 126),Z496,Z496⟩,⟨Z1353,Z6154,Z1353,Z1353⟩,⟨(R Z2238 u108 108),(R (R Z7068 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3321⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5445,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2499 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3649,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z767,(R (R Z5505 u63 63) u127 127),Z767,Z767⟩,⟨(R Z1552 u126 126),Z6366,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2550 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4756,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1082 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1826 44),Z6564,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2770,Z7681,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4935 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1229,Z6046,Z1229,Z1229⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6809,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R u124 Z2975 124)⟩,⟨⟨Z524,(R (R Z5164 u63 63) u127 127),Z524,Z524⟩,⟨Z1406,Z6200,Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z923 84),Z5555,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1617,Z6410,Z1617,Z1617⟩,⟨(R u49 Z2587 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4803,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,(R (R (R (R Z5816 u62 62) u63 63) u126 126) u127 127),Z1133,Z1133⟩,⟨Z1860,Z6660,Z1860,Z1860⟩,⟨Z2820,Z7787,Z2820,Z2820⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z5011 u63 63) u127 127),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1251,Z6086,Z1251,Z1251⟩,⟨(R u44 Z2151 44),Z6905,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3079 124)⟩,⟨⟨Z560,(R (R Z5233 u62 62) u126 126),Z560,Z560⟩,⟨(R u124 Z1443 124),Z6254,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2331 45),Z7264,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z988 u81 81),(R (R Z5615 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1658 u80 80),Z6458,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2628,(R (R Z7486 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z282,Z4829,Z282,Z282⟩,⟨Z1158,(R (R Z5970 u16 16) u80 80),Z1158,Z1158⟩,⟨(R u104 Z1951 104),Z6714,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R Z2864 u40 40)⟩,⟨⟨Z472,Z5089,Z472,Z472⟩,⟨Z1323,Z6118,Z1323,Z1323⟩,⟨Z2189,(R (R Z6945 u16 16) u80 80),Z2189,Z2189⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z593,Z5420,Z593,Z593⟩,⟨(R u29 Z1468 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2412 109),Z7323,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),(R (R Z5671 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1765,Z6516,Z1765,Z1765⟩,⟨(R u84 Z2673 84),Z7633,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z303,Z4864,Z303,Z303⟩,⟨Z1198,Z6012,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6770,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z2893⟩,⟨⟨Z500,Z5123,Z500,Z500⟩,⟨Z1357,Z6164,Z1357,Z1357⟩,⟨(R u44 Z2243 44),(R (R Z7072 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3335⟩,⟨⟨Z671,Z5454,Z671,Z671⟩,⟨(R u93 Z1497 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),Z5522,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),Z6384,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4767 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1095,(R (R Z5759 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u44 Z1833 44),Z6580,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2781 u126 126),Z7691,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z354,Z4962,Z354,Z354⟩,⟨(R u84 Z1233 84),Z6054,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u104 Z2075 104),Z6843,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u124 Z2988 124)⟩,⟨⟨Z541,(R (R Z5177 u63 63) u127 127),Z541,Z541⟩,⟨Z1410,Z6220,Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z934 u81 81),(R (R Z5570 u62 62) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1629 u16 16),Z6426,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2591 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z255,(R (R Z4811 u62 62) u126 126),Z255,Z255⟩,⟨Z1137,(R (R (R (R Z5852 u62 62) u63 63) u126 126) u127 127),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6668,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2835 u127 127),Z7833,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z5037,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z6094,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z6927,Z2171,Z2171⟩,(R u124 Z3085 124)⟩,⟨⟨Z564,Z5258,Z564,Z564⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6270,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2356 109),Z7291,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1019 84),(R (R Z5624 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1736 u33 33),Z6474,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7522,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z287,Z4840,Z287,Z287⟩,⟨Z1169,Z5978,Z1169,Z1169⟩,⟨(R u104 Z1962 104),Z6721,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u104 Z2872 104)⟩,⟨⟨Z478,Z5096,Z478,Z478⟩,⟨Z1341,Z6128,Z1341,Z1341⟩,⟨Z2209,Z6981,Z2209,Z2209⟩,(R u124 Z3307 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5429 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z6305 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z7341,Z2435,Z2435⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z4737,Z141,Z141⟩,⟨(R u84 Z1035 84),(R (R Z5704 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1789 u33 33),Z6528,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2708 113),Z7647,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4885,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1203,Z6020,Z1203,Z1203⟩,⟨(R u103 Z2021 103),(R (R Z6781 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z504,(R (R Z5136 u62 62) u126 126),Z504,Z504⟩,⟨Z1368,(R (R Z6176 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u44 Z2249 44),(R (R Z7078 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3352⟩,⟨⟨(R Z695 u16 16),(R (R Z5463 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7411 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨(R (R Z904 u17 17) u20 20),Z5528,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z6392,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4774,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1111,(R (R Z5773 u63 63) u127 127),Z1111,Z1111⟩,⟨(R u104 Z1845 104),Z6590,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2785 u126 126),Z7739,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4980,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u84 Z1238 84),Z6064,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2110 109),Z6869,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z545,(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),Z545,Z545⟩,⟨Z1416,(R (R Z6236 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u109 Z2322 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5583 u63 63) u127 127),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1641,Z6436,Z1641,Z1641⟩,⟨(R u113 Z2605 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z264,Z4816,Z264,Z264⟩,⟨Z1143,Z5915,Z1143,Z1143⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6692,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2844,Z7845,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5046 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),Z6102,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2181,(R (R Z6935 u16 16) u80 80),Z2181,Z2181⟩,(R u124 Z3093 124)⟩,⟨⟨(R u44 Z569 44),(R (R Z5276 u63 63) u127 127),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1452 124),Z6280,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2362 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3850,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1023 84),(R (R Z5648 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1754,Z6484,Z1754,Z1754⟩,⟨(R u124 Z2662 124),Z7538,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z293,Z4850,Z293,Z293⟩,⟨Z1181,Z5986,Z1181,Z1181⟩,⟨(R u104 Z1966 104),(R (R Z6733 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u104 Z2878 104)⟩,⟨⟨Z489,Z5102,Z489,Z489⟩,⟨Z1348,Z6136,Z1348,Z1348⟩,⟨Z2232,Z7030,Z2232,Z2232⟩,Z3317⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5436,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7351,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3581⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4741,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1039 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1800,Z6546,Z1800,Z1800⟩,⟨Z2734,Z7655,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z333 103),(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1210,Z6026,Z1210,Z1210⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6787 u16 16) u80 80),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z508,Z5148,Z508,Z508⟩,⟨Z1381,Z6184,Z1381,Z1381⟩,⟨(R u44 Z2257 44),Z7136,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3359⟩,⟨⟨(R Z719 u80 80),(R (R Z5472 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z6348 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),(R (R Z5492 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z6360,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),(R (R Z7425 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z167 u20 20),Z4751,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1070 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1820 44),Z6558,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2757,Z7674,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4920 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1221,Z6038,Z1221,Z1221⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6796,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R Z2970 u60 60)⟩,⟨⟨Z518,Z5158,Z518,Z518⟩,⟨Z1395,Z6194,Z1395,Z1395⟩,⟨(R u45 Z2303 45),(R (R Z7188 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z920 84),Z5547,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1593 93),Z6402,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4799,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1124,(R (R Z5801 u63 63) u127 127),Z1124,Z1124⟩,⟨Z1854,Z6600,Z1854,Z1854⟩,⟨(R u103 Z2816 103),Z7765,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z382,(R (R Z5001 u63 63) u127 127),Z382,Z382⟩,⟨(R u84 Z1244 84),Z6080,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2133 u97 97),(R (R Z6886 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3034 124)⟩,⟨⟨Z556,(R (R Z5220 u62 62) u126 126),Z556,Z556⟩,⟨(R (R Z1439 u20 20) u60 60),Z6246,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2328 109),Z7248,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3464⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨(R u84 Z972 84),Z5610,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1655 u80 80),Z6452,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z275,(R (R Z4824 u62 62) u126 126),Z275,Z275⟩,⟨Z1148,Z5962,Z1148,Z1148⟩,⟨(R Z1947 u40 40),Z6704,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2853⟩,⟨⟨Z465,(R (R Z5071 u62 62) u126 126),Z465,Z465⟩,⟨Z1318,(R (R Z6112 u16 16) u80 80),Z1318,Z1318⟩,⟨(R Z2186 u108 108),(R (R Z6942 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u44 Z580 44),(R (R Z5308 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6292,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2395 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1028 84),(R (R Z5661 u62 62) u126 126),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1761 u97 97),Z6498,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7591,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z298,(R (R Z4858 u63 63) u127 127),Z298,Z298⟩,⟨Z1195,Z5996,Z1195,Z1195⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6763,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u104 Z2885 104)⟩,⟨⟨Z497,Z5117,Z497,Z497⟩,⟨Z1354,Z6156,Z1354,Z1354⟩,⟨(R Z2239 u108 108),(R (R Z7069 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3323⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5448,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7400 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z768,(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),Z768,Z768⟩,⟨Z1553,Z6368,Z1553,Z1553⟩,⟨(R u113 Z2551 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z176,Z4757,Z176,Z176⟩,⟨(R u93 Z1083 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1827 44),Z6566,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2772,Z7684,Z2772,Z2772⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4936 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1230,Z6048,Z1230,Z1230⟩,⟨(R u104 Z2068 104),Z6818,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u124 Z2976 124)⟩,⟨⟨Z531,Z5173,Z531,Z531⟩,⟨Z1407,Z6210,Z1407,Z1407⟩,⟨(R u109 Z2315 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z924 84),(R (R Z5557 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1624,Z6412,Z1624,Z1624⟩,⟨(R u49 Z2588 49),(R (R Z7452 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4804,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,(R (R Z5841 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u104 Z1863 104),Z6662,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u103 Z2823 103),Z7790,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u104 Z395 104),Z5014,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u29 Z1255 29),Z6088,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2152 44),Z6912,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3080 124)⟩,⟨⟨Z561,(R (R Z5234 u63 63) u127 127),Z561,Z561⟩,⟨(R u84 Z1444 84),Z6256,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2333 45),Z7278,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1016 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1712,Z6460,Z1712,Z1712⟩,⟨(R Z2649 u60 60),(R (R Z7487 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z283,Z4833,Z283,Z283⟩,⟨Z1160,(R (R Z5972 u16 16) u80 80),Z1160,Z1160⟩,⟨(R u104 Z1953 104),(R (R Z6716 u16 16) u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R Z2866 u40 40)⟩,⟨⟨Z475,Z5090,Z475,Z475⟩,⟨Z1325,Z6120,Z1325,Z1325⟩,⟨(R u44 Z2197 44),Z6958,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z594,Z5421,Z594,Z594⟩,⟨(R u29 Z1474 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7332,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1032 84),(R (R Z5691 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6518,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7634,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z306,(R (R Z4866 u62 62) u126 126),Z306,Z306⟩,⟨Z1199,Z6014,Z1199,Z1199⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6774,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z501,(R (R Z5125 u62 62) u126 126),Z501,Z501⟩,⟨Z1358,Z6166,Z1358,Z1358⟩,⟨(R u44 Z2244 44),(R (R Z7073 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3337⟩,⟨⟨(R Z692 u16 16),Z5455,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),Z5525,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),Z6386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4769,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1102,(R (R Z5760 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1834,Z6584,Z1834,Z1834⟩,⟨(R Z2782 u126 126),Z7695,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z356,(R (R Z4965 u63 63) u127 127),Z356,Z356⟩,⟨(R u84 Z1234 84),Z6058,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u104 Z2082 104),Z6847,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R Z2997 u126 126)⟩,⟨⟨Z542,(R (R Z5181 u62 62) u126 126),Z542,Z542⟩,⟨Z1411,Z6224,Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R (R Z7198 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3795,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,(R (R Z5571 u63 63) u127 127),Z936,Z936⟩,⟨(R Z1630 u16 16),Z6428,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2602 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,(R (R Z4812 u63 63) u127 127),Z261,Z261⟩,⟨Z1139,(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z6676,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2840,Z7834,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5040 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z6096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2172,Z6931,Z2172,Z2172⟩,(R u124 Z3087 124)⟩,⟨⟨Z565,(R (R Z5266 u62 62) u126 126),Z565,Z565⟩,⟨(R u124 Z1449 124),Z6272,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2357 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1020 84),Z5633,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1737 u33 33),Z6476,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7525,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z290,Z4844,Z290,Z290⟩,⟨Z1170,Z5980,Z1170,Z1170⟩,⟨(R u104 Z1963 104),Z6722,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u104 Z2874 104)⟩,⟨⟨Z483,Z5098,Z483,Z483⟩,⟨Z1343,Z6130,Z1343,Z1343⟩,⟨Z2229,Z6987,Z2229,Z2229⟩,(R u124 Z3308 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5430 u63 63) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u40 40),Z7342,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3566⟩⟩,⟨⟨⟨Z146,Z4738,Z146,Z146⟩,⟨(R u84 Z1036 84),(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6530,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2713 113),Z7648,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,(R (R Z4887 u62 62) u126 126),Z328,Z328⟩,⟨Z1204,Z6022,Z1204,Z1204⟩,⟨(R u103 Z2022 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z505,Z5139,Z505,Z505⟩,⟨Z1369,Z6178,Z1369,Z1369⟩,⟨(R u44 Z2251 44),(R (R Z7080 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3353⟩,⟨⟨Z714,Z5464,Z714,Z714⟩,⟨(R u29 Z1502 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R (R Z7412 u16 16) u80 80),Z2522,Z2522⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z5531 u63 63) u127 127),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6394,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,(R (R Z7442 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z185,Z4775,Z185,Z185⟩,⟨Z1114,(R (R Z5777 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1847,Z6592,Z1847,Z1847⟩,⟨(R Z2786 u126 126),Z7740,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4981,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u84 Z1239 84),Z6066,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2115 109),Z6875,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z546,Z5208,Z546,Z546⟩,⟨Z1419,Z6238,Z1419,Z1419⟩,⟨(R u109 Z2323 109),Z7227,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1643,Z6438,Z1643,Z1643⟩,⟨(R u113 Z2612 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,Z4817,Z267,Z267⟩,⟨Z1144,Z5954,Z1144,Z1144⟩,⟨(R u109 Z1917 109),Z6694,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2845⟩,⟨⟨(R u65 Z447 65),(R (R Z5052 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1304 u81 81),Z6104,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2182,(R (R Z6936 u16 16) u80 80),Z2182,Z2182⟩,(R u124 Z3096 124)⟩,⟨⟨Z573,(R (R Z5283 u62 62) u126 126),Z573,Z573⟩,⟨(R u84 Z1453 84),Z6282,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2364 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1756,Z6488,Z1756,Z1756⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7552,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z294,Z4852,Z294,Z294⟩,⟨Z1183,Z5988,Z1183,Z1183⟩,⟨Z1969,Z6747,Z1969,Z1969⟩,(R u104 Z2880 104)⟩,⟨⟨Z491,Z5103,Z491,Z491⟩,⟨Z1349,Z6146,Z1349,Z1349⟩,⟨Z2235,Z7035,Z2235,Z2235⟩,Z3318⟩,⟨⟨Z618,Z5439,Z618,Z618⟩,⟨(R u93 Z1490 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),Z7369,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3582⟩⟩,⟨⟨⟨Z163,Z4744,Z163,Z163⟩,⟨(R u84 Z1040 84),(R (R Z5723 u62 62) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u103 Z1808 103),Z6548,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2744,Z7656,Z2744,Z2744⟩⟩,⟨⟨(R u103 Z335 103),Z4910,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1211,Z6027,Z1211,Z1211⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z6788 u16 16) u80 80),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z2942⟩,⟨⟨Z509,Z5150,Z509,Z509⟩,⟨Z1382,Z6186,Z1382,Z1382⟩,⟨(R u44 Z2260 44),Z7158,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3373⟩,⟨⟨(R Z720 u80 80),Z5474,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z6350,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28922 ok28922)
