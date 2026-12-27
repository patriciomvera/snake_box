import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s40014 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1121531563521933496) (lf 8560226107782356140102) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1135014320695902262) (lf 1417261) (lf 1417261)) (node (lf 12953526449) (lf 1135017065582231592) (lf 12953526449) (lf 12953526449)) (node (lf 1892547) (lf 5534689831825006821388) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3326247) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365801) (lf 7379472334386467536924) (lf 26941189365801) (lf 26941189365801)) (node (lf 128106595131529) (lf 1008901980485697582) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 91268994875406) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29139004465171) (lf 3359063) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 138550143057966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7583965263) (lf 9150666030031676768320) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 6789194535126662774806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1400995) (lf 878300893853155356) (lf 1400995) (lf 1400995)) (node (lf 136902151184565) (lf 136353804124246) (lf 136902151184565) (lf 136902151184565)) (node (lf 761939) (lf 6789077433839769534472) (lf 761939) (lf 761939)) (node (lf 136905641320629) (lf 101166881374256) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4630585349) (lf 1720444884563640414) (lf 129756331606096) (lf 4630585349)) (node (lf 130303739125901) (lf 1080973869248479299) (lf 130303739125901) (lf 130303739125901)) (node (lf 117111747322053) (lf 1117010363385823272) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 96766418878476) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3424565) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362477609) (lf 8265060165114212745244) (lf 4362477609) (lf 4362477609)) (node (lf 1679437) (lf 7379562419573154644020) (lf 1679437) (lf 1679437)) (node (lf 1071986469458493610) (lf 7674737325460087685134) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 954862087049461892) (lf 3514795) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 112162400469046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 131955422757064) (lf 9298113888429124780108) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913489) (lf 127553416003606) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 30239724216359) (lf 13087653934) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564843) (lf 918828887084204072) (lf 1564843) (lf 1564843)) (node (lf 6510321693) (lf 8560036922513145774088) (lf 6510321693) (lf 6510321693)) (node (lf 9298276040563618382004) (lf 134152230699056) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1105927) (lf 3326211) (lf 135255768875116) (lf 1105927)) (node (lf 26941189316623) (lf 139651063988302) (lf 26941189316623) (lf 26941189316623)) (node (lf 98531217785703672605851654) (lf 8264952087519248678956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 129751768203276) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301985295) (lf 3506497) (lf 5301985295) (lf 5301985295)) (node (lf 7717953587) (lf 14227767336) (lf 7717953587) (lf 7717953587)) (node (lf 130305886871693) (lf 8855446060660679245876) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 129751902421006) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825393673) (lf 3408241) (lf 3825393673) (lf 3825393673)) (node (lf 135802505322647) (lf 139650862661696) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262509879316) (lf 9372026971011221946454) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856721) (lf 8781541981979301953572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 57727112241189) (lf 15033720928) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559197) (lf 819754091852234792) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 7305793433487435923464) (lf 16980353181) (lf 16980353181)) (node (lf 140204444672231) (lf 9076689898154307928120) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155279) (lf 10469621788) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535120453641) (lf 9371900847131911159852) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 9076473702282449567758) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219401) (lf 3375437) (lf 5436219401) (lf 5436219401)) (node (lf 93091568025198314593337380) (lf 123156845821996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028331806735) (lf 9372026953419035902006) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 101165002326036) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12684861581) (lf 3441021) (lf 12684861581) (lf 12684861581)) (node (lf 3825655849) (lf 139651667968076) (lf 3825655849) (lf 3825655849)) (node (lf 12618104422856248672326) (lf 6051171642093026263048) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880243) (lf 101166210285606) (lf 16577880243) (lf 16577880243))) (node (node (lf 57728185999369) (lf 116561319460904) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953575599) (lf 1008906378532012072) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 135249057988616) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9150697582724241866934) (lf 129754720993336) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1335429) (lf 1711436585663037532) (lf 130855172161606) (lf 1335429)) (node (lf 59926672416781) (lf 918841539252813888) (lf 59926672416781) (lf 59926672416781)) (node (lf 581699) (lf 1008918473160097832) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 82472767504396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3375405) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622121) (lf 8855220867485170778140) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560226109437932765320) (lf 8855392014166615818286) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465828) (lf 7674638246268285353998) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 29139004465157) (lf 3490135) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 109963242962996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 8855355999663247949896) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485231) (lf 7674674279463350894614) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88255274378863047984037892) (lf 918841536836894748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 136352328261814) (lf 136354475212896) (lf 136352328261814) (lf 136352328261814)) (node (lf 1558297154291384394) (lf 82472499068936) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 139104933028069) (lf 107763951239216) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4630814725) (lf 14093884494345342271550) (lf 129757942218856) (lf 4630814725)) (node (lf 103915728511117) (lf 1144024269602144328) (lf 103915728511117) (lf 103915728511117)) (node (lf 117111478853765) (lf 1135030259721961512) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 8707691942095406694412) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3424567) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 7896161312436369653788) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162573) (lf 7527172400960118521908) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 108861181181966) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5838659591) (lf 3228003) (lf 5838659591) (lf 5838659591)) (node (lf 135802102669491) (lf 123157516910646) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728595) (lf 9298167931624653324364) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 8560036937906308562980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88859811120685952352403462) (lf 12885450816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575925) (lf 1008900880973791272) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 7305703361494888349704) (lf 8389369933) (lf 8389369933)) (node (lf 2023543) (lf 129754184122416) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 1135023667417153620) (lf 61026049777679) (lf 61026049777679)) (node (lf 127007083520135) (lf 7379562415175108132908) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040927463) (lf 8707908114877520871436) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667109314694) (lf 3195205) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170899) (lf 16643981352) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 7527136373262611120182) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 6789140490831622602772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 153935386165268) (lf 3277173) (lf 153935386165268) (lf 153935386165268)) (node (lf 9076653869361651925142) (lf 117661166649416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319253) (lf 5534653800828964536328) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587536) (lf 1343524) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31338833174537) (lf 16107044931) (lf 31338833174537) (lf 31338833174537)) (node (lf 16980091061) (lf 954862082686615592) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 107761266884616) (lf 8523620447) (lf 8523620447)) (node (lf 136905775440055) (lf 8707800052675719594040) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 73735) (lf 3375389) (lf 73735) (lf 73735)) (node (lf 131403384971431) (lf 131951865233436) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259970569) (lf 9372026947921477763116) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 6789140487533087719438) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1225023082331226120) (lf 3490125) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 101716973740181) (lf 139649520484396) (lf 101716973740181) (lf 101716973740181)) (node (lf 100948774286038799349235726) (lf 7527172407557188288576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 114359142055956) (lf 1957999) (lf 1957999))) (node (node (lf 15101075613) (lf 3359103) (lf 15101075613) (lf 15101075613)) (node (lf 4362543157) (lf 16107044942) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 7674485120582419595272) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867123) (lf 8781541983078813581350) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1400875) (lf 900827139401121836) (lf 1400875) (lf 1400875)) (node (lf 17114325167) (lf 900825483422728232) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 135249057988616) (lf 15101305041) (lf 15101305041)) (node (lf 66528440393833) (lf 7674737355146901635140) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1335431) (lf 14020088509751603462204) (lf 127556637229126) (lf 1335431)) (node (lf 90673421184014633310388236) (lf 963875879145463872) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630403) (lf 123151745400872) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 8707601870102859120652) (lf 7047258149) (lf 7047258149))) (node (node (lf 1946263563) (lf 3506477) (lf 1946263563) (lf 1946263563)) (node (lf 62126769446959) (lf 7896017197248293535772) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663051) (lf 8855446057362144362542) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 96766553096206) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 117110136283283) (lf 3473755) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 117659824472116) (lf 31339772698647) (lf 31339772698647)) (node (lf 7583965257) (lf 9298122893429356281928) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796782) (lf 101165136543766) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 125906229502117) (lf 1135014318951071772) (lf 125906229502117) (lf 125906229502117)) (node (lf 516147) (lf 138554572243056) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 90169080578056) (lf 1827027) (lf 1827027)) (node (lf 136905641205941) (lf 108863462883376) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13221568645) (lf 140204243271870) (lf 134156257230956) (lf 13221568645)) (node (lf 130303739076749) (lf 1008918477656555596) (lf 130303739076749) (lf 130303739076749)) (node (lf 8412670172896167502018) (lf 7084333445201925619756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 108861046964236) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095354028164) (lf 3473723) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564995961004) (lf 11543085096) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827885064449117683724) (lf 9371846808334429126708) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 9076734911060837531662) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145159) (lf 3178857) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 1144031961552699470) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488242360368) (lf 8560081973902582349860) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 819750800901554310) (lf 13690830915) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4094074925) (lf 864786790262095912) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 8781442887394336833544) (lf 15101305037) (lf 15101305037)) (node (lf 66528440148023) (lf 135251742343216) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 9597689991) (lf 3326223) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 1144052856904466556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1035937878814244998) (lf 7527172396562072010796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 6124994650483552600078) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288457229) (lf 3211591) (lf 3288457229) (lf 3288457229)) (node (lf 8929043885775664726162) (lf 98967589650476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 7896107283534492270646) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091565) (lf 90169885884436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1279055281468375052) (lf 3424633) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1515577) (lf 139651399532616) (lf 1515577) (lf 1515577)) (node (lf 990909030104334484) (lf 6789032397843495747592) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367650955440) (lf 7674638259462424887334) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 26940786647049) (lf 16912449571) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564735) (lf 1135006070465789992) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 108860778528776) (lf 15101321431) (lf 15101321431)) (node (lf 135805995245751) (lf 127555697705016) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4899282953) (lf 3490077) (lf 4899282953) (lf 4899282953)) (node (lf 131404458745999) (lf 810733698323644444) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912455614661) (lf 9371765740242601426990) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807456308923179341512744) (lf 6494001589552452780046) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3457359) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 109962840309806) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712209) (lf 9298059838636526469184) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 130851816718356) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1835200) (lf 3473791) (lf 1835200) (lf 1835200)) (node (lf 8120639541) (lf 117661971955796) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 9076437670186895654920) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867093) (lf 8781587019075087368230) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 90068884478223274941366282) (lf 954870335063883822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1441187619047702584) (lf 1008911876090232872) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 6124958620587021942796) (lf 843843) (lf 843843)) (node (lf 1693419988130267192) (lf 8560226106682844512324) (lf 1693419988130267192) (lf 1693419988130267192))))) (node (node (node (node (lf 1597587) (lf 139104597278908) (lf 130855843250256) (lf 1597587)) (node (lf 97318390292621) (lf 109956397858883) (lf 97318390292621) (lf 97318390292621)) (node (lf 55531042086981) (lf 1080980466318344232) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 8707610877302113878028) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020136461) (lf 3506479) (lf 3020136461) (lf 3020136461)) (node (lf 62125695672361) (lf 7379562406379015110684) (lf 62125695672361) (lf 62125695672361)) (node (lf 15772262603) (lf 7379517383576880857140) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 8560117990604973473806) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283269) (lf 3408225) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 132505178579145) (lf 963882476215320652) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 8781587010278994346006) (lf 1974385) (lf 1974385))) (node (node (lf 1026915284114751620) (lf 1597480) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564861) (lf 139654889193596) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 6494001586253917896712) (lf 1810525) (lf 1810525)) (node (lf 139104664330421) (lf 114361021104176) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074183301) (lf 3162371) (lf 1998964) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 116561319460942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8412670172895966150788) (lf 8855220876281263800364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 9002947933666353479692) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828892453707908) (lf 3375425) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131954281685164) (lf 12885426216) (lf 131954281685164) (lf 131954281685164)) (node (lf 130306155323595) (lf 7896161325630509187124) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 134149948997646) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870385950048390) (lf 3244397) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968418983) (lf 117660629778496) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 8781478931584518651940) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8486322024707295297670) (lf 14227767363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8389107757) (lf 1008901980485435432) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 101164197019656) (lf 16980353237) (lf 16980353237)) (node (lf 69826975031351) (lf 107764488110136) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10134610055) (lf 3522833) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221931) (lf 98966515908636) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120453701) (lf 963864884029276204) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 7674521152677973508110) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219407) (lf 3408201) (lf 5436219407) (lf 5436219407)) (node (lf 64325255864357) (lf 112161729380396) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523139655) (lf 9150548930943806783542) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307497500845) (lf 96766955749396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038557708) (lf 3219847) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 66524279136309) (lf 123158993305676) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653250196) (lf 8559919828922833928200) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896691) (lf 7674674288259443916838) (lf 16577896691) (lf 16577896691))) (node (node (lf 57727112224777) (lf 17047249022) (lf 57727112224777) (lf 57727112224777)) (node (lf 4228309039) (lf 918834384642424872) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 9076734907762302648328) (lf 1843297) (lf 1843297)) (node (lf 135805189939383) (lf 8707908139066776682552) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 109960357789828) (lf 3309861) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715651726) (lf 85767141785628) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614601) (lf 918829986730311726) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 91268994875406) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161207443) (lf 3391829) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 117659421818926) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465229) (lf 9150548936441364922432) (lf 5436465229) (lf 5436465229)) (node (lf 69826438291535) (lf 90170020102166) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 352291) (lf 10469531676) (lf 352291) (lf 352291)) (node (lf 8120639529) (lf 138552693194836) (lf 8120639529) (lf 8120639529)) (node (lf 1108003719927611542) (lf 81372987424776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329169461) (lf 1359910) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745452171) (lf 1008913530995081268) (lf 11745452171) (lf 11745452171)) (node (lf 12953575609) (lf 954873077803057192) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 78074720927756) (lf 1990885) (lf 1990885)) (node (lf 136905641238713) (lf 135253084520516) (lf 136905641238713) (lf 136905641238713)))))) (node (node (node (node (node (lf 1106053) (lf 136905708339384) (lf 8707800060372300988486) (lf 1106053)) (node (lf 24741897609229) (lf 900825483422728227) (lf 24741897609229) (lf 24741897609229)) (node (lf 869299194305118384) (lf 1144024264971190312) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 7674512144379207122956) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3457321) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622125) (lf 7895981168451274506268) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107132035209) (lf 1080959575597367342) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 6789194530728616263694) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3557007381) (lf 3408215) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 139649654702126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843418185) (lf 9372062987713613070400) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 96767089967126) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1466531) (lf 878301993364799516) (lf 1466531) (lf 1466531)) (node (lf 105565532897460) (lf 138552827412566) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 7674521149379438624776) (lf 761931) (lf 761931)) (node (lf 139104664576213) (lf 8560118009296671146032) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483134469) (lf 1720444884563640382) (lf 130855843250256) (lf 2483134469)) (node (lf 103915728511141) (lf 1080973874818842696) (lf 103915728511141) (lf 103915728511141)) (node (lf 125907840344261) (lf 1144031961552699432) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 7231952416195958210572) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3473717) (lf 112710479093899) (lf 112710479093899)) (node (lf 62126769446953) (lf 9298077833243826683932) (lf 62126769446953) (lf 62126769446953)) (node (lf 59928551710789) (lf 8265006135112823734324) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 108861181181966) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 3539297) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 12214452278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131956429430988) (lf 9371909871923351961676) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856913457) (lf 6494001601647080685604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 56628540153895) (lf 12080144436) (lf 56628540153895) (lf 56628540153895)) (node (lf 1466539) (lf 94563234840616) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 8781397851398063046664) (lf 6241820749) (lf 6241820749)) (node (lf 9150688575524852891828) (lf 135251742343216) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 134156391448686) (lf 2617319431)) (node (lf 61026184060967) (lf 1008922877850550356) (lf 61026184060967) (lf 61026184060967)) (node (lf 98531217821732469624815622) (lf 7527091331768779194412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 134149814779916) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593105863866925062) (lf 3522881) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3691405331) (lf 14362001448) (lf 3691405331) (lf 3691405331)) (node (lf 130306155323589) (lf 9150593965840568942644) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 130851414065166) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825377289) (lf 3457393) (lf 3825377289) (lf 3825377289)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308434414017740820) (lf 9298240000213807661152) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856689) (lf 114360215797796) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31339370061863) (lf 15033172035) (lf 31339370061863) (lf 31339370061863)) (node (lf 16980123837) (lf 864790088797028392) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 7674728314962298044424) (lf 1826911) (lf 1826911)) (node (lf 140204444672215) (lf 108863999754296) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13356032135) (lf 3473689) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 116558702215196) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259986953) (lf 8855401020266358947884) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 82472901722126) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1225005487863463944) (lf 3391821) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 93091568025198314593337364) (lf 131952938975276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028197556295) (lf 9298276005921082507318) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368015970476) (lf 114359142055956) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14832345229) (lf 3473789) (lf 14832345229) (lf 14832345229)) (node (lf 66524279136297) (lf 14227767374) (lf 66524279136297) (lf 66524279136297)) (node (lf 12617996332616565440534) (lf 6124958618387998687240) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16309182643) (lf 107763280150566) (lf 16309182643) (lf 16309182643))) (node (node (lf 89462576903014139050622984) (lf 131954482479144) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 17114341567) (lf 1080963973643681832) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818512) (lf 1114120) (lf 193520556818512) (lf 193520556818512)) (node (lf 9372063017957162926262) (lf 130854232637496) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1597573) (lf 1711436585663037500) (lf 134153707094086) (lf 1597573)) (node (lf 59926403915789) (lf 105558351306816) (lf 59926403915789) (lf 59926403915789)) (node (lf 614467) (lf 1135019264605519912) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3391789) (lf 13624500363) (lf 13624500363)) (node (lf 3288719401) (lf 9371729701549977747484) (lf 3288719401) (lf 3288719401)) (node (lf 1044945627757707400) (lf 9298113871936450363438) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 96766553096206) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801187861) (lf 3359067) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 112162266251316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965261) (lf 1008916274136858696) (lf 7583965261) (lf 7583965261)) (node (lf 140203773452463) (lf 101165136543766) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88255274414891845003001860) (lf 107212853329948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 136352328261812) (lf 138553498501216) (lf 136352328261812) (lf 136352328261812)) (node (lf 1827037) (lf 6125057697579801018376) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 107763951239216) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 9463472261) (lf 140204310388959) (lf 130857453863016) (lf 9463472261)) (node (lf 130304812916909) (lf 112163272900684) (lf 130304812916909) (lf 130304812916909)) (node (lf 125907571875973) (lf 1135039055815114792) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 9076626823570268815372) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3506487) (lf 112711552835717) (lf 112711552835717)) (node (lf 132503030849709) (lf 8855401011470265925660) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551661581) (lf 7822320306140008218676) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662957) (lf 114358739402766) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5838921751) (lf 3260771) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167571) (lf 1135023662652096590) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 91270471270436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100617059360903) (lf 13087801408) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575917) (lf 1080958476085461032) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 7674638242969750470664) (lf 6241755165) (lf 6241755165)) (node (lf 69827109511283) (lf 9076870037741356564528) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 1117024662070427760) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127008023044231) (lf 7896071249239915102252) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 7674512145478718750734) (lf 16577798375) (lf 16577798375))) (node (node (lf 11678113930) (lf 3293509) (lf 11678113930) (lf 11678113930)) (node (lf 16308936883) (lf 16912449576) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 8265006136212335362102) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 90169885884436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 153935386165256) (lf 3309941) (lf 153935386165256) (lf 153935386165256)) (node (lf 9076626847213796245654) (lf 131954818023496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 6051162634893771505672) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587504) (lf 127554355527716) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 57728185999399) (lf 16107724912) (lf 57728185999399) (lf 57728185999399)) (node (lf 12684992669) (lf 1008905279020367912) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 7674737322161552801800) (lf 6376054863) (lf 6376054863)) (node (lf 136905775308983) (lf 8781587028970692018232) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 335881) (lf 3391773) (lf 335881) (lf 335881)) (node (lf 131403384971407) (lf 136349911810076) (lf 131403384971407) (lf 131403384971407)) (node (lf 57729796874249) (lf 8264952088618760306734) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 7305649321597894688782) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1225023082331209736) (lf 3539277) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702591025331) (lf 98967723868206) (lf 134702591025331) (lf 134702591025331)) (node (lf 100949364581849158054887438) (lf 900825483825446976) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 69826572574823) (lf 127553281785876) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1573020) (lf 3383707) (lf 1573020) (lf 1573020)) (node (lf 66524816023605) (lf 16643981390) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164759) (lf 78074452492296) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415253) (lf 108862791794726) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154485291) (lf 954870334929666092) (lf 3154485291) (lf 3154485291)) (node (lf 1581121) (lf 918839882200645672) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 5460875833932270125068) (lf 123709958095056) (lf 123709958095056)) (node (lf 66528306077753) (lf 108864805060676) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1597575) (lf 139104664527037) (lf 9076870049835984470086) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 1080969471201927232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663171) (lf 131948912164904) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 6494001588452941152268) (lf 7852630117) (lf 7852630117))) (node (node (lf 3020005387) (lf 3359023) (lf 3020005387) (lf 3020005387)) (node (lf 7583703087) (lf 8855247889082935050268) (lf 7583703087) (lf 7583703087)) (node (lf 5302231115) (lf 9150593962542034059310) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 7305739393590442262542) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 3539291) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 123157382692916) (lf 65424767508519) (lf 65424767508519)) (node (lf 7584096337) (lf 9371909869724328706120) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788374702) (lf 107762206408726) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 125906229436549) (lf 1144021518205829148) (lf 125906229436549) (lf 125906229436549)) (node (lf 516139) (lf 139654083887216) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 8560027915313891016712) (lf 1827019) (lf 1827019)) (node (lf 136905641074869) (lf 114361021104176) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 10000375941) (lf 140204243140798) (lf 1933420) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1008918479804039244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7822338331541218279556) (lf 783720898397323308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 114358605185036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891447050372) (lf 3506491) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131953275027628) (lf 11677319208) (lf 131953275027628) (lf 131953275027628)) (node (lf 100344827939109294114947084) (lf 963869282075787316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 114358739402766) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100065692762246) (lf 3211625) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 1080987063388209230) (lf 16309215443) (lf 16309215443)) (node (lf 13577312604388730732592) (lf 96768029491236) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1035927981531652258) (lf 13691805772) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4094074909) (lf 900815587817930792) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 96766150443016) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260759) (lf 7674728341350577111096) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 10469310492) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8486466154191170060422) (lf 9298059827641410191404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 6493929531958414721038) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435940877) (lf 3293511) (lf 5435940877) (lf 5435940877)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 9298059833138968330294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057627309) (lf 91269397528596) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1279072873654419468) (lf 3449251) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35737953558581) (lf 13690847308) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364884) (lf 7305541231908302716936) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1085497268139327664) (lf 96768163708966) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 57727649128485) (lf 16912449603) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592311) (lf 1144013269854748712) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 114358336749576) (lf 17114603743) (lf 17114603743)) (node (lf 140204310323415) (lf 130854232637496) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 9195012228) (lf 3522845) (lf 9195012228) (lf 9195012228)) (node (lf 7010555477762724118670) (lf 864776894657396764) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147973) (lf 7896071250339426730030) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751456828358694338600) (lf 6789149494732342476814) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013707411) (lf 3539279) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 112161863598126) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523156041) (lf 9371846814931498893376) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 134150351650836) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 15033958556) (lf 3506559) (lf 15033958556) (lf 15033958556)) (node (lf 4362543145) (lf 123159530176596) (lf 4362543145) (lf 4362543145)) (node (lf 1108007568553951430) (lf 78074452492296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867061) (lf 114360350015526) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745468587) (lf 1135014320159031342) (lf 11745468587) (lf 11745468587)) (node (lf 1441187619047702576) (lf 1080969471201902632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 6493893502061884063756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775554793) (lf 8707800059272789360708) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 7158066364012550996100) (lf 139104060407996) (lf 135253889826896) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 109964249645128) (lf 130304007577771) (lf 130304007577771)) (node (lf 46734412128261) (lf 1135023662652096552) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 6789194529629104635916) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167620109) (lf 3522863) (lf 5167620109) (lf 5167620109)) (node (lf 4362477613) (lf 7527172387765978988572) (lf 4362477613) (lf 4362477613)) (node (lf 13758980235) (lf 7896026217641687826484) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 8781478919489890746382) (lf 16040943819) (lf 16040943819))) (node (node (lf 810733704834072708) (lf 3440993) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93694038668630720082395158) (lf 139650057355316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132506252353741) (lf 1008918473160114252) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 114359276273686) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1026919682161262724) (lf 11543273516) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1548467) (lf 783720896249823272) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 6789149491433807593480) (lf 6510321749) (lf 6510321749)) (node (lf 134705544077493) (lf 127555160834096) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 2015350) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 117660831105102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1630279) (lf 9371729710346070769708) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 9076734909961325903884) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3408193) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 13422362664) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 8265096207105371308084) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824868412175078228012) (lf 135249460641806) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117659959222406) (lf 3211631) (lf 117659959222406) (lf 117659959222406)) (node (lf 135801968418967) (lf 131954281152576) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 9002839860469435924516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 26940786663461) (lf 14362001443) (lf 26940786663461) (lf 26940786663461)) (node (lf 8389107741) (lf 1080959575597105192) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 8560117987306438590472) (lf 14832803997) (lf 14832803997)) (node (lf 140204444672243) (lf 7674737348549831868472) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 11208351879) (lf 3211543) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155303) (lf 100066027552796) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259987013) (lf 1008900880974069804) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 82472901722126) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288440841) (lf 3424585) (lf 3288440841) (lf 3288440841)) (node (lf 64325255864341) (lf 11543363628) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028331806791) (lf 9150593966940080570422) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127393965) (lf 7674674278363839266836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537312397) (lf 3375485) (lf 10537312397) (lf 10537312397)) (node (lf 35737953558569) (lf 131955086458956) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 8707493781512778776584) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 8560118003799113007142) (lf 16443662547) (lf 16443662547))) (node (node (lf 31339370061833) (lf 107213926793256) (lf 31339370061833) (lf 31339370061833)) (node (lf 8523341879) (lf 100060793061416) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 114358336749576) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363734) (lf 8781695115361749106744) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 13422895238) (lf 3326245) (lf 13422895238) (lf 13422895238)) (node (lf 8781505959783715618958) (lf 954848888546983964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147913) (lf 8265060175009817395246) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 8560036925811680657422) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 945853788350218387) (lf 3424597) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025301) (lf 123156980039726) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436465225) (lf 8855446067257749012544) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 6789149499130388987926) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 417827) (lf 13087506460) (lf 417827) (lf 417827)) (node (lf 106115288719541) (lf 139652204838996) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 9002677715489687502856) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434528969722038816768052) (lf 127554489745446) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15772016811) (lf 1116999922052169780) (lf 15772016811) (lf 15772016811)) (node (lf 12953575601) (lf 963880277192015912) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 8559928838321111941132) (lf 1876163) (lf 1876163)) (node (lf 136905708437736) (lf 1605700) (lf 136905708437736) (lf 136905708437736)))))) (node (node (node (node (node (lf 1138821) (lf 136905574121656) (lf 114362497499206) (lf 1138821)) (node (lf 59926403964941) (lf 900825483422752832) (lf 59926403964941) (lf 59926403964941)) (node (lf 1597507) (lf 954875276826345512) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3162411) (lf 13624254603) (lf 13624254603)) (node (lf 3288719405) (lf 8264916049926136627228) (lf 3288719405) (lf 3288719405)) (node (lf 1044949476249747652) (lf 1116988373153202222) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803273) (lf 7231916388498450808846) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5704491029) (lf 3424599) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 9372081002112122585152) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 96767089967126) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1351717) (lf 878307490923020316) (lf 1351717) (lf 1351717)) (node (lf 1116998273120780468) (lf 139652339056726) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778323) (lf 82472499068936) (lf 778323) (lf 778323)) (node (lf 139104664576181) (lf 9076626843361478115376) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630618117) (lf 1720444884563509310) (lf 134154378182736) (lf 4630618117)) (node (lf 97318390243469) (lf 1117002671837872200) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713432342661) (lf 1080987063388209192) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 7674674273965792755724) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3522869) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703081) (lf 1080949679992717340) (lf 7583703081) (lf 7583703081)) (node (lf 59928820162629) (lf 8855301945472603127860) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 8560181040999756775438) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 954862087519248516) (lf 3162467) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 131956429430984) (lf 8855446073854818779212) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856716849) (lf 6789149506826970382372) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88859811084653856798556166) (lf 12214362166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104466222563498) (lf 954857684640038952) (lf 104466222563498) (lf 104466222563498)) (node (lf 8389369941) (lf 91268592222216) (lf 8389369941) (lf 8389369941)) (node (lf 9298262528114529304756) (lf 1441840) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 1080980471888609364) (lf 61026184060943) (lf 61026184060943)) (node (lf 127008023060679) (lf 8264961094718503436332) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 135249326424076) (lf 7986798631) (lf 7986798631))) (node (node (lf 95667109314694) (lf 3547567) (lf 95667109314694) (lf 95667109314694)) (node (lf 92487031301390908245950482) (lf 15033172008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 9298167918430513791028) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 7674521155976508391444) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1261038683465875464) (lf 3482023) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 7010591510958326464662) (lf 13422411848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509764628) (lf 9372063014101892137072) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507057660081) (lf 127554355527716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 26940786663433) (lf 15033983072) (lf 26940786663433) (lf 26940786663433)) (node (lf 12685058221) (lf 900818886352863272) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 107761266884616) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672183) (lf 114361557975096) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 7305658333200028598407) (lf 3490073) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403519221903) (lf 117658213859356) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874309) (lf 8855446056262632734764) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 6125057700878335901710) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1225023080049508360) (lf 3440973) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93091568025198314593222676) (lf 136350985551916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028197523471) (lf 9372062982216054931510) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 8781587009179482718228) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 103914386137229) (lf 3506557) (lf 103914386137229) (lf 103914386137229)) (node (lf 8120639543) (lf 14362001486) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856248672278) (lf 6493893499862860808200) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1108019665060905138) (lf 7674737338654227218470) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 89464347826477860678582280) (lf 138551552344104) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12819292335) (lf 1116992771199516712) (lf 12819292335) (lf 12819292335)) (node (lf 193520556802128) (lf 8781695088973470040072) (lf 193520556802128) (lf 193520556802128)) (node (lf 9372058511608756486326) (lf 134152767569976) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1138823) (lf 1711436585662906428) (lf 135253218738246) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 954868679756505152) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 680003) (lf 116553870327848) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 6789140486433576091660) (lf 7852597349) (lf 7852597349))) (node (node (lf 909820592747806859) (lf 3440941) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 62125695688745) (lf 7084360458003596869660) (lf 62125695688745) (lf 62125695688745)) (node (lf 1044949476249747592) (lf 8855401021365870575662) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129425608) (lf 8560081961807954444302) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 12080234548) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 1080973869248528456) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 8781478923887937257494) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 88255274414894044026257412) (lf 954870333855924252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516157) (lf 139653010145376) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 6493992579054663139336) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 108863462883376) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 10000343173) (lf 140204310388927) (lf 1900648) (lf 10000343173)) (node (lf 130304007577741) (lf 954875276826345539) (lf 130304007577741) (lf 130304007577741)) (node (lf 125908377247941) (lf 1144050653250650152) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 101164465455116) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3359035) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607919) (lf 8855446047466539712540) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947140) (lf 7896107282434980642868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 8707800029585975410702) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777044238822162438) (lf 3309923) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 136351656640566) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430150867) (lf 1008923970718318670) (lf 14430150867) (lf 14430150867)) (node (lf 111225344864161882050265136) (lf 6789194542823244169252) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 127005875364007) (lf 13422362691) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575901) (lf 1135001672419213352) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 96766150443016) (lf 8389369885) (lf 8389369885)) (node (lf 69827109511255) (lf 130853695766576) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 1135039060579942512) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1035945575462789314) (lf 8265006130714777223212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 81373390077966) (lf 15638257863) (lf 15638257863))) (node (node (lf 11678113926) (lf 3342661) (lf 11678113926) (lf 11678113926)) (node (lf 12282388627) (lf 17046683688) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 9150449851752004452406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 8707601874500905631764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 153935386148872) (lf 3252619) (lf 153935386148872) (lf 153935386148872)) (node (lf 9076653869361651826838) (lf 136352864600136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 6124949611188743929864) (lf 134704470204565) (lf 134704470204565)) (node (lf 8892402629997261095088) (lf 130852890460196) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57727112241161) (lf 16643981347) (lf 57727112241161) (lf 57727112241161)) (node (lf 16980091053) (lf 1080962874132037672) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 108860778528776) (lf 8523604055) (lf 8523604055)) (node (lf 140204310421719) (lf 9076734934150581715000) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 598025) (lf 3440925) (lf 598025) (lf 598025)) (node (lf 131404458746023) (lf 138548935098396) (lf 131404458746023) (lf 131404458746023)) (node (lf 12101424440460528091144) (lf 7084369475098456277038) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807751488355205487820872) (lf 8560027918612425900046) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1543675923) (lf 3359055) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 100067235512366) (lf 99517816152213) (lf 99517816152213)) (node (lf 100949364644900102929465358) (lf 7822320312737077985344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856897103) (lf 134150351650836) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1835164) (lf 3408255) (lf 1835164) (lf 1835164)) (node (lf 3825639465) (lf 16912449614) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068487) (lf 8559928836122088685576) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329415221) (lf 114360350015526) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3020251147) (lf 1135014320024813612) (lf 3020251147) (lf 3020251147)) (node (lf 11806208975238779568176) (lf 105558351282216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 5534662810227242549260) (lf 843877) (lf 843877)) (node (lf 1693419988264583224) (lf 8560181070686570725444) (lf 1693419988264583224) (lf 1693419988264583224))))) (node (node (node (node (lf 1204363) (lf 139104597410012) (lf 127557308317776) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 1135012667535679552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728707) (lf 136347495546920) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 7305658327697637818380) (lf 7315693637) (lf 7315693637))) (node (node (lf 3020005381) (lf 3408175) (lf 3020005381) (lf 3020005381)) (node (lf 35737416605737) (lf 7527091322972686172188) (lf 35737416605737) (lf 35737416605737)) (node (lf 5167996939) (lf 9371954891426951331886) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 7674674275065304383502) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670533) (lf 3318163) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 131953475846196) (lf 65424767508503) (lf 65424767508503)) (node (lf 101553901350691461298487368) (lf 8855446071655795523656) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1144046262788341934) (lf 108861718052886) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 810742502000967812) (lf 1335336) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 417835) (lf 138555109113976) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 8781388844198808289288) (lf 1728715) (lf 1728715)) (node (lf 139104664461525) (lf 8560226095687728234544) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074117765) (lf 140203706269886) (lf 1949806) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1135019269370642508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412634141899923931268) (lf 7895990184446622285868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 8707800028486463782924) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707914) (lf 3522875) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1080969475564880044) (lf 12080021544) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939109294114897932) (lf 1008905279020580916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 127552879132686) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117657878806662) (lf 3342697) (lf 117657878806662) (lf 117657878806662)) (node (lf 135802102669463) (lf 12885540928) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 1117024657037197390) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 101166076067876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1035923583015338118) (lf 639043) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8389107765) (lf 95662746484776) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 7231952413996934955016) (lf 15101304989) (lf 15101304989)) (node (lf 69826975260727) (lf 8560172056890246201400) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 11208302727) (lf 11208302727)) (node (lf 97318524510375) (lf 94568469331996) (lf 97318524510375) (lf 97318524510375)) (node (lf 1035945575395639430) (lf 7896125292435443646508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 6789077437138304417806) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288457225) (lf 3342663) (lf 3288457225) (lf 3288457225)) (node (lf 64324987412517) (lf 105564659515436) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 9371846809433940754486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 96766955749396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1279072875734867988) (lf 3539321) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 31339772813353) (lf 116561923440716) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098995421161226388) (lf 7674476113383164837896) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986913395) (lf 8560081975002093977638) (lf 7986913395) (lf 7986913395))) (node (node (lf 31338833158153) (lf 16913031292) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592303) (lf 864791188308672552) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 8560226073697495678984) (lf 17114587351) (lf 17114587351)) (node (lf 140204310323383) (lf 135252279214136) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 109960357789828) (lf 3178789) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959783715651750) (lf 900805692213231644) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 110514274869385) (lf 8855301942174068244526) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487591464) (lf 7305658328797149446158) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 11677581358) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750412365) (lf 918839882334961728) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 6789140491931134230550) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 303139) (lf 3539327) (lf 303139) (lf 303139)) (node (lf 66524816023593) (lf 131955623329876) (lf 66524816023593) (lf 66524816023593)) (node (lf 999917328870719638) (lf 6493920521460625080328) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305913909) (lf 127554489745446) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11611234443) (lf 864790088998453300) (lf 11611234443) (lf 11611234443)) (node (lf 1441187619047669808) (lf 1116998268757737512) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 6789041407241773760524) (lf 1892581) (lf 1892581)) (node (lf 136905775554745) (lf 114362363281476) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 1089541) (lf 1139544861982818492) (lf 1704016) (lf 1089541)) (node (lf 95119232770189) (lf 954873085252239432) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681079912863791333380) (lf 1144030862041055272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 7674638245168773726220) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167751181) (lf 3277107) (lf 5167751181) (lf 5167751181)) (node (lf 62126769446957) (lf 7822320292945868685340) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772246155) (lf 8264961099116549947444) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 9076626824669780443150) (lf 16040943787) (lf 16040943787))) (node (node (lf 954848892909928580) (lf 3473761) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132506252353737) (lf 1080976068271784012) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 134150485868566) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8412526040113556504708) (lf 13087637548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548459) (lf 864785690750451752) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 7674593206973476683784) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513108) (lf 129754184122416) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 130857453863016) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 138551552344142) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834058006599) (lf 7379508371979579588652) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 114358605185036) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301723147) (lf 3440961) (lf 5301723147) (lf 5301723147)) (node (lf 3691421747) (lf 13690830888) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871749) (lf 9371900851529957670964) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1163278) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675913) (lf 3285391) (lf 1543675913) (lf 1543675913)) (node (lf 105015642742935) (lf 136352327729216) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308438262509879364) (lf 8855446079352376918102) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192074417) (lf 101166076067876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31338833174565) (lf 14362001475) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953559221) (lf 1135002771930857512) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 9076626821371245559816) (lf 16980353229) (lf 16980353229)) (node (lf 136905775538391) (lf 108863999754296) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 105563585773596) (lf 97318524477583) (lf 97318524477583)) (node (lf 40136939708425) (lf 1135001672419491884) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 8559964868217642598414) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435924489) (lf 3457353) (lf 5435924489) (lf 5435924489)) (node (lf 64324987297813) (lf 116559775957036) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523106831) (lf 9371954895824997842998) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167116) (lf 101165002326036) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12684861589) (lf 3391869) (lf 12684861589) (lf 12684861589)) (node (lf 4362543159) (lf 136353133035596) (lf 4362543159) (lf 4362543159)) (node (lf 65426781003847) (lf 8781280757807751200776) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662515) (lf 8781478932684030279718) (lf 16443662515) (lf 16443662515))) (node (node (lf 57728186064937) (lf 109964249595944) (lf 57728186064937) (lf 57728186064937)) (node (lf 8523341871) (lf 954863182198259752) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 127552476479496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372063017957968363702) (lf 127555697705016) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 13422895236) (lf 3162407) (lf 13422895236) (lf 13422895236)) (node (lf 8781505959233624260750) (lf 6715389547731715719196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035269) (lf 9371864819434403758126) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 8781397854696597929998) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 131953073193006) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192783) (lf 9150593972437638709312) (lf 62128917192783) (lf 62128917192783)) (node (lf 110620845065368920025317422) (lf 8560036930209727168534) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1351843) (lf 878296495806578716) (lf 1351843) (lf 1351843)) (node (lf 136901614297269) (lf 123159664394326) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798001593970114710) (lf 81372987424776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028083) (lf 135251071254566) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15771984011) (lf 1135014320561684532) (lf 15771984011) (lf 15771984011)) (node (lf 12953559225) (lf 1008916274136809512) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 8781289767206029213708) (lf 1925351) (lf 1925351)) (node (lf 1121531563521933496) (lf 127556503011396) (lf 1121531563521933496) (lf 1121531563521933496)))))) (node (node (node (node (node (lf 1204357) (lf 2072701) (lf 127556637229126) (lf 1204357)) (node (lf 59926672416805) (lf 918839882200670272) (lf 59926672416805) (lf 59926672416805)) (node (lf 565315) (lf 963882476215304232) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 81373255860236) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3326251) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 783712102304301084) (lf 62125695688749) (lf 62125695688749)) (node (lf 936859236700815496) (lf 1135002771931119662) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052579048063176) (lf 7305703364793423233038) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5704687637) (lf 3473751) (lf 5704687637) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 105565196386356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192781) (lf 918844280381472840) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 7305739397988488773654) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29140078370853) (lf 900827138327379996) (lf 29140078370853) (lf 29140078370853)) (node (lf 136351858475188) (lf 131956428636256) (lf 136351858475188) (lf 136351858475188)) (node (lf 778315) (lf 9076473698983914684424) (lf 778315) (lf 778315)) (node (lf 134706483601589) (lf 101166881374256) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630683653) (lf 1720444884026638398) (lf 135253889826896) (lf 4630683653)) (node (lf 130304007577765) (lf 1135017070347386952) (lf 130304007577765) (lf 130304007577765)) (node (lf 125908377215173) (lf 1117015860944044072) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 101164465455116) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3359031) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583834161) (lf 1144000075715428380) (lf 7583834161) (lf 7583834161)) (node (lf 44535388872717) (lf 9150449850652492824628) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722712109) (lf 8781541969884674048014) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 117659958689846) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080987069898653896) (lf 9150593979034708475980) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 91270471270436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88859811120682653817520134) (lf 13087719478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548349) (lf 963864884028997672) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 6789194527430081380360) (lf 6241820701) (lf 6241820701)) (node (lf 9298276040562678857908) (lf 127555160834096) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810471) (lf 1117009268907638868) (lf 61026049810471) (lf 61026049810471)) (node (lf 118210990497927) (lf 9150404810258172526636) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 1146892) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597698182) (lf 3178821) (lf 9597698182) (lf 9597698182)) (node (lf 12282405043) (lf 16107044904) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 7379562420672666271798) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 82473304375316) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 153933104447496) (lf 3506545) (lf 153933104447496) (lf 153933104447496)) (node (lf 9076653869361651925158) (lf 116561655005256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 5239505895649074839560) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 135250937036836) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 57727649128487) (lf 16107044899) (lf 57727649128487) (lf 57727649128487)) (node (lf 12685058205) (lf 918833285130780712) (lf 12685058205) (lf 12685058205)) (node (lf 6510338127) (lf 8560172030501967134728) (lf 6510338127) (lf 6510338127)) (node (lf 136905775440087) (lf 8560226100085774745656) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1122313) (lf 3522841) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 123155772080156) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535120437257) (lf 9298167914032467279916) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 6493992582353198022670) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1225023082331226124) (lf 3457357) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 101716973740197) (lf 138550008840236) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929465414) (lf 9372080996614564446262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007367613317292) (lf 9002947938064399990804) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 990895282651824268) (lf 3539325) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 35737953542185) (lf 15033172046) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164807) (lf 6789041405042750504968) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 108862791794726) (lf 2007157) (lf 2007157))) (node (node (lf 89464347826477860678565896) (lf 864785690951942188) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 17114325175) (lf 1144014369366392872) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 127552476479496) (lf 15101321425) (lf 15101321425)) (node (lf 2039929) (lf 135252279214136) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204359) (lf 1711436585126035516) (lf 1622086) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 954870336271843392) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1614019) (lf 117653516173352) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 90169349013516) (lf 7047258181) (lf 7047258181))) (node (node (lf 1155085) (lf 3457325) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 7379508363183486566428) (lf 4362477615) (lf 4362477615)) (node (lf 1044949476249731208) (lf 9371909855430677545006) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117024664621465800) (lf 9076590795872761413646) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 117108525670547) (lf 3440987) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508531) (lf 116560312827956) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510223433) (lf 1144024264971239496) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017710) (lf 9076626829067826954262) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99517413499013) (lf 1116999920441557020) (lf 99517413499013) (lf 99517413499013)) (node (lf 499755) (lf 136355548954736) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 6789140484234552836104) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 9076689893756261417008) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11074084997) (lf 140204243271902) (lf 130857722298476) (lf 11074084997)) (node (lf 130304812884133) (lf 954875284275494988) (lf 130304812884133) (lf 130304812884133)) (node (lf 117111747289221) (lf 1144052852273938472) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 7674737324360576057356) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3391803) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607917) (lf 9372026939125384740892) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344237589254090412032012) (lf 9298059832039456702516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 8781587005880947834894) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145171) (lf 3342691) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 138550679928886) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309199059) (lf 1080981565829988430) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510795824) (lf 96768029491236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 127005338427527) (lf 13423370312) (lf 127005338427527) (lf 127005338427527)) (node (lf 8389140541) (lf 810743593928343592) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 8560081958509419560968) (lf 15101305045) (lf 15101305045)) (node (lf 69827109511223) (lf 134152230699056) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 1135043458626453624) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 963880284776317062) (lf 8855301941074556616748) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 9002677718788222386190) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739465) (lf 3162439) (lf 1006739465) (lf 1006739465)) (node (lf 16308953267) (lf 95669054717996) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 9371810780636921724982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 9002749779680795328532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1286173) (lf 3408249) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 138551887888456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364932) (lf 6493884492663606050824) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919390896) (lf 6789194543922755797030) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 31339370061861) (lf 16643981379) (lf 31339370061861) (lf 31339370061861)) (node (lf 16980091037) (lf 1116991671687872552) (lf 16980091037) (lf 16980091037)) (node (lf 8523604047) (lf 8560181037701221892104) (lf 8523604047) (lf 8523604047)) (node (lf 140204310421687) (lf 114361557975096) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4899282953) (lf 3473693) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 139648446742556) (lf 131403384938639) (lf 131403384938639)) (node (lf 12101532530700077006856) (lf 8264961095818015064110) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 108807751488355205487820840) (lf 8781388847497343172622) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3422724115) (lf 3408207) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 105564793733166) (lf 134702322573461) (lf 134702322573461)) (node (lf 100949364644900102929432590) (lf 8855337980866691924032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 1212436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 15033958556) (lf 3441023) (lf 15033958556) (lf 15033958556)) (node (lf 66524279119913) (lf 17046683726) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068439) (lf 8781289765007005958152) (lf 135804653068439) (lf 135804653068439)) (node (lf 64329148440629) (lf 8560226090190170095654) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7181017131) (lf 900827139535339566) (lf 7181017131) (lf 7181017131)) (node (lf 11806208975238779568176) (lf 963875879145439272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827459) (lf 6051171644292049518604) (lf 827459) (lf 827459)) (node (lf 1693419988264484920) (lf 114362363281476) (lf 1693419988264484920) (lf 1693419988264484920))))) (node (node (node (node (lf 1597579) (lf 139104597409980) (lf 129756331606096) (lf 1597579)) (node (lf 97318390292645) (lf 918844288233209928) (lf 97318390292645) (lf 97318390292645)) (node (lf 1613893) (lf 139646433083432) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 91268860657676) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167489029) (lf 3457327) (lf 5167489029) (lf 5167489029)) (node (lf 3288703017) (lf 7896026204447548293148) (lf 3288703017) (lf 3288703017)) (node (lf 7181295691) (lf 7084369478396991160372) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 101164599672846) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258023) (lf 136351522422836) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709085556937) (lf 9372081006510169096264) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 114359276273686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1026919682631049378) (lf 548904) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1414164371881738282) (lf 139654620758136) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 122060556353738) (lf 90169080578056) (lf 122060556353738) (lf 122060556353738)) (node (lf 139104664461493) (lf 8707800048277673082928) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221601413) (lf 1148553160883421374) (lf 135256305746036) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 1144026463994478659) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8412670170696942895236) (lf 8264925065921484406828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 8781587004781436207116) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 3350935) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131954281685166) (lf 12214255656) (lf 131954281685166) (lf 131954281685166)) (node (lf 114912724082885) (lf 1080962874132250676) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630988) (lf 130851414065166) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117659959222418) (lf 3195245) (lf 117659959222418) (lf 117659959222418)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 1144046255204073550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 8560118002699601379364) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1035927981061849222) (lf 1597518) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4094009373) (lf 963865983540641832) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 7674674271766769500168) (lf 14832804045) (lf 14832804045)) (node (lf 69826975162455) (lf 8707746009480191049784) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13355786375) (lf 3490065) (lf 13355786375) (lf 13355786375)) (node (lf 97318524510351) (lf 95667980976156) (lf 97318524510351) (lf 97318524510351)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 7305586271203111387150) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435940873) (lf 3375433) (lf 5435940873) (lf 5435940873)) (node (lf 64324987412501) (lf 109962706092076) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898083468) (lf 8855401025763917086774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 9002803822876323872788) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1279072875734867980) (lf 3187075) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 3825655861) (lf 117661435084876) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 76974940848136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 96768163708966) (lf 7852679219) (lf 7852679219))) (node (node (lf 57728185999397) (lf 17046683715) (lf 57728185999397) (lf 57728185999397)) (node (lf 8523358271) (lf 900819985864507432) (lf 8523358271) (lf 8523358271)) (node (lf 139653010940118) (lf 8707800026287440527368) (lf 139653010940118) (lf 139653010940118)) (node (lf 140204310192311) (lf 1507384) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 109960357789828) (lf 3195173) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781442908838841073806) (lf 918820090991149084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035271) (lf 9371810776238875213870) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205353373736) (lf 7674593210272011567118) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013723795) (lf 3375445) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 116559910174766) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434573) (lf 1116998268757852224) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438324271) (lf 90170020102166) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 319523) (lf 116561319460899) (lf 319523) (lf 319523)) (node (lf 8120705081) (lf 136353669906516) (lf 8120705081) (lf 8120705081)) (node (lf 1108007568553951382) (lf 7674512142180183867400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329300565) (lf 130853024677926) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15772000427) (lf 954870335466537012) (lf 15772000427) (lf 15772000427)) (node (lf 1441187618913452080) (lf 918844280247222312) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925349) (lf 7674485122781442850828) (lf 1925349) (lf 1925349)) (node (lf 136905775456441) (lf 127556503011396) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 2483101701) (lf 2089087) (lf 127557308317776) (lf 2483101701)) (node (lf 130303739125925) (lf 1008916280780783688) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681115941660810297348) (lf 1080981565829988392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 96766418878476) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3391797) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 7896125283639350624284) (lf 7583703085) (lf 7583703085)) (node (lf 1053954476615417994) (lf 9150404814656219037748) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 101164599672846) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087519248530) (lf 3490145) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855638) (lf 109963377180726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734856) (lf 1144026463994495052) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946225) (lf 1228822) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1368103) (lf 11677491246) (lf 1368103) (lf 1368103)) (node (lf 1564851) (lf 900814488306286632) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 91268592222216) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618513076) (lf 130853695766576) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 135255500439656) (lf 7231862348606289805445)) (node (lf 1433647) (lf 139646433083459) (lf 1433647) (lf 1433647)) (node (lf 56630151012359) (lf 7527082324569524437036) (lf 56630151012359) (lf 56630151012359)) (node (lf 7986864231) (lf 127552744914956) (lf 7986864231) (lf 7986864231))) (node (node (lf 5301723143) (lf 3473729) (lf 5301723143) (lf 5301723143)) (node (lf 3557187603) (lf 639016) (lf 3557187603) (lf 3557187603)) (node (lf 112713566560397) (lf 9150548929844295155764) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 127552879132686) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825393685) (lf 3375473) (lf 3825393685) (lf 3825393685)) (node (lf 135802505322663) (lf 138551351017536) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544200348022960848916) (lf 9150666042126304673878) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507191877809) (lf 108862657576996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 22542605918217) (lf 14362894422) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559213) (lf 1144009971319816232) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 101164197019656) (lf 14832738461) (lf 14832738461)) (node (lf 136905775538359) (lf 8781541992974418231352) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 11208417415) (lf 3408153) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 112160655638556) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874311) (lf 8265096202707324796972) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 8781325797102559870990) (lf 1908841) (lf 1908841))) (node (node (lf 5436219405) (lf 3539273) (lf 5436219405) (lf 5436219405)) (node (lf 93089501971846011145191444) (lf 117659287601196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 52232238784527) (lf 9150666024534118629430) (lf 52232238784527) (lf 52232238784527)) (node (lf 9298240007368016167084) (lf 9002839851673342902292) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023607) (lf 138552156323916) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426780905495) (lf 76974940848136) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 9076626837863919976486) (lf 16577880275) (lf 16577880275))) (node (node (lf 57727649128457) (lf 112163272884264) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575607) (lf 963870381587218472) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818524) (lf 129751499767816) (lf 193520556818524) (lf 193520556818524)) (node (lf 9372063017957968232630) (lf 8781713129760258621496) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1006739467) (lf 3309863) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 7084324429206577840156) (lf 1450033) (lf 1450033)) (node (lf 114912455598217) (lf 963865983540903982) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803301) (lf 9076545759876487626766) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3556941843) (lf 3539285) (lf 3556941843) (lf 3556941843)) (node (lf 134702322458773) (lf 136351119769646) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223439) (lf 9298167925027583557696) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735787) (lf 91269531746326) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1368227) (lf 878297595318222876) (lf 1368227) (lf 1368227)) (node (lf 136902151184567) (lf 131955757547606) (lf 136902151184567) (lf 136902151184567)) (node (lf 778333) (lf 6493929528659879837704) (lf 778333) (lf 778333)) (node (lf 136905641320661) (lf 7674674293757002055728) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 8633859947400709554314) (lf 954870335600754742) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953559217) (lf 1080973869248479272) (lf 12953559217) (lf 12953559217)) (node (lf 1990887) (lf 78074720927756) (lf 1990887) (lf 1990887)) (node (lf 136905708437688) (lf 114362497499206) (lf 136905708437688) (lf 136905708437688)))))))
set_option maxRecDepth 524288 in
private def p40014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f948dfc6030e2d46f646789308af71f7438486088af315e42c8857aa1d3018c87451bb8a5a15da8dcc7590c5a182243ac40f10e90d36019815b23090d2e1a5839f069946de3ce82cb0dcd46d60038003026546ce0018134a3631d643fa87e0889b104422651af80ba1142185c7c30f8a04da183c30b07360c1a863c063218d46b62c591ab87ce20ca09dc02b00e6003405941378276003c09b51a98f8a446a8d3c17d006a06523d3c37906e6329a3d0c0f102351b9e3d385f90f411b8e37385f70dc5469628b85b109ad468e2d4809d228e1ad410991a192c6223e4a2888ea33f07ac128519d8c6206722a3c5470b2d466e04080aea3330cbc19483a49c6b027471a519787ca0d123f5c7eb1d2d465607881349c87390c713518f8bee1c3a75cc501231d1fae75a87eb1d71464e7e38fcb0e363f228c8c8e312be23ba8c7c0c10de63aba68dc5010a26142c68d505fa0be0942550c09d1541390e72187eb1c7d46360788120a317045c18247e3810202ca3efc7df0bfe1f8a25ac3e10969462620785af0b6210e245ac397118a22d218fc31f12de22a64a988a8a30f08d411e81f50161461604080b0a30714bc3b251818102031a8bfc18103ea006a8bec0110c1145ee3238441881211028bcc409009e110a4a4c93d129145de16383a4a2eb05fc32a8608a2e7195402a81b4a2e31c4c49848f5919e23d28b7c1f304e5343627f8d0ca2db14f44b088fb92a623ea8b5c175004618440c651698c921a228b3c17510f206324aec3d507dd21164ae88451232177a4a8c9610fda211e4238950a2cb0ebc405441d880e1072467c957119d06260ba8188a2c7014c03a5161876a202a8afc4070c1e119420e515d83e60e928adc21b074945663ad8596a2af07cc04380c4a2ab1e6440c40b981e2047205ac0b5000a02e28a1d1430bbd454e2db8421099d45462ea87d71065453e418833304f5453634285190ea5441e1ea9106a2971e543c18608a2931eb4410514787721ad440751458bc2450e1f99141923e2484460513f87c6174c4198651078616cc40d8695024944f62e99138896b07cc1548278896312c42c184b4a27716a43569058a2730f8c41a51378b7a206a89ac4fd0dde408a092c81910361d643138608823f0ab43a5407d823e001c092407b80fa000c03d5133802a003c06351318d36127a22ac06108a944be3dd88330b221d92896c5e12257209c894d053122d449e0a69125923621864a9886088ab10442b8865708a9448e1f48836a243188c218511f8c4a1a2a88ec17f066206da88dc3e7106144660bf864f0369445e0438267018944561e0816ca2271884344511182e216d40b5510f859e0e92886c41108ee1934229510b858e0d1a882d1050189442601d8120a20f0ebc1f95105802a04d2881c3ab209d44062968596929718a42648438907f20fc4a550ff8ad2165a87ec877126543ee3a382b690ef256443b50f98c9a43c243dc0f30749210e421887aa1ef096c12a83a4a1eb0224063444f8822113a879d0d7091543c62088450a1df194c32d8274a1d3104487450ed818e418e00a813291e3418c47850eb8d2a1c32874c65b08a1439e32c81b6837305fc0dc50e581ee04ca871c0f10265438608a810f0035437e0a7816ca1bb180c3cf50db8b6e154286cc65721af104422a50d5a1821782869c4110cb61152868c17f0cb606e2862c6d32189433e2d88517099d2536296855691db25ac4764939929a24e2866c7590f3922962d884ce909b213445250cb8b6643261e4881a9193256446450c78cb606da480c96b1201431628c84d0a18721ac48c488b92be222a860d057123124264908908a17f211c48248ab9212248445548799196245443c50bd877e425285dc8a112a621b285cc8c912b224ca85bc773076a203285ac667030e3cc2859c6950dbd25a64b4872ea16322844a98960a15f194438650ad83e609d2855c5f50fb91a462a485968d1f1a3c2fa8690a15317fc301870ca14f17d42fb870ca14b41244b250a3811e1a8c84a50a18ca21f724b4c96912d624fa4a1c72f109321244a15075876e41d284fd05312b542762e786ef1041422e1d9908aa1370d3c84cc3a304f9425e0c08183074942560f98238a09f1bbc82750938936165a848c3cd0db62072847c6670e61423600280c6a11716b43b9880ca0d30f4c8345089a0d60fc2442c8bb10d7257c4354857a0d60fba425c84b10ad20ee41d888503e1314e1d783ab18a5421e17190859176227e4af889ea107104c20a8596a1030af4171507f8a56150283ec52b0ac941ee1739070a0f31044329806108a141de3578212a0eb16b4357880ea0e70b1c838c1f3078a0e92837c5ad02a941b61b5877307de202c835d0571175213e42789010ac941a615e831e90fb16b440648758c5a10da38ac8750e27255c43e40cd8e2617f438a40cb81960034066506792ea0fbc461c84d1185226e426889aa0cb173c4134925907624942f9505fa0be209a831c94512e14186128905f92e2225e4a28896a0bb094449f889392d6224a82dc52d0aa54166397880f1282415e4af895ca0ab0144063505392d625a2828c3c50469413e1eb85cf104e41361f9904b92d225ac45c5049909621c2823c86b12be214a1fbc4fd0b8e17821fac3f7071a0fd22f2c4990999178e2f2857f0bc541161ae83d307e9) (ReplayFast.packedGroup 6 0x41a279bcf371ded457e8af914ea5531df430452a7880205c2952c2210d324a32951c3df08054a862ef929f913a246294ec2c706014a6e32c81b4a53307ec30452978c4e201294ac7930f2210e2949c54d08714a462fe86dca51f1a74946c08303fd44fe328913ea5171e4c2a75289a14e45a2943c6490c3e1cd434452858c3e1a22941c16b2222059a940c38920e60e2a93fc61f23f949f61168748a4f71cf48b452798c42192c3f98688a4ef16c42f551b980a646e293ac3e7074949ce2ec816ca4e342a43f2526f8b662052936c5d902e149ae0299194a4d3194c86b51b9a37201ca933c5af0aa149962d884cca4c7044407d514f804a453a930c619083d24d65a4812b163d21464288934a4bf09040d2525d87320d3a92dc03124b3188c21a52538c961fdc3464f478062015c03a4f378abe3d1a796c64b0fe6482a794cf291e6e3c940e38f2ca49715442ca84ce8cef015483b4675853a413a2f6c6770bda19d243ac54d10e948be02b844e92bf015c4af51d18936023284dc3e52135472e02991632373001c09a515fa172457a8d1c63b0881457e30786708cdf1fa4337487f90fe47428a7c4a722bd45264028759100544160258647048243b48bd4f418c5210d2735d1051cd613847a0513fa1521f6a882c4dd09b639ba876c8d511020692794d0ed1e62070c79450ed83960774791507784be41a632a81b492d7196c229495f8c9a114a409c627102515ee328857a92af1944917495387ce453a4a2c033249524f632091ca925f0ee48d1492d80b24412495c05921d924a61dc90769243103c929491f80a201ca48ac40f2371244e89f913c922317348a4418d82ea06320c5c175031523161a99068835305dc0d444438812110a0d2c177034921ce462887290cf23144334859918a216247ec921123d23a649088fc916f24844744865924221920f8c8b703e1210645b884090a322dc428483d922a20f2469c91511a5239e4a288e691bb251446e4883928a220a42ac94510a9236e4a988da9143254c450489d92be227241cc95f1071238e4af88e2915f25ac45748a792d6229a162c93d058900064ab80008be724bc2f9490d925a17ca485c92b0be522ce49485f28b13244c2c448b192221622457c90b0b1122764868588872f22cc1cb488791620e5a41cc8af072d0b1644e82c483e3221c0f840019072000241ec83d000121064208000a4af194c22652078096481a92ac05323e9474602791d0a35f10448d7519d82fa46728bdc04f22f544c620991309297103c4a55121881e448288ec05f2239445e02d911683ff06040ff41b582fe06d20d9c17f0365127e209849e833b05f40ce419b82fa066a0cbc17d032d06660be8198836305fc0d84433881e10ca21cc40f0871114e208845285a3060c1684537882a14da0cac17d032921f61dd887c886b103c21a4431881e10c21a1c05f0685486632b9218a39f017c8e751eb830247aa8a8c3e722a1434603190d0a12316f48485253898a10d2928c3a307420d1a927c52d0ae5439e3ac87e4834f18f40bb90e7034d08f602a817f04ba06d211bc237073a08f2926c05721e1492e0ad92498236491e00a80aea48b015c921c65321e1490634a86dca47f0154039523d871648ee15b9071057145ce0298072a0e70adc15c887187ca41ca136c871072e248445941b780aa05fc8b9865504d209b40db523980aa476a440c8b7110148de24d84d2836f06dc91ac325074948ce0398005019148c632886950c1148be207875923721c243f250e7a2e219ca1a1c17f0686439a846d08d00e546f68de8670a45b05fc19986590365476e0bf91daa457246447cc95f11f1478e3fa91e2a45322141f652278cb20ccc8d8454b845a0ae22a3c54b0a8d48960bb82490349107e203841ea44705dc0d351eb8d3247aa910c3c90749472e0bb92070492472a90fc15b0235243e2d785ea920b15842c4890512a6243a90ec05d21ad47368e688f8a3c71d6431691e2a3b719648ed521b8d2e165a869c221074915b603190d28acf15b42b35219882201842b88452a25b17248965217a3fe1a2a90ac14f12b30fac0b5493792b224da909c6190a761dea456c96b115a0e5a908c4010571477632691dca41f09641d2520d815a0472905c7590fb5482630f86950e6a1b82903c64109ca1102902c6030e211146208864d08f61142863c17f218d15663e5834a8aab15542c68558a4071f2c2bc4437881e10da900c02d00e547fe2fb8710a3fb192c34451fb8b2a164c2b951f9874609ca8fbc6890c1207ec3808278a3eb00ac03951f3873a09ca8f8c335026d0bce17d838a85d30bcc17483a48d731a4c35c51ef82b605aa43fc87f11a5477631191dc8acf159c2cb51ed82b600cc05851eb84ae086c04381fea3d31eec304433f86720cfc1d251e788e61a2a8adc327065a0e92493c959124e17ca409c6dd0dc2204c8ad48cb82fe06da41fc83f1195479632684730c461a328f1c54d05f61e8a8f0c015016d477e34a86e0a3bb11cc34351db866606da010c4070042107a8ecc6950e21475e39a86490e21475639a90eaa3a707ec1d2412382ca048a8e8c1770c8e069a8e7c64f223947364af89190bb9472e469887f034908a611482190749472646488d0a38f1f7c3f08651227921fe48a887ea38b164c26651c3845a132c05951c18ca2)) (q (ReplayFast.packedGroup 6 0x51c60c78232a8df1e2c40c546d86fe05aa8b3c5fd0dc931468b3841c95032a0404d8c50a8d71cec2905469866246d2a33c1bb1e8545562dc83c922a94bf632d806325f9519608b8382a8c70be40cb5461813e055aa2fc6bf0d961822a2ec6290c4e153aa2dc3cf0b82509440d877d2899516645488bca8af1a6c2cb54558b424d62a29c52d0aa1508617f9420a8a3103c20984cca89f16749e6544d8d921af4304544b8f0a1e5c30454498b924cf489485dea88f0a5ca22c06b01d550fe0f580c1287d510e2ff85f50f45510624784870c9a435aa1fc28507ba1bec82f543d8d9e1352a1dc5a128514cf61ed933ca8731684a1490c30bbd50de27f85c7286b1684a1490c30bc150ce2f180e728632164491406f852e01bc075542f888a1212a16c62d10ea10dca15c0a902cd08562ca85930aed084610a838f042150a61db809902ad3fc67f88dd508ba40027fec46708ca379a6e4cff51b9211ac7fe54278b761e2ca1253f986f24fe2a12c3cf1031508e2d4932527b54f662e093d8a8370eac141941aa84318bc0ce541f87d250763e1827b8baa20ca13bc27b074209da8a3c59d21aa451aa0dc1eb0425506629588aea6eb1c1ca095345904a4d149ba541789ee4f1a9bac36b26e950562e9941387d220d29f2c6fb04a125863b983b90d5e202c4b089631142223c9f2541187de503e8258824a81b023c259540b8b66206a830c6fb20c220a2a04c6e9033e0f8413a54078cb206caa02c59f216d500e0f58285125d03ee29a80faa8030f0c40d53ff8b1a15da9fec05b03614efe9df8960a7f7199c14c8fa6a7f3199c3f853f78baa44e29fac62b0331226e128889b09d94dce07e9372a60b189c98286e0a7e716a440750b5853242d29f8c1ab070d4fbe3b0930ea7db1fb49a28824a7d722b4444820ea7d33ccc7d493e78c56065a858c7c510650b863b990b721620b829f2c299030e083c1ca82e0a7c71bc441153e18b36176a9efc19727bb18bc315881ca67b172499e53db8d6a16a440853d9879e206a9ebc5a9228d4f5646188ea911b0eac9e588bb07de0e4c1c8821305c6228444653cb9116227c9e553d38ef24e429e8c70723514f3e1c882e2a79b124c25953cb84260e5417153c98f1a20628efc62723bd4f1e1eb86ef278b173c4b453c38dd2209a9e0c5850a814efe47d8540a77b06ac8cb53bb907a24329dcc6cd0d8218229dbc3d7270317349c053b587ae20929d9c6fb1d854ec6356880ea707173c9c1534992ce4d229d7c65f0e954eb60608ec2a7570ed43bc880c921324242b2536392d21cbc2c3936312814e262d983cd0ba60f9c40d8833106a1b149c4538f879a4e3a9d4c43b0ae54e9e1b382a307dd4e963338fd0a7471bc441353a1858e0c129cfc59309a54e76314843690af215c406539b824e0d2a998c5a50fda4cc44065399a0d6203a9cbc3cd272b16cc40c5393a65a12b29c8c3b526ae20329c7c5b326cd4e363168434a71719540d953898ca204929c3c1bf1ea94e1643988fe92ab230c4aa53838dde209a9c0c7ad10494dfe119937d8c56066a9bdc667054a1cca9bcc6a3101d4dde2968574a6eb1dd43f653738ece0c129b8c1a106394dbe24984eca6db016c00d536b8de225a298ec221074a0b442fc931ca6d3142c89d53678da2206a9b2c06121c525a64b48826a6c7238c25952718ca249c29b0c6510fb54d7e32b844ca6bb1bec413535b8f5e1ee469f5359820605529abd0b105c54d5641388f109d94d4e1849351874608d29a7c52d0a9d4d362d2877110194d2e2e7933ea6931dc443e5205a38e194490253478fda4d16423896ea6870f8413c53418f72209299fc3db267b1ebc412533b857a22b299cd32f095d4cde85393358c921a2a999c64f0365226e44d88f2a663211c4b0532f91ce21ba484c90912e5493632b924ca65b22dc4b2532b8c5e065a994c961108e1fc2993c49f0b2d4c964b188e709654c8e435885ea643154c2a7931f80763d0298ec6030db94c6e01c8194a633049c3d48348a62f18940cb531580c2113a989c625262300bc0cc495f88f6257a8f3c62323cd48863d1879d058e4882987c0f305a14c3697683a4a617016409a488784a2225c44353098ba620ca983c05d2485498629d9260a557016c95553058c061e8a981c5ff24094c0601a8198a5cf18c497352e380724b8a97fc75d05a1048e0198122a5fb18c401e92c0a5f706d443888caa5f300e431782ff03354bde4818560a5eb00dc21952f38c6200f421c52f1810a44c2977c1ff07494bb634e81fea5d7180c2fb87a2a5d30be40cd52e7807a10da490c471124142e631b872109b642e243ac03b10e9248601b8920916312cc47388b0a5cb056c8cd52e38c4a4b8617b819aa5bf018487c52dd8c3a107296ac64d25a94b6e24c86a0a5b3193434552d7858e0d2296ac477235d4b0e02f92c2a5a7196c0da51bd842e0e9285cd1bd088119c620e90b90ce14b46317819aa5674acc49952cf858e0f941a452cd8b1615da965c02f00f14b261e29094a58f18940cc50eda1da110a962c02f046d4b0e32786252583232c0da819b10e2066295fc63103354af61d08238a5771d1c34552b98c62066295bc2250331114602b8450a56b00bc0ca52b390ee062a958c05708f601da957c02f00e54ab600a812089af11e403a44d189a2163c26b52ab84de) (q (ReplayFast.packedGroup 6 0x4e7aaeec39f0601576e0fb83a4abb30f140c887910605575ea1f8b66862f0c5c12655d5ab0203a2494cb8712522b82ae9c6af03d6083aac5c0ad2b15574645d83f2ab9f068473955cd8e6e08d2ad5c7672b55092e453889303420d6c1254247872a091c18e55cb8b5a0eecae28154ab933dcc78d83111f9d4cc63b89330a65b4f5c99695a8a857044ca1555c79d064ff47a755c5a14a21f2ae1c88f10dd570628c86d30e91092e9b88395049556fe00187e291e70f1410e88f2ab7b017c0da55bb8f3a0c12adcc10d0226006aadbc58b02cd56d604d88e72a6556ce3b387ecab6322141f955af88421342ad6c76723170f1c8c555ab8d46202aaabc4112aad56a62d486b52a69569e15a8e90ab4b1bcc5b351ff8bea47faad1c19f221556860958148a41b00cc90655198db25462acfc4232aa156761d1839d2531566e1d1839d060549861658764907f20fc930559986060c1401c819890cb219446055438d5e315a497d5431a4a24bc6325597aaa2561421c55958592006aac9c7910ff941c61e29071212e0b2c30455918b6e1084a8f854eab1f068473854e780aa539aa44c3b90b5a5224a14558d8ee21fb2ac5c5bf02cd5626a518308ab0f1c1c3a855398faa54e2ac2d551000600c486b848cab070a8414d8ba8ab03212c460557f84ea55b413c557d8932126c0ff557b83f209f2abcc3e90faa1f3c94c5577806e123a94cd09725320e92abac035258d55ce0359536aae3032caad8e90aadf0174245556d80b6232aab5c88507e955a603580e8aacf0a6c49755658ece202aab1c6850ea1558616583a4aabf17e42fa87e0aabb0e9484b81f70c1155061e29540aab72bec0608b66aab345cc1a7555780e61222aaac0370871554e2638522aaa3123c242805721ad553e02a81b0aa9b034c710554b83e60f1483d823282e702b40b955499a4a02b45565547872a0932aa2c4210999550e153829b18c9550611a953f85ce0e92a9ec11702cd54ee3858608a20f0a3c88355398f9e1822a9bc0c109f203a2a9ac09d2a6713e49e655318a5e153aa83c6b52a0d54be0fb92daaa5b230c1f8552b90fa03f43b38554aa5321aca6655278a021cbaa92c3cb015a08e2a91c70925b524be1d793d7125e259c1c988c307e554860fb86a0a56f00d495b551f8b2a1332a8ec3c5022e02b40b353f38d5a4fcaa8dc2a12a2550a62d69428aa33108c319551788421552a8ad0750b5a4294a14551386e60fd2a88c6092a1206b41a3476b8ed6249aa87c6af1f51543611b823b03e60adaa85c185042154263df87c90c11541e04e8212912322dc44848f382b60c0242cc85911e5540e1e29502aa0b13e4a805503855606440f98234aa030274a2354fd8e021c1430454ef8b7653f285cc45f217151e63c99478a9d318b4a7753a387ba4e8aa48c5bb29d101160229490a89f13d4a27543f8b9e50faa1ec5bd287925861b78960a6b30ecc9ac51c3806e470a92fc04924bd0b160bd82c483e305e40f8483b82f220eaa30c3b728c14d061ed9340a6db0f249b654d78776535a96ec02925b9518e3179462a75716949d551e78c9a479a930c02724c14f6e1dc93daa0db0ebc83654cb85de532a949c62d25254ae601e92b8a8170f0ca0554258b82509292dc48124b525ae031896aa33b00f48ce523187c644e49188832a8c316aca3054ff8b5648a4a3054fda94618ac0cd94fb822a059aa3cc2c7022e51e29b9c3bb0b5a21ac82b815526e621f2a7cc5a5020a0eec0aa53418b9a4d02a7bc7bf0f92517aa7ac5cd07ae1eb4a0794e2a357174c8d554f38b62146c2f554f187560a6c1f654ef886250b62df942ca9db169ca1454cd8b565332a75c5c90bbd53a608b87930aa5539e0288276a9cb17142d085dea9c70ddc1fa4317a0a6208c18b88aca9c30f6c58f54df8bbe537689488248b13124c2d18588a9b716042bf83d70f5a2424412536d8f1a205a040c27504f202049b65351878a4d4418154d9875e4d32a6bc5ad02ad53563798ec2a9a700ec2a3939ca9a3149426754cf8db644daa66c09b02ad47a61f48707106147863e091e8899312f426485968647189c8ba432186460e44190416587d2032a091c03302ca478409154cb81e64bfa949c03b25255326a6494cb03be073473854cb9d1a071473d54c99ac635940e38d6ca98f358c0dd8d60a98b399c73881bf1ac9530e0958b2ca9831a54a5fc6530e1942e602790b8a97b000c87854bb8842123aa58c61d005252c249ec04f127952e6014861d031152de02e9180a96b016c8c0517d802645f2a59c64f0d1552c620e8879031152be083818aa95b435440754a3806a528aa55c05f026952a601c93f4a94f00f49fa52138e72529a41fc83f2425529e32a825f23b152963a1864f2909528e3158231033152863fb91fca93f00bc9fa549d8e86187c370549b8e86187c96c54998ca21c429fac22727e951a6a349172a92f00b408e52e98c5e4ba2a4ac6252575524e38a8188a9231174220426584ca032a8afc6430e4211940e0915ea91f16b41dd880ea5a7018c969548d8b5a203aa45c88f117d52264398967101d521e4568916a90b187c34554838f8615caa40caf901822d92a3fc69523ad51f63be8764a8f71df440c50dda1ba1b7aa3cc37d0609508601c9420a8ef180c372547580761e828bac69522e951ce20784110915) (ReplayFast.packedGroup 6 0x4d8e285829307ba1bc49b156b9a08e03aa991d323029958fe2d396c0a70f47d4015963e9e473c8c79893871b5d3c8eb5c81cd03b23c8ab62d17323ea01541a753558b9e4d52b61c5a7075a5b060828154ad7f06bc13e5689ad123f72b5ec05100aa09cab59c8cb04e51c3e3878170a7fb1ebc3f653e387b24f8a387d6b327fa1c3c0b690d3878a1704a1290d327b15aee3338fa6a1a70bec17590d302cd5a666d98f57037e3cca173c3c505ce5a62b5ccd8d03823662b5bd3d902d95ad6082907ead670fe49fe56b188724bcc01b8232a7fb0f149fe96af87c20aa420156558c021814386418f878a063cb2a56ad86ca2f82b48c3c5299e5a429fed3fd15895aae900802d001e047266dc36119b54ff69fe82af0e1e0f14a6783fb02da5a462e0942527b21b14116881305de059a9fec3c508060f7c387816d27b21b445948afb20e206841b093fd1e9d59963278688a7fb1c3c0cf81b327164ff4aa7864f2d2241c4b3256918da21d2ab3bc64b2cee1f72b36c09b02a541c614582a519211c3e387907107c205c2b29c5a51011590e1dd94ccac5f076c0ef81c51eb5571e1dd906ea0f739cc18a8e50a0e305c438783f90e1e0f7c83d819f20e206cc9fe954f0c9e0f7c5628afb2ab60a2cae355498a661ef43c09260a0f71c3c1ef966ca0e30fec387c70f02e1250e35189428e1f1c3c0f982a920f65a440b6814f2c5e41c432a81af096a4604aa5507186f60e0415481f3078a232cabf801300aa590c291947120e2064411a8233250e55245628f432ca607447cc5653aca65a8e6f381d31b2d51c634a9540a0f71c3c154969120f61c3a6e5c45b1b9541ee0f9827328e2014483d547183e651c483dcac500d641ecb51569f80d636946d981c71bcd51c61e29470ad270b1c1a256918e1e0aa4b48470f8e1e5a4cb4f81712d2f0decaa78afb2d2e2b12b54c06d02955a7eb4f8170ad4f36cc0288e90ad4b01ac14581a12d3a0144aad8e70ad4736946cb81bb1b65599e0479666ad4336cc76c813d1e095a7eb49837b16521c3c5628afb051606847a955e1877616b4af0569d851606846cc569b92ce2042b4cc21f07495a5e1459630ad2b414c9a0569382e21c3cb48c3c508055a3e6b28df301ba3a22b32d55b2b8d598e6b28d4f01a636aab0fc29305163092ae3cd652b8e0784746561b80a604ca66dc37919b554761d18232a54f0dec0b8470fa54e1c3a649c5bb2a391c3e0b882af0e1e05fc64982c7158a586c1a48659036a004c02a82c7078a598cb0f868903221884181561f858e0f14aed961eacc70b1c1e295db2c3e0e945c38b89042e199c6f38fdd03aa3d2ab0fc2c72cc5586e3878c93058e0f1402f81b50c0205b4b3083a5042e586c8bf515790aa218a649c70f0366553c9fe864f158a556c479cd731d7e078474f470facda0b1c1a28ac52d1e587c387966519251c3e1e2966d058e05c4562968f055e05b4aed83452c3e0d1c38787cf074a23cc10b959b2a7a1e74310967b22ae581eb038e2c8e1f1c3c5c3566580d65992387cb89171a1bc4387568f858e0d1c1a287bf0f961f2416395d9078a576c8be8135212e0064a84568d9d3e48cc6df568b8d1245a43258830ad13192c3ee5349877641bc4399348a9171ba4a4556878cca1cc2b42cb7d06c204ac77d566d958a2ca457d967f2cd95a0e29b8596ad03535c82380e2acff0684594567d9fba59eeb3481cb0392379ab3cc3dd270159de2fc86889097212c44c56758df634cab39c2ed074959c60668ec2acdf0684b36c3611ec159ae4b2904929f1587e1e280532c3e01cab34cf611b4a07547955667a092535ab32c3791b7d587e0c7961eacc75764a845661878a063c0898300a4670144919565f83420d846cd565d9fae3c7c0a08de2acb70b1c3e28346acb31ba441a565780a604e2b2ac02b0465594e1e28db300aa51c6a388072aca3032c73951579d3e0e9402c9156ac9f0f84201564da716501c418564b91f2217ab24c0552535591e13c82730caa591602a88caa8e347d4a385643aa061c0438290708e1f199c1bc8fdd1fc61924387560586c258146df560f9c3e583c6d656419f3e3e6c38d8f9cac7f0034058563d88ae19cab1dc3eb02e12176453885cac7301acb1bc1a11b66553c7ab563580d63042b19c5cd274558c60358db2ac5f0f14ac580ad05ee08cab16d1b522e5540e3669502ac57049c83e5319a632052aa9ec5bb2a7958a62d484a9101d589ea0390d10362017c2bc4bfd80d601b45fe56258182588e27d80e8ac430f4c1ae83f0864304ac3dc8320ac1b03f4b06561f805a0c02b0ec37306ba2f82b0dc2c901e20c02b0cc3a30611585e1d7880cac2b1f5c41b56138f1a5092479c8f307495846368936cac1f033c748560d811e05429f1c7af27c5091e1238822ac17173c41256098ca21f92b03c0cf1b7d5816aa78f60ac071ac46945601811e02740b385bf1a5157fe3698236ab4b2becad28b86abfb20c42ea87e0aa93346caa495fb89f234caafcc5a31176238ca9955f781963a42a45c7a9106d506ea45941aab6356c4a6655f5a1060492af9c3a1047557c63679136abdf1b4c11a55ed875a53329aec5cf26b957aea968974abd3111c2bc55e78b1a165426a55d190d60a6cae855e583065652af1c2ab03e60fa438391e92afe196485655e1901e4294a6b55df8b16)))) (q (q (ReplayFast.packedGroup 6 0x14049968dbf1fc23f3c5ac807b293e50ac2418f3d247e3f740e08f6091e7187cb45418183024a9c4798170aa1f1b8ca878d249f570f4c82287af0b9e503a7c7c3d70b9e0fc4825933e9d1f3e3c74784e51f5523ce0c088f307f25a9cb8dc06b15895a9eb8d83810e1e2e24b538db300f65b8e5c38ae116ce2b149fd850109063e62b53d71b02be47a43838db32472415613a827703f241528fbc12b16f924b607e816691e72e2c562806b0e1e06041c08ae1158a5c6c5c488f3170e1abc9fd96971f5123ce0c083fd070205b4b8d8b89125a3ebc3b888f31b6601ec387813b23ea1464b5380571f323e4426e8b66925b057c0c083fd070205b41fc971b0e1e2b841dc89c5158a0be417d96e31e6638846d9909723ea014402a82771eae1c140e08b29125a3e9c3cd878723ed5c6e3879719958a0a5c57057178a5a5c5621090da9a2b13ec68a5713852e2fc20c9c11303260c1ab88d41310621754b87c6590fc15c36af588268303598c0b8417f830205fc13a570b84ea07e406357098baa20dab56ccdb2d595c161e3953d022e356a496cb8d125a2e22a5ac279296a09d2b72c301112a0662b71c08f013a059c2df8b58adb301448c056d58f7220a2b67c2c70f221e04a8853c58dde14049e256a58a5a46862db84210a9d09468d08250ad2f187c344968f8bfa1b7ab42c3e1077a100ab31c3bd2c9e057ab28d1812ba55896b128ba9053e3092b12c297054a3192ae9c27904e6440632a88ca98af0f249e44aa18b6e4402542caa1150a026c62b52ed810e4bb2ae7d1f50056003405755ad80d62f8270ed6632d1e033c06b8e1c9543026455042c3858622b2a15c5bf078e50aa709d20123ea059a0afc70f02be05b40b896cf08020dec1e38ac515c22becb4b8b2900d60684b52969d240247d40b38e130b7e02745ac55a58eb242ac3ce55a38a6a165aab2c315028d42ce1d583f2a1631e648c54ec190c2052270cd34d101656b45b94a3380da5892518ca311466006a6b3c7932315212e3c985bb1095356e44a9301060124b63d7836526622dca494c3e721612256180862f06090c5e3b38804849b0f7406086fb0b9e13e4249889a82bf05c40b6815f284a1e34065955b17122b141bc8e9682bf057c0b683c70e1e09341f182b30805094618183a5030a07a4107424d97161c3c0b683c702be2b8412883b915f60a140f58b87171a1abc3788895049a22244ad89291ab6203a126d6d920a6224c18b8823049a2ca43d495a2912b1bc40f583b9073e0f7c1818b29030a0c5c44495d29097045c82d4251971605b41e3815f10960f8c201827f17fa1d9c38783b915f607ac5c395a50d5e556c6b3889504a2093c1ec819f16524544b49892d1d823b0c31390b29acf0f1c4459057125220446adc08f0b4a23cea9e8b729097057c3878ae115f62e2c5c38b8d050a07acb6c83b90d5e1bc4ab2895b12c6224c447884904a25b94494415f82da0f1c387884b17fa359c1f180cb2ab62e2c56288f320c2057a479cac515f60b1cb268b2903420d84b28415f80d60f1c18183052b32057c01c815b0c4a356a0afc3c706060c14acc83a52572056c0af85f70c4a07fc006808b240213544798c089acf212c70c816d078e2bec3878ac520c201ac1638d66a0c30c0c31595989c332ff4425870f2d9e2bec5c58b8d2db23862724c5cf20c138660b683c715f607ac3878ac500d6573c1638303060a566401c92b902b6057c3128d5b16b2134426a955b16ce13c424886fb0b9e226a6adc09d0d6a39247148d5b039648fc70c55cf958a01ac57d8d67965206841b080cb2ab6359aabec3b926994f6e04e86b50421212e0b683c70ece2bec42586272afa0f8cb70909704fe1ce4065955b10621d645fe81eb1716271456293db16b21afca2f96d52a72196466d95cf1651575e0358c28aafb212c3518afb17fa0a140f58b8b171a0ee4ab2895b11264f945b3542d82ce45f48ca484b8e1e05b41e3884b011e54f4aeb83e317fa02745ac85bf02ce0bbc1d2957d09a6135428c942cacff55f41d255d795f62ff4aeb8b8c9a9f1a144014bfd8e1e2b82425c84b17fa2bec5c48ac500d60de46df8e2d07f64954015923f2d2659fc7b0484b97fa09fc57d884b0f0205b457d83c707c6507484b89c5158a5b5437f91a92c9a04dc59481a12d09212e3878ae103d62e34562806b2ab62d9c071884b27c92ff60b68afb078e100c1cf83df17fa1c3c570828517122ca41b28f8697fb1d9c0b6870f0f225c145709709229a0f1c03d8bfd1a9e056c05496e2ae1307ac5ac93db17155c1e0358ba8ae0b1c3cb675703ab86084a18bc3dd11260c5a6b3cd672a9e39cab80c3d707e55bfe02c8132adfb020c05756fb86f25be6035814c848f0f6482988a7048e22b2b7bc1eb04195bd69c18c5aade701ac0a256f18f8a0d22b77c68510095bb683583f2a7cb0f7406093e4add716dc26656e98d3a0e929a4c10526915b9e1bc814aadcb034c39753db87724f6c8d09506adc706641804cdd87b20f7466e55c5ab8a50a2b70c3e308055b7eae1820cadbb075c7aa569b90e65a6ab6dc0992d015b661ee8b8cadaf366c6c581d71b415b563c8860923c21c0c41856d38b161542b68c0dd1acd5b3eb67828505162ea2b67cbb9052e30dab66c58511f21502b65c6d127b15b2627c96c78182039ab60c88507e1) (q (ReplayFast.packedGroup 6 0x24b4171578ba0ae4fcabc4cfe121ba3f9216ac88b10720b5410757878f961ffab91d5431a52319c3588d42aa875c8c3569542ae475c8c63254cf879a533aab5c3692ad64d62a3dc3cd28f55e161e683a4918b0d4c462577d8b6e1354bbe84d2af0708cc34a862b0db932461d98c912e4d5e063e191baaeff515ca4c577d88421492bbdc77520fd5de62fb879e8aaf16dc2cb84bf0aad34ee3ba8d3aaeef1a8c11b533b87b24ceabbac3a5030a0aecb0fc3b30206587c9ac571987765c62bb9c03302351d8e3b1853505a15dc61678346ae1b0f9485656d587ae5c3218fc3db2daa1ee4095831eaedf5da46d98e2101ba3e62873c80321ce2012bb4d7692edb037c0708d5eaed73acc7cc80d51bb55da671e80db1bb55d9e153904eaecb376c7748f1b827a3c6abb1c60700320b42bb0c015000e02c2bafc01501614e463bc85a5020e4e42baec3a92e9d5b562e696d4848f0af4123574d8f5a1fb2ad8c3ad2b6141be837887d01fa5d32badc3b527e554b6b9390a527550b6e1dd82da92eb0da4b60935885b725b44ba82db2a595d663e58802aceb0dfc201546f8b7251ba85dc49309f213b2648c10b21753206b3a8c910dde3202b3ac6f12ce904260958108aeaf0b341a442478f5e091aba7c3d706d60fc2abdc8b920a64e02a1ec50109cd330620784132af650f265ac5bd2e9d328e6518cb519815d563ac87dcaea716aca99575187862062ba7c6d52c2b1e2440a52a987ce585266ec5bd226e206436186d5255132563c588148193000c0644c6f99ba31bc1ed8c94ae9b1d9c82d4ec19d8221b2924c03324910b6e1dd82daa5db09ac9765459a8b25ca2136c3b904da50a2ba5c06d028d04261ed87b9063e4d02080c1010212210286ec62721b95d2611997358c565cd2ba3c33704e556d6ada8962ae8b07cc84a9743846a5d0601a973f8c4a066ab9ec2cf2e771dfc8c1573984aa4942b9bce21234e3ccab9ac02f03355cce351875284a70a5cb6d424f84a60e4c12757318c421a242ff879eae5f189411b572d82060542ad7c5192b5d5caeb8a859522a5516643989672115330e1b6837919852316a2c88c48f1f1e3c3bf8180ae5316b49ac5459a8b20fb2b93c3b30b4e042c0aa56e3877616b443590572dc55c96016811aae33590c85293f2adeb17d43cf56e3a9ae428c4074be197960d5c5f056ad87b64e0a65ad04f196938b671691a71e795a6e07b82d0ad134ad46df566383b23f72b27c03d257d587e43688a105bd0b6e435905720de0b6c43e561da40200b4007811aab5b0ab4b274c9d86c20db464e50bba1760b8a824c96520924d62aabc007001e01caa9dc78f0c1150b62d683bb2d36535a918c239046a00d49685071ac3e41c45dc520f8b26133a858c03500660c02747d6f518c9336e7128db7019e3a52387c3d727050606384953a8227044c0b8415f9116084a089c1810792057c1f08e8f022610041c0816d284a0bac8e983a503020f242e0942505f6059c9ec87970e1e1b84263815f05f2589466d8db31f32035c7488ac504ce5a6266dc70f2c4a01ecb718b888227057c1f0818107921c3c089840319b60b1c8a8920f23a643dc0b688192d260d1c7f387850f2e1f54a164cdb82be0f840c083c90226425c747870f02da1704b0993d9284a336c3c287972d1648c4370942b21620e8c1778167098e132cad6961d2aae1c2cb88827caaaf1e5c3c2944b22fa555ab0ed18100ba014424450b18302057c1f083c92c26100c66d83a504b244e42ea8a85826e2ca48fb8f0a8993000c08e4113950a0b1c0c0870f02be3a3c0b690b10b820f841e483a51fce059c089810d2cc643dc12b93d92d2645cc4e283c907c20b1c8e996350f2e1b841a396930f0a0e940fc90970036512c09880610c9614dc2eb84c909165872b1ac3c920c22072b0ed4010b2e1b8425c8d0b2bfb3aac71980cf1ba557ee1ed93c49fcf056c6ad4a859d1e06041e4870f1fce2064a1285bd150a02d42918e3d1a37346cafd8d24ab7f003400180b2ab5b342c7e24fe783023a3c3c6878517122ca466d8b87171a1ebc5628fe70cce5a22918c3e10c0a17f438495fd2461483e1f0858b241e44e2abdc017001602ba86dc3c90f3216e440e4e8f82be0f840c083c90e1e0ab4af884031d1e1c1c8f4816d22721704a1285d505f60bac9138167074a09dc0fc95bf018d3a3e0af83e103020f24156840307020dec0c083c9212e57c40af870f02da17049ec94250d921af43c282fb05d6059c1d281f90166002c001944b29fa5c645c6870f03020f24af885c1284a0bec0b3813b02be46045c48277218e19646d995ad2c6a1ebc7474d33885e046486d4d158b6e13542ca85569a17345469985111a1534562808d14a54f115c96e4e19a36a458a66dd6ad19b6309a665d61d19960d845f84bfd9c5a573c6df418183022e2a4e0c6010ca255ec00d4251839636920c0c17102be4a9c0c0837b055a05b4128870f058e5c145fe83b9158a2e1c3578b8916e6386433383790ee24ca2128c15f254e0b1c1f283bd02da474c387837b03025c14156827f17fa0ee45c386af138a27045b996cf0b4a094440757238d6a3492953d2a702e15c8607584e101c55c7e222848cae3b07e405191d0ad4f02cc0b3492d811e24b2953cb8b2e360604594815f055a10045fe816d170e1abc5628b6706c2) (ReplayFast.packedGroup 6 0x3de101915107c605b41e0840301ee0aa46618b8705ae446c8d6973910661c24385825f074a16441a59771059a04d4001917d032a1f549438627284a39623eacc2702da4f645c48c5f1c96188c310854f16262b8462281871e750b5e101816d07820f8c66180f7212e1f5416b8709105634ec101816d07820f8c20182a9162631bc57042d784061f540b683c107c6330c6138b87080603dc15491390b1634a47568cfb05ad3ab610183e3198605b41e0840301ee0aa48a88b870faa44e469488f30b160ce484b827d074607ec8cb9077026a004c7565077840605b41f183c1212e0064756c1251cb3392c5c44cfb84060f8c479816d07822e1c84b8e5900262e2467d8e4a9cb305b41e0820307c644cc4798b87212e031c8c08005002e059c0908b891c965094361914a9c97309c9d28c5e9a5305b49ec8c5f171225865898ae112c22e2a62fcbcb18be2ea2685d1330b26162c0639181000a392c0b34339867243da661c16d0782080c1f1840301ee0aa48a887c523525ce4384870b04be0e941a59771059a04d48be8cff19862c4c1b68ac499ff187c31387fc9987080c49485930f8a46b40b693d919861a0c69485251a165c8c7e44cc38f8a200a07bc0cb2ab603dc6138e9e81ef05b41e0820322a20f8c20182b3170e556c06587c5125246a42c98cc319fe0d2c1a380f7026a000c02991d702da4f6472c8d1b0a4635a473b8ead0392575c3568c089cb302b4ac58e4baefa048267fc2b320ee484c32a800300be1c442fb869d033608ec056815b1a36148c725813f1cb1330e10189290b261f148d691a902da0f041f184030566032c8a88cff015a562c661834b068e465407b800302425df48ebc69523ae200a661d0772426003cbbe910909a93276b8d968c97c332745f04c2799862f2c1b88c26a7d30f8c8998ca3074a07cc57051f7a3ee2ca269dc5c12be93316317879e988b311469d8cc4988b1dcc622532b87d20f3ca1287890efa425c1d2976303014c5e00a80072d4d4c361e585c12f564f62846c015059a4c327cbc5bb0aa1319e3718c670a46346c7cb4cbb867632ea7d4d6071d3d23161e988c49db3014484640c9800a032274cce99212a18ac0cd8ec3800a000c0634e99806a4604747c19b001e17e41684e738c4a5a2a6a1c5d5106934e67398e6903823a62694c6830c4614942664d27a2660b42692c6d70f12205a67fd55b0a46346c74a4cfd87c60f0cb4586210c3e205a67dc6c3024932ee07b8ca38ec20b42640c5cf01825e6a133c267069d0d8e0d083632a8e4dc2632c6270f49316e833934082bf057c4a0420384062e32612c3cb2b152ab6b5e807285af148c16b4203840605c2497c5bb0796029ca7d492d81365ae4a6642d79a363f3a101cb8704060b5c1548ac5054a3e92405c05f21c90b5e0668c812ab6032c76142d582ce4be4119420583823752101c1132c4a24b41f5820318820eac6514203925a0fac15c83d72c4a044c1d483f31172414c1018205209e05b41e797b31e6630440c38e8e840b589463282051e665cdc9958099284a2ab2101c3a92c4a0f5c1f988bb20ae22e482983eb0572044c101816c840b30940c38c64840724bc74782031852061c79993e92e6e4cac98d82051f5e3b6416b88388407415c35793e910160b7416a8ed90406056c710492f87d60ae4b128113184a31946a18187125e4eac7998d3917e34cac9f391a7233a4c6c68a492d925a2fc2622c77119752fc60898b12925b58940898c4502da24b45f882b919f6313467e818727f64c5c799492d95c20f04b12811319fe5ecc62d8351125a061c9088f32925b33fc9ec86a3284a1d9c2e083c12c4a30944968c1098b7044c1e08cff2f662b140c38c5a99ff58940898cff1c5a061cb00808f013a5ed46928d2712c234a2716cc25184e30a43b986af24223ebc86e8fa899ff0f040898c6f98be061c6618e2c98bf30946138c290ee61abc1b8978898b7330c79e4c45ac4a044c0b68c4517e20ae467d8c4d030e4fa435186af27b233fa622d62502260f04562950f27b25ecc3518c5f18de061c6328c4507b64f1462d4c6fa7d2100464e8f3c98bf543ca12877d0f12044c1e097b328de201c56283df06fe5ebc63793eb059a5edc62f9707020e0db47708dbf005a0482bdbc1872a870db479e550f958a5edc57096250226061caa19601011e0274bda84012a1e34a2bdac3c10b7e059c200931b1e6558062009736aa87061c1e08113193a38b67168f3d2f6a023c98d960102ce16fcaa157b795c20dfc56283c10226061cbdb836d1c5a3cf498d9600af6f2b140c3837f02262e1c357836d2f6b3f849f38f3caf674cac9f38816af274804016800f02414fae84b91d3074a43dca889251232e004c00c87cb026931be1e09625056659d45c593d90d462b84bc98c6f07622b140c393eb03d62beabd8d1a7032a00bc6a857af878659d61ef967499230af464857ad878651babd5c22d02cd07b61d482e2812707b40498212ac0700e41194c67aa86580c63357a9875e203abd3c7bd0a6615cabd2c7bd0f8e4ee2bd1c7a90fd95e8628280eaaf3f041c83f579d8da65492bcdc6fb21755e661da8810af2f17fc8df579581fa0b8a956c00525595e4e15e8b28af23175c2cb578f828641fabc6c0a702cd24b61d886ef0a024f14397839307222504445889f0426))) (q (ReplayFast.packedGroup 6 0x1fdc7eb57f186ce3f5abf7c5af0a9d5fb62ca858f0a9d5fae2e89376afd316bc2a797e78b2217aa684c50f0a123422bf2c68300f553762e494dcafc316dc2a757d9afb2189434187f700f65f6e7eb8f4903aa378abecc6230c3e19fc31286832fb65f8425097d88993003c26457d980f65f64bf28de2afb301ec7fd90331e921abcbec94b0afcb01b45ff57e388ba050480792191e3d5f86bef8bff17ee1ab481957df80f65f629a7c5af269d5f763588bacafb71fcc30f97d515955f660368de2afaf16c48e285eaafab0f0c40b51cd8b3617148e6907eafa716d40b357d18b5e416a90dd45d0dbb486c36e4109857a0422be7c29d21654f864a8961689471dc42d4852b0b8a4f8448b891911f2415c29e8809094622babe6c4fd0dde0fdcbe5c72f10922472be4c6cf170d5f1e1b887ecaf8b0f0caf857c387d220c2be0c64d08995efe36192daaf7b1b543ca881caf7717142ef53bfa7561de49df566d87ba4fa2b2dc37d2cb5548e2d5966c9a4b0f34692547983f6548a9aec3dd26b951561e3947882ff0ecca2a408182fe02029e5c3b1279553fe1db94fea95b167ca56534587ae4d12bdcc3c72b7257941844c6d87b631b27b7c1d303763dba793cf272d3144ae9a48b7a9ea71f2c2b94e798b9244ac2ef4c7187ae0f541e98c708483090473c8eb704863a2a120c2411d333a647a957b587722032bd9c01502395eae2cf85a113215e6e1db8156af2b1724566578987320d22bbbc6570fc95d8e559967915915cde6d581bf1ea156ee31195baae4726344c88771131d5c6e2e485c517095c1e43594f8ae0318b421c56eda14a4f5ab6bc05f23295aee70e80d501a203646aa56a781c2037c6a3568d801a000c057567b81be03640708d469ad7583cb3d8d6b01b637e28d6c4cb235959f61a18572ab2b07640df8f6e83fb07f43504f3b9e7656540708d6aab2b3cec7554ff79fee3714aca8ddcaa7754ec6ee81c71b3d59ee06880d51aad58be2ca858f0aa558961e4881ca9bb53742f05619873e0e641814c5f813a317a8a2c5c907ae4512b03c5e322820fd2b00c015000e02caafac0f50239575e0dd81d11b3957562e0881caa7b0f1ca9e52cb9e4e3cba164c5310591366e16592ca9b33366c6cc55bb806e10daac5c3ad02ad3fdeac58ff708ba401aacac45b1b99562e23184691fd555c69eb8b009a17342c833c2a120cd3cbe7c08dad03aa3cbaaaec59f0b362922aadc3af2e0155566d581c91ea1551e3108625060554fe06f8d56aa7707140ef8f74aa1f188c21b54fb875e0eac5734cf98f5e1ee467c54df87ae392aa46d0c1101923a647488c0a8ef35446d380df1b6d508e1db829529fd4fae1e4944b10394fa62e494de9b3758bc9f481c703ba366a9f4d62f1b42070c6dd53538bf251da995c6c90d9e10e20bec3c72bca0c14181817d2b713c9e7938d9f03763642793c1d1038a3c9a98ec5bf0999498e04d8a5485930b2493151678bea459a551c59f0b42167455152cb8f0e460a93ac11900e5494ea2e86e4a4270f14aae51df878a4d4a8ebc629086146b63149554a31f00b4184518780ae4b2a85ac09d0132297a41bd539106d425e178953ea1130b1c93a4f25acfa59ec79281c103b25b5a792cd8f039a3c927a2cf45211207040ec8d9ea11336440e68f269e8b3d146ee81bf1ee93d56316879c9b5f0e8c1ce83089b3336bc7a78f5503c236626d7d0891b5e072c6d35089839a07247c150778c4a18848c38237046a00ccb0c50718c4a494a833c29b15613ab62cf859d16bd31ce1428c729a4334847564f9fa12e56541d24f3b81aa03646e94ead9d5a0a2c1428b9c9d5b30c414b8bb0848309141208f769d3309247cf4e598bfe17d43ce4e4b875e5bb4b0b4d7f9afe38b614782a1156535fe577828b157134a6a6c83af2111348614d828f159d346e70f820b1e5d342e55c829715a927564d9899d27ae275267dc59f0b3a166c6904cc39f0236b40a18ed4993b0c143ac8c95912a56ea637c8fd0bc5319eaea83f498bf1ad41dc9422988b181c30087e097c31dfca9d4885a8c222148594ba987ae419c9c04b878b723252542d42523be4f62479c6270dc11f5695c93e7234e134214cc18705323cca16bc5b922962062101d1690c92463a0dbc3bb10d6415ca6b948d011e5dda0cac7672f2903de0b8811304060f8c0b683c101ee065416b8387283a04dc8fb87d5170e2b1415288f31ca6556c0f984b504e606dcb8d8d7e91e705b41e080f7032a0b5c10183e3070e50743ea8201019644cc0f993e9074a20c474c932b046608d4056931c8fab47dc09b96251e090b5e200819581ee080c0b68be1032a556c64e419587c60f0420181950baa20cc89c8be104b20e9465195572e3636fa0cacbe1150903de10183e302da0f0407b82d70faa065447981f312c30e94192827291e7080c07b837f170e0f8c3ea8b8912c223cc9f38b1315c242d4562496182da4f644b08ba8832b080c1f187d501ee0dfc5c3819511e62e2456282a52d7506560b687d505ae06540f995251a36309e291901c832b05b49ec83c104060f8c3ea80f706fe2e1c16b962518ce309c137826b074a0ca40ca8832984f05b43ea962527b2080c07b837f170e319c1e0911b22720ccc0cacd0b000601440ca9699175358945e58e2d17511f5620080f685af03dc83884012ae1) (q (ReplayFast.packedGroup 6 0x2c40808e47136648d4255966b291d0406005814f002e287c68980b101223f9451781010136147471e4101ae322912048ce11012200944fc82d3029e0064009800b081e005c2db8a312c8621cc4b3887d0ece046c2aa4091881e10547a640259fca178c96e8ecd246a3f9450f8405081e245c48c891d1246224c476886b20ae3ee442a88492b8e535c43e948f01fa023c01287670c321a8c46388cd1a2a13444bb8519148a28e4a8a86a50122171c3b481010eda1d5c4fb89e1054a10fc06086f3049e03a40e68730887f27ac1dd89f11076185443888b5141e0f4c4ff41018c3220fc49281010dda02fc21f84ee8ed32914a8a8a3912ee10143b4925f124a283c3768661054e1cc296ed23525ba2464435905729ae12aca4752dd9fca178a51dc5c314753b367f285e3246a103c48c8fb91d9a28ba95dc09b26712906b8389189477104420a85c50b8e172451d94831481497e2f183bb1232247482b8849269a27ac5228a390c2a27c44f086f324770a4c8475235881e3fea679c5e919e5344e28b8d129fcb3f9450f520790da23ec29f4a2b89fe28aa8bcc3d707e13f962788fe1881e10442438013001601ca689c5b11a2527e608989f89d9b21ac82b952b2b8d345e27f89b6943713fc50d4a1f9d9a287c7f085e30776103c48c886b20ae571c43e80fd0ece155468b4fe19d9a287c2d68fe11232286c7f1c5c70bbd3f8627883bb081e21ac82b94d7291e023cb1486a309a2285a7a6cf4d0a9d3f0e852948e9f7321ac82b95c70a7621f2708c40f082a16bc7088f4d9f461542766cecd1e9a285a7d1c76701fa572a7a6c5b119e6344a766c14f0016005c250809b0162391a708c40f082a5fba68bd63f1439344e209840f28a2133c3518d11811e5782679c5e7210533c63fc879e99df00acabb4ced8ca21ce48ec4ceb9f46157c7814ce989061d1c347432b865648d25e4c5f50bfa1b8253dc107020629ea538cbc9020a29c266ac52d2da64dda5ffc3b90d5e167c407461585522ffa012c615004933466688ac70cca2b22669c551271a154a668c6690cd62e3a0b7c81b27b216cc0b74cc78b665d425eccbeb06ba2f62658c475245d32be3c98804995b02b40b644d780ae4aba20ec05709ad012e02584dd23450096012841c89c7138c457476b80724b823aac7410d1505de0bb8755063217cc0d4c88103511ade49b876b0d6d32a632c87da8043183c234802090ff44cc98542d990fe0b6220ec4ab08393296973851725e51c5632381bb24be1c54a5c4ca1840e383a64cc3812b59314e28386ad29590bb6176930e98a30e8cba34c498de244b261ec3b90d5e52b25ffc3bf2dc520de1f2883697f70f242d993c897ef0414ae38bd7a18653925d9c3e3106529d653a900e973f378c0a18eee953359a40e481bd1b2d2816502900e94eb378c22e8ffa940b3fec22c901c94071264269495f890201ea395c2252571182e112957485b7120c95d42d98c8e45e20d1c72b1f490636bf280798c463fec6f187f70d0601e4bf18fd6824700a40c6407980f25f6430f86250d061fcc0d182d919e22fa49ec936d170e349440b8cb5153232846768c4919d2042c0c3809f0d623b340918e1085b3068c03c861f0d060b646008d25196a2e7c16d8bf685b31fcc3fb86830c4a187c03c81a32fe2182c9b68fd717fe30041ad82d926da1ea43e587c5058e344468b95d90b9a0dcc1eb8c532821182e6578d25196a30f465482db8d6240ca16cccd326da32620d1c0792fb2188c30f867f0c4a1a0c30587f70fe6192c5fd82d905b6068c5e28c5106b632620d1c2db0c961fcc3fb86830c4a19fc30f86232fb201e45fd82d9075e182c3d4895f06ce068c7dc8fe51fc23cf41eb84070eda1ab43528175274e4b7445c88c720a62494375882292bf2f5c1a98fb91fc23cf435686af2961068e16d80790c961fcc3fb86830c4a19fc30f86232fb22fec16c860b05460d9c7c38fb91fca3f8479e84070eda1ab4352817525ba231c467892514063d840d1895f0ab63292501d56d218e501c74f8fc304be481c7f1495f837e191c6df895f1f850b6e3e287cb00f2192c3f987f70d06189433f861f0c465f645fd82d90f520b6c6588bc5195a0a8c5f142db8d061f143e5864b0fe61fdc312867f0c3e188cbec807917f60b643d48b5116922f8c16d827f05220a741518bb3173e0f2cba242db87ae17345f193b505460b6c53a42d99942331c3e285f70c16280c6798ceb214e1bbc7a682d92085280e6798a0514063ee47f28fe11e7a1db435686a525ba231c49286eb0e1a3f8a663cbe91942331c1aa8fd697f7182c5fd8cd1198e2fa4169836118a1334616395d918921abc8194bfb85a6182c5ff8c5106ba0dcc3d48bd70f961f145fd8be3180531467dc8fe11e7a1ab4357802918a1329665287cb0f8a344a652ccd10f8633525ffc27f053a0a8c9a88b9e97c70f5c2e6940f2ab501e6bec867f0d065fcc03c8bff06e633ba03cc6231ff601e4bf98ca50fe61fdc312867f2fb2192c5f182c72c323d240e7923b1f492f8e7a497db037a59147bc4079afe61a0c03c97e31bc501e633f97d917e65fcc3fb87f30c4a3294b0c83070d0600b41ae807906e62f8a03cc07900a60154b494ca58cfe5f64bfa8ca5179a0dccbf957f7abd64ed2bfac7f72fea0db47eb57f58cfe5f645f983692fe7) (ReplayFast.packedGroup 6 0x29242e4883b0dd2004c00b897b018e3e5c1e08a352b5a1784b59915d137d3fd67058a490dd217241eb882718df31bc4b94e0b907628aa68bc5090a1e285a0bdc17b200129264158e8913b128f61de92a293ef3d2c0e38f2a93db0f6c89649afa18a05fa4d5c82b1d1218143008716931b0a5c0c38e0a9077345c250882b0e321044209840f10765b4c2df898d263a133c39c8ff5200a3e6480f96550c7627dca518f42931b20ec41596d30a3205ec4d789858822103c7fb497fa25a0f5c4d5483b905628f468b882b1d121ba4209840f132617244f6883b0b4244b42f0838d123221ac0ab8155011e133c2db8a48907727b44158e891326172468b86e90826103c4c8859f225a17841c683d707ba0f6c48c898512fe260c82b82ad101a203c35196eb131a5c8c1bf883a93db20ac7448d170dd218143008411081e1cec28c8717131627b44c3817b1fed27b64c985c90b42009489685e1071a0f6c48c9437140221ac4f688712cb605524fbc60f0052074c338497793ee25da4c4c6050bf626243704a4d949a27b452793fb13c95ace1e0860100260e8c4b096b2af975504201574faf96178aba3c29f0e5d06a60d488d4acab10442078ff5200a116c80f4ffd9ffa3722528c38d27e520ae4158cf302d9264e5288025132520ae302860110561c32a94c5c913b126fe48c905713a920aea948cf30822006400985232aee17544158135201e40ec78f855f137d54a667989c50c0217ec208840f2caa269c68986890909283e1e1840293670aa450749898b7a1b7a4bdc9890b9244b42f0838d123225eca9489b2a1db191c02790ec9d8f050c7635707854e03a2a39c3af27e527c61de9472934f17640b885d902da006400983e3283a04d4744800b07825c1c4d389f100e626640358d88ae0f181430087c523520dfcb3a834b04be1c42b78c2c72dc927ce4bf802513e55bb6289850f144534262898d08a003104420790011fe2116c6e1c4631b854006208840f1fd21d5c80056d38826103c39d873526395a46b1f8105264559ae2ee88e7123959a61f5926ca7930fa49e44cc1a2820fc251ed4cf1981263e4c78025149d262e4c580251479596e08189fcac5327e485b4e899a2e18042fd80130016005c063926d136e2664b2d9629036a268414580c11d1239c40d089a713c2066c73394c5038201dc2418e8cacb7266430085fb0026002c15782ad033206d44d080c100e601ac6b484010e8e3c92b14c3e30e0e47a49e4827723b658661ce96e0946b167c2ce8a34988b0f8c89c88310baa3112abdcf9702d955de2df9082a8e70e042014a2b8a1228aa986c361030e0af4b0f49e186f627824c4c5a10b3a2622062cf97018a005c30294cf03fe18042fd80130016066415981b500e64c34a39957b2f5e55daa39d425079e0baca39557b879e006430382d128e70fe41d2530d80264f6400585c1299e0acc0398601036a17ec0cc83cf0822006420796192f5a584c0908167098e26646cc8487290903167cb93d90b820f3c30285fb0dc24c340628167254a08c4a39957b2cea004c00580731332004c30081b913960a94b4c557b8c02004cabd840307be06e4b0cc6010bf6004c00580730d1257767928998aaf7004c30085fb0032002c30383f9074a0b4419280732aef1a244cc8f23054a272aa39d3d9079e17040b3823128e60fe48695473abba100a062cf970026056c06292010822103c2918486818b3e5c9ec86050bf61b849868013002e0314005852700ea18644f78a2305263872986d3d9079e18042fd84110032004c005840f261a089c20083fb00e606d4b48812128de1a2430c8f25091627727cbd3d9079e17047cb81670026344c9008411081e121c3a09472aa571b3c9ec4817879a1b4440b5367879a4d9aa5cd727270a1502a58c68528e5520e0a68861117a0fc2a28c36907e13f0e209840f0da63f0a9e6c4f72799504635184d4a81f1b44a0053c98e0e09e29d3c9550fe1497e1eb925e9f2f002c00b97c52d9602ca20ac40f082a3e5a9a8c3cf02cd4a8e1bd92a2a6731ec4787530f877a0c12970c5bd18ad4b7616383e72de1497e1d4957b2e9d215e1d788569e3b157c78e49f78ee21dcc4fb4305858e0dec1825235875e58828b7c2c706f60f7c1a251298d0a1d4a862d0c30bc542f64c38a17013e27a2524c025020a292284fca49004a26327f2c3d727d13f0e2df80ad09a93ee648c905727553dc61f3965a9e9b14242f04ecda252176a73ec6010bf61a2a73bce7d09ca136c73b4e7d9ee2137473e4e11a81605aa6e5c5b31b4b174c2f54d15855242f2679c619135e33cc7f04d138c3226ba675c5d10ae5317e84f94d894871e944024a398926317a518c1d303763dd2517cceb1f19287e2e88574941f0f848b74a058b6627fe2e885ea907f157c70446198c3220fa4fccc6f12c927c609589be93d717542cb49e1877a5b824bbca490eea27f241fc40f082229d241dc3df08065ebc1de8991275626023b6c1050826103cb1f8153076e023c86289ec804b009486f84110826103c20a8a050bd21da62f385968eaf11a46e546ed9f86571a30cc45702f51856b769460895706846d2443f854e0fd20bdc013001601d20bcc17902f620e2202c2ab259104061de8c98812316b49c9948e804b00940808091148654b44fc41018016053c00b8a1f1a26))))) (q (q (q (ReplayFast.packedGroup 6 0x28ee00594fc946b002ca844a2b8016516a514c00b2899289e005945e944b002ca254a238016438250ec00b271115ee005857a9437002c8bf4a178016452a489c00b1225049600581248c13002c304401b8016006a3f1c22d0fc5283e87885fd093d152e3a1854a940317543e1882e8cdf19bc75b84dd201119be26d84e11d4518e61be910a8c1b18e4306866e93fb167c2e493e90bbe0e34a4649fb8b3e17247c149f380664b924f7c5a5277d27a6018843293cb4a6c1a481b093c7414c9ae49df81e2487a4eecb5f07722b624edc64f2c8927668b881a493ab27544ec8c8d0dde323a4ecc6fb0de635024eacd3118fe1bc469749cb8062458a4e2c05f069126fe2fa87da936f059c2a88553006e18b425f843482a704140a949af87c65c224d3c3a3073a0c024d0c03d25724b2495f40798d1e192c03c868a933b061c108499993320dc41b48bf493332f0c1bb8bce932729ec5384991801618ac8ba498f800e46ca4c5c7592ee1262615083f4930b05d430e80292775260e1eb8981853642ca4bfc7ad26892086152872e89c71734295859b0bb6245c82989011042138c2b0400b8016277a4bbc2a70e6520ee28982a72c0d002e2ec800b02e118161bb85a129d64504302482b8a26178a36fc3a928a1186635193d88c0f174c4174605875a45e2300c3e7106917ee149801987ba4daa00bc5c12801004e15295688017002c00c882b0026005c06384b50bf6272c4d094d5136d17ee70589b680ef0f7c03b441586f6442a209c5c92745104628981b987ba3122062c3e3141d02de74c8e90804b0f8415490ac8017004c3008019077e00941579675016e06e40058073018a10446cc8998882300640128cf302da271474495292d963f0c51a86851a2e10542f040c58026002c039860100320efc01282af2cea02dc0dc85fb0702066c06296990c3252c414589ee818b004c0058073296218644ee40b780320efcb3a882b0c020f840f9957e804b33cc4e28e89003202dc2088413131e03144c985c90bbe245c48c905320ae262c27f935d13e600944c889af10e227f2012c019004a42dc4388980882702dc2088cf3138a3a2400c8fc32a52104c20ac91720a600644158013002e031c25a89d9136e4d744d0441394561782208c01919e6271451a8fc32f55103e2e48f4c860b3b3499e40c5931e5eac4c994491306009450040b799e655ea00cccf3003205b203bc37b25ad006605b8cf31f2e105405b85c1280201dc26380b70016104400c83c10b82059c090961319e63e5c30085fb00265094062942105de0bec1f080730d12100c87b95dc816f02dc4ea896511fa0c1467989c50822557403b84f11476178205bc0b7060a10441e080770c020064009800b0b7e146403a840f098e1d043a281672cea048464c838103723664303440f8b7e104c20784d5011e1812303c98513b9181603b95770b8633cc4e284112aba13c42f0891d10aa2674a238998860b33cc4e280b7082201dc27886190bc6246482b83050a322752182c9e9144e2894abe8a1c816f104c207897f0c0a17ec36f85bf09aa104430389770f3a0f040ad898910760c1405b9038931333cc4e284112aba25fcabb85c300ee13c42f0891d10aa104c20786050bf61b7c2df84d5011e26244ce8cf3138a01dc278841112ee178c48c90570c0217ec4d386891499269e5ff83b9148a4d34525497799e601dc20889c5134e25fcabb8413081e16fc30285fb0dbe135404784f10b8655742f0891d10aa25dca23899c931301dc2788cf3138a09fca22897692ff33cc20ac52300ed104620884150b76420c67989c500ee28d42e184f1137e178220ac41100ee33cc7cb8522882301dc679897f0a4a1054bd6897f0c0217ec20880130016103c0398689091510564bf85bb0c0a17ec209840f0dbe13540ad841492ff25fc03b49878b3e5ed24bfc5191a2525f60f081d71b2d25ee794897b039e074c0dd8f5a92f725fc0de96dc92ef276c4f19795187a279241dc82b18891db61f1883082f743545ff40b792ee293c4fd8779148d01de05b807719e62714209840f12f6133c2689153107616642df85bd0d463a24a94909f0bbe2464435905702f61db44c8497ba00202de03b8cf3138a02dc41d808f0c3227a4b76897b19e6178c4e2497b923a2154a2389dc9077104c20784cf131213420bdc80f291e0ee44be40b78c3233cc4e28e8900ee5f14209840f13d228a451385c90b3e0ee40128987263a1a8c407896511fa167c50d85e080ef33cc4e28fe11a2e3f8420880130016103c0bd80b720063fcc03b8dd708ba20ea05bcfe10c0a17ec37086e51f2e18640058017016e25ea4d5c1cf1e8520ee50b89e90016005c0598e3482f73f8441586a310761d240bd8a2290771a8c415883b0e9e3f8473e483b9fc218042fd868b1fc2002c00b80b310763e5c4d5483b801617ec0cc8f4300263f8403b90bd1075288e4f48a170d62288a85ec2ad2232376c0df8f72a0031044009840f23ea121a7fac3dd0df603049aa4f83908a203a6e0c45f08d63702705c0c1134136867a195d72e6d29262d2852b020e4efa504c1d10376074c6d0482b9056277e67989c492ff3d3c0e08f829077277c4f286b513b520ae415883b12fe16747fa8a0892ff20ac3748a491c1625fa4d5c61912f742f4719482b935620ac15683e11c16) (q (ReplayFast.packedGroup 6 0x5aee31386970c11002600496baacab0024b2a51e180124782ac0c0092b015676004959cab730024adc511b8012446a7c1c0091f0545fe004917e9f8700247e14fe180123f82479c00911e5427e004909ea5cb00249724ff380123fca005c0090015375e0048dd69a2f002468b42d780120b5a66ec00919b934ee0048d3a97c300245f04c9980123262647c009191d270600489c098ff002463f4181801206023c7c0090f1d29ee0048a7a949f00245274a4d80122932523c009148d29160048a449477002451d4a35801228d2515c009145528a60048a28944f00245134a2580122892511c009144528760048a1c92af00244ab457b801215ea48ac0091229285e0048a1692270024489412580120492304c0090c11006e004801aae4700f49745711a88a1654b8a54c7a98e07140e88e64ae13174486b505f87ba417ab76c74327b1508e1e487a29ffb1abc27e859f20b10fbe1ad83ee86cf0d9ca114dc99b923ff480f84691bb52a6654c8f611e7a06fc6df56eb837a3deab6ecfdd1ec2070479e56d38b5245e2b67c5d129e531261ee859f18914eee2d793baad8f1cfc7594e4b8ee6392ab62c59f1fc55b062898c3ca6af0f14844516186d60ebc836916107224d5ab3ed0c72cf95aee1e18c8ead674e2ca03882eaa4b1d4434a8752a95b549435194ac867b0cf419b83a4ad5f11cc43a56a7859a03eab4cc6310ed5596e3df82cf069158362c9859122a65834b8a56558b721e2c5c386c90d7a20643fd839b0cf2460c3044085810a12ec8985607855642524a8c59f0ee6254485b55d58a2e5baa5ebc3cf2ba904e60038003027105fe5eb817e98ff0df463f424b87b2092aa22c5b728893b362df8ecc82a7169c0a94cf18c4233c23abc4650ead31461cf8c5082130d5c08450038b5e27fa0c1c183200557ae0169172abcb0efcb5751a3800e468a20ac3df0829277e01989dea5bb0df496e404b88be012a5e7c5bd2f79048e30e8122906f0e845e744c1898220daa97c6c72a5d491623c9244abbb0d649a355d780565b124b0c3e512c10d8e1ec8362938319644e04a4587ca291216ac3cb05a93f9e1e38fe6aba30fa4b884c7f87ca31fa125c289049523161d488c4ab430d94ad055078772541a724c3dd1c9156e62ea9123244645faacec5d522fe20caac0c5d507860f8c8f0557b859e1d928f0d1e1227142461e790910db602b461292f92a19304e27f8513182555e62cf8acaaaef0f8ca0e556983e65e72660ccc10bbd557605b912caa8b0fa41d2553991c64f32a94c61b008554461a982bd03d954262e485faa9fb13fcb6354f7854e4f12a75c0992e5953561f2834ea9731cdc3a282769893144c62454b18b3e45e24b4c6ef09ee25a29ffd3ff0bd5524e295822ea91b57ac9c054758ba653caa2fc5d326e94fae86097baa7234fac1c89390a8b71ec43f65083875a420aa28cde31e3e04f477749558fda25541fa544d8a361d4aa25c3c72fa54d46a9e816a848b0a1474842438b824d4205bc6e9016e09141218e80a88b1464aa2543788fe1552824c8270e3a17826c9c1c71b253b3e0c38ece8ce3119433848118b5a4124408495da6ba412c4ae542186a60fd29fdc51d2ac52656b8a815b22a500460958f1e80130044004899500d601cc6f153eba7324eaa9dfc5170bd54eee28e85eaa73f16cca79851b0d9e4e7a79fc2a3209d3cde79b8f3ea7735094663816aa733259c46186dea7131754bc0536b80da05329a2c39906894c7635e931d106a162c2c9881b073a1a8298ec3990742206c2c786a0a23729ec88d47d38fa64382972c3e503e609e41e583a5059a0b3c4c880a1014e006a70ec4f726dd35a670e96bb2d4e35a406d8df69aef35dc6c18f0902863b126bbd2e51aee050476d52e5827e04f46db52c984f2292c13952bf8a2613fc5b452a381d250c42f0529b801a000c0585299858e4ef2927c5cb09f610f4277522383f65efa90fc50f0bc5484e38597c285070a0c4ae520fa86203a28f0cfc3106546ce2e28f28a3470054007817ca2ff1f4c3e68608a2f30ebc9cc83f2a2eb0eb404c95d12f3545c62e4859b108a4eaa8b1c3a50eba20624c8c1f304e642544c882329767174c5d9506f90d6415c837514b8aa651d42a75141ab0203aa870c5d5105d25d61d485ad12e923ce2e093d9284a3f8447950d58792206285ed13325fd427e2e985b310663f0c41a5083ad8258fa117c5a7021652e2021c01f037e010ca499222843f087c11783a4a007192c3b08608a003174c06648f58b16483a28ac45f0a2a23d48d14ff38bfa0df416385ff0bea29127f0c3cd28f6349440d86c50c113f0e328881b0d2a04927cfc7c523553e5e02e844e9f071a5432986089eb7038c82381569e9b1a143fd4f298b36177a766c4250152133a74cc3af269a41ac91a4e898a5617142b14e7d8ba2493a3aac61f0ea938d63f090890fb5382e01b91ad087218b440e48378d2e021424f400b801620da0bec00b02f9375e00597b89a63002c9094d1780164faa689c00b2bc933ce0058f9e85af002c16b4cdd801656e25f0c00b17c1326600597a4991f002c66e4c7f80165b3a0c0c00b03011e3e005878e988b002c94c4bcf8016567253dc00b2a7129c600595788103002c0404a4f80164782526c00b29ed292e00591748647002c1914a4780164ee2522c00b2a21) (ReplayFast.packedGroup 6 0x4d3a688d42527b21e5435e873722fe181a51bc4f3242a28848a884a1146e34444e94a21812213cc5108409201d2886226935f1d41236e46d8c568a0716bc2f585910f162e1cbf4931f0aa513ce2798091135a141480e44f389e6140c0488a21080e10240368eb99bc63fec7a3900e89e74aec2798091271e101c2048eb9133625e404e829b284a4f643ca87451f223e2c4908e20a57713cc1f58091080e102c0b589ad0a0a275c1eb89d30b52315c46c88df11c6230c25786df011e54f44d1516d8cae46ba46bc407081a4eac3bc916c89e726e42d189d70122103420589ad136a173c2798c57115e235a925c7a90ac148564bc80911d733ae44d65083a4964bda75cc50525753a8638186069a23174c9ba8091135a267c282828f07aa0ebc68883ed06ba2692688c091117e23744d68c57880e1024036846c946f16d42e8942527b2189c35e917f0c0e1c0c5148a2522b2130424f92ad0485251e28289ac90cb1a8c3b38bd68ceb0ddca7188652d51140e0488407081626b428189470cea274a4a3c091135a140c51b89790e32128420483cf136a148484189d7213e23140b293d9133e3ae406091d90ca63a8245bc8b7128d23ae15395b0918b0fa484f4675875e16a49c944ad82562312048c0910a3a145c27884ad136226d44e4867513a60ebc2d4980e8ceb12b484189d7257625e4153840908160f3c9ec909f0d460fa44cf80c10de613ac476893f0e5d02462568407012234444e985b31b9619d44bc89d713620f5c4da84f9210627249c7899b0bd64f641d5829b013a174435189bd096253d447589cf1186315c1f683691345420e1eb94f88ceb34446e584ad299e26d44cd897913ae0eac33a83cf2be22722688d215095928fe2149452946f142c95d4a2d8eea08ba426c8c3109a0c5e9e783ec812312b49d88d110b5a523404883d722ea28dc3428a3f278628b408290832b960d4418b53c3813656c4af0827f2e6528fe34284ad07ae103420594f30b8622744cd896d2786570251bc4ad075e6002048cd112b2212b40488a37257613e451f4091abda1c6404855ed895a26c44e495ed28be21ac4cf88bb220d56462d88da513ad5236b068d10812302444d84d11a76212b4206840b2b2252342d7897913ae0f5cc0989b10b5234444de85cd0bd61644a48889d134622ec36f5813b0262724a7985910b262652c09c4ad2ff30f5c4da94f9a70623c4a1e548da9f25234bfc580f880e102c28593938d5a4e4c9f94d118ba23442bfcd591095a26f44eb85cd2ff160064e482a7209e26d2bfcc407081a1024205901d201e3fec23a889d1bc622ec070955aab23174cac8548d8ba256429d8d3b1095a273c4eb948d0ba6243aac8c9791a2316d42f5487d884221f43b395912fda1a8c6889152a91b5fe44dc53b1b00212b41eb83af276252344e75801937a12b41eb9003095a273c1bb8d29137153e62d289b8a7630ddc4e744ad895a4ec4a7c89a8ac7f1d9c40786a32b2153e6c0885d3080e102ca7c85ad0bd616c44d8809b2c8621bc47384af09f226d29c2d3852c7d53e648989d2a76312b49d889a913a660444eb94f9137258362d785eb077616b4206840b0b8622bc434960d2c8626c2a7cc5ad081a102ca7c8869115e173c4da409181222722a1ec5cf0812102c377943c8123101c205850b01214ec64d4840728161a8c4eb89b527624e3cbe2899b1362027427c84b111d605a4439946112f14ec64da89c90a022724a0586a30812102cc0085cf0dde26c427394cf11da266c49f9746895b13c428b851d276212b44d4940b0d4626c44eb89b53003173cc009810895b26d44d884070812102c4e989c913ae16a435686ef0b9e12b48c884e6a763603c4d48517136214742788407081660442d5809b095e239c4b189d313920eec9d8581182d225e2c07c913135160361e7909ea577101c20595ed0b564aeac05c6a317ad5ef61bb97bcb013053c0b553558dde14049aa5807ad1a5102c02d7c5300757c41e7816ab003103420585ab013622c2bffc05723e95ff61bb8d28aff70a9c65553bf8b624efa048c6ad01215fe6203840d0ee216948b694d8afeb041429f57f18ee2169429e57ef87ce427abf2c06b06da05322a2c3bd22ed150e2a185810a895f8e57e80c116d1580e18c80429463056cb01812093ef28c44fb57db843a425abecd53d022e0f1cb82821d06015efe3b387f0a2af01ac0a5915701d556262f19431288d436e86d87992b114c06163930106115ef615183f49ef73f746f381c91ef5599e0f9839b059a08d4b03803500353fd6bb885831fe9103e2d4840ea497102c206889c90fb16dcae5887d01fa2594b33924a93df1a1428c848e8b0b4eac4f789650b0a23f47944ca786ae0d7465357b98b662072bd5c0332ebe0472bd2c66700d60de4152937b0e62052c07481e703ca1fc43f786930dd6011c30d8176af030a7c424888310aa199c035944706f24dec10581e6aee30f7427f86fb22595cde3698d14ae5b1674207514587564512126c1eb050a09328f0c3e3078616f48f056d387025eb403e54b19ef20c6478f53d380725cfa8bdc2bd27a542660f9827ca0930e7c84c48c1918223f445c905307ae17242cf9049296132ae35696d28353013c0d4917a953b144ca1a4a8f951e040c0838a9c951f2a3c0828caa85b7192c16d818d19d1))) (q (ReplayFast.packedGroup 6 0x7cc15485c916fe427c28989171232414c82b90bf071a0ed44128b112d0a0e041bd8f90a17f4fcca568b56a1072e0c2cf9082a13f167c2e496c50bc234be2898d2ea1072be42088b7e881f382c0b683c1055e420cab48b830b3e0f840f982af0b922d5c2078509122e24648299057213e2c9c99f89ed17021ba4080957f162219e41da93790e95427e157967513463d3a841cb830b3e2be4bb88b649c172df42e48e0b1706413656f96c116fd382e70582ad15be2be4a1f8b649f5f3ebca318f329c1705b4705904d0b922e045c18adf1e9e167c1dc85df2892281c48c8b2716e2415c1bd82c723161d9c4c3504d82023ae456f8b111586061c0358fb19e663e2e95a8db29d732b7c14b8ac29c1705b475c8e0b1f16207c3ef8fb11f232e043d78b269f1705b475c85c9147a3d3e5c08b831622167c4224eb9878259d47058af9164e58e45614e0b95be0a1457c4d118e8e356262bd71d003530f603b96d708292886523966694331704a074a158f82181a509c3cd213d28460d0835b05123d3a286c50d2d0d28361df908906f629ec0c8959a85230f5c148904d2745282e1c5834a908b211485b4a07a69a430479449f587025a124f3c4fd1879275e0f983e90e0e0aac8f490ad296a1d8432c8a472c0d274e6a786850ea645243a88651148d273e20095429393043cb8a48c188023cf229ec8c12ab513ae1579674812313ac04885a10a79270e7e18f830ae526f62ea852d0b72205440d879507325674a2b883493730f0c16b49b58d021d4a4d8c5b9142e20524d6c793261d26a65278832934b1f1c3de860893470decb42499f8b72206440a839b0daa1b0c53d911b230606024cdc53324c1265e37f931c92f3023c4a3c0fd0485241e1b49390920b07dc0fa932692074e64bd448f38c962396206868891b728049ec8653079e28046478a2b0d2a23ca46bd17f2b3a43841f486530e2102a605180a900351036310861f17ad102ebf684ce880f1d9c7a64091812213ac203859f081a102c2e492a08bdf5f140b845438536450a203c09109d6172446b83eb13a617bc48b88ed0a8626c428484068a875f144e4943d1369101e2ce840d08164a7c2ed40918122101c4e1440987521dd42a183f0880f236c4bc853d0b322394204840713a6235cac089d691ef17042968799022e154a29ec53d0b8e26d246dc4091379101e4de89d70baa13ac4e7840713924dd44da899f019617c60608ebc880f144c47489a3080e26e446d85f0880f167c203840b2a7a023c2f1891911c6415c2578bff1362324c4cd48e98b3e58a2472c40913ae23944de9577135123961f588d691b748ac2f148d98e062802204c40912f113ce2cf93eb216d102620484eb09e6235e048817089e726e42dd83c109e6059c07e953d1346236c46b85e289e7171404784f3136202b44cd88d911b713fc4da48d9ab12265a46bc91b10c25f944cb44f3880e102c2ce850909e517be2f185df0b3a17ba433c7ad2f8d17be4d889a92f8a144c4e44409812210244e145e98ece50922b1c3cf0b82382c121803b252610e43148bd68ac30ea4083836929051026204859b0b9a14f6206840b254113ceb3584ae881325e427989d313ae1694048840d0812270c2e288d72366268c48b8919120223e42b185f1024e04ac4e792dd134913ce275859b0b8a101c20694250ece14f447c89190bba26d427e84f5139254ac4d844eb8122270a236c10709e502462f798110122169c2368407081a102c45788f72fe911b623685e9137a17344eb446d88da17ba048c4eb135202444eb846d97661ea448985e9137a60444e985ad08da172c4da446d881a102484143a7855228f2048c4eb135260442f783a7139e26e4bd680910b5a274a048c5e90122101c2068409081626f44d685cd00da22744da88d909f611b21d3c4eb081a102447488670b9a1eb446d8a0d11ca281c2d68561142a240c85f886b12de0e9c509909d14150e9e27595f1271e45541d389e729d627d246dc86711d202444d888db0f5a173420684090ac2241c46e89d32f8a27244d6851118ad236e2d688da91d316ac46d886691cb17a42758a1111b71034204840b0b9a1eb448248678bd226f22f8c407081a5fc22f4c5e90bdf13ac4d445e98bde17a40489811135a16ac203840b013612bc46d88e48bdf17a404889468bd317444d892770122174420385f10bde10242f4900f1ff6219c87484c5096e130c7bc8e470b2e159c819852d0ad240ec97394b11e92082c021454391d2150a279c7750a8513ae04889ad136a13ec27989b109d6146c80e44eb89d61f9c4e48665080e1024816900f23ba3fea46fc5d1237521663be8a3a89d713ac04889ad09e6024403689b509f626c428d885890cf101c2048eb890b3101c2048d1089d727244e788df134a024450c89ad0812102c1ae806d10ce5fe44eb89b5137a507450083e90dd2267c060970710b213aa46fcf9f2ff2275a433c06d0256315c0a5886711bd28662888501143113ce04884a109e6288490a85210b6a3692688cdd31ffe3d1c7f74a37889a113c2fa8003086928862798a2122a2174c2508091242a16d42f58a370a5a165c6888f8b0e0644c400680151f213e2e2da85d30a5a165c8a886070fa620d450087cd073226dc08b8115021e3e2c2fb849f001a3e4609990f10ae93e2e3cf8ea1886a) (q (ReplayFast.packedGroup 6 0x8ec31780390c620484af3854e801754bc0054a33a8be24e489186a31e9e0ebc66c83f1117e2124a2f8a330dd2428c5bf512387d207cc17650a38e5e14045b242ed984a02b41e582ed047617e4ab08e4b8072066a519cf4f03e60fa41e583a5184a174c891876127de0bb464986a322f216945b8492987d2174c0f983eb1f3e4c24a0987bb03021b640b582ed879602b461283a505da08ea439c68d02ee12a443983eb125205ac4398a332146278c5ab85a9170a2e045b28fab1c962c9c4388b1094670f2c51990a385422b0a519c2ab10e6278c1d783f3117222fc829885516ae28cc2d49399214645e2519cb8516ca2d242e788270dd24fea494c9e3127224a24f1c3d7170921cea2f887292530ebc1f988bb20ae24a45bf48738ba621ca49cc2a716fd21ce4398b7e89531a340bb84a915f224e41479107117e21549c88b6514662d2249ccb65220e22e44f18b84916724e445949a380da588a254c1770d1a12a44d1508396ae559c56f409181225e924c2c09113091ade04886b690830244420400181220002459c09111652436048890c924f024449345f3812217ca485c091121524960488924907b024441e44a987d660242548af916ae0a3c88388bf10aa29942d48a51170252b41bb8d291c96023c5b8953d162133661bb835d19b112a62548b56a0bb14746d244a981962be42d48a51051e441c8bc88bf10aa12a47cf8b8511e22d92254c137295a2d9425480c12a6e3acc731806d0a3a24d24d1c68d16fe29441d782a713460fca528c3d515f1268e45d905712534fcc5ab487396ae0a9c1d785a90d5a4da48bc86e907a220d23f0c0c10de64172346c17714a24e4c53288730fc224a434690830a36517c4d182ad0b5a0404342914d27f61b2c51d914906fe2c9c5618adf261a2c424d1d3c313451a363f08177125221cc28d868d055a2d245b284fb1d723e62845d24702691a3615683bf0da607cc9e1874f0ea608d438286250d1924a643981770fc229944949083125251d4845851b055e1b4c3a787530c921c5c2fb868c925324a49c8908b217f0abc85f49298a3616c4a3a892921172be45b28b85287e2b7a494c0cb077e0abc36984eb0e9e1d4c09b86490e2e11340d9807b0d3a17940328d69046a02ac052974125ce0b2400d47e182ee21cc532892916fe422ca8a93792a2a44f45d9870b15be0f841df95e503e646643f0876107494de656f89a3877e0aa4b71896d17022d945c293792696268a9bccb8128b22c42845d08b16fe54549bc8adf16e227d4a968b10a1172dfca8a8adf05522b0c03d9182925321cc4948176a1074de45c0934916e124a649480cb13aa03344b3caf9275a2d92494d13d17664e4432894990bee032c57c8b7f16922d9403680c115861a2c03d86691ad921ce5ab943d02ee2994494908328be0ab4b21886910e6414c4b38b81170a2d94845934b1622268e4d18b26a6e30efcaf281f3096a0094327832b2ad9420e5ab964310de215404d8af9210652b2494cb57287a05dc53289292c8621bc473937115be56a45b2537182022c44b21886f11ce026c15685ad077e57940f984eb06a22c9c15e961f030a08d45b286a32a6524a65ab964310d2229c494937089d70efc2755371ac8621a44768af9170a32045b24929a27a2ecc37f8a4f17661ea42e98929291a4dc2a56caf92d922d929b8caf9164e2b0c58883d906ae0af49b8548d976606341c08791100950f65328b7f2e322d5a65cc103020a32e29f5c5a50ef25e629e1c101055a0efc36981f32e6e5d0c3a953b183d60a141095355855e5b82477ce1d26aa23bc1c6978aa0bb1ab4285829322761cbc1c7838d20b94eae28e9128a7470a140f59506a73301b4bd0539394a205aa9c8c5b10a2e36929bcc51710f929460bb81691671238635685a92a662384473905312c629449c1531f8d0a3d34ad58748a5ef1b4c05695dea577037c6ff52a1890a195caa84e739ce640b24f7c42113dd4a7e36980ad2b5d49de1559568a4c302b4aff5215811e54f2478cc8111e24d728c1c06b054a36ca7fec3b91ff927d615489f4a26313fc2848d1892a30dc44a8509faac238d2697c4ff1a5d423e1da8c529967303c0c38cb2a0b313fc7fa504d855e27c20bbc17702e13d3e1e98b2698e758fc40646a5853631ca30bc2c726e5103e0568d1482ef2df42078f4f20b22e0c0b68b8502ee09fc154904c82ef02445bf8513047e2b0c152806b213e2e042f183790cce247448d885511062124430884701d2079c0f2937b211e052c3f787f1008e185c32186a502ed427e5bf851307c227c47cc904d16222d9429181f3076a171ca5650599e9e103c0b68b830b3e2be45bf8b850a260a4c1f1909f08022b0c035913120b22e048a1c3791fad44c65618af9164e5934b3750599252170c5b285e10182483a826cb7f0a26167c8268adf0b860ee435791390dd2416284fcaf90526144c1e08ac300d6427c5c085e306f2199c48e88551106212407481e50492423a84fcac315f259d4b1b8b269e9f05b41e0840f1e9e427a860c297030e36327a7c2ad170a4dd42e18f4f2bc63ae47d24f4facea27847a7509fa13e2e0a85fc6d32299427e57c8b65019613fc060909f04fe2b0c03580e910aa2474b62509f95f22d940608e9121070a2c5614e0b8516563a207cb7d1c1605b420790831706) (ReplayFast.packedGroup 6 0x180c2fe87da8443116c005822101fe1704a078eb894a30cac8878a3b04e9116e22d800b044203fc0b48b7d2f8a44c2527c4c12f21278e0c38fae88b7088407f845b055a3e924a1ca7b23d121ce007800302411c2652787030ed9116e54f80ff001608842e094010e8a4072110c0ff02d2116c00580ff0b825004a12862702d203dc439870904860f0c4a18c23176e02b411095e507c2458c1d290d3259202ec4f1971b14a20e1c2f1832b122e2dfc13a88ed054a1ba460390bb181d294600580ff2f5e42f24f1c3e1030252d24a1c00b01fe21cc2e094010e12090c0b495531f3121ce0058709048603fc0b485c1080203dca00822d128621cc2898d3f2286307a4c2c13d1dc1250e07f800b0b8250043848243294608b4200961312851c2607f800b0b82056c3849425130a24e46118fa4930b03fc384840100160f0c2e09401130a52a41548942930b52a4a1282ef21ee3f5c7a48f79037a2b0a4a1cadf15865edc5884939855207cc16a487381ee2dfc5c08adf1586178cbc0891c8ce7170433947098e12032ca40800b299e30841598e908f570accbd747098196520407f816908b6148c75946eb802a03cc97746a5a24a5f9210dc5c107865004a1286270d8a086c409916305de1e8a22dcd2f196634f216dca3b0e9d03fe00586eb300605ac00581710dd64e3c1e793d9284a1a8c35e8b3912860b6c3b3845b197e24e438482d70c6a278c5c28adf29e222e445d88bf20a621545c088730756222c04988e316ae2d94588809d09f2173c37a97212796084425893b500d203fc3d5898488b71e64352845a935306b4a6a445b96ae2d9456f8b8116e20274afc94e285b7002c0b886eb271e517c16d948101960f3cbf7894316724f6422d8939070a3a0c3a28dca88b7002c0b886eb28be520406583cf2fde174c9ec86bd284a1e6451285630e0620bc32b864b001605c409b938f28be0b6c22d82b10ea1116e28e87451ca63a147468e8708b624d24a1cb39001605c4375938f12861a9615086a49287002ca138bfb27b21a8c9c78a510e13278c5ab8b6515be2c445b8809d092613e41b485a309664f54a7846eb96fe2ce468c800b054e1baca678ebf17091bae6a08b39054e34640b8800b0ba6533c3758d231936504c3858f9122aa1ba438489a91362250c45f4c9b9672350468c800b02e2533c3758a65054e348c46283c9214626a6153893907e91baea6785d3054e2fec65a8f9f0dd63d3c5328c9b07da428ca378b8707321b0c4d450a3917621ac56f94ed16e1426e28b8421090d3e462788dca9d7f2d948818ade9a832ce40058d41170a4f6435189e3054e4f145b24d4196720a9c00583cf1a3205c446294cf1a47032ca4095a694a350943b383cf118a2feca138a509a332dfc0b58b39054e05c400583cf27b21a8c6a088c51d7e34646918501278d3afe59c800b02e20f3c6a088c527b21a8c1538b85282e2d92622d09b035a31126a0d48101962ce41538d4094a329447cf8c9b16220ea41f688bb113e2dc459381072a21326e1ae83691935350615b8e909a5b06ac84d4d25845a090a204c369020e102266cc707263a4dd42c591e90f821eec66b8a292c29335e52797c2911b041c1b4888c90a3029c00d46eb875a0ea454846738dd60fa41e796130ce650949ec877d0f122f240c08c452352532c1689601048519ce1e79425196a323c3be86728dd734947f0947b0ce706043e097c28187030c37588510ce532ce2808d2c93931eec0c045318a622722109c09d0d62084a62cc6f3233d2fbe36b86c50c1107b63ba810703d92e9e3798e1c8d4b2e9c14d8bee85b71a9416d4c359a824d6c66b4c2398462e9c14f8c1e98470a9414b8c6298433084646829f18693086149828518c52f7e5ef8c210f5e308a5dbcc59176e0a946464c5985260a2c60f4c4b867e1d84b8742db986a0a3c62540798ffe201416d807898ab4a6c8c048b3877616b435695b527e51ae645986b8969332cc62c483d907a243254fc0cb29023a42541c50f286928ce2e38b649377593c26a49299d023a7c49481c9090635ca128c1e104a124a674f8e8103963afa111c21704460e9233acf91170912a6254809d01362a0a254cc5501322a7a0bbd1912a65002e0058b82812b01ec792400b99b2002c254868d02ee28cc4f18adf053642cc45c8b8510e6428c5c0892916fe0ebc14d90b31176415c9a688b910d650a453288bd10c222fc42a888b20a626ec5b28b710b9e3eac37a86f9276a2c9c3d591230d461acc2f98095169256bc0ad9710812b0ddc14d806d134619d49b59721017e02f407680951081448e1d7934d16e24594836876716220f1c08b953d058e023ca858308a1470a6c4f190b3117221cc3748b851176415c829892916fe146c1d78b650b9e4ed43d4931f169201b427d807b1bb524a614d89e3216622e4829892894672b7c1d7829b146622fc424945f0ba6504c3748b7f0d5e428a519c3f314663e7c7a750838b4a5ea266cc00b21061a3265fc29b05422e9a519c3f506ee2e0249cc37706d232fa439d053170a209c2e78b64801705dc34684a910e6002c49c89589293173cb6a477b8ef62524485493993c649dc1d7893907e622e48298b7f12532e143878b6480170fac494816b07d2174c0f983cb015a30941d280f314664d5c1678cd90302002a66cc5b10db2)))) (q (q (ReplayFast.packedGroup 6 0x14b428f8d6902b615449c6905a819349b436c82af00f613acabb85d9019255a428f8d07168e01ac6ed4b4797f201b46e940c986a249b415780c90da63094bce92610ed607dc97185f522490326065807b24da0abc2ec851f1a0e33ec0648433168e45c48be90d10366193c6e14d8bab362bda5a3cb09168e16145a74a43a292290a504cf231412364c6c55171af2a2fe42ee806d123621840a68c019582041c55a4bf9978a300c600917117f145f60648d691b425d049be87529e9f3e946f180d51d7907167d28de3038a3de2781ced51f0204fc7814ebf83863672629c62f1349262e1df898a979b07dc00d849d2b692ef65668ab303722b1a36cd26d0db20e04aa489f52aee17645d780ad0b7e3094a15810d019a032ca978eb9179a314c29294d31779348e4d2880298a757f46868447212212325e6c07b00a6534c4d28c52977b26948488802975f1764556cd1d184d1b6693683bf155a02b461286d9131707cc15495e50eff08ccafc876a8db349b41df877f2cea2ab4abb80cd2a5e032c61285bf015a17644c5892f021e3afc75c86d908061ffc1d082d48db355dc066952f1d7e53ac2c9977d0db20efc1fc962713762ef41198d6907461494b9d844722fa424432e498ba4da55dc06597932c1e59ec691477fa4da2ab40658c250b7e02b42ec840107f61dfc3e58c53131624bca84477fa4da2ab41fd84012aee0334a9780cb184a16fc05685d9175e24bc0878ebf1d721ffc40194eb0efe1534848859329a12ebe93696272aee0334a9783bf0bb221cc8718c530f8e1ef48de89a5232255e45d78ac1031a2f3440284f1122a1342629cf4f042a1ffc401857908ee5abc2674aada4da55dc1df85d92b9607cc15483e12cea34742918c53125e0e945568f991bb65da406a94b51d6642a469355ffad7a47d2afcc2390c5608caae5d26d2aee176468e8523019a032c81195cb1d65262e3ff88030c421e942ff898b2b7a596aaf6cf73038a376aaf0ca992e8236628ded79327de46f454c4d23a86a348c695959b2b6f06e4ad34e87835604c42ac4c539a3a49b4abb8e870dd233ec62994349d0f0f8415481f3077e12d4a5a892b22663a1c51895b68ec71d8c1d24c538b9244b44f6838d16562c846298b2eab975f8c97395ab818256aaadac01b10a20232973cb0316022bac57e92e715e556ae3788b6eab4f2da482c8b92ab372c042c28aeaab2314cc3b18c2fabb618225dec00f00a6015c2bc89a51946576a5d7cac1175e16145de40c9814e03246b44bd396f606e45ba4bcd979a161461581b9185d2f365e681b917a555b60608b6a8d4b041c35285dca0f32f8483c554d8d46581a945c52d251529065208f28aa8b2cd40608aeeaa5b1214018848caa3f17549ba55198ea21d3c33c8a46aa171634a8f5509826204bc75c55078f2219fc40254f9a36a02e2a78c6570c961232870d17f21c153ae296857300c246ea83cc7c30ff61a1483c54e387ae0f4c59854d58a265422a69c1910f221a0ca8c4d178b7a345a825d04b220d52c60c095b88faf1f5c1a54fa3ad4a3e8cb8b4ff5961a2c6c7fa8aeaa7132dac5cb8ff515fd41e629685d50f864e2487090790ae53afe3e38ebea95b3b5429d8f88a9530f342c68533103232fc40d548d8bfe17d43e387a50ff550f67cc8e9101ae36caa1acb7b163616145cc45278bb2149a9eacfcf1dd2050c6ed53c399464e4a75cceb9014a006a9d6c48d090e188c21c539383e655127accdb71eb207147bf4eb1847208dc01c8a1a9a13016487145278a4e342480e4e3b8c8a1874b014dd99c7637640678eb09a1b144c2878d0ca63b2fbc84a4ca78d8a4bac5eb4c9f993e329c98e8ccc981f303c5bb5379854e4dae1478afca6d3526441a4c9f994e327a993c131025e006a64fc37706d2327a98fc5c7140d4c761b88c9697eb2fd41b28bd4a61b17043e38fe09d073a0c8b942d185a217fc46552ef87960e94aed81f30e2d4b362c692cca5cf17248474ca786ca329a923c2c7069d3d3e10a87ff10ea133c7a784d4a3231b6436386089d733ae400d49bba6fa26ea898d2770195449638b874aa2471f643e8917ca20b126c5115103ae7e593c24550b98c2242e2128c2511ef5434e86980d901a238f2869d54d1f3142f629284cf29a6134a0e3d00f1f4a3de481681c7220942ce18487f50601428e3b885409a3b144c27f85091a3924f67599023200a24f47b9403f80f600fa7f8c7fb05f6200a7f4c0c11d65370e7f887571b863fa2636c3d707ba31b2687c50f09fe343a848c67d0d0618227d7c5330aed161608385849a6f144c27f8d369f23593c968854e9edb178ca1880ea941f283c2cb4f4f8da61492695c59f0b3634aa75fc52d17c2269421697e09d73286c8e84d078a1e13fc2848d069d0f07cc1e58a31212a08cc0b3821f0b1a15dc3e58ca29d0b43a498390ac8ecb1d943044e83814e394e01682429a83048400d80a104851d9629987649a7f005429a93269a7b001409082429a5f49dc8484d2b9a5641646454d2395ee346682c8b6290a302844284cbf8dae1e8a659c2cd2f09326e24f86030bfa1f72637c1f3055608ca610c59b0b3a2d521b1c7af06c50c6e0d0831a981f1de43b88b16980f11fc2a74bb78d0a589c7d2902d038e3de25bec1cb1ed92ce602e801a95bf1764110816c953f104c2898c6e88b7) (q (ReplayFast.packedGroup 6 0x34d24c2c9851e21078693682af1a1a176429284011f9e34342ec852501921a3c80f807b1bb60784668493da5b2172468385e1122e414cada41c79bc63e9406d8e46810b49b45258c2f147a17640b6808527ee032c9c68cd500f6553c22b893d143258346c5847909063af40e3903509ca403a6c5c74f21a63e647b9823128cd335652580cb1e9d30be7a884570bb205b4525926d010a4fdc06483bf019624f450c902519aa13c424184792c1a1d2c36697351b160f7c2018c2f0af20cc47ab4d8b870e553c7954cd594324fdc869875124aa056c92d847b19aa4e346c550258bb205b4936808514963d4422b893d1432032c9fb80c9077e44946b584f1204a0f7ca5694d30806111c032922d0af14096b0683872c4e578249ec0cb0bb2148c68e912521a63acc7cc91f52fc6015c02a82a512793dbeaf68f989ea301ec52585d90a3e3a3606591249b17362c2f14c2f8fa21f646174c85aad215e25dac05522312ebeab68afe949749b45259233055e1764291808501920fec2008d431a3a3acc8118fcf2fc64b64ad59135176a0de46424a4b8196021493683fb1a8610041578d1d0bb2148cafe8eb31bb6408c7e782252fc656ac7a181d515651c564be8de6810b032c04242398b8e4dba0b1cf6f1ea102165d7926d077e0214a3f864902c628f48a8871703ee3d620b1c0850c9251fc5d780c924da0efca1e873b02c63a3438b81f7046a08e401a91252c5a4ac42bc4325877e5f2a0b1c3bf07c65b8437f959d2c2a1894310838723be056c83b4085975e49b41df85d9010a45441ef816d019a100c0b191bf064a1cdc96285790fb20ca49774325975e02148a880cd24da17640b68a192f2e28f4064875319021b34328879f0e29058e0429151019a49b42ec83bf175e05b41ef84032f2e058c28f8d6b295a534c22380650caa0c9497741638ea635a43668a4b1f0652b4a698064810b2ebc064926d287a02147468163237e1f36b1685788e2b4e349c4901f204e1fa481241638bb205b404280c924da2ebca1e938b14324494278969f2c19021693680c9175e50f49c583bf040217642ea83e32dc220cc38186ff2b3a0e1c3e68a4703221d4caa0823709e2147c04283a303ea023c8f683090c5a05b40b194710ace019c7a494311ef2403c7d287151ff551c60b18567091550f61df80cd07c6100c13d838703ee51c2922c3e32b3946fe9228ff58ca63202746d0a10ca246fa6c5c91920ae3fd46c54e719cce3a340e08e709ea33d440e08f94a5770f7c8875125aed650f407080d91ae5434e869912525763a42891d123069d071e0e38ebc975f49b41578bae84f70334a4c827a944306ac51083a496972d145a594e116a126461f082a9077e12d44d98991035652b2972c2a9136606ac972559b835a566aa70d4e12705288616781ad1441588e3ba8b78ac3f030455f4c2f865230bab0ac61f2e5d583e222864b0af147162c591c4ac1b55e45a38ab2ac07167455e52a98baa4aa2ae6c48d090e188c8b452c5a4aa4b148b94cd18d1e2aec0368cd11ba9572e0a08f16a15717e485555b595ea4e24576934b1605569e0ee81e11b5550c62f1943101c9566e3ec834aaad314cc3ee40758a5a5574aaa8074903b3d0443a881caabb00c40168550aaab014c02b93769feb4e247fa94052a132db482c8b98a9a704c4a5654d196022baca028afea86b14cca1a54ad82da5236428815b025e5a9aa1ac7d12af54e36284930d89fe2d4a8bed1b5253645f27abc9f71ead4b665b780c116053d66ba182389d7f3d64aaa81db1d7d4a467b08804a37b374c71980db1f25328e1d28763194615da8bed75f02653e86a568fa09eaf3d5c7d381c11e6544968698eb29ec312147b0848c98a7200c6298804819303249394f7b8f8e06343454f6180625c02795d6dd224a072c0eb8f2a84a33dec1288dbf039a3d828b8cb9f1fad4496b758f4a95270ed45494e83855207cc1df937f1a2933ee957823293a7569c57e45279826149a49cc5f525211b6696c85788a4f55e45de40c9a4da0324bd694cf284a17042b193d9261a1df47f086c50a4e4244222848b1d0615e2293c0c9299e5b2c29340c9a4da1b6415784eb01921a144e98101176e24ac67d8c990ff615e49668939088e460267dc3e103e60efc68a8235014e57fc8c08c0780ba440a5dbc3e103e60abc1df95d3096a000cb5e8447091a440cae649d3a4da1b6406490bf055e13acabb80cb180e212c1c089d32c4e13c45db8cfb22f9301e93686d901921a1415783bf180e100c6a78805074232649184c07a4da1b6406580c9217e1a1415784eb2aee589c89285bb125e301c8b891bd220613c4504957922f928260358a08a37b24bc2dd852d088e1114238854f0aa22f840878bcca2fb2acc6838acca2e31a1424684451901301e296868522e601cc02b857919321fd46038752a24b589c065868519f6523464084f11b1650d4683c3dd2ab932063a895250e2d2fe60608b62968f5e542ee891711da2afc55e8c811599032693686d9055e17640648101209a032c1d0979d0a3e341c03d976a819301ec93686d9055e0efc064840307425e7468385d90a3e56b4065976a819349b436c82af09d6176403d80c9125e2fe428f8b4701960f844958e850af232646c9c7f70ea52fe649785bb015a309493089bb25f25a64bf64b478b76) (ReplayFast.packedGroup 6 0x218448e88551232415c47180850b3a553c2e094010d4628fc9d48ae9013a5606a998b6ea7531704a0086a3010a16749d4809d2a6641e251fc59d24e6246448d8847168e0ab482b891d10aa2184aa785c1280250943b383c12b5a0d4436486a307c2238c0428a3d14a207e4ac08ae90b9228faac0c09d2a0255c6a998abe947f02145728ad115621fc4bf286a50cd603f456e8ad7048628fc0595569830e3d22aa7c0850b3a4dbc2e4954f29c24ea4a2491471729553e2e483e12633553c1bd82c72a265c14a80806b15ba2b94573837926325632aa7c5c90b3a42dc8a39501159542de5728ae7216e2b42a89cacb228e2ac28bbc3e522ed29f604e8a7c9ee714242f149998e0a3dca283c9990bc617242838b92a8cf06bc13b44f589ea519aa70cad3228e2cbaa69c35d1659531e1eb8b96a98b5efc5eb54ad8b824f645e48c86a59f0df496749998b3a177a3d3c99906da1e9aa54d6ad156d41e683c8b6ea8e32b240c38ae49da3061c76854678a0e2da2a2dc1f32bf229427fec6f3050e3ff2861d5a3003534d68618d34a87b518404f9702a8072b1ca808ae29fd31704ac04b47968e3fa457953c188023a7a4fcc51313f22ffa89cc5c916ba5124503940516422d545858117261d3fa65a391391a3a176429180cb1fd22d4a89ccb4724da4f0404280cb16a62b645b080c1050a13fc2ea91392d8e3a429e0cb4720b22d4a9c6cc212f5a3ab25a3c509168d30ce2ce8c32968f2d1c042938d159e178c48c90572ae14ea6572830515a5498e04e9262a71b2d1c04280cb264b17c4992536f97324f5c574532595b6500c5b652c58bc24ac62e385c916dd47b65c893d715c5477e9b98a6ea37f2c342c28b62a26b2e6458d975b17252a4e1dd8a92a1b72e5c5cc90b7163541e6591830516d541de5868b6d216e2daa4c2c9851b7d41be02f81328d3f1a7c24f50258caa56f2802c6ad0d622b9a7f9c40115313dce33d875098772b8ca308a68968f14245a34bbf8bb2309a5a3cf730b3a021493993d9177e17242f0891d10aa2d1c567950115652d1e2ce85c90bc2247442a891720a64d7456d9501168d2efe06585d925b23acc29187451d223fcc61d8297177d3fce1428ae8955f0a141498c688d3f1a7c1d24aa5954a2a2437d8aae947f16e451f4f7b95ea1bbc5814f73a4da56042e092728a4f0f2c293481d807620727a8c52d295107b61bb81ec84270a7c10945958792436a2c7c5950b1d3356a6394c4986333546184a4b9496589a11cc4f504713d1e7bd868e85fb0bf4b39467399b219ca384c5fd0e11279e2e389e68d1b201c3464f1b87465f622a2c3df0a89202e21095d4866f0cdc4054ee9810a2b7a747c4751e8d394e15496849b170f947f949b7877641ba35bc6130d6d19c630786708b1f163c4db4d3b86ca516a69ac5a10bb934ae1e78d3a8c0b2d7452f860516c134961ea8afe9a0f0f541eb8b0299f70f5457e441b88362802643c3c9144a206241ec3851fad106e46c86ff20f10a8e15195128833106c20c883c9867451c9eb86b50b0e4c9230acc33190e18545434ced813a0a14b64482987ba1bec41484e70f524ea2141c3ab05050c162e48304986333b463a829f186133b61498285189d33a6aa487910c1107f624e81fc99ab0a9c147829b187106760ce8039006a090a668c02b1ca5020e090808304851dfe15483bf07c2100c0f9877e944307cc5104cad9d1e574a0c7c02f005a269c0c741bb9f4a3de40dd8f48985f3f3c2008f9894974b4c91683310af126468028ddb08c6407a49ec1d91e65058e0b18f428437533c1fd93d90436349241ac03108711a1eaaa955d00e50b56222867d05a90b9e42f886111f2246c9e085dc81f721440ad80fa85ab1f1c32e40c9881a1a1a042d26d010a0efc1f095e505aa07cc064883505ce0e1c19580c924da0214af282d5077e0aa41f081f3106a17641738387127a009451d95f92302466402e80590af10b9eaf283e1055207cc1df9503064a0b9c51d94b518dd24f6af284b50e0a0f8415481f3077e20d44c88a472a820e1a494c1df03a23d2a41ad10f2ac20e1a16ad26d010a579415481f3077e176416a877f82da149e61280ad0efd0b569368085055217642918d1d077e0f840f082d52ede376c1a691811dd2016478d41e183e65af40f042d5810a49b42ec8523055244920f0c1f32bfe33ea0d4c6ff2489021606585d9010a06a452581e10a3230ba0f0c0850352176493680c903c2292c65684f1299e0efc0b685bf015a384c02a8cd108060e841f183df05aa149cb528929106a24f2668c1e124da0efc2ec80c9010a06a40b685bf1c260154612802d149632b424194cf19a20e1cbc991512d4a149c9748f5699a328f417b943d1eae4fdc2934cad8bb230be65690d2949701ec0f042ed83664e2c327874a83c3032c0d480850bb232b46b541a98bb205b493682af010a533c2ec80c903c2292c065840105da149c22b83bf0b7e30941fd8e132bd6111c02a8c2f1e5633a495f81a8985f085cb3992f92d4a5e4a0d4c0cd1d663dcc81190052b925f8c96c86472b561bbc0d44a4b810a49b415785d90192032c525840105da13c40b680ad1f52533c2938379271120d669592d885db0abc2ea83e322a220cc41a8ced293205b40fb82ec9497032c15785d9080205b40568fa92bfa13fc2898c1306f2))) (q (ReplayFast.packedGroup 6 0x45642948a29203a3e940d688af0e8227dc2498abe837306e4a80976281cb1ee44844081810216742e485df1232415c07286e323da40148194249959e451c58040e58b3a005c11085c90bbe245c82993410a120204a70891d10aa0f04124837f2b5a544ca808ae7159e0f74b3688270f52039456882c700ee10544c7805f232a5b92072c5df1232415c07242498b3a005c11085c90bbe245c82993410a120204a7083df1236211c430891d10aa246482b931883733ec457240e5876a09244064081802e08842ce85c90bbe245c82993410102138c0dc89f501ca2cac597908f160903964fa85090b3a172400b82210bbe245c476905312320dfc0728b9109ce2db2072c5090b3a17242ef891d10aa246482b891720a603949f9908f071a209c37484b50176004c55a40e583e60f841e080170bb22c541da880f0d463454047815b25ca0e9405d82cd01ca4c2c03385da837302042848017044216742e485df122e414c9a0889d165606e4576489d802e088404084e30a1216742e485df1232415c1e083df06fe56dc57e8b0125ce1ab416388092bb657643b38a35234601dca55841489c716742e485df122e414c9a0891920ae08e42718c3b16562cbc44e8b2c9877579415481f307c20f040f08c3b12221ba4195802498772e3c8c18ac889c7246482b891720a62bf4580889d15fd08e62089679171d020600b82210b3a17242ef891720a64d041e082af010213ac11c83e1156e0784251c06b1bc508e62e485df122e414c576935d164502061578509044216742e485df122e414c9a084e307c207cc11c8b2f026e2cb425184f312222c9458286e92a7a24bc1648080847307cc1f082af122e414c1e092bb047224443748025035a291c68a80a1144108e61d383e1055e246482b891711da0f042ce8b95162e0ed440786a31a2a02849728a2101760094374823916d5138e284859d044217242ef891720a64b3c48c905718764e241ee87ad1602534457a89fd09c60dec163876723162bda44ec89d27e5176e2918d768493176c48d8861123a220c035828b2fca0db495182dd0492078a44ec38d27011576b4a891689cf124c377909d09ce157444e4cf999f21eb4666530d8e724f62967d34115da59e459652c58f622cc28a2c12b29861eb45985139970e595436486bd146944b64018349068e19e4ade4fb1acf22b3a61fc7ad2cd930ee8968bc727022d9437d8af8978f2bfc37d8b6a8c0b0dcc1b48bc683271f2c1f283c706fa362c1639549259e3a1c8e98609025e31fc44a819300360c0c0fc82fc89eb0eac1d48c3e802f176400b8170841f1814599414b80d60d840a540179f6230ec042820f002e17642e48b5b271a2b64b60851316be5eb427a8b55222b2c2c3528abc987730ec7d8c085041e005c5ad8b6115b2144c2f1891910d6415ca1d8bff14be3fa45af4c3b810a083c00b85c924e62d6c5ae8ad92d82144c5af85e3186728fc55e479995b253b41db815516aa03f43cc930e968f061c4f1c2971e65083e00b930d041d27765ae94491641083e1078b47055a040400b8085133b2b645858abd00d60a5c0c38fb0860b297c9ac8b0a841f2d1ca8f801716c22d1c93983c12b5a083c7568305184223dc1c34305a4e62d1c00b8085041e3ab4a128767078256b41568a3d15b22c2c55e829713c5083e00b8305133a49cc9ec86c90d4617242f0891911162d1c1e095ad055a0f8400b8a3d14a207a44ee8b0b157a0ec414b8187041d2776042801715b126762e485e124e6246482b8085002e2b645af89dd2f6a22163b39138860b2d741828b20907316e4a2e89bc853b1ac414e8884861f0c3c41c4885875622141c9943c930718a431697d48b7714cca3e4507852e267227ad61302d912ce88a9674802f176400b8170892b2b8c35a8b90802f14245a3801707d2175404285d926ea12cc24a900509ea0a7cb2c974e89eb17640428017092a2d1c2ea9375096655dc28485e3123a2124572900526f62ac2259c50915c6178c04e8919186621ac5c88fe9187512567f4816c854755dc0b840178b7613d428385bb010a005c574809d018756245664017810a16742e485e11232248c47188c3002e030c151809d0d620a7ca99914516690a8e2e485e11246230c56a82a31561030e59d898315c5005e5a380850b3a17242f0891d1092215448c88e311161f9c11f9403002e0274a8086b1053e084407593992a6612cc073872f0e66184403484950185005e042859d0b92178448e8855280616742e485e1123a21540428ab1054a01ac0759263002e5f3456d40178d46005c80245078b76141c2dd80850b3a246447192c515d22e4c04e86b12b014b16284891d10aa2464471859d258a4ea404e95010d6255c29d4d2c5168e021448e88551106212448d8861108e14249b7c23f21014b1604285bb123a21542849402a1032b940488ab0947f246c423891d10924dec33383790d4653122ddc59d0b76142496245bb947e49cc0428b470bb2246448e889f20ae21540b885090b3a0ab408083c12cea56b41a885bb284e50943b38f732a022adc55a8c01076242027b9cae915a22ac456e85c90d4916ee284859d26de1724a8994e12a020f6c5738ad129ba16141da87a915ba203429685bb0ece1fec82d854f0d0a19fc08a8434947f3dcc2ec81710a1249cc5a3891b108e) (q (ReplayFast.packedGroup 6 0x217650c83cf0b2a53bc5ae8ad916162af44ce8371030e23023dbc081028e167c5af40e5a68204ac07244f590ba052a0a3c7b724e6051c040886709ea584c4428aac89eb219c1eb85c901025b2c27a86051981219e1e78081002e219cb0982212f76245c8298b3313ba2d741bd96792b5a2bca433c081002e0f3c2e082212f762ccc585891b14320424423881916421d9c896886716b9051e0408b61028e0f5c2e4808116be0ebc66083731579234e00b8220910b3f943d68b5c828f051c3dbc08116c1051e93990bb0102005c44282212f76245c48c905320ae4d044fe40458a565eec48c88f90a7e246c43089171202414cb36935d0f521edc96b890d024e234c7448045028d27f600b8b3316be2c8408084eb15e62b64b3697b50f521d9c03b84152dae4c3a442d2730102005c11097bb122e2464829905716662d7c5ae93810f5a0e3444289fca177020400b822121762c2cbdd891720a64d0459090db225b2ccc56c837f157a0db40c38f3d00d65a2286dc4eb166542ee0408b0b0102005c11088b596be13cc5ae478dac221e32162c3dd2cda22d43d987b70589310e04c8c42a16f0ab451e508f83f2006a846d7ad0015185e1be8616a1030da41d483eca04b46a47b8902525b93b060818ec0a0f30efc9aa4083a7b21b244cb96cb07820f8c88d8703211a26e451492bb03fe001404150778f8a46a41bf84b320c31cf4401502199ba059a69ed11b0e06423416b8a29221e4a3c69e81fe9f6304ac58e4f81858e0f9c3e2837d23d244b27b9c2812ded254e9e489532c3133b609587b920f933961a382cd02691e361e4878d26da0df41639060984f1de4bcf4c0190c208e24a1c239159519564cb89430d92206a2eec017001516761ea8cc08a131c1c8d495e2849352643888655082902de1bd929c810317640b8859d155a14242e285dd1236211c48e88551232238c04085d9016e092461383c3132e05b4a1293d915521d9c31386a3180247a4ad687a906a21fb4572953516d5300635180cb18022bd4a9a8ace98033004a808ced157d30065728adb1a7603045698c011d652ab600b8ade849302dc12486e30b3a005c00585090b8a177448c90570bb2148c8f690052041092600b800b0a12171405b8081155a092438391e923520c2c00894e0955b176405b80170016167428485c50bba02040b683c11236211c430891920ae238c556870723d20ab4ad687a906a233944f094e10472544a672c59d20ee42dc04e93d7289e2e5435193af0fdd2ab600b800b049314242e280cb264a092205bc0b70bb22ab40b64bbf943205b205bc081016e14245df4cb980d65b9a05bc59d1dd214242e285dd1236218448b88ed077e0f8c15789d70196339465c89e1016d339606582af07c613ac05bd64d19ca02dc5598ce784722bb205bc0c1016e42ea672cabf04722c8a4ebc9d7272532e677480cb0b3a14242e285dd1232415c83b85f129a1165616381170b2a54f261dd4250f2e4f641de9089147a1a64a56873922352aa69ec85c12ea2189c3848a2a83a307447a44a9199722a440838aa898031cdc88d431b87b20c6a10bc217134d28361b08f1082fb0f9c1e282c7074a07d4aed837b2cc228340be807700be442a4fbc37913ed2f4e38396e123325f0a556c5d92d962ab24fbc91b108e247442486672476522c3f7490b83f245da484cd070dbd0b16162890a85bf0e5416f44e3a31a5d5c09041b990f60482040d26d010249cc00b8221037214242ce85c50bba247442a8acd2a022ba20dcc01724e608842ce81b90a12242427189f5002e242411085c50bbe247442a8b93159a4b6400944e38b3a17142ef891b10c2139c284859d13ee1704bd697af280250943b384e293ef16742e285df1232415c89a4909844213ac2e285df115f246c43084e7959a08e4598431b86c20c6a0dccacd09ce005c9398221037214242ce85c50bbe246c430891d109208e44578ce519c228fc9bd86ad19cd22be1bd9143172d139e00b9273044206e42ce85c50bbe1424566891920ae436c5cb8a3f172506e62ce8acd03720abc2e285df1236218411c8b9716620dec1d38091160508e6095814a837328642e285df1232415c86d409186f20a2c7c04081a4e606e4b96891d10aa1424040859d002e088404882392c265eb4a1287671ee6540460091cd158108e600b82210b3a5cb448b90530472247442a84e727020e341c9972d1236211c430891d1092220c42a891911161424a0182132101139e2848ae52a022b22048c1b9002e0884b96891720a64d0428480810b82167404896132f5a5004a12876709c65ebc45744e3855208b412180fd239a2f4c57b409184425cb448b90532682246c4238861123a2124441885511da2464284859d0b92024459584e720f1024611083c107be02440f982a925ca5e1495d80bb059a138c48886e9004a016c0d688512639138e5c780131591024611c8afd15fe02445de41b9802e0884b96891720a64d0448d8847123a215448c88f90a1202042ce85c90bb22864a1293d90ece06e4b09942709c622be582889d964a176e08391cc89c714242ce97af06fe3dcc13f87451f9e0274a8080eb2f1e2b020dcca19284a1d9c110905326820f040dc95ad06a2138cba68b2c89c70f04ad682ad07c228649ec86c9284a1704528946303f21af42eb849f0b2e) (ReplayFast.packedGroup 6 0x31ce2cf859b191531665808afd13f22b3a4f2c9e522dd2e9e57e85130bc624644358ba714ae50eca678ace974f2bfc57e85130bc628fc5594985879257c24bdc4ff15e9085e10b8fe2926f28f4468c7df20751aee4d18209286113f62ff96f489df030402744ed8a3231ca24bc513196d110e5cf898485b325ec95a8d98809f13f437985c71e52245c48e889311da21245d384ef2e9e093c91d873109da013c33186650886125c16c88d107b224dc62c86baa28f1a04acf514389fa1bcc143974ea26b14ac2b2c12b0f621592427c12b0f62213c48b49b589fe0304276489b87b2160a44cc51913690926124869d0a89160e14281eb0b8e030427f919f113622642c188fd1fc5431603587768f671154401477789fe03049078fe28def0d949fe404587ba167c73c86f72cda1ecc3b38777274203f402246b389fe0304a1942c58ee247320bcd2a10ff5055628990c5287503be1ee81eb076e1684a728e792cda27ec48b891912461bdc3dc86b3115a21ac0bc82c501de0552897c3af227544b60fa91d0996f13fc65b46b98f7e5cf2148c3ab05211a4e34986b89ccb3c349c58efa839b07347325115882e504286dc19f273542ee1cd925ca15f00ec21a4cb399662b82851d5852e01421e0308134a10b4c0c8ff87a4a0ef2b846598b1297af4b4c79248b58ca2182209cc1390f4120ae001811a8daf475c41543f18dae1e545eb4363875222d41f8428da7c60a341b1459daf7a0dd42ce50758f5a4e041bb934699db17346764fe5932e196413b4ec183d61eb47244ead87364d12744c3b72879275e1d289d7024134f61bd82c72a8e1a24b32864b082910362069168904b57744124d1d8a5a27aa66bc52d229526c6471940d0485267e4d8899f0d861b543c18181223533060fd90ae9967061c5624c5f87920fa43cb8c5e936351e44cf89b10f2a1c2c88d4c8f991e1b0c36a94b122fe1e144cd4c8f8b7a5894a3c8d170f2e1c2cadc4c5f8f0a29ec0c0910b244606b45124a7b8b7a3f0c9118a7a98b70fa465a8c5b191e0e6c62f81812446182262fc77d225d316e2fe870b19ad30ee36186d514f530ce1d28269069d30861ae8a7098030da48439080955b47e41a7419d879e17049ee819c95471eb49a39678932f265c8f493750b160492538c3d718b528b6a219112943315e49668f83103520e62968838942b0604a0949fd879a26f436282d693bb14ac51643638de20d8a4b8c52b214525be1eb8c5f270122a62e594188bf7142c2fd48978e0e47a43e0957e86c725c444b896f11520d8a4b0c2af03e60f841df945b18aa25824ebc00503fd0a262d785528497092c45c828887df19fc366875285130f5414483ee933b1de41174953a2223692486ca7b2355234e3c28a288bbb177422648c18e06285241dc4b5296a20ea40bc3bf13ad0c960f983e1055e0efc3688817064a48c204fc09f2dbe518245ad08505c9219e2d586b1013e518499793cc90bb331ca058627078616cc1f082a903e65794bc2916302d20bac9648c5510773b0c74145fb8bf615fc9b1482ba5e608ea3dbc38b22ee0e222eecf970bb91e668998d408cab07cc1f28cb28bbb194c87482768b3b199c9d34599891e193424345958c4a0c22221c6610cca110a2c0c3cb2725104e3e1860684370cec538420fa7b21b24b6585c1132e0f3c1f3820f0caa34f2041cec126b102060418081002e49cc1108137110a3c7a10bcc011235083e4cb8c87012317d42094083a4da020c1bd9273028e0f1c844820f0aba02442ca8c3b04360312048c147010649cc1e39089041e15741bd80810bba2d745af8b5b1d5a5eec48c88f920ae2ffc56c817d074e1d9c5798f1b16aa41fc55e80fd042e02422aec37b0f8a59d48d497390d3a0922107c08306f6051c0408f811fae2d741bc8abc810749b41079273028e02040418d1d0bc615749c68b5b16ba28fcb01455d828e49cc1078aad010634742f1891911f21704ba88767079e02045858b5b2f3e2d54a378c3316b914f6b0095bf0269020e2e083cf0caa020a107c0170102157429e8b5b1616083c599453d8016176429e837f1a3a148c7e78b0b06da2af22aec1470102005c2ae8b571d5a17145af853d0f8a47a45858af316660ed41b4859c8abb051c04085d9155a41dc29ec8b51615104e381911a860b0ab43838952828f02040a38b6081cb17241ed87b901ca16049f44147828e0204b348b32841f0da441d41478102005c0a38b5701021724107858101ca2c82107d7bb0aba2c820a3c20f028e0c14209808116b61664610853d105516662e480812f76144c29e8b5518662d74b0991148a7b020448b90532f5a2d743d6909d16a5104e4698305841e051c0408aad16b60c142d08a5e860b297cbdd89171232414c4358413060a2bcc1d38798841f3ab40408147041e1664bdd8b5b16be246482b87b716660f5c29e97a90e3e39e23dbc0812f76245c829841315e62d7c48c905717fe2b649a08b21123a215428992e50176004c55e4599802e0884107caa3028e02045568a5f2f762d6c5af89171232414c43590572682104c182907516422bcc56c83a7078a185c107414781022d843db814724e61664a138c208b3349cc3db8147002e020411085991842217459988670b2a2d74a6d888582562c82433cb5d24be2c2a42ed40122aa217458581091641)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cbc2cf8830934704ac7888e6306c2587a418cab7218a2c8a3b6cb7517fe2b72277cb2b17fe2b4a143ca3d02fb0c0411196e4809f02042ec817d050e013c0be85d906f60b1cb82816c809f02040be85d9050e013c0be85d902da156c09b80812f8a045c3b6859f2f7613bc48c83b920ae203440787670d4658bca22807b28a11db65978b950eda2b9a359cb2d01ca2e5a0aacb2b01ca2e4a027c17d009e167cbdd8831058e0ef448c837b26e6455482b89a302aa0b1c2cf953d2316023c3b397b515c60a4c3598ada9063156c09b883113470204649927292e304ac1b282489063167cbdd891920ae20c45c78bff15c920c62cf97bb1232415c4188ae315a604ac1b28293049120c65ff8b2b0edb04ac1b282850491013e0be80810bb2013c143cc9302d9013e8aa8b91009e455457382872a7a023c3598b6c84933c142008f1082fb02040be97c50a7e5eec48b891920a623e4124876d13461714b3c883116f6281c4b883b901fa3094574476d973230fc5ca4249810205f4be2853f2f76246447c891712020ef42e282490aca0b1c1bd937320f23f5c065876d1d7a0ee4ab6837913ed1596bdd891911f2245c480855b0102171409b8f1f0256530c5928a0712e22e9c1dc80fd184a2902124cb9516f22b2c29583790aca3f5c1bd8b2e82fb05f4124837b141a167cbdd8bf71fae245c1bc90532cf22b32506c17d010228342cd8c5917ee533c56f4bf7971e10445cb4adfa366247448b90530b3659e45c98ae90a265e045de424984922dec0728b24849317148d9852b122e414c48092cf172e1594598417d81020ef42e282490b3e5eec48c891b11f2415c4308847109e2b7c163837b26e61db40be8a6914c629ac3b893f914a505f6612817d01fa1d9c83f8b772df62b023b6c2c7100e2b745728a5512e216fc07e876d21112b7e2cf97bb122e24042ad8081026e2b7c5d3801116492e9e2e2852b17ee29ac2b28a5a95bf17142cf97bb122e240448c9057109e290448d886111f2309407e8adf16ee56845924adf8b3e25c4a618f1e94832b74572913515a5213e5ff83b91481092604083bd109e0dec1248b91172a34f4565837927492536bc08aca8edb059c64a8603251909262de9401049230ec3b6484f8ab602042e28137129a14fc5ca8b79165e5eec295884e929b16f4a6794011e3e1a8c0958b2b15a6450c5914017802e2b7a2c1cb9528922cba2aecb9315d23ff45b743dd87ba1bec3798b9287bb2e9c5b741558aba29a2027cb9115ce05545364017a4da0b1402783dd0b06005c97082810b92177c48c90572cda1ea4042957707022534bda87670ffd160eabb808515d20a1400b92e105022dbcabb858298e72dbc2c1d0c515990f76042801725c255dc5cc8ae716da0f7437d8582850314fc425897a809f49b41628281009d312651385e4906344ac5374281858a005cbe282812a1220c44d1cb9720b22daa418c085129a0ee42cf92b10bbe245c48c891d20a6415c42a97b5140e1d9c41896a513462d1414294390a1e01b453092151ed9268e9ae92d916a20a144d1494d95b641645744281810a005cbe285d907c645442ea88331a861ea437481a9129a14fc277828116d62b2414290c489df2b6c558828b21890a0614084ee929b16dc3cd842d129a045c0b642818772167c4fb837905024cc48628b6293ef2b0498f8abe89df2db444d8b2e809f49cc027808513ee13bc5718ae718922ba262ccb9108222e62277c5d9002e033406584ef022e5c5c68685251d66408c96c86fb174f1bc45b449f7810a0f8c2ea8ba715c62b9428985e313ee2ac25d3c5d5009e005c277852d2a7a045c550855709321e6c9224aeb97fe2b2a277c4ef15d627e45b44aeb8772171c7fe8a41971e281c5ba44ef97222e545b68b79050e13ba027cfe911ee28342cd8085009e2b8c2088ae8941b2dd454f8b7a809f23dc7f488072562177c48b9053009e2da42088b6e809f4d745c98b9716f64b64143804e936f0df4bac48d9aa921f0c46c8a010dfe33a4304867f0ff525ee2cf85a114d920c668c8b7a8ef70264573455d94aa2ffc536453f8b3e166c5bc433da5ba3dc42ae833c89d71ed43bd43e787ce1c4441843f7af8a0202162caeb058a49b404083f725c20ef4580859f12f62c0c2e484eb14ae290457b85b7136e177a275d2e11602167c1c083bd285616fc5068af92f76039448c8aed11f20f7c16384eb28aa59fc7f396e5159e2bdc07e83b90a5614fc88a89fa941b17242cf8381077a212c0428af7159e3ca448c9057130e1d9c50683df058e1f2c88592d706064b0c3fe4a0d87022bb41ed93e9138b1ea43ff497b870255dc7c08af915da04dc559812b14190fde5d38b030b9202049708b010b3e2bf41de897b14ae290457b85b7136e0fdc57a49b78b92290457b89190c2e26dc57c80e515d925ee2e492e116022bf41c083bd12f65b045678ee91926309405680e515ee03f40868aed239a0f7c16387672bb20c0caed821f04460bf451a8eb1138a49425d3c08125c255dc5808af90b3e5eec48d886115664094673497b8a262bf2162d26d174e176457f808102da5f145808c59159e3ba46498c2515ee25ec07e82c498b30ee44bd8af50b8e281c57b953d011e56245594ba7810249cc5d38aff18b23ba46498c250b8a31cc07e85df123223e4580897115ed) (q (ReplayFast.packedGroup 6 0x13e2ec816d28560b4c022857b02e20ef4032884f039615bc0e48d3d1482013c8b9821b08aa108c24541c98bb205c42008fd702da08841698045077a0fa41cb81c92f86557cb458199205a075c7a441c987d2096412f870b2ac238d460c81c88adf17640b8857b0802072c7eb816d044250ac1698045077a01941f49137284a22bc36a93f50ece1e1409b968b1e92060478f902d2ba2075c7bc8c13062204fc8e68bdc83970b4c022857b0bb205c4200806507d2350c647825f0ade3f5c7bc81bd039639cc7a4457b8bb20b4c022806502e205b41f483bd0806213c418856f0af63e92418c3bd07d244dc7f494250daa1e1417d968b0302090cbe184c709964a822bdc2a5052e2b8a1cbc5c52af20e5c2ef456f9826178c1cbc91920ae09565638aeb156101962ec817100ca1764169804504aa0b1c1bd8a3d0a8a29040b68257131e45cc7f382eb93ee3af212ac0650bb204dc3ef8f1f207605b48a28220821b1eb45f3406585a6011403283e1077a176412a82c706f605b47f385bf2856059c08682eb068a1054993856b0ade424a175c25d0356315a12ad27328560b4c022806507c2095412e8257123e303412890971fe5095693982d3008a5c74a158065077a10041cb923f04aa0bac2bd92bf0bc515ee48c90571062110c0ad8fa906f20d846238cdf17fe338a175c05f066e438cb72425584aa50ac1f083bd05d633ca1cbc0650802213c939942b0b7e0ef41cb8a25257e01cc02b962d05a601142f1891b10c220c4033857b01fa31a22bdc3e1077a5b941d182cb04fa15e4853857a98d3053460ac37906c22cb2512d62d226e20649fa86c3144a583c7958c0d9826178c48b89a7a0a6160a1cbc0650802213c939942b05a60114128883108025c74a1585bf07c20ef411f913710324fd43618a25088a0e5c4d384c709964a24244439788ae156c6068fa885d70f841de825f04aa06bc1cb40658bb20ef4169804507c205b4a158a3d0806019449582eb123e3054863805b23b615e260ac1c510610bae51e83bd05a601141f080650bb205b4a15891f0b7e100c89b88190ece0bec1758243074a131c88b8c15257e3dba1cbd56124460e5a2c1c583157d305660985e3122e246c8298847182a160e56694a9158d0196169804507c20ef42018a3d00ca4d0c13b81fb0bb205b4a15923f05a60114643884f285616fc4188583258e0742427c5d91419160e863892905ee066431881670912023c27885e3122e246448e905320ae21542c19183288e31a22c1c5c90a7e160c277933f23062e3a418d79510623ca448c90571596213c5584c878b7e44dc40c8c8705f606bc1218e13098e4492032c3bd05a601141f084030bb205b468c86e9147a01941349647212e4a24494957918262b344f68ab680cb0b4c02283e104e607ec1d183bd080617640b68d192e3a50ac1a88d332512429c38681990ca6375c1848f5701fa5e544188f29123621840a6814900ce049c0324d3387c209cc0fd8e590e1934662df913710320bec12184c7257e407268bd34304ee06bc41b4c15982a305c37b8bda9a27362c3c8878118fe20dc5138a3b25b5339e2309006996f03bc3fd4c95906e55fa645d1d318fd32160f9852698e731640ef8c5f9bd237442af8d8898b340fc808855f1e4124f614d8baa83a307447d24929927a24a4b51493d9f4e24f46d94c3f805e463a0e4cf790392378a606cde31ef2403c0e490ec906320c46064c1b80f6149468693d4983345cc039805712f507460e88de285b714644cc8a2711320b6a5fbd08f2ba52e9e78b855f1ffd2e963829466934f056c7f389a72d7e344a56fcfd7027e3bba128c251258e2a62520c2c7077a43dc8b74a0d8a4a343480e49f79bc627160678e4692f73c7c807855f20751c8eb20897b0e3e1c8c814497ba05e1ca481548af8b7a0b1c62f96348ffb3fe42af8f1282ab5c5c0aa87fc9063306c60c89e717491ff6088801a872f345c36a8608867b32142ba430f8dde5d3a0becebd201e137480e41558a5a34ca077c5f90bea1f92072cec71b09013e51e837b058e0f7c1de8077187a263c0be4045810249b41628017009e4b841c083bd0ab6176407282c701de0114457967504fe05b4a2a942b0a7e5b9461e87a92cda31ca022c0ef058e02049708381077a156c02289ad28aa30f44bd87a92f763164b3691df1231011607782c707be02049708381077a156c29f97bb18b2245c48c937320a601140aa8a6f2c6629a20aac2c7070257641ef83bd184a576c51a8c3c808b5eec48c90570eda01145c98bff15d10116bdd891920ae245c8299633138e2b8c02297b481df0ef47c0833c81cb020493682c5002e013c9708381077a156c2ec883113460554457830f0ffa039452d8ad301de2cc2072c59f2f7623f448c83d901ca2ba453781eb07724dcc15d83968ffb1e4c1c083bd2a7a045c6b38307073e0b2c20192b72aea17d43f287fc915f0abc82683a12f3a05b2187c59f2f76246482b855b026e0c3c5698b312f6a59b43b389c4861f167cbdd8917120224642e283d901ca04ac5bd8ae920fa3c440f583b9061d05564d1859f2f76246482b8917114e0ef40aa88af08222cc40958bff15d2324c537937305760c6c56649a3965e03945cc48af82aa14fcbdd8411115d20c62ad81370102013c970838107c627c413f80cb1346) (ReplayFast.packedGroup 6 0xd9e7ba8f6308d2367a14ad41d073e16ec1cc87c31402286496687891031027e14a8367030e0e4c04f4a338e02314a518c357192128961cd9788942b29540c38a52941b109caa849c39386340c3d88cce933b14ac4ce4a0794fe2a340c38a7293f31714794859b0eea48acbcf43dd87ba20c457e49f795fa2c04a398af2936b31b463b83d9199d171e2e389b48daf4bd436b49ed877a34f204fc3b7013d27ae2d2917a939b0ab45e949c38ab633e2281d7c90a0527063b99160935f169cb5a48998d9622624d3c5a5184d268e39a937093370f0cad640918bfa02422ddc7bd0b751c262fa870893070b14635404585a6011200bc2d3002d25f6052912c9053173c41449739386206a4b8c3a31959250e1f28a50927728c403e46a58b361a92173c59b05cd24a61d18c4a91bb2b2c35b89e2915f2a7452b484f997a061c60e483187ba3dea3cfc3c3001232d489b86c30cfa348a38ad7c5130610c2140ca7d1529082668d82091941016e02d82808e172cbcb568b6c8dfb189c3cf42df85be083237ccb9116ea1acc58a46b79632061c56546b39f7246ca354cb19269a2c5a350cb15161a279c58c455d8aba2c0a306cb9317fe2e621cbd3c9073a0e5a2f7ce0305ba38e22bdc65724390d4e1d483528adf0a7c2b2c6ef0e5d155e2fa914686a70d4c538417b8a2605ea29fc7ad258914ee41b86a08a7300dcaef4525ad5a2daa287ca9d14dd0a4652e8a6f052229a2275d1ed16b511be12183972b7e46021cbc7071fca5f0a18ac74527b10b2693190b515b10a0686388cb0c9e12320eac1d50e2a36fa0eac1d52cc63cf20eac1d512fa3d2a128cfbb0abe3f3210dcec304f9078e4e081f9213d076e8b387488397569c7ca81db1ba9071604d8c42809f17640b8804f05a6011404085d91ca60aa4642816c832756fc121404f809e02020a5ca3b058e0df46c58a45144e20dc96d40c38bb217ba037c3e50356491a027d26d009e0b4c02282ad147a49cc02782d3008a0ab41de8101032654f4047806f01862b945cb951f2dc22dac1108ac906a213fca61829722ad030e9398193022e54f4a15814b0b3e013c1698045055a0f841de810101861c1ca8f96e1038a5f0ca5a83510bbe1ea4aaf83a31236066442395b30611030e037819324e62cc457480c3044204dc4b882971599030ea9e808f022e5c5c68780c280df064c29c814b0b3e013c1698045020217242ef891920ae01bc57289cd165a0ee4bda83db13f62dac73c93e90c261aa437c84ea80df052c2cf85c90bbe247442a891920ae245c8299273009e0b4c0228101103e064c08b953d267a2b4c1dc97b513f61d9c351806f0fbe0884b1787ad288a2c7c2878555098a406a037d53d011e045cb8b8b23163e13fc0378ab6832749cc0a5804f05a60114080819303962e5c57483b916f64ac450341cb8b3e547c2b28220832749cc2df814b0b3e0ef402782d3008a04042508719047e207c2e485df122e246448e891b20a6415c46e886103261acc5bb8ae5139a2e0459683b92f6a0f6c4fd87671cf24fa435186a90dd218fc3d486b7133624cc49d86fd09fe072c5a6806d03be03f429d816708de023cac4860c83bf55940a641cb855a0f8428c874d0d0219ec64a4193a67a2c94abe8ad28297013cbe282d3008a0ab40808b9515ce052ca8f89e117062b2c09b8b2f052e25c20a5c04f2f8a49cc169804502022e541568a3d1732077c5979449267a14fc4b9811711fa5c5c90f8b4e809f02042ec817124e650ac0e5804f05a6011410d8b9115c6167c0a58b7f2f76245c48c891b1202415c4308251165608e4563414b8772167c4e384a105a6011411f95771096064c5c98b751656172479489fb07b6246448e891b0d5239e49f490571106218431f89870d6e24ec37e84ff02960c5418c8ac72b1201ac14b820b03c5052e0c98b2b02962b1a10dd2732856072c02782d3008a086c2cf828104425eec48b89191236240482b886117fe09442778239156109462e283e107020f1c163945523a609443b642818b3e0b4c0229577032627e45748ad30a2627b43778ada843750ac16980450a26086c5c185c50bc6245c48d890110c20a044a18b2e85032e0c1f08381078e0b1ca2a91d316f2094663f930f22ee468c61e81f900361ea4b1593bc8437144c16980452aee064c1408b99165e27b43778b6c83bf268c5c141cb81024b84027c04f010107261db97032f3507162e28a328317431cb2286590af1007e00f818a8147263cb7240658bca1c32027c04f05a601142ec817102da0ef4a9e81172856455405184011ab60b1c16581c900ca08840e5839704a2071403d41cb84be57420e4c5d902da013ca9e942b022e05c41de82d3008a028c2008d5b058e3c6c8aa81c9026e17640b6822102e210041f08397088648fc48f827d214e4a2495b8f2a83931764b8b8c1a814717640b6804f05a6011408b80a3141a071621097150aaa1644297879b1429028e2ec8171147a013c0b6953d014650ac08b81c904421f7c09b82c900360b4c02283e122aa045ca9e8397039652d41d181df04ee247c0e241df9b3628f41de90c700b648fc5178d170f360c243128c7283974a2485381991eae48fc49441c98bb25c5c2928d0d00f61a3c7cc85e3203e376c48b81df134d01962db852d0baa27ac2ab84990f361e1c8bf8181135d))) (q (ReplayFast.packedGroup 6 0x16843518a5528020a42105c0c51dd2144c008883104162b3c14f86192e9d082e54f8017818a3ba40088ae90416005c2ae8b9884170044958850e802f004458180c51dd22abc57480170a26067406592d9019a20c4a198e6f04165d3a062c2390102144c2e280c5153e0b140bf8a570bc6246c430824516025b045678c2501fa5f945594245858a004428985e31246230c4848aef122e414cbd68aff07ba2442062c011018a013c58d40c580222c0c11c80810a2605fc53785e31232246c82b8861018a18345748c2501fa5f9456640c58a26178c48e884910aa245c476801102fe29bc149855b0bb2175c0628b6e8473144c00882390b92091211cc239002e144c0088b7b1636166c08385e312362184bf28bbc8473013c11c85c50a260044122ca9f058a2bdc352859b177908e62e2851300222dec58d86b3169a2e6453785e90bb506eea398b2e834f069c52b40cf85360a9c57140c58b721764a7e86f3019e023c2e384210486124485e40919f6203fa008d26d002202440f982a90bb202040b685272bc902460dd80110122176406282390ce605b211cc04f0471031602781bb012249cc1228fe9284a125c1108767010203142f1891b108e2c5c69d8b04848b06ec027809104731a8456841bb85a600440488081037649cc7f4942527b2316ca6782210ece1b0c95f80c5026e08e45728b8f29862cb414f8357049108e62f1891b108e00441b88d3b0fda22743d49213137106ee04080110bb21dfc04082d30022024493983c10b7e06ecabb800b152a091428985e31232246c82b8861049e16143b682550f1e08e4277424f85a62b9c56586b7139e2372122c1bb2aee002c00882d301222e442cf97bb1232246c82b88610df209543c782391655085e4a68b94818b4f6436194250c4e3fa40088673078202441f185d914f6267c88d87a30c664aec167901d0176096461984c7237235aa009c1f3055220ea008c011058a004c1e180910102013ca6791370d462c54586914315a1004600980810b7a5d443b391e10baa533c04885d9018a5eb40b682210f5604dc00892bf113903161698081042e004c1e191370daa1b0c35194cf01220acc062838722361ba428987c52e9d085e0098081299e0b4c2ec816d033a004c1e191370daa1b0c2de9751299e024467e82b3018a0e1c61d83e7223617fc1918f57158d069e0608a60819f0a4c37994fd0b8e1cbc04784910d46579c2cb4013808a024400982c516322c542cf8293156a01ac3bb8b0c8027020404885d900260214005817f034e167c1da8a492f76246448d905710c2203440787670d46085c289816d184a02b407e97e515822acc2ec80cb157e29fcbbe80c1019d085e5348ac7184a03f4bf241a7810a002c0bf8b9114da2b2c2898c2506da01ac2f180fd224d05eeb7d8aca802706ecabb800b0b8a004c2cf81a702f62b3c06585f115b5069e04880cb2fc63af2009c1bb2aee002c3f3821715ce2c0414f85130bc624744248855122e23b44498b6d17a61bcc92791431136004c074824f0e621aac03481a6842f02445c841bb812206ec10b851311d22b944f38b6a842f2e3ca02896511fa5b145b441bb81222e445ca85130bc6246482b891d01222b9cbc08254819f12dc7594091a4e60244067850901960a0404040cfa4e602441e083e30e12033c8f48707055a4f44ad688970f761fdc0fd86090e961b2c04040cfa4e60244abb822107822aa402780810b7e2a5453880cf058a2c645868a9d156a167c862411f82563be2067c21706362adcab48ad281230fdc0489273102e032c83c8351055e020461286d324c202b407e92e30ea62e0c75e891b1c8e2184067814c812349cc1e0804f048a56b40dd8387010249cc1e0951f055a1c1c8f4804f01220c144e687cf1d86247c90e81fb05b6289c3048b09023e188c53a41bba4e60f0412295ad2a3e0884156870723d202040dd859f076a13ccbdd891920ae203c351811f0e9e14648388f491f4a081c57241bb809e49cc12283c12b5a0e1c939824501024dd42c583c12b5a0ab48f4804f01221f3c1998a95144e40cc0dd8f491f4a081c5d64245809e032c12282c50be22c32122d27307c609148a893f70baa1ba441987a917360ed44a88aff16d62cb44438ae4973749cc1228b9517362f765e98b009737454402780cb06e20e1c74f4245819608841228ebd160213cc5d7424597360914ab68eb309fe2daa122c37109e62f4c7598e9f09fe10041228c5c97a703045b64b9b9706246475e90572ada0304a028b6c970713c42f14929925241225a7ca270a32134a5a6cd352e4d21361b4884c931b02744c649ef8d0a14644f784210a62121402b80a922a64414b954aeb80da1dda54ec28b050a2ac254ad1a72636059a443c2bd07b2221a546c86d10c25f9253fd7ed2ef929f65fc8af68f8b0a4c14f82a517351e3e1bf91a90f8a1e3c3ff4a7380a604d2319d42527b2189c8a8899f0d8630ec3d1911b059e443c61992ed131e46347559553048502c611a82370c6607d401b84c5016113d60608e0a842f2acc5808af515da167c10b431b857a0f64095831b15962afcabc8ab1076a3f8c0f59486863713d418d4a71a3520dfc3e290612ce929463528ab094832d8c3528abe85030abc85f80ad00f635aa0e2c1c50501221e06081eb050a221a50cc2ab2159) (q (ReplayFast.packedGroup 6 0x652062c5d92c760744040804f0022051c00b80c50b922c5458396c1048a2b420e8c2070102013c58c8081009e125c93697ad162e07442f142078bb258ec040804f018a2c642e4804f01022c3c7948011028e005c105804f0102125c00881470b7e24744248b0728021a8c5688b150ade2c320e8c04f0102125c58a8a3f15690316040804f00222c6a042cb750e1e2d8a040d6690022051c2df804f002e020493683c1010a49dc15680c5076a08e410b89ef152a01ec4fd8f491f4a07441038ab0842f005c0088147010a49b4062808104920ab493b85bf009e085a11cc0c50b0a49b400b8085055a00440a39277078216fc0278add152a2d1c560421795ca0f0454a8ac928e2278a0efd4452b5e2514b17419580d60a5c6d940c5a4da005c04282ad07ee00440a392770b7e013c57383c1152a2372042c085076a16142cf926d0102172400881470b7e005c2ef89fb122e246448d86a320a6415c430840f101a1d9c062819504421db427796a507b62d2c9f4806d03be03f482d4195818a005c008814724da02141da808113f61a8c20785c90b3e177c48c9057021213ba062d26d0102021400b8011028e0ed44fd86a3081e167c2e485df1232415c4068767078216fc027821704720654b608ac7152a01ec0624239881e16fc21095172fda251426a4195802e00440a3926d010a02042e4859f0bbe246482b83b513f61a8c2078249032a0dfc406891b10c2201c1e085bf009e2b5c0368a9504aa01ec1b697e505ba363a10bc5850ed906562e48ae52d822e3a042c0170022051c9368085009e09145c88ae3257e093c5634085847249b404085130bc6245c8298195010a5eb4385419584720214936837f2f5a005c0088147009e09145738bf115961adcaa140858472144c2f1891d04ce02140ca821715cd065600b8011028e020428985e3122e021448d884710c22474424888310aa246444f905326de0ec414f824f157e2b24377938306e214341c881951575099e00b8011028e49b428985e31236211c430891d1092220c42a8081009e09149b78217002e020493685130bc6245c829891d10aa220c424891b10c2211c00881470442013c122936f049e2b243d6909d157d093e2f1891b10c256244bc97e4847302042e4823916ea041c794891b10c25f9456342398102144c2f18917123a414c42482390e16144c93680810b9200440a385bf28021a8c52085830dde208211cc5130472021404085c9049e0a44289926d0102172400881470b7e5004bd786a304fe0c3c520424f8a26178c48c889f122e414c040824f0762144c2f1891d04ce2ddcbc08ac084cf144c2f18919113e245c82985c9020e1a945208ac927060dc43ba93ce849f2b6c56e8ae52706041c1b88775071a4f3a11cd26d0102013c0088147002e088408482810a260914127829f047222745928b23165e1d9c2cd980b2f9908e69368081044204241408513002e00440a3804f048a093c2e4826704720a465bc86a515950a06110804f0022051c00b8b9116ea2cac11c89f9171d08e61bf85bf0012500465a85ff0bfa1f240d682391489099e9368221078200440a385bf009e2a54ab48ac913f22b02127c0810b92294456e4195ae2e0654b5240c580d60312104c06d09fe1aea062c1871b2d02a6133910e810300440a385bf009e005c054859f0b0a0ed4040927724da0f0415682810d1a0a4454a82c513de0314127891920ae2034407876720b6251410442c58022318460e884f13c50a46008859f256221145cb42818b3e13ccbdd891b10c20a0400884e68503005c15683c1002259d45cb40818152167c403801124da0a44774808125620a042f04291876a167c00885c52f76246482b880f0d460a44b608b928523005c0088147081e093a140c91920ae1834127c01115d102a6054824f00220fdc5cc424f802202a40a3952b1a0902a69368081002202a45cc8011049e5eb4a12876716622dec5668357020e0b9cb7c40a9815200445cc40a9809e00440a38017041606741408221049e5eb4004837f284a06b4acd879f1d0e1d9c093812f00f602a454c8243183a300c07e82e72e950a0600b83e10022051c2df804f0ab6093cbd6800906fe50042ff81ad0f920d1c11cc2cd0471093e0088b930bc600445cb8a3f159909161e581f3184a02b415482332bf2392a11cc34b07ca170400885d9131e14dc2718a4f0485082e0568d2f0db63452061ca19018652d40d581ad000a31bcafc92c082ff07cc1f2910f1476030e15583e514422862040c0111a6d01169ae8b62802f004402282c5160617240618b01028e161457b801714ae05fc7748af9159e3e8c5418af0802f01140088b0301862c04162824915fe161457b8147002e27bcbef8af0808b49cc00b820b20b2011411c8081048a2c341248b6b13de5f7c5a242498b3e17244224245808a46fa11cc0170102004493697c52a11082e00b8011008a2c6c0a380c31732167c2c283b516f6082c574828516de5b14575891916a2415c276420b802216145bd8147002e17647749131253e05c45b792d916a20abc036843d24c235cc8c38ea8818b004468785e28187020406180178022274c0628ee9002e17241058239159e5b045804239802210442cf95088417005c2e480c51dd2020411c85b7041609144578ace848b1724008841129aa) (ReplayFast.packedGroup 6 0x147432986511ec23d3244ec69522ce1c5a44bc8971d41226e3219224912f4d3c01d97d091232b7c78f41419dee3cd40a08d90910f3c547de81411b99213e42786410c863d9a427d0090c8e3dda31dc6370c7618f47b448459032206c8b18cbe90770f2cbc6403fa7ce00fa419d21b0475166634485990d1d20c61b983791a011c768c9871d1fbe1c9c7ed471da3261c743908fd88e3b1c748c94809901203320e6c1cd1ada39ec0df8e6c839b07346b181c11ac107360ec81cc88bf117c6ee48219bb613746b942059e8656541028d9c902f11ac67347458e8a2d6a407cfdb03823d72404d1ff24f61fb60bb93348fb3515c46b47cf8eda2fd23ddd24714151eae1c4935707151d5e1cc95f28e5b1cb46e187571b8104363d8810c8f3f0dcc1bc836119991e3e7db8fc9094e38a23bfc88516ad1dde5ec837306c233223b6c37729a51d2e31697b88e8b1d1463e86f31a3d1d1637886ef18f11cb66e1872d08ce11646e7472d9b8e11847f6470bac36122a384c5d3074207cc0fb936926111be61bb86eb8f5a0f5cbfb46d58a5a14d409046cb87ca3112361d003198e1e0c29685d10b6650042cb84b92d761f6473e84450a411aee2d990d48d671e4cbe8456b8ad6326c2cb46aba27a48145d946a997f6509c09046a582062a34ae346a186ee2ea2346c7710b4a4f82051c3df06fe0ef41638c3d01464b5a0afc39302bd19ce2cd82ad01ed18ce1f083bd058e322c18142df90de21b444788a105bd0546075904702a11866285892c8c1b17d4b4740e581ca3c2a104c2910411178e7b58eff0abe3df2032d0eb00c9167e8028ad90d5e2d7a24ac49516b514260958b2a83ff05a41e085c110361af440c97c503fe090c1fc9601251a0e942cf837f25fd07fe1e085c110361af440c83f90dd607fc1bf97ad2996275a0ffc3c10b82206c35e83f90dd610042cf81ff000a1424090459f88020fe41e085c11032206c31391630f46142627f83c10b82206c35e82d702d2067403585090bc6167c86089828bc70a2c1278d8c8a1301ec2f1867b1ead139e66880c52aae04ec1218121033a0f042e08e13123e183407b881b10321af450b8ba50a12167c4c1898d09cd18362e083c101ee044c40d88192f8a5bb43a2813b1c2601ec1218057252612122f4ce690802399a2f1ccd1247d17869948808810f337404382e88bbf1ee437d8e49072a0c7a2edc3bf055e57ba2ecc6230c521d4a2e4c93929090e6e1cd951c8b8f12040188436847b196c11e45c5805a247a008c0111965145600885148b7b00448fb45a18022332a2cfc011186d166e0088afa8b0b00445b945838022299a2b7c01116b115760088b288a870044589452780222e22289c0111881143e0088ae08a1b00445e5450980222ee227fc011158913ce0088c2889df004460444ed80223042273c01118f5138e0088b6689ab00445c5449780222e32208ceeb1da60704765440faaa2111c24243f780c2014c24443e780a255ba1c8c1f32f06425218dd035227e40ea13cc83704f10c2e2d5809b1eb506ce30f9240832f0eb491496c282ef3e7c33e868305ce06cc9c88685063605dc5fd830f1226372c1c882b91a4202d40cb84832a8a032c7338df319aa0f9c503417786361a0c17393910d0a197c0bb8ab315fa2c045798aef054a142c35685a9227a05a43748a570e5a026c57a9539128105de1fb8f9f0cfa1a0c17381b30d0a05dc1738ac70342032cbf18e8082ef0fdc18d8f9f0cfa1a0c17381b327221a14149840f082244f45d995770dd21fdc005830b14a62afc55e8acb0b5a026c06085cb1c3a1ab40bb430baaee002c89e86e917663e7c0d0830b02560d84732441181960adc55c95452b1d103e149831b0d060b9c34281690b6a0adc6d28483019655146b2806b15710fde3418685081e0b9c7cf83f715d9103e7cf8b2a87ef0c6c9c8865f1f3e2c8c7cf83f707c62c721fbcf9f283a002c2e58b2101821bcc28082931c3a23b449f872d0d5a2cba1f3c09901362e821c8c5d3061e509454287f3105d0c6e34182e70d0a0c6c9b5831b0d060b9c34283eb056e0e44bf18e9087231a0c17380ca86371a0c1738685054e0fac15b8fa485cf0b9c182430f8b663f82182c3e926110b9e4e4941485bb189434442c587324af20cac195167d02160428b7a85230a44587877116310a463b9962285071ac45994281898a4bd2133c0112b0509566d38f7f01ba386a127c01120ed092600897131899091ea0d8282848b0f2c50d8851046508e639a8f58842f54843044209981e2e52089c011022503de00880f6840f3fdc7928be883bf1efcabd419596662cd49968ad4828f56a444893da82274d9c07b40c58022044a040c359048d013e2e6897e802f07ac7244011a4e617640b880170022051c0629277009e020456883f716320ee42cf82ad163617240ca89fb0bbe246448e905710aa261c3b381df04425a945868b09041202ec03d8f4e83bf005c0088147018a49dc027808115a20fdc58c8b1b0b92167c2ef891920ae261c3b383b913f61a8c15681950ab62c340ef8b090bba01b421e81d180f637320cac0170022051c06292770102013c0ca8b1b161e2b442e483d70b360eac2a14195802e00440a380c524ee02040278b0716362c3c56883f7055a17247948b1912320ee482b89fb0d521a8c8a68ab500f6)))) (q (q (ReplayFast.packedGroup 6 0x2e44bf81690fa2260c03e87ff25f218cc8da4983a00611dc73e47d1931e1f424bfc67d2b7a1ffc97c95eb02ee1a140658a99019a25e41ee8eb692f3587c55947d181e204dc0b48c3d023501b60368314892b1ee400b42fd8b3e125210ad4350fa2456410a849b264d059e1e382fd02cd1e3632d80632e11095612a878d28ed25964b280e101b638ca0a1c1431fad2596a9f91bc92a3192490483cd17de1d6c40c472d99b61cb4b688df4929b45146c04935854224d2407c80f1e7124d6152828b18e924b6018874a923b1bc455348d7ac1e50ba3c1c7832a6116662cc848e915f572c6e9448f9b92123c18a474b9e821d2c21a443d887a0c52456c477292922aebba823491430a14b6d48258bb210e20a5cd1306fa0394a8381df02951f3e4cc90d68f3f4d6408193228f1f38ac06f8fcc8f1b038406d8e248f171e7c3e7472d81ae034c6a8407180e20c5222fc48d08be0c5238ac06124d10a6e14d8ba8894b1e3c71184a51c491226244872d06291b467fb831481531d7405446cba5e24aa2044c08916711b261e390208b1b0f6c412420787b6081a29cc6d30a365f5a281ce59038912b604d975289475d84bb943678a5a486a18cd4ff07263a2218ac07b09462aea16cc6d3289909361d786f8840f0d943d786f727da253c2bf96cc838b40e481687e9207506be358850b2e8d064e21884370a7253ca072c58d2fcd02562e893fe807f201c3658267049a0254103803f08024fea01fc8070d96099c2d98095040e331ca05877d1452064c9c797c5016a1fd43fc86bd2da65eb41e18bfb049a1c5403d803f01ca174469f83f925fe071420081af0749071632e81c5089604ca0d7ca4b222e06bc5fb40e580f604dc07281c5218e3fda0e2c2d9016a01b41b38de11aae361418c81c485b302d403e8a8f115a3812103c16b0327025440386cb04ce2fec0b48382812b201c3658267271e2fec04a851b0a3a064c10393d91456158c18a87411006196432b82d900f63fdc55d420782d602540c988070d96099c28e851b271e2feca058cc70e2a1b2435e87410efa01ec30488030f8e4d7c7fb80e483271e2c5c387411009039603e80b5026e24d454788ad1c01025640386cb04ce28149c78bfb1b9604dcc0286d1115e140c03d8095281605a49f3807d01c90256365880704ce372c50298050da222bc03d938f17f6093407f816b033a28ac0c98679089e1d444018dc904fe1ea432c8b1f012a081c2568bc48da3201c365826717f64e3c8ce8a050b6617ac09b85910da20394949803b24de5bbc990932a8da3496c747807b100a1e2c94840e5828235dc072877f09f22472367c36d06c2325a365c92d11421b2435e8a350da21b3c3c6824d11ae05a41e7942514561df433c8193129a090cb008803230225444b288ab209204d4365496591ae28ac126867911421b2435e8a35079e24b43c686d1129a090c40189510cba16cc26081931c2605a469082b10ea24fecb5085e721fe113a4a8c1ad254a0caa4a6c92d22721e3445086c90d7a235c51592ad0da2064ca12877d079e05a451a824d018e25340d688ab20924654365494d8f1a228436888d7125a064c89c92ad0b66031c1e78e1302b605a41588d6a91af228436486bd11ae28d4a36880291af228435e86d10d9e527446b492d914205c41bf86c90d7a28d4bd787431005228645085b32d6d2286a0093d902d5093612696b7100e093413387392f5e05c242cd0a32aa109364a886cf129a24b4502938f1142495c4b293b910b2372c22f824c92cb01ec450c9510d9e4ee43c5877d114228a24a8d3d91c2109365a28af116862d441268ad6929b19e439a8a2b1c2124b639b93d9100e24b47088266925b1cdc9ec873f11af5ebc0b548ad91ae2a0242cc78910b122ae1f28a0502d60c549ec819314561cdc0d6970b04ed229e2908a0491471f0c50088d90e76131e1c1880281eb16d46d28f9f0ba62feca12942727b21df429084b9098e165c12180f510e614dc09982949113412c9ae46f98b9a1be2411cc2501fa0532339c95302e10d66039807b00ae1212012c2a9077e5d14943861f00490c7616383df13c902063d783db06b20af482988a7010222b4411831d0b3619cc0f49408816f0ef405b4817ae4e42949f5458380ba49a2283c59b0182138a237c3191ca90e5e162827285c70fbc51d951884cf0b8c0b8408b81160e92124c2670491064e1e7946f2a5621cc0c9432199da22ac19042e389aa031407b8bbf0a1e15742a180f72f8a0b8c192c09d0add0b8e86f83b101ee5f142c193d9284a1a8c171960125fe0c942cd81eb27624cec444432587620af41e183e1064a0e9424b81e907b60e5c4568888872f160c9ec86a3072d0b8e2c194250ece4f6435183b106ae0af412180fd05c6228c44783978a0e13fa192c16d27b21b24a12899b055a0f8419297c507863364a8f870723d20e5c4cb846f0eb2489c32591e305f609d43a887a303f2147c1f38a22895f124c27c84ae804b5994012445f9322205c22f8dcc924735149ad8cde923b2d2448dc12b164524662fc89be922f13f4905490984e6330413b48fd8a860db427f48e991d223f4bee8c0a91fb1abc3568ba091d32d6c5d586b5185523761f28aac85bf041cbf2415987620b7c0ac48d78402498c04c8a9a915f1474342848510064524bbb48a18d0a) (q (ReplayFast.packedGroup 6 0x21a4829967926822bdc85b8b248343161408f8b7502022b742e881a10d6a53cc5aa41a195ba16140b4948914c5047e0808add11b21612080c10116ea16140b48a63023e2de4489940b299e2dec3518b5510ba026c2fd8af6823f04045ba804516ee16140b48a6328b22c3cb8c8b5503422dec5608667054a0de408f8b25051a2bdc1548fa483432b040228b7702022dd433383790b0a174c08f8b25277e12aa08fc37b13da3f72080cac100d616149c782af16f205a453183bb020244f45d9907928be1bfc9168b63019629f457b84f505162c946b2830b121a01ec44c8b54820316140b48a63271e2de415783bf158201145bb8b7b28b22c3c51e8b251f4a0a2c57b96e316c625b49a540458b0a2b040e886a328162de40808b2506fe05a4531804515ba1abc35a8b7516aa146c03595c50ece5bbc03d8b6309f6376a022c58502d2298c7cf8b7b06fe1a8ca058b79077e579457b804512da21ac30b9729161d0406560811f0702040456e89f515ee0684186806b2c09040608f830d0b0a0744351940b16f21abc35a8b7516aa0404b6780cb14fa2dc409b812b1cc5047e186858503a21a8ca058b7915822c3c1aa8add030e1abc35a8b7516aa146cb6787d516e204dc08f435595822c3c1aa81d10b0a2d8c20288ab16ea0a9428084ab0a2e30ba255cac100d60c3418a807b2306379c154933309562bda455c30d1582161428d96cf217e2dc409b807109f601ec0958d82880b2d8c5608355061a1614351940b16f22d542d486ad16ea0abc2028af701960bb427a4405855e0efc2c2816907c207cc4558a6283a3161456081d116f200fc4898b7516f60a9420288b5164910163598b0f0b0a0dfc0b4807d14c6040c1b68ee083a316140e88b251f3e0dfc0b48b7b14c6523c4ad905329122b74af2804515ed07462c28ac1080a2dec0b4913d01ea298c5b8948f12c6239c5b184ad16aa4e440389257087a074246cc1692a2a298a202cac10b0a23645ba8b63080a1614a47895b12c6414c4739341095a2dc4b678b5491b30a9445ad5fb16c510160b48a6286b716141ad8375164a3e7c5bb43f3875a16141f9938f16ea5d9c5b143f396f20f5c45a88da836f23645bc85ad075e0f5c2c291752b620fcc8bc8add16aa22e445d86a30a36414c43594d716c6023c9ae84d115ee0aac202964f036d23665ba8b79054e236246dc975161d23661d7904f16c522d65bc83af07ae207c1e285ad15820a841f99179117222ec351905310d62d8c042958b26ba023cb038af68acb13dc2b2460b8e86182c26843b987760ee452a48af8a2e454a456c5d10ba60c6a451c07b08bd226e3ac88b4912b194448a484d9e3a40da162c3a12e920b12416c2772c8e20b4938482b93120a848a04815878a5432404c3cd17de54323fec50b0d5a4dea3f6c5af19a51bae3fe8fea8cdb19b449a8293176119b649a8bf28cd31734375445788ae19b220fc457083d110622b84408bdb115c2f643158cd20c52234c46906291416282831489f713ec18a45118a220c52233c46706291196232831488c7118c18a446188c20c5222ec45d0629116622c831488d711ac18a466b8cd60c52332c66506291f661d4884c8f8725440d9429b87560a6a3c8c3732de50c761bd831c85c70aac171435f86be3e3a3c1c73d1011155e28c85568b2b0aac2ca45b98b721e0a3c4c64d11590126024889a83671cd40d942dd8c9e0b72385cc711369171e31185c68d771aec06246b397f603122eac3a9180116ee1cf89708b2b0f94a2d45699fe63c9a25dc37308370da41ae8bc0882748bcbe0848e8603003c41542a3931e1e8214ad08d01fd03d63e1957706020a8c7cf8413283e12ec14a94752722106c98191ff01ea1e941c187fe852b0a8c25d85b5283a0e641cf941f08263e7c2ea85950ad251bca1293d9052a03d446d85bb0f1225cc2b1947f0a6a1c2a2cac2a30baa12ec2da85eb1f3e55dc45145698546507c20983010f8615a418a81770ff6106c84245698546175425d85b50bd6115c29044bbaaee05aa20dc2a3283e104c2ea87c3083616bc73e852d23fe1f62180c301018911be4578fc48627551cac943018f860c047f881770826192446c941f242d0c4625d83131cc20c4474e4313862611ba25dd07b1cfd0c0618085d50b6217ac9c883150f8655dca0f88d9283a0e7c1cc82b70d66104c2ca87fb02d601eca258c2529d212ec6188ff70b2e15a4b5043018f8655dca0f88d9283a0e7c1cc82b70742104c5fd83010b2a1fec4018791102a49048288c308b2b05dc324868b0f221652180d41d07420e641cf88d9283e104c5fd8f9f0baa1fb418483010f221fe492096b320a23e747ab88e88fdb50741cc839f11b2104c3e18815112a1fb4401481585f21fec0bb8649223d203640d94231029163607f9401001515fe3de8fae810316342bf880d0102256a3f9cf151fd637348068e3b1ecd1ece0f983bf07c20e9234fc69f0b2d18ceaf587b30fa22012111c0f102661f2c8ca4139827257ac11186330fa3122c22f8517252518ce078845500c2200c1bf8132844720141bf83810fa104e631986830d0a52843f9816902721f2c19d898f07be03c408d83bd147a0c0c1119598827305a409c813729f216bc801847d251518ce319837f07021fe43e8c169027301f409c85af19ad18ce0b487d11306) (ReplayFast.packedGroup 6 0x42c76f8e4f06de25e20c3c9dd008a1a945598ab112f2061c45081b700d9061e0c381d195662b34a1f8abe83432c045738b9517323b045b6419182760abc008851b05a61f54be282ad04fe2b2c573836d0d6e032c5ee85e882b300440b482af02765f14008851b02b2064416987d505a629b45658ae70ef62cbc081818706da0dfc76492491c19064609d80112d9e146c0ac97c5055e0b4c3ea830d026e002c0958acb03ce2b9a0acc19103a207ac09d80112d9e056409b97c5001606841ec82bd04da04ac09d82af0022146c16987d503ce05a452941a1876a2adc0c381690342296a0f3c18706da100477a41d18276004428d8191055e0b4c3ea82ad2ad22aca0acc19100220ab413f816903a22acc52b818706da040c2d6809902b1074600881691f3e064409d82af0a360b4c3ea827f03a228547a441d183d60ed42d680992f3621a44378893111e08340c38acd27ca2afa0c8c011055e05a452a86a5156100460c882af00220abc0c8816d027616fc1e0840105a62a5415684ff00d60db46c792330a0e39a20e4c4010885068604c8f732b8650a20c8c0c50a8504ee15781a1027602d41568191048e074412581e724c625e40e48def293e4c4c3a441e783d2079c0e8c24703d20abc0d0813b24c602d415680cb12f207446a34247855e068409d9263016a01ac6ab82af048e4ae40f481a10276498c05a92b5293e4c4c988802f0c5e01ec957923f0a3a0fdc200916f2dde3054252424b855a48ca123c1911e9107a609d816c839325e4931873f039237da0c8c191055e068409d9263016a0ab413f80cb12f213fc0e88d4703ce37dc27c8a79174616ac1db8f5a83cf147403d41d192f2032c93180b5039237dc28e806c839313e455f4191855e068409d9263016a0ab40e8806b0322079c123807b0392356439f81c1019635746a68d4703d213949698d52848f0684157813b016a498c0e8851d1c7a13e40f4c191055a2bd20f3c06b055e068409d9263016a0ab43a387430e7a502c0e48d5f246611ec30a84f91c6e37dc2728e2e839301ec2828d54832301ac15781a10276498c05a8401032201ec2828d511aaa075c6884191855a068409d82af016a498c0e8806b080207246a881d706f235643a1873d0d0a502c6ae913d178e06420e4d263246607246fa81d7037a37ec5da8df08393498c0608a6104fe16ac56d81eb03921a8c35a940b16d9074615780c5049d04ee1578169018a093c0b482af018a1004287832509fe23f403597b11c1a04ec6c741a1834205a42b741a1957a0abc16481a0836f174c9dd41a196a60ab4065806b055e02d40d080c104fe10046fa837914be2d74b40803f16bd06861568af2832329bc5cc94d710de223c9d18ae8806b1cac01a9265093602ba08fc8051006226c3a841018aba166c27f80712cbd027e9fd96ef27561a5444d8d4e810b14443328976808b04045aa8085023e2dec5b18045166e1614a2f8af707aa2b041ad809f16f20ebc15083ed117e2154ab9411f83221ba404f8b79008a2cdc1d78ac106e6047a0c8c045166e2b0404f8b7902022d540e88b7b0542559c56e806b032202146d982ab15ee22245b1419183ce0684033809f16f204045aa85a9010a2b040228b370542161403d81d127f62dec5bb81b72ab6537c1488a63117e0f1c2da88551c26015402882770321079e0338045166e027c5bc83af15821ba41b981e7023e2dea0f3c045166e2b042c2837302022d5404282a128be2d8c53e84f918cd07462c280850ba61804592882f0f52517c57b8045166e027c5bc83af158229f412541a180ce04045aa809f16f202145608045166e0a84ab3951b15ba22fc155885503232bdca9b8b6282af01cc8b9891f1a59047e4a48b628203011459b8ac10b0a021404f8b790542047c5bd83d72ab622e4829810116ee4e04b678b708203027c5bc8045166e16140808ac10542047c5bd955b1172414c1eb80850a360ebcb678b7118421734592882729e62d8c97b86fb15ba2bdc0a58b0f0faa55a208fc58528ea0212080c04502d5027e0428045013e600c5aa409f9582011459b8085007e2ddc1ba8585271e2b742d982a10202298c18c809f0d46432458741018b0a02149c78add013a2b040228b37007e2ddc1ba82a127b21a8c035824715ee517c5bd94f510562dc42788a04810b04040228b371582546c45c9053010904060808add023e0f2c0228585166e2b042e981571426287446283a1164a5acc57b82b714221eac359838282af011459b8ac1023e0dcc035810115ba2dd45bc83af2a3622ec45e905710c24fcc4118b54823f040456e8b751582011459b82a10b0a298c1f983ad16f60d6c035861916aa533c5bc85ad2a3655ac45d88bf161e21ac82b8883078a055ca478b63011e1a8c280950d18ce06140c88a7d03ce0b9c3338b768203011459b820105722dd456085852306546c03d88b9117e414c42a8b63010a54149c88b54808b16140b4811f16f201145bb8ac100d6040456e829703422dd41bc8a63013207449088bfc83a3460cae78e2083431614663940b0c4e1a8c1e185b315ba5f140b48b550592298c74485ab076e3d6c0f481eb01762bdc1f082ad22c64b2208fcac102022b7403580450b0a047c5ba81a116e207445bd816928be298c53e825283a316144038b7702d2298cae294290412))) (q (ReplayFast.packedGroup 6 0x140e2fa8683141913d62e890c72cfa287a141cad505062cea045c08b0b2d13ce2ff85f5179220320dbc1b7186913be0868bde89db17dc216849e89c704140838a5889ab40b4235901c89a33fec80e84671bc512ce7c48f9308ce36b2255c7cb0c7112968b79219082912561be87932f0d118e87c850321e110ae0a3956288370f1c84440818f5e1dcc1da8080880b005c07b43f39bc6403c231902c86d71dcc1b593a707e90fbe14f9526837307cc1f2887103710fb615483e103e60efc25a94b51d864254119909726f90f6625b854687730e648f94319a61609f2173c4db09ba3a6a170c5b70815061628f81478a3a05b428e80c505ce005c0c2814705c20f840f983190e6e3454aff963109fd0b86173851d002e061417041478a3a14640c282e7018a005c1dc850f0ade138c12781468773031426a824f033a3cca1d6c06b09fd0dd67c5824f1e650aee18c873705750b8628395f6842f291c10b40c387ca0f2c0f980c2830b0b9c28e8185018a0b8414b831987c2004a14bc4ff052e143a0c2c51d030a1c1c17041858a3a0614170c59b051613fa15dcd15078207cc05387b3046a066c2dd85f91a4d061628e82e709e2146437487370e76061413f84b302da03141f083c108060d449ec8543092e157427f82bd063e0a5c005850f176e34540f981e123023b0c6038234830b05b406283e104fe0f04201835127b2149c18c81f30f6608d415d81850a8615bc26a85a9076a0b8218cc527018a0c64287829709e613bc276877314710c6628682970a250b9e28e817085bf0f940f996bc854317447a9424985be592c4d34173aa0605fa02dc05b06b60c640b8405b82e2254c0b9805b049247d4150920100e605ac888883b28960e0c1ba424980b6555c0b9965701fe254c1ad827f0006014402b824907060e241cb80ef0fee0394950816b292210e41738eab01be37e48d680ad1b26094a173c27f05ce32146854397869a03641abcba720350d3675d8e5b0abe3a8a124c05b00a20d6c13f824906ea0d34123424982e603fc4a9878b049105ce2e891110bd5016e1ad827f1e76016c0b9838906ae094c14285d1121e24ac0f98383078a0e242e880950fee4efc2f5848f2d6216d421591852bf10d5e2e88685275624ac80180952a4a17ac24789a50856252a02dcf3b06b603fc0b983891256016c07080df0616317ca5b8d56861753c43fb921d08bd016e13f835b1e7605cc1c4835700b60e0c185892b1b420bdcbb243578d0a4fec2c1845e82e73cec0b9892b08dd09263ef82491d3a03647e642a18f160e2407f87df0f1e092608682a11385063e0ad844282e75db40c7817309e2063c1cb878b06de0dd20b9c17304910d3634293fb2dde200c1f795251135063e06c80df09e209fc1d685a106ae1e2c1a68375031e01cc48f80531bf24a6c72d813f827e056c726437586b609fc690832504a50d36278827f1e7625941a68374875b036406f83971d2e5b64713439781c236e21bac92b08850dbe056816a86b701ec1acc06d1bc50d5e1aa82a108350d563678bd506ae2f0a192c03f28be4fec34296ef13324eac38090e7229233a45f08c64863314741234311a97207cc1cb430b95720a9c5634247848e0a9c1508ac6848f091c59d42e792f20a84aa242af91a61aea156c02b005e0e6a146c7610fb502262d7852d26ee02242cb4285a6f219b2136c7c504da30e414b8bba84db0a141458baa836f248c0db87ad19c1094e12982a1054a0a5c627425384a60a7c1538b9c84a724f45f9410d821a2f943dc8c2c849700dc2444247854a2ae2106c5d1154107ae0728a1e83cf056c25141d589b614520e8c003086d06de3d8892283633c2c7de855f1fa9068676c96468323213480541878a3a281209dc359091d042e2219293091d028e4c7968d2115005e0088169002d00d609580a31235005e00b813b00220ab44bc851b055e100401a87430216061cae794a317ae12220c3c51b0b6222942c985ea82171d0c0d389792572132c25e810b00f600c4457923f008a5aac0828410821707544bc403582760044200851b0b62061c00882ad055e04ec00b8979006a146c3a4810b2b9e5a3488c856882174ae430540358a361e0c39c810b257200d4268410b8b62042c0c3d5df0bd5042eae7968d20d23c92051c0c115d9005e008816902760044a3a813b0022146c2d897c5002e27fc005401782760ab4065810b2f8a0abc13f855b0322061c58c8b9916da2c0457380170f521ee40518b2e830f042c0db81a1156a061c52c41a1836e0ab4157813b2f8a032c0c8855b04fe0ef41c081a12d1a07a418e81d10362079c18891c10256061c72f8ab3157e1bec56641e9826e263c8ca96f083430ab4157813b2f8a032c0c881b70ab609fc0d0813703a202646f6812b03cf061c55b41d194ae2984537849514b506de15783b9055a04ecbe280cb0322156c085827f15a22ac45678adb14aa2ba403585ad1eb6023c0d08ad306c2177a0d0c3bd0276004428d85b1055e0ab41ef82c7014659fc52684d2832309fc0d08191036e2ac41bc93c0836f06dc0c381d0836f295c530943f14dd06465728a6b1592061e035825282b34ae493294a31149042e15682af02765f140088159032205a4200810b0a360b4c3ea8f488217032c28d94710ee6285416981870016400c373804500fa) (q (ReplayFast.packedGroup 6 0x644033917300e60b7c02b827f055608940eb822284cf2af42858ac6844703ac111823390a6415c55e8ab9159651cc56342239e56466462c8f37043707042f141d783ae13e42858b6883af2d6c2808b52832307cc1e583e5000e51446f18eef074a0c9c0a1418589161b42087c2cd0749029e13a858304e5001e0f983e50796443c133810f000e000c08a80a7007200b401d8185046608ec63281d70436064429b82230ff61f242024223802216d430f822305da179c1d186dc85db00442f584870b26133c2e44223a9364434a20419187ca1f2c2bc87fb0c9a064210dc3270749075e01d802d0006075c11187fe832307cc8c8819083af000c00283e503e60d2c2ac87c905da000c20281918366086a087c3cb0372099c0c881f307ca0f2c887810f061a0c641ba81850476075c8c881b302e209f448f930b2cb90dd60b491ee8633099c0c8830d02d2200c40287c90a9a15245f0813b23de00440f983e50796443c2da81850476179c363921a861b4f4c97c880483af00441f287c906961ffc40185490c9219341508318837b5b740eb81bd1df9064600881f307960f941d2832704ce06e48cc838706ea0c340b485b523de165420581910b22179c2a787f90275102e97493d30ff50646008890f11be03fc1e582010b6a08ec90d85490ff6172424184770f860642202d0f308a61b421c3c37502d20f2c0f9964f070e10e43148404870f0044133964f06ea4a4c0f983e50796443c186816904020e948cc832711be03fc1c3840b148e18a4920827d0b8a48740c8cf370322186c2f18c5f0086190c32286472025102e0f983cb2c9e05a4202d1ef04750e1e94983cb0bea10d47a6893923de54321bac01104ce07cc1f283cb221e0c340b4820124ee02b41ba823b232218d43e481b9070e108443a84bd00f60e94106832701fe1fec8f38c5f0bc63cdca948190870f07cc1f280110796443c056823b23221f242da83a5064e237c07f83870ff2152409d83a3802216d425c8768870f004446f82010816145c03d87fb2f82317c79b86eb08ba1fca1bac011015a0f2c2da92e92c9e26ecbf681b885db07cc8c880c7057b194413e42bb83e64dfc84a4297a1360042044c0110ba20222133c1690f4e087e1c58fd6833b14842324185943228ec366960682e300441e585b50ba21b547c8883282d305a4008416d8f264682080c7211f5903de3bc8ece818b4a5c69140c3891e4ae479140819b5a11847c6401182e205b40ce8081018a03dc008829706e9020606180f702e20044040816d25ca141c2cd84ff05163a42061c171010205b41ef83bf018a03dc008913101963b0c0c280c303e63a0c382910f123e46045238a3b00ba5d1411a86310911020607b8171018a04041c39079010104060b680f702e2004415e80f502021b043668c99043e051c34288030ea21fec1fc82670c123e0c3e6971e84cf17fc3ae92ee843f0af407b8101193205c400882bb0ff603dc0b88011018a040415d807b0da61b341338807043e31944978185086a123a10fc2ed02e20fe407b8011057a040415d807b0eba1ecc10f8a4b141213fa176c0f702e2004415e81010576326440142bb80f619e43aa89a31d19040615e817101ee0efc0628011063e01ec08082bb0cf219fc3fb87f91eb20e8c0fb8764857705c406280f700221d4c15d817109fe15740ce80f700220bb4b4e859a820305c403d83bf01ee0044ad682ed02010af60b8819d01ee00442de8137057a101418fc14722510af60b881370b7a088407b80c500221b3427381470d0a1d44374855d0a8623f415e831f092e16fc08f44e782e20674202c07b1b0902062ae80c50a86149c24b8267010205c20afd3c502be0fba1d6c06d02990ab643d811b007200cc1cd424f855a1eca107d13f125107fe247861f0b3107e60b48404833b05a41d64185830a148a089d3d9022605a406280f7080a067401f81f9028e1d0429384ff049e0a5c3358f3083f34f640898169080a0f042e088190c4e201c13383df080603dc06281ff12860e8c35e803f041e07e409893f1224507e60898169018a03dc1e0880704ce4f6420283df080607fc2e088190c4e250c0fc97c5047e139c2eb420f822605a406280f70782201c13393d9080a0f7c20181ff0b822064313894303f25f1411f84e70d7a083c2ebc0c72249083e10785c12b7e090c24f85d70d2221ca089c5c102d2044a30ac01702d5182eb5c94d68c0314d450f45df879a4e5440d8bef0eb23eba24acde31ff611a481643038d720dfc1ef83bd0f260b1c4d68495023230f440283030f92177c96345fb802e0e04a83809e823f549408f45f992c2579209ec13d1c1117a60f98e8504e5177eaec8d30862f0ea442f8861113e22f418b45bf802e051c342837f2b0e16f409b80cb0a0e398a2ddc56d08bd16de2e78968894b25ac25244bb81161a7a20fc4bb06a9009e0138933119221dca57841e8b5b4a6cbb081348b4316c491b451f8c921a3c3459337031a147a2c2cde31ff61174807456f9fde374c22e8ffe8a8f159c9af451f8c0e0c148ff44ed8bea13b400690f088cb151c28f846708ca36ea2a3cfb31b6e11a47e3451f9b6a11ac7da451b95921a845664519875e2572289cb99276e2e52287d09d166913de27b93cd116e1cca1a3c4550ada0d1a286cab9158e2afc56694171579) (ReplayFast.packedGroup 6 0x10a024c01110a2523429a84f48073004400380390006018c02f86d5143d00e60088049000e05a41e581f30b6a384c42880c50556097412d80e70072048475c86a902e100e600883cb02d2001c02485b51c262144062825b01ce045401c90f703e608ec050825d05560b441678337065606b490188092322319440094a508ee11bc39680f116b62c5427c836d06d22fb2078c50b0a02181467a40e78716457419b965c818b0f2c0f982bb022a24ea050c34323b65972024c007001e555c29a80f10092232c02883332cb9014600885d10aed012600885d10cb2196c2be4043a3de110a003c00702d2010c1c28c9f1fad010e02480a122e2004400380e7236a463406285d121c653ac0508049008605a41e581f30b6a17ac8f78051028205c2073c0a100925972028c011055614740c8892b1d86110c02880e68323004428e82ab2d9e07cca5c8277046a51ac519416f96661ab459d414399562d4a0a0c0c50142001c1e581f30f8e1ef49f79191074a0c343ab40c58142012400381690796050c6128141026e03fc0b780c502563ec458283691b71050e003813702d203fc05080490796110c0a08143018a05be0b7806b15722ad402d8353159905be0358ab68287001c09b816901fe012402183cb0efe04ac7d88b05165e538c2d497fb031e240caa68b2a828300441828133a7de4e4a062c41f1b01028600381690705014600885e723de0c442ee892b22da1b542bb40498022010c0038169079616d4b1680a101fe04cc15583832aae384c001804100a2015c20f81b127860e0c062807b01fe06c493880ef033605040248f06828304ac7d8850912362cbc55b8b0516620ed479f4049909e06c477d8f0d1caa139422088d511020124bf996dc826705a4003962d079607cc1c181a1058a47bc02d8f0281f7015c93440c5993e0322050c011000e58b42da85d1014200b436a8575083a17aa050c011000e58b4033804302d20f2c0f997d3184a023c050827f055647d402b8a1f0ec60f44008838303d613c407d80c51fad03ee5958b1501d6215445f9421167503161aa877706e60da46558bd0814300441e597d30b6a5b6461285d1000e58b4021816903e609dc13992f1073e0fa407d859700ae5554299857921420e0c03d801103d6120c28e90a71485010e00380a1008603140088cd12c5a01cc02b8f51143d03160088cd102d20e1464f83cb118a01cc02b80c880870044021800702d202841c28c9f04160f2c46280c50191039e00885d10c02110c9bb8120819303fc09b87df03610316008938f0ba20314b3b8f510ae5031600885d10b6a06142b18e7d2fd615ac006906280870044003816901420e1464f820b079623149c782010b6a0314064856323ba109c238964f1e4a010c2e884470a5a165c87a80e721c65f4c26092f10e3a2b1a073c18f0e59010e1c28c9f01fe04dc3ef84ef00863f4431e8f5e81930044062800702d202841c28c9f0796231410080c90c6a17d43268657088a03fc09b80438886392c7e88f25028204343088f0f1b7a3d7c095804281930044062800702d202841c2820b0b6a03242e8844701ce329c69f81330bbd039e00885d10b6a0fc429685b928a6165c304849d14450326008938f026e435c221800310e60fc42dc819b23de2022062c011000e05a40508385193e082c9c780c501ce03240ce40e7802203141c28c9f271e19340ce40c580220f2c2b1892f0e95028600380a100220c3c32b864d02d2131a050c011061e17f410594270ac616d4a3d9397271e001c0b480a1030a1fe43259091018a229c09b40c58af2221c07f8c5f08ba1baa050c011061e17f49ec9427271e001c0b483cb03e602841c1807b2f2619f406297d3100608b441640a199a2509c0288798800f00440f983e5000e082c0509427061e158c0738cd11d8609f432486530309039e00880a1000e0c3c10594270ac64f6432a83e5079607cc3548d412fa608b413a90ef05be19240c240a18022001c32a83e503e65e140b483cb0142039cbe9885100b23144116816e81cf00441f281f3000e5e14050833b0caa4e3c1e585b501ce2394206864d04fa4c2c73e884481cf0284003820b02d219540f983e50796443c073892f07e2066c00895eb271e47bc4048011028614849ca87d1088a421a0a1c011091e117c3a5971f210d039e00883cb0b6a2112050c011000e0f941e581f30b6a028441d8115108902860088007271e05a41c5834b11e6082c1e588c503e60f9488780a103720fc40cd80e710120aec11d865104fe1a8c13e891f1e4a1432073c37501430044003816907160d2c0f983e5079616d4050891f1f8609f2050c0110796063cbe940078022001c0b481910f4e0e2c1e597d3014216d441d814301ce4c9c3eb414383e60f948878ee10366088c8b981431b7d088e1f2834b08861f6c48f82bc83674c9c44841918022001c61283cb2fa602842da883b07ca07cc7cf80e70ba2523499387cb0af253ac22380570bd2017436b82ab04fa148499b848e81cf00441e58007184a5f4c04781f307ca05a40c881b32e8a09fc15580e703ae01ac075885310aa415c45f951b167e2c1c599975b1675039e32f823304ce039c05d827d0dd22ae456387311282415c55e9473159506ce2a581b304e90646008816901fe0f2c2da8007184a5f4c047883b03e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a52251cb6112de2d7a230d6ef10061f2442c40c196a6030457944079c6638c42308d56868b341c6948b6b15fe2e5c1478518855f39146ec80d301ba35c2119c7df0ca21f6c3b08344830f191427d81538cca075c157840704662cd45a98b6b0a0a026c0a9934910da2db447d82bd030e1d9c4d78b6484672d4c15785ab0cca026c59a8407055e08cc0eb801709e22dac022818f00ca128c5b691550c322c3470f837101c21e7a251cb6b16ca1eb440f9459126e2c32203c2af0466207c0eb84f1007e0394203801716a62db4282809b0d0a165418f842b2a4a2c34351942d102e1d9c0228f4d2dde063c032925305120dfc8e084a3131519961f58407846605aa157c23314c10a6e1578576846708cc08784f1040508ce0b48b3503ae101c110866516da08cc56d8b6b06ee0a6a332c3af0df22daa203c2210b9a075c01f8b5316da14142d4956715b6199445c88bb20a6415c9da96170f52101a332c3af07ae1b7c8839621161a2bd44388b228cb32f7496c8be32a89195629787590511192e295810502a6169c903464989c60112323c50916fd191627d85051a3d126e32491d48897126424d86090896006a321c6ef0de62a2a31cc633077e0f8415481f3296a192431c9745047243aca428177250d18e60f982a907c227d472992872a8118ce0658ec3058b3a0c118c2a907c2552c729412393da0b4c073868f0282080ca6784a1040213fc166800b026e164c0b89285033a59dc32682310dd63d249538879024500963478141299e5cc401284210589080e0c88132804b009410194cf2e6208241ee90428afb01ec240867d0867464416640c7818e3b0c21940c79d864604063939d0af9188615c9099056d122e00b848a8c3749f415b4619af8a503c05a4617802e1d42303c0cd227e2372302d2570ea1180608780e7253517ee07386232f8243e40c88003086e083425b81328bd701b46ef454781ce12dc2a341d1889e11342fa81d08b8b171454b45e987ca24222f3c38b248e0e222f1c52d2be9177e276925908bd02060408f928baf40746f18461201d174e8e787f70129174626497648b93172438d87291f59172681e871f1f4d04960788124860b107418293028b8b04ac53245c1a2de593a2dfc48f146e117a2dec9f715dd148e27d8523087a03fc2acc1910a4f444409944ed886228dc2968191031e165c2768435215e000c2ac4431a24210c44f484330bea52f422f4523887a148c293846680eb064403a45278322149c22f89e900eb063c03a452780ca4482291c00b01e20f0c2338523103a149c4c79764887b10f47ff456f81ce133c2c9813288cf01ec22cc56f08ce371422c8dcc8b73305c3dc8bda88cf15bc23084671fd514ee3048a3b0a7516d63478f47031a1b620fed45703f915660c78559000a283a2d9c0e721250d9e0c883668b6329ac5ae88b316d516be1eb8b9129ee2db22d0c627219915262968548839b08140e680d301ae35646a581c11a99030e69080c286cf063c1b3418d8c4206343ff40118c0200422cdc5df002116562fd80108afb1684008451f8a3e004227ac4f5002115de86580108ae722b4008456bafd600420f5c1eb002105660ac80108a7314e40084187830e004204fc09f0021158e50f80108abb22bc00845598fda00422a4d26700210836106801085430a840084325864a00420a5c14b0021150e3c68010827304e40084527925a0042291c74b00211476b6780108a2f18cc0084507914a0042144c289002113fe9df801085b30b6400840e581ca00420c9c193002113be502801089cf225c0084095812a0042263c90f002113063618010893b1c240084497b01a0042245d44d00211226355801082ef05dc008430f861e0042182c30500211196460801088bb284c008445390ba0042213d05d0021107e9c88010883b181c008440dafde0042205c8c5002110166d2801087e3237c00843e9901600421d1d3bb00210e7ea0a8010870f512c0084375a8be00421aad47500210d4e7cf801086332ecc00843119cfa0042186d00100210bb69cf801085bf4d3c00842d1afa20042166d7d700210b16bf48010857b331c00842bb994a0042133d7d30021096ea798010846b502c0084233a71e0042112ca1d0021088e8e380108417462400841b9a34a00420d9c913002106b689e8010833b433c00841918ba200420c7c5af002105c62e980108283145c00841338bd60042090c5e70021043e2da801081e316cc00840e78b620042050d21d0ada09da032d0030021017e00885b10c920192024cceb002100e657495151731001e00885b503e60f2c0b480390092384c00397d310a2017c1f2810e80bf0e0c09b818e800f012401c800702d20f2c8ca80a10716039c863841f00bd039e1e581f30092001c19f816901420e2c01c919501fe15b4062c7a703610286003816901420e0c1e581f30655028602483cb000e05a40f980a1083e0f9488781ad067e21ec42880c504ba039c186823a81cf00441878cff0c122f3408a8c650ffd028601c8049232a0f2c0b480ff000e07cc2b681b10cb20cfc465405f81fe032409981b0809301240b480070356107c1c1805500be018c007803901fe0f2c02181b1018a4fbc87b4049800e015402f816903560e0c22140398022001c0b483cb0b6a00e4be9883b247e01240d5805f0706) (q (ReplayFast.packedGroup 6 0x252caa840238046012c00b837f063e5bbc313809e8097008c0a380e50096019426385030d72164c0b580e32dde3d34144832f065228d4077815d2dd1038e0a3816b13de008ca2a8065052a1ae42818685007e03dc51d80cb023e0f2c497813b2526099c0a5819b112a1ea43fa952503ee09fc19f81570216019c7a48659011e038c69c813f0379038e55a80e310aa22fc55c8d072101055e1a0833b0749052e0b583cb0d0a051c09d929304ce008c40192e902960864195915b28a2032c23a8f49069a316410d897882971a140a3869108be45cc6bf8a2e823f00fc158889d063d03de0a384c702d627bca2a85930d7201942818685007e10ac3a480ef023e001c0ed851901ee5614949825d10fe1f8c85d8266823f0ac4497822b027503de342803f028e0f9400381db2b0a20dc0ab85bb04f903be0a386850e9210ac3e48a352b0a085c34c827105620f9413e923f0b75012e02580230d0a00fc0a380ef023e17d42fb814b2dde3d341be87a90f960ccc1978329001605acaa885d90c524bcc13f874925de1c5c12c83a5008a057407b8b191596041c20840f797c62c6c5748acd020e03da0a5c11f0bea03bc34281472222080c42c411f81de008c342803f028e4444099811f0bfe1f247a6880306fa1e9208fc1912b2d03be0118685007e051c28e825b0aae164c077816a8097008c342803f028e05ac08782030266002c2c9804b0aae03be97b8ecd01de047c7a687a50bfe0b3c0a583e5032e117c91f9558832f150c86b8061069d052e1588c80823f1efc3e48a350b720ac4a9240ef821e04cc97b837d02960ac408f404b828e043c10180230d0a00fc59f804b166e2c1c1248ab880970df42304023855e008c0259451028e080c087806500fa16540b5404b80960abc0a380230a3a065c0c8857f05c6080c08780b50d0a0b2471f404b855e051c011851d032e06442bf82e30406043c05a8615063e10ac51d862b00963ccc7a180df1c1d012e0a38197055e008c28e8203021e06442bf82e30c2a0c941648147012a1fd40f584750a3a06442bf82e30406043c05a844700ca1a1402083f913e204ec9008ec31c3e074c55a89930bde03646f54041828e1562011c2af032e08fc34287e7028e1c6417a80ef2542082c250825b08421094135801705564ae4138830908ea01cc91f8f49008216ac169804b2bbe008c39c81a508ae18ec1854457a02a034c75286191cb90c2e3088457038224c4467830b1cea034c7b2430b9cee11020d2ce3f0382385a025c16b078e47bc8d690b30e921d8451d402384b6128434287e7028e1c64aef8739004638cc6fc8e3f0bda18ec4988713119e06940258e148047008c18590150c224acc2f645ab807e186c521430b81a616ac30c8ea71d4a19ac73a4309828e1a140cb82af05ea4a84105842501de09ac13882ab2572096c00b816b007e002c11f87e70e32117ca78856d21ae439c8d887e50082186c3b083c7061247bcaef8739039a0c2c32280dd01a635bc6b18d6d0cd718dc4ec85ec8c8b051cafe430b9bfe57f406b8d491aba138448d42718af6247c22f426b8d0a051c17a92a1063e10ac08f84cb21a609ac13881a10615122e06880df1d55082e3428147032e0abc17a92a101de0394245859504162664ac28439292205aa105c48b0d0a051c0cb82af05ea4a8407780e5007e0aac0ed90e723621f94ac29353041610e43a4855304c6096417441db8e0a076a245c685028e065c15782f5254203bc01f848b0556186cb7790e712ae076a245c685028e00fc18f842b2a4a1b9451d80070ec21ecc0b542f58d0a051c7a688030a3218b417a9585041604cc2c9848b2e024a545f0861b2a49122e17a8f4d0c5a1a14401803f0016051c2dc87810916132c30d842b0c8a160c1ab8a2f01be391441f8e308c8b35a423a8397145d186e00b838289171a1424583828b73289c29d42f58d0a200c7a6803f028e17fc38282e30c2e1d248b3838309960bd47f892828a331a1401f8147091e1214aa8805701f617fc3a482e323ea459c12d859303390abe09b8685028e0abc22a952d22e6117a157c1470d0a0abcb16848e855f051c7a680650a3a46d4b8041978d0a051c28c86450cd6186c22f8691002e065c2ac8136832f051c32280cb012a00fc0058685028e1464322866b0c36117c34880170e1609fc8688f4d0c5a0d4433c842519de561401d8429007a0abc2ff97651e8a1e941c385b909f229dc602819717d51a4634281471fea10aa33cc1470c8a3d343358519002e05ac15880170c5a082c09992f7252a0e0a30dcf4d0c5a051c072803f08ea00c4024820b001604cc09b80cb072e28bc00b861b02d519ae28c8685028e123c24280570cd6194c30b91f524020e0c1c3816a8cdb18448b590fd08ad19ae3428147090a123c02b8c8121ae005c2ac46458d0a051c32282030f8e3204332c017222119168e0842b028e1a1430b92a101de14643fa80e5222205ac099861b29e2561432295c10561191621c94650aa5186e07282b107064bdca4888348a331a140a396ef10061464101813301de4704950811f0c2e05ac11582b08c33013433785151d6916ae72b8e5f1cba42e4728422b8e92185c97b861b04564a4c13345198d0a200c0a3818f01ce4a4408786570c2a320209ece05027a355a282c62d04164b44a5392b709a6) (ReplayFast.packedGroup 6 0x8de792838b041b375c0b540c3807a00ac0ce80a58b2613fa015d7ff007a00ac1408237014a050406182b1091e108c2658a3b0e91030e0158281046e029401e8141091e108c265874d14764b4c061402b807a050411b8079014a0a04015848f097e33bc073830b0ada018c969820d23025c740b5430b8572342c791402b828211d4015813a85035ffc14042f588022822178c1410096185c00b865305b63202140c079007a13fc2a18568846f029401e814101ce11442398281046d0aee073860918921a22140c1690406601a11bc03d08e6193405280790282039c11b86090bca1afc15c82810a8613fa140c4511e4d08de23981410157187c16640a5807a050405280ab0c9a10ca055d7ff014a00f40a0848e814b3a3c03c803d08e6039c05580a5097e08342b68f4480f300f40738281084a4ae417a84bf014a01e4106c191088e430a03cc28125720bd410e872b007a0aec11b97232c9e0bc4b4c842508464bf4185820d243a01e416c930f070226cc24480cc86170294612844919e60fe40b5430981ce18248c88a0285eb0a0401e82bb1d1e4bf40a08229294e5a7a140c03d057605041408449255e123a140c03d02820a0415d86090c5606e420782f48503039c14042bb8282039c32684730c4a1824140c4990bca528c2834253929a36f211bc03d09ae050424792fd084610946cc92b727ea08a6aef84fe841b1824a978198840b051c30b4079984a05aa01ec07b007a125401e90e92f8211443268191041a189410281470d1e3c9c0a38078841b096c3454205807a0814a4d82cc840b11448748f26807b17ec74790e91e8a00f425b82bb2c9e083426181471d1e039c98a858d040a12940388ddd1b0a0c542844205898a4d4201ec03d01ce08141148631256e577c09942299d1e43a47a242059d1e43a4a538f44807b00f42618228807b081401e8229a1d23a3c114403d84a63a3c2f590e91b32051c4908237057600f4974969913420b447cb94c90b925f8a11bc253124212dc0a38e8f21d208dc14085dd04ee06445508ec3086d0a061368f2284a743a474786311e4d08168748e8f260e532418485f7085a18c4791825301b20812129c653028e0a042a3870d046e0c641294309a486000c0079257032210dc2258aa0845354ec1148f9a85eb47d424741b78c8e06da171c48708b10abe4bc8eb284d75a84bb280df027909668998ec3023909261de838107be0b1c3e589b709560c4ca5941b78fbe06dc6c3401f8c22007a114cdad08d63e4a10dc0e721ae182400784992d0504067cc81011f4d085e40a82b884174b8c97c8cb70ed507de285809b2d72548a0e8c97914a62af404d8dfc838b1f2440141a98c065de20c9c2350d3226e20a9c2570195053e2388048818f2a94321891d150d020648d8b64807f051c063808100962dbc0a78153010200fc210816b2f8a0114530934916d9054e0a38153018f043c0b4820301fe064c063808100962dba0c9c1690102012c01f952b03ed054e0408153030f051c073825b0a72080c2c9819d2d1a47d4a2041538102012c5b7814f828e031e0a9901c810300fc040819104b6051c03284310266043c2779111002e119c06381bd0966193487c820b235e1804b3d40c78fce015c926846281030204be0814700f6175a040c1470102185c92b88a28103051c01f87e702d6020491792570826113c226935f0c0a16fc3a4800d0bfe07148e1952b03a254f437e4081828e228a01fc14716d6008c01f814f03520204be092570c2e05aa040cb6b007e053c0d482290046051c124867f00f60204add950f0326000c3a180c71ad102065b58023007e053c0d48229049201ec0a3818f080a05ac00b808100da374c0c3842f224a037c06586392336101a0d4c023028e019407a851d0862061c0d4820b00f606f2105c14721f2114496f85d08353008c0a38466807f2dac01f8147042e043c09981a916d6008c0a3855b04362dac105855b00460964be0935f0ff61534917931528a10966011807b028e008c2eb420b842e082c115c55b028e043c0998023045210c497b81d1045609260a38023114508ae011807b0ab608a40a3867f2a1e064c4c7803b0e86342cb5042298046051c10dc41308cd085e0b5820b82d229820fbcb3516de0ddc33483af16d907567858fc51fa23ef47e9804d0e4207520f5c1470a41076e62a84b50169051e0ed814706b1076e0a3807a837b123c276845e83530644005407980f606f40d4851f00f21614908840121f643a496a8789293607cc13e836f0ead06f624a87f90b6a4b7c2c241a980f61252079c22901e648320cdc07d22e1055e46492a68297459c9a987da827f2ebc1bb9544823f138474940f789b6139474a40ef9caa3a543bf84f91235027ea618b808097051c0b881332222027c0b883a306ea051c00b81ad06321c0c39a80cb01ee2784a038133009603bc3158ebd002e3d5c4bc40f782d205c41d1864901ed042e0228105034d03de0b883a302d201f401181b3013e0c642d082091de5027e0b881470a4e05c404f868101de0dd41d18147002e06b40b481330196434c0738601270e49a4a208037275903be0a38203222206a40d640d7abfa034c06b8d5e81c72ebc5ee95450d1a011204fc1470ea6005c3394023828e1a14011817101ea119421384c70096199418f404bab0a))) (q (ReplayFast.packedGroup 6 0x33412f92ab2249058e15c8d0b25723cba071c67d028252842e991cf01fe05ac0718123815a0c22071c2b91a1628ba064c41f00e10096025802b004a028e0a385d6804b051c07382030056008c1aa8009004a00f63c5838901910096011804b0056051c22f867b05c6188c1068297001200944c28f5504b6051c0b591ef078e4bdc980402584b6012c015814705c61094881800900461e9c1c5835508be19ec3ed8623041a12fc2dc8a2701ce16340b581b125ee56f415892ca8013012c01580e7007a01c40a082e30c46002401f802306aa19ecbe28017144e0834304820305b6002c3a787db02d2032c34e80e3026e028c51e83bf047100260918071009600ac0a082e3084a00f4311829702d20094848867d0012058c09b81a500fa51420d2c3812cb9058e1ef81a513e20ef41638162834b0dfc1ef8169220601f43d284430ffe0d0c19d92cb07fe058e8e995db05650096038802b009600f40a0829705c6109409184ff02e205a40b1813713da28b401282bd2d2e028caef416385c6188cb3281a513da01ac0b141a5a20615a20b1c1b71b1202042808dda824701c4080c141043501c6038804b1bc500f6025802b0079030e94080a580d60294025802b0282030c08095cd10621e9c839812302c63afc0e58dab05ba26aa0b1c4db0e4a36a2091cdb1039e07740e18d951bca0b746d1410186e60de467b40c3809636fa052c78b009601ac6df408d86e60de459e405f9eae59240b18a2e8097073404681012aae29cc02f923300f6012c011803f018600ac052936101c5040607f97c50015038e1ab834d09ba02ac80640a580f600ac061808d014a54b491f848500be08140b580e325720ac47ab40e3811a54ac0e6807b014a081401580c32a5a48fc2ab955714e6017c9198023007e54bc304865d0f521214210810106a219bc0718eaa8203128433781d516fa4052052c0c312be08a2046c1cd00f6017c061802b01ce0234242952d0842108c0919557247e29cc29b823702d6091408082b3014a1004a9786091e56069432e4101854a0402122c30d026508de073822102d20adc1428a2f02020c34bbf412380f600ac061808d2a5a017c919923f2fc6048c20f80cd014a3a2c1458c830cde3aaa052d52d090a0adc20080a5100a14147954123839a555c539805f2fc6023403d802b018654b491f9233090a108420b81231d160adc1598401299e002c1a68f2b034b17041114123850a0a2c6468c89091605a43258a8881572ebc3d692d8811b01ec4af80c30ade02ac02f895f039a495427f81710246573c159808d02d2056ca5082851e05048e4af80c3015a15f40b581230049023692a805f00560694ae782b302d20232055c95f018602aa114c0230cf61a0415d420f860e1e9a0e6c1910399017e06180e70406017a0fac0c312be07d4283420b8696465c756820e8333157c12884dd1d39059e78391451f81017e02f807b0186059c4af819903ea029428341f58a960b320ccc95f00be01ec15480a50331069603d80c3044213fcae788f482cf017c0d2807b018600ac242952d247e059c15481f482cf00ac02f81a52aae29cc061807b090a54b491f820b00e6108c07382b91e5607ccb2792b7253205ac0b3826304520dcc1b08b1c845312840ea420b855607d695c8f2a834b030c02f840106a2555c03d802b01ce13fc10180e50b2605c407f8a7302d63b344ca923f123e07d410082ab03e6001c1e28c25015a0b4c43887b704160ba4a86857d1e92098c8c881a50c6a1f9c27f817101ce080c2508229046e0204790804516462dbc0e08320846f140480e42298cda115a0fac05f00f613fc2c980c3080205ac766891f00560ae40be803e83a739dc8074199833a05a4ae741818a6a13d20b1cf3703a6316202fc05f03ea00c401580c300f648fc039891f084609dc0298a3b0302086c07f819902c628ba10dc0e70405066613b80ff072e058e2f4960880bf07d4018802b00be0f840b1807b247e01cc48f842305b626cc13b80530332060448485791e92074c62c8c2282c70f840fa80310056017c06180e700f648fc039891f08460b6c4d9827700a606640c081631ce224242bc8a2f0b1a034c2658e1e83c30f841df81e083eb01ec01580c3090a017e061895f00bd030e0a0807a80bf030c02f81f504ee276c32783e504f107d6b6c85070b26073627f807a818701ec30f91c509fd017e51d818100bd02361428a2e80f315e407f403d88be05041f9402b807a030c015808d043601e40fa8e8f028213fc0c88543243a07320fac03d01863a3c015808d043601e432d8f2505ea00f4061802b011a086c74780790cb607d411486db05723c9a114c23702d507d601e802b028207d4114423786160f2ca8641f581863a3c01e802b011a086c03c865b1e4a112421286570842039c306816b0796099c0fa86c918ca1fec1c541f5802a07d44be92ad048a0ba413080ca84371934239819d037212648489284811b00ac01e8141011a11cc2b7408d805600f40618423041a111432d808c841b039c3048499169d023601e802305e2030c74780791e4a0e2c210842300560bb43ce84250282039c04695df246e086c224820c811b00f401182f101863a3c03c8f2507120e2c1638421084600ac176879d084a12f45138657089208dc00a90870bce26a41d080cb0119) (q (ReplayFast.packedGroup 6 0x51caab96011ad103be087802510fe04d48ca834307724c5a00ac023008200f4007800d004a0dd40a380ef002a0e2c3d380f70e7a097c0868233131e01cc22f410d99ca1eea00ac025055600f40078047021e0dd40a383c71c2600540868159826a04568ca9316821b0b1c1e3802521ee1eea00ac3c71232005466e8115260202cc796824a802b001400a81e281df008c020803d001e00340128ed904ae097443f91810f76073c07782e9071503be011802506ea051c8cb94f1051900f607f8047007e00941ba814707121e2c09b87df02ce00f476c820d021a2af427c8fcc807b066407784dd1e11003e012814707320e841f287b70f16016c130826301ed003600180410046011c0128375028e003415595bf001e0564a9e803d07161e9c0d587bb277a08cc07b828d0cf609c20acc00f004a0034155827f0082008c0ac817f007a015403380472b7e073c07e9793058e06c40df417f80aa3b640238025055656fca128243261a0bcc82493bd042d05660238003028e4eb208fc047007e00941ba81470306011403581d509f2376a007c047004a003415595bf0006003c020887f14e6008c023814708be4eb439e953d0716047a006c00f0082008c023802506ea051c4cc81d300b6056443f8a7318a2003497795bf03b90566012805b03560dd43dd828d25de0562006c047000607d401280230082016c0d5800f001a051c43f8a7307ee0ee4340817f2b7e35a20fac1471049016e07f802506ea0e243c581370fbe016c7c291451e01074e01294e7028e1d3c4cc80030082008c023810f01ca00f49d681ab2e1a09d41ce81fb05ae494a01ec02506ea00f20dfc19507ea22f4430814c830700941ba8d0b040a2b22023c02524ee011c0accd0b1f49011e02380af80460d6a023c02524ee051c10d859302b2064405780470a86060c7a2955714e600720c1c21b032254ac0129277041d028e8f79450808f02bc10d8191028e028c22f955714e6117c023901c815f086c0c880ff004a49dc0a3859302b2028c13f952b021e00fc39e81f50e86032426991c50aae19ec0b091e50a7602bc10b8215059e43dc0e981bf0305085e0a383890f1603da10ace6b1e85083e07f827f0305035e10a80d72bfa03746b941b1804a0d449de878a830700941ba8ab929f6146a051c1470a4e085c0a395df230201740c8887f01fe009493b859302b24714132825725b609741308ed92a56117c31189f302c20e940c180a3004610842f391b7041e06c210bc02504ba098476c8ec3028e1d0c12d819110fe09c422f8f970046179cb2e421581ae37fa09fcb952ace2d7208ac10f0d9102360c7852d0d0d009610a81a50046085c0468025168208540d28023011a009410a816b046e54ac0d28023042e051c5cc8acd068a00245bd852f08425c548f7856e811b023455c83771591009608a821502d608dca9581a50046085c065803f004a2ae4004979727662bba012c5cf004a04fc1c78b010df60a3c82f413f92921bec5804025875e22244a48d7f15662f1c1a28fab29ea00240228aed004a03fa08ac229042a05ac11b952b034a008c10b803f25b2137c2708bdd2a8a04fc1d796d4804b5c5c08a8024846f08dc11c80cb028e0aba11cc03f046e13e455e4237807e08dc11481a50046085404684f91666262445c905326ba2bca11bc229042e00fc27c8b60845306940118217042a032c0a38eb30ab24b645d780ff1afe53d4aa2421b828e149a10bc2152222051c2024215842a005c06581470436040410b421b82d2051c00b80cb224a4e1c869421780f6449210ac0170196051c892955714e60136026901c830f10840c3420d87121e2c3ef813700d6094a102cab929ea2b320eec1472a7a0e2c3d3825483ab2d742518b32839f099c1c3838b1d59070e0e19210839b002c048877f0a1204aca7197fb165d072e1ad802301c5070e00382b68383085c1c141b78a4206f20d2c07b028e03220aac0b52d1a064401989450a5a16cc0aa419d96560d4c5c9417d96d61a845b740f9826e5bfc07c804882c7178c2b14129ae825f6caba411f8f4e03de01f811f1f7603dc7e5411f85ce047c7df40ed8ae247c2069c62b0ed502be4108dd0809b3c7c00e900f009a0d6c03f84811ff63b640be803f03ae128427f82cd0b2605c424d819d206a528c32080af1e9101fe1ad801d2a5a247c023c01d06b6121478f902d1d7a011c0be900f007e075c250851501a61c9c72384cb2065007600e80572402224200ec35b08f640b423a8ffb08f240740b180571e3e480409d92af23ea3bbc00e8f491c8e03b40ba914f01be231c7d2840101fe04a4000807f1d7a160c11e903522be3de20b1c35b08f2015c23a847b02020254900813b255e47d4816801d112248e480e8ffb1e92391c7bc81d7094e18f40e087190ce1038e0eb901c8193175c26880c909aa378a064d0f92f82000c032950e815f4a9c8e48440806700ccbd980ae8187159c86c40a5a70a26ba038c0612329012e3ac8222805703fc15e800a804b039c0c88214801300ac0258009004a01c40a082e308be188c06495cd2cca0294061816307125c34065836f1ad10326025802b00e2050422f800905c6188c33e80250192038c17182b902c74ae479340e3824605aa064c02b00120094038804b0282117c171862301c6424406481632a5e) (ReplayFast.packedGroup 6 0x32c06683dd25b23ada037c50102e202640a8806b159900e600a8171077e0f041e1803914dd018e0b88b97032200543d48b850f622cc401e8b1b06e20f7c03080fd008e018c566829900d65bec152866715d2218c42a888301d2079405d80ab033e26ca031c71902e2034c3b592e3214e1c8a030c01502e205a45378103159a0a9476a40478806005201ec01507be064403b8c3d058e0ef41bd898f050d00ce0c88171041500560198015032203fc0b8803d16822e5c1bb804700062e4c153843f117e22f4441886100c22b3465c866700d6436c0f2406182e22e4c21f88bd108e2e5c3d487ef0cce2b32023c171172e064409b87df166204ac99c403d82d6000c0c880ff007a1eb400a8047166a2cec3778572809b44fc8114047807a064407f8047009a0a9c1268b90809b00f40c894f501fd011e01e819101fe0f5ca12876720e900f600a8b6b167a0f5c0b58003171e0a9cbb393c5075e1a8c9ec8b94806700cc0b5403785f61aea019c35b006600f400a819101fe0484001838b071201341e382c7006e46b402380d72ede032c130923c806f07fc01b848524fe25ea02ec1d72ec900ce0198003024201360c88137064e0cb443f8015237248f48924033806605042c5859309a6133401e91ef28a2011e80e85c700fd00ce0908032807b000c090803d0b2616440b5899501c500f603d8121007a123c019842106b500f60908015032205c401e89190087000ca50403d832203fc00a803d0006162c2c880430c9a4774889854e80870d5c17181d708421a3a01ec1210066064409b832d064e0cd401e8043032219340cb4043852e0484064403d832200f40238421262a010a01ec0470322164401e8289232a018402140478322162c2c8855100e2061201ec03d0087048422f403d8322263c316843508e200ce80e80258006075a00ac015004a00cc023812106b652ec0e54033804a00540c885930b16164432684512f8211cc86b802308ee153c03087f9008611bc8a981d6804b00540c8802506b600cc32684510ff211cc86b8061007900ce00a80250b26162c01980c308aa1fd402b965c806700540198047803a01060c891b88067200c0c880ff02d608ac09080150a8600cc09b887f0e2a0cb43109124806704842478803004a51448f782fb221244cc06b402586b60054012816b032203fc11581210066193423990d700c2028c2c9858b099e038a01ec19101fe05ac11581210b26162c021846f099e075a019c015004a04840c888050ff603b42bd945123de035a012c121032248bc2288cb102f100560908015006600540c880ff12f600543fb804d2cb900560b58191237200941ad8023032221fc09b898f007a00549d6845f084619f402087f9008e309409187812319011e011819110fe0ae46858d6923de330a020c59103be048c15c9124802b050400a97010ff60cd4402403d82420b8a012c121004a06448dc8191026e1ae4a1385912922162c01e8553024212346789170807b008c14b81d70b2252440c8887f0242277cafe403388be01fc80e40258322472c064401780062d6a00ac47d2241003e09b8f1e80070094001801707c200f400782d92e6e07ccaf281290bb5003e01e851d0006005c0078169028e573c00a400f8006005c0078169028e010401982591ad10106020813728a101060578003002e28f400781690c92000c00b8a3d001e00f4be286e702d201f41048003002e051c76b8ee701b203847278ed91af500f601e802500060f840b48017016a4a6c0f995e50bf20fb4880918104e500f60018017028e5dbc0018017028e005676c90d2801f000c0b481a5030e051c00b901d1f4a037c06c8e4718aa3af2006d6ab2cb9000e0b58047001a01ec087800f0006051c2ef82e30406104a007c00d00f6011c01f8147037a43e4291400d807a0034011801507160f1c01b80250712003c155804706ea018422484472b7e01bc07f953d2416509408f403d804600541c4838b058e0f1c012800f05560034023810f0082435c86c89a9022a421a01bc10f006d00560068023028e00542ac803c80b743d42cb403d804a0f942b6803d10fe1c548248346807b15b401283e506ea1eec8cb86570519005600690c700461e2c0128375028e00f402d8015226601748c096ff08de389c2ac80ff0fbe0374129405b821e00940a38ed900ae384c1ce827d040603ea01ec00f001a043c012839904c2005401bc0571c250056011878b028e010409b80430e59003e006810f004a003c00a800d004600941ba80610892018c22380a100b60f9411987ba802b00340118047004a0e241c583e5002a112402b8063088e029c07f81f32b7e0a6ca9e811e802b0034012810f001f051c10187ce801b008c0128041001e003401e801507160f1c0598037121605ca059c3c7021e242c3644037804600541c583c7004a0104007803d021e00347098147008e242c059803705c500560128147002a26640118041007a003c006804701de04340a58007018a289443f80f702690316012800f007a04340a5800701fe011c08781590189052e1e392d725f607a2077c025028e00544cc8023008200f41ba891924160a3407783c710e25662077c023004a0dd40208147002a26649059425051a1f6c01e800f001a011c003814b0e9e03bc8cb826f04d2443c0b090d281ef)))) (q (q (ReplayFast.packedGroup 6 0x8c32382a508023e92019c9931c0e026c5294011808205a40068381006601f41bf8011030241bca284011802600341fe8401008200441f0803301ea0d6c27f802307020dfc02397a7009a15e407c91b52d3609dc8e990a7212200f2026c00d0802010400883e102d20e04019807d01ea0d6c011837f121224aca284047801a0ff4200804100220f840b48381006601f407a835b00460dfc223844528a224ac872827723a61c32020c01107c203d4006835b00460dfc200962d1db206840c581fb121209dca5f85788023004c019835b09fe008c0b480112fc6042c4bc8039818201ac15281f7034d004600980cb001a0d6c01180f5019a05a427f837f002245f475b80c70e8a026c6fc4011802600341ad802301ea03340b48381006601f427f8eb7018e1d1404d8df9270e0174009800d06b613fc0b48381004603d40668eb7018e1d1404d8df9016a292c16a837f007215e42ba80110fea1fdc20083fd07f2328c9529591043a02c201cc00d06b605a41c0803300fa11e4a284033802600341ad84c7006646ec2b587f508e20b7a019c0130a5a131c0c7800d07020d6c0b48139229615243fa814e801b004c0b48039001a00cc09b91b5008213fc70c8013098e063c8b883d925161e82020c013001a131c0a38039006604dc29081390a9211fc8b8403d88720612006c00d007200f4b169170807b2244006c35b027205a4006403980721f2c401818d02d2000c01e824900f61a2c3268311033500f601c87cb100600f409c804101ca0a842289170808300e43e58803007a04e42419170807b000c2bc809508ee16d201cc039006722440b4965d00665aaa01cd1b922e2263c0b482a3060602e2019c013098e01ecaab8483195e5c9200ac4ff06b5004e0c8801502e2162c01c804d0b1a0884001806100c600f4009829506fe2a4403e812100660284875849b038900ce0c8804d00062dfa009c121007a064402682210056002c2c9803300260104a67807d0a9a25142834033824200cc03080030322162c026858d005600540b890a906464a1ca60845f23723b641a584010c0d0106023806e8027048401e801500c20f7c0018191009a08840eb80410026076c2548e3c80df048401e800303220134110859106b63bc48118a912e2a075a023c03d00c6005403083df00060644026800b0786088401c81710b162754377801315562c546318c1f27be040c7684041800606440268171019603344ea948100dd00ce0b88191009a00ac9058657007a162c2c686270eb21e8c6548f2d000644fc00a806107be1644090845f2aba00cc82a8271027601ec4ea94810842075c037403380fe0644026802b007a162c2c686270eb21e8c0b88f2d0242482c32b845f008232a4001913f002a01842008ed9006627544b34041807a005403083df00060644026800b078608842c5858d0056164465d83350546472c0239715102500f60308191009a00ac005801502e21acc01e87850242482c7968ca90cae45bc020845e80c701340c88b6480c306440268b6500c60182050c5010dde3b92030c191009a088400580610d660a5403e8a91026e000c2e28aab0a02048476240638322013400580610d660a54015876716e22c445188b2680c3064402681710cea2342026c00302424074026801502d2018c030850103ae005453480a1008a028c5c882bd0d661d9ca498b148147169c00a81050a56170c1dd899d2b8e029458a88690ece0e0448088a90ffe136492540a194d200542c985912f5a0fa40b691a117221a8c58a8a930ece2042031c1d7009a00540b48b690a22298403197ad10fa2db2031c01502d22984022810500c62c343598b6d2a2a3bbc56d86ed002a1a8c0d195df07f603ca031c0151492524c5b6876705790136026901d16d200e40c8817116d61eb418d903b0e4224648fe902c809b06440b8804d01421f7c89f901d00c22e3c0eb801507be064403182c706f6151451e81530cde150c1a3969280c72c5400a81690b26164453489dd28b201145c8971500c61572050c04d00722e3c3d6903a809b00540b480390a021bbc0c88171009a409c0c887ad0f722cb4535803d162e040c05180a1131e1e8477140a183223c641ab80a11d89028e0c8812706ae406477180a1860249a203fc19102e2116a038c0031725018ea6792488073000c01c81711725018609084fb032201b4030922f1ba5018627d843c807305c45b780630a02064400a817100e223445cb803901422ba414f806103f229bc566886701320edc035837916c2182cb488009173201142ff8193257501860b880a115d2005438c807f07c2011c1bd8b1b159a018498d82988143005438c807f07c205c415487b303e60e9c58d8007055a0182038c7190a0201fc00a8171159a01ac152812100e22ba415481e11b5501c60b880150a0201c456682a502d229bc035886701320edc5b08151001203f40828655008901fe0b880cb019a0f7496c806e80e3140403840638a021ea4031807182e201c4566806b054a05c45668a6f002a01fc050837f007a2c6c090810306da36dcb0e8eda814305c45668191170a005409b8b3102560d8409084011e1101fe0908f9280e305a400a406f82423aba031c7a90a021c640c8801502e22e145cb87b1166200f458d803900c609fc0fc8a6f02060ecc0378ae90552) (q (ReplayFast.packedGroup 6 0x345ae8ae5053a559c00f8a6b172a0f4424b94c6803f025c285800d054e0eacbe786b1013a22ec45f888b11c621544248211042612c407581af12ee05d41ca81ef0c1e11a40ec86372c7a24cc01388c910ee249c010801f0ede175200ac097001a00f400a8035013200ec020847f1395010601d84f103d611f4020851722e101061538081024e3e94153835107ea22f443088b920a60fac043819d00d61e4441583c701fa010201dc2a707d60d6c78f847d08e211fcb2e945106a2056c94983f5284a22ec82b803b01ea0d4c07f8885025606ea01dc03b0086480c2b592f3087218a409480c70e4502660cf800c8083023c1334035801a067c0068097007a005402084f1006a0264050880323721f2cb1640a180a6019c0408127054e0d44a3483f5117222fc45e905310aa21840758145011e03f41c383eb255e06747ab8086813302041ad8041054e0fac0c284550ff6200c1a883f51172414c04c833106fa0674b4f808681330a9c1a883f51172414c09b91b5088a4ba488e8f45010f02f455f408181ea0d4c09b4035801a025c01e801506b613c415383eb1e3e028421d847928a259740ae835107ea22e445d88ed20ae021c07a835301fe02043bf812b0b96124ca3984e9165e102c01a4087807a13c400a800d012e0d6c050847928a2056cb2e8041054e0fac0438db3033a022c08b86b301320112043c479021e071c1f380cb04c2021c0ce410f938a3af2050c00d012e00f400a8f1f09e2010415383eb021e03d41a980ff110a3e944bd812b014201bc3e0830f073e2cbc374912e821f061403383eb0086480c2bc856b03161f1c0228fa5021e0fac050806f0796060c0f9800701322014448815b05fe08ec79586a3030102661f580a100de001c1a883f5117622fc82b885501d6023c1c382f7018e1a8c8418079830e2e62021cf1f1f4a028403780e3000e1acc0cd404186b60fac34181a1033e13c424180412cba010c4bd8078808319f40bb82a707d6068c09b813921223e94050830f0082197c153835d208a5fcc45f91fb109225dc04c87308347022c7d241a186b60fac23b8198833f0fac0cc408b80de038c050403d92b20032001c0030079004e009808a811b004c046419d8006070a0cdc003039906660098526832f004c0fe419380260f620c8c00306cd063600185bc830f000c2d741838026166a0b7c00302dd0606001850c818b000c062417f80060a0a0bcc013097505ce009890482e3000c260416d80060bf20b3c00309390136001804c82c7000c1c8416180060f720afc013067905660018a8482ab000c49c4153802620a20a8c00319f5053e00994ea8297000c13d414780065f8a09fc003260904ee0098d2a8273004cbd3413580064372099c00323b104c600991588253000c853412380061c42090c0030dc1047e00186e2822b000c595410d80062e42085c00315f9040e0018b3a81f7000c58a40f98026165a07bc00315c503be0018a68819f000c15a40bf802604ca05ec70f1599026637486a32a41016e009805a812f003404c8003012e033c57180bf130222ec82b801516b613acad8809d0d6629a458a9427284a4f6405e8044817f000c1eb83d3033902f63b386a31119025e1f5816b0006025cbf180cb017a0f74b3840bd800603d41a980bc812f000c100823f01c6001c04b8b9301ea02f609b86471e3d025e0018b2b0d662e4491a88bb20ae238c45c88ed20a6230c1d783d3007e271c1f5960b20ca173c9a087a90c7e1ed437a80ff109601142d290832c2e184c34985f3092613e404b84e9087601242948588812f02f40f882c3017a02fc20c8841012e12ba04cc003171d0036001809901de00345c740ef82d6000c04c81691675026604c8169167a03bc00a80f901ee03ca07cc00300262ccc28580ef1682043c56a8283013a0654a13942527b201143be8bc92d76168c2cb8529166a124c2e788b081ef05a407780070d660392079c00316822bbc37880cb2a8a59c2077c35301ea024609b80911e3d02660b5800d16d629ac0778ae52a2a0edc14f8099172a06cc11a8b970d461bbc0af40ef801a2dac07781b3299e02545cb8b5d11e22bfa077c00d172a00542d840ed82820d6a074d19925365942020c00316562c8c5988b2100822cba072c003166a2cfc5a08b3b1666010637785cf0926010447740e390e2001a070c013098d037e81490410fd240c203ac003088a193403a81b681bb000c34d870c81b3004c1e6852d01e227f441c85ff12e61f4a06bc15b02a9034e0018304802b004c00a40d1802613fa066c1312bd10326080835a807b156c01e40c780060702013c61d004d031607884f280bb0f9402e40c38006166205dc00d11a102ce00196768163000c123401f83b2007a025c00d009502be0c78d1c8157000c13640a981e23f0a053c00d044500fe01f8b68814b088453240a380062b1a050c00305710256a67845280ff000c93c406f80060ada031c18f0a9d01861b4836280bb1d64054404d801a1222023c13f16790106377850b0d5a238406893c5071a44ea019cd6b08025972011c915029d004616882df085211c43d08162801b004c008800d06b613fc011837f02d204dc01997ad052a00f678f86470efe04ac52d9719165d00ce0098169001a0dfc1c0835b09fe004403e81371e3e1dfca2893870066) (ReplayFast.packedGroup 6 0x3ac03394510052106c01e86cb015d00f600782a70a7a08647d24029801a007c1bb83891fad00962808025192601045b64027801a007c1bb883d001a0ddc007843f06b6005c45d9057004e00a401e841f001a142c153818d07aa2d7c585836b0e4e41b201ec01f07163f3a014c141031a032c1ea85f1054e050c5b64027801a0ddc007835b002e001c01481410b3e009a014c00d000e0ddc007800106b6005c21f88bb20ae00a42cf811f004a405a014c2a7007a025c0304017803e00041e79155013d003e006980901de0ddc000818f001e0f3c00b80fb075200a4036803f00e20f5c37c9483044203f4296858f01f100fe006801f013100a6006801f001e005cc0480ef079e0ddc0148497081a102c0b28385028e3a7a014c00d0002003c00b80fb0752602407783cf031e01c41eb975d0df222e4110905311da14b402380f90922013c0148311004a00fc02c807502a60d7c06e810b022a0f940bc83372091013e1f880298f52582c01f4017a2aa0002007c00d301203bc1bb8001021a00a400b800f2a7a324c047906707ea22ec45f905710aa00f4036809101d5003e0068029002e0434c0480ef06ee000407d800f20ce0fd445d9057007a0d6a007c00d0ee60ddc0568c25000e03f4716831713820eb4351800e80530034086980901de0ddcab385a901ee00a407d80070ee638b40a8885680530034000980901de54f40478377014601ac41584f1033100060069809009e011404e8001005201a4077810d002e022c1e397fd2ace0b1c1eb815101ee4e4c0384069801a0ddc153843f117622fc82b885529b229b45af83c70a1601a407e8267011e03ac0358aca80d300341bb843f117a21840bd4029801a0274022804f167e2ccc081816f0ee2594c4b188490ffa2ae2000c01f001a0274022804f30121b9c1488001167e2974583816f0b4a0dc41da810713d629242f09331163a088432f87a901be06540728155000e04cc9544001801a0ddc00085a3005201a40868b19054e10fc08380bc80d300341bb890729b201bc07d402994b2241c53640018002043448380fa800300341bb82a7087e16741ad88bb117a222c44f88f920ae218442394d90fe2274458c86610cc6041c23681ed07520b940a682bf05824a9c0148069118e23340008925108606243538092813b03b40cc40978a022db2043d067010d024627d803e8117003408681031d320452037d06b087d01860458f92809f0114030816b009e02449ec94250d461d9c0378097013a538c0508b3116420454153850b278e2c8a050c00d06ee50943b380a1001a01c43d793ed0b9e00fa050c00d06ee50943b382a70b3a25543d78acc813b003459981031682168c2858b1d06ca1ebc1ed82070dee4fb407e894f0b0e26c204bc01f284a1e149ec8627079245dc07180c5106d01be030809100de2ccc5778b41010323c459a406f9c5a01bc7d24061801a05ac02783c901225094206840b27b21d9c04083771c5a25543d4841d02b23e940308fd6810300349ec8103163a2bbc1b282931fae3e940678061845a00dc121404f82d600340228091079e025c1bb80a1020e1dd404e80c307ae013c103975d00c215842048221117622f40368069113e21840f68149057e049c096808110b6168c0ab40c3801a01143ba810706ee2d8403885a3054e10fc05ec3170fb222f40a488ff024e5dec04082208143007c07d8b0d087e22e4829870f1636027e206883c813b003400f809701330ddc1e7840d08160e14716806f1f0d025e00f8091012e50949ec944325d604fc5f7813b01a5025e0068045160e1dd4083837101222d04583810316662cd407986ef000e2b540bf809d053e06bc9e589408123024404b8099299e0f3c20580cf092e040c56a829f02ca55147454099801a533c56a810327b21a8c5a08b350dde0fbc49f90531222032411040978122602452e4091812205aca6783cf0816033c8338fa48123007c0068377299e602483383f51172414c06480ff29ea29bc0388ae9284a0eac3b3817d0b3a02f2043c29f15a90166078805900b502160b9823a808f007c0a080468103003442388fb0a8214a4bd18050808f10845e7808d0185010e44582128083003401e80850d5e2b6a01ec01f100e0504210803d23de045c1708135037100f621081412e2a1554a8587670d46459201dc40d012100d641c89bd0d2e0482013c11f206500860b381ad06320f8c1df95e5055203a40b1401f8fce003200ac3b30029006e296818f00ea111c304819700350056a66932f0959003e21081b8801b00340768098801b008400a800d012e0a9c1f58b5d165a009c1e98a6b2ff6007c5ca8ae50eda411445d889f001e0e1458b8f87284a1d9c9ec9511045a251a007c00d012e0a9c0108015165a2d740138a6b208a22fc42488b920a60f4cbfd8b95003e2b94285800f0a4a2e5a007c015001a025c15394250f2e15dc35186c50e5e1ba4870809f001d008600a800d012e0a9c1f58021058e2d740138a6b006a2e540238cab15ca34942c094c6806b00545ae802714d600841e3800d081a531c5cb801f15ca21c457f88f116d5009e00a8097001a23ac14e971907a2531c572845d172900860108015001a025c1538b5d162e0ea40138b95044a2e5c8278b6a804f00540068097054e32acb8c8d25000e29aa010c015012e))) (q (ReplayFast.packedGroup 6 0xe001800b000a0a8c1ad80d103ce00240358a53157a026c7234009800200242008011800e00046ab8d6b0c660b22002c00706b2007c00080130006002c03e852d00ca063c0808011002e1e8400281710352127c07c401787e20404000852d031e001cb2e83fd002d004e001800b00fa14b4032818f0602001c00090e30ad60fc432b8013035a490c02d810103ce00ca009c01f00fa5d5485582df0022064c273400b82d20002001c00102d20004005835b00260dec17d80370056034409b80028027002c1ad8001077a006426491950026006c8b78c3d147a0ce418e401b803e0ef40078319014e557c02587612b31004e26491950026000200cc00122aa034400c801b046205b408f803a8037003400380cb1f520de44bc8ebc8033000494d80b50b5a004e729831d0031002e1ad81010016455403281110232004c2b5847105be06443c3879b0035004e0008101000e004c1bd84011a1245f46b54013801a00040058065020203f4009847d0a9a0084729801d01961faa010c00d01ae0b24721401d8002394c4bc8039028d004e29681190002063c1de800705be0bbc00990e326ca053c03f8184802700041ef8013264d002e08080072f56002c05c8ec305d5002e08097ab000e00040058ec30065002e00081012f56001c08e913300650026b2e80078002002c03d9557000e02348dc801d001200b40b4811a801301ec003800b0011007600e800922de015493a401d831e003c18c80bf014e11fc3af8062801350dc0704007aaae00040058021000e0c64004930f001e586c00e400980420022003c021000e46e4005802b000205a415e807b00124c3c0688002801300340008169008a002c15e8008800f0034000802102d2011400582bd000e002614884e31dd9001e03d80450002002c15e802102d2001caab930f2c36062c00483e302023b649c380271d7a391c16482c517ba069cb8c80c0804f0ef4018802f187e0c1c6d784011f420e6c13980aa8013007caab80010042002c987961b077a01ec02282bd02d2001c0598009006200bc61f830705961f7485088d70282055420087228013007c00680b30002002c15e95572c3600840b4804500e6015c2b1815f0a661944013800914a64d245654027808a000400582bd02d2001c0aa872308022242010d55700420002005c001004e555c046800b004300b40b4811c8017007c013807b011a002c014800102d200d486685a10bee18bc05b95a507c606b4080814b270e00840b6803b8592390201ac02700f6002c03f800100520ef40548101270e3b6401a840105f248e41fc8f57048241545594035801a00040d98e471d7a0b2404a816112f20de47e94029804e002c000808d0029009e00f800b0eb201ec0008029004e245c27e81a90dfa05a40d680d1024600840b682c9016a3902013c01f001a00a403d8027001600043ac8113036608d41e180a90f2a32a49058f2d01a217f432b8121012a058406591b92e6a4e1c0e88eb706f2203ca40840100bd00a6000800b00960f7c3ac83bd06f600a48dc916e8053007c0144027803e0004005804b07be1d6400a83bd004e45bc1bd8029995206b433b8402804f000400580150096014c93592af016d005600f9443004d002e01491b9003e002c00083190052003c1ef807725d61b9ca2180f1046a0f0c3138609059e0d241a78401247e01540da95d7049e0174098813f0972434a005c001063200a400791b900ee01ec070814108f2002c11a86a312f602945b28b11002a2d5a005c97b001500a603d8029062211e40324029805258b400ec01d0af100a600f807b00020f7c06680290dce0ef403b837b025e100c000837b077a07e49579497253900a600f807b0002044c11a84ef0c4e11e42bc8049025e1d6ca4b87a3016e527c51e4027803e1b9c97583c302490066026800f8176003400f853f0ce9001e00680ef26920432000c09d001e2ccc013980914ba00040c7801911ee14b458380f900522d0401a800701022bba01acb3302062b54043817f07622cd49e285650726010c4a0402981b200d200cd809001e297401383cf0076009c0009155001a03fc0078b410b9a2ccc081850b004e602452e8b0706e2042458e802901c62bbc1498aa310ca0062014c00d0f5a040c5998ad5010e05fc1d8802912da143a014c1031116084c1c985b71669009e04e80b10002003cc048a5d032a2cd40068b3f166616a40b781030fc22bbc003953d011e13dc3338ab8801f003c0b540258a5a063c00b83f1065a0c9c0bc4017865e0ca40bc400f803e00340008377001e455410f400f803e003400b8377001e10fc45d90571172414c153835b01a2009407f851329ea51cc5b04025801a0004007835b002e06640688377087e22f4430852d0322009401380fd022e056c01e82df08e200a42b1403d801a007c000852d001e0d6c0688377087e22f443088bb20ae063c3b3803d0eb23314042859f22ca01e201ec52d00a200a60938148804f0034153835b06ee0b442a4876708e20c443d48954804b007c29683c702ba0b442a484fd0352008a00bc00d06ee003c0008017087e22fc42488bb20ae009c012800d0002009ca9e808f022e0ddc007843f117e2154153835b01d6019ca2880290a625c5c843829680530034000800f054e009c08b953d011e0ddc21f88bf10aa) (q (ReplayFast.packedGroup 4 0x40028003001e0c6432a80a6801b01140008169001210041ad80d1001a01ac008810514a50046000800302d23b5406a80db1c9a3154702400d800210040018169000e36b46bc81050021002e001800722e200340058001000a001c200892b1ad100360058003000e00040e4826a801700040018169001a4a6c8c0800522fa001c0e4800a801b039c05f400b800e4492002c001001a0efc00283df000605a400480e106b605040058013064e0cd42d695db06220b44296854900ea008a009c003000e5142008ca53054a03ba005c0010012100400280e106b6050400683bf000605a40038025001635ac008887f01b65a82006c001001a1004004400d800200140c7816900120ff405f835b028202d4164800b800e0014001813d1ad6009443f40098006001c8b840058002002451e800d0012001402280030002002c00985a7002e01ac55a877513ba08bc0418ac30a52049c02880151dd9005e00180071af9004e000800302d2001c0778a5300d60a946ba4009800a00040048401008a002c0018edc801700040b484e28013007c002800107be000c1de930f06f60b1c0048e59193a0d2420a90f72b7900260008003261e02dc317837b058e0ef40b48007046a1e1411380090a8a3ea485896fc8013007c1ef91eb244100160018007173d) (ReplayFast.packedGroup 1 0x40018169000a002c006800f0a920b443168009000e1314490917d0ad50026007800d000a24ac8998ec30111001e0008007001210046b5400f801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40014 : (runProg 6 (evenMask 217) (s40014,get4 s40014 0) p40014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s40014 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3102 u108 108),Z7770,(R u1 Z18 1)⟩,⟨Z1095,Z4508,Z1095,Z1095⟩,⟨(R u80 Z1649 80),(R Z5380 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2513 113),Z6901,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1202,Z5092,Z1202,Z1202⟩,⟨Z1860,(R Z5561 u103 103),Z1860,Z1860⟩,⟨Z2666,(R (R Z7106 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z465,Z3716,Z465,Z465⟩,⟨Z1354,(R (R Z5233 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u8 Z2040 8),Z5747,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2817,Z7332,Z2817,Z2817⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4140,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1452,(R (R Z5300 u15 15) u79 79),Z1452,Z1452⟩,⟨(R u45 Z2298 45),Z6768,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2976,(R (R Z7636 u44 44) u108 108),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3232 u61 61) u64 64),(R (R Z7811 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1131,Z4575,Z1131,Z1131⟩,⟨Z1749,(R Z5405 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3566,Z281,Z281⟩,⟨(R u8 Z1218 8),Z5160,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1924,Z5598,Z1924,Z1924⟩,⟨(R Z2731 u125 125),Z7137,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z509 u76 76),Z3763,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1384,(R (R Z5249 u15 15) u79 79),Z1384,Z1384⟩,⟨(R (R Z2079 u72 72) u103 103),Z5800,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2846,(R (R Z7387 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z941,(R (R Z4200 u15 15) u79 79),Z941,Z941⟩,⟨(R u93 Z1490 93),(R Z5318 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2333 45),Z6812,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2995,(R (R Z7670 u44 44) u108 108),Z2995,Z2995⟩⟩⟩,⟨⟨⟨Z88,Z3327,(R (R Z7848 u64 64) u128 128),Z88⟩,⟨Z1154,(R Z4648 u103 103),Z1154,Z1154⟩,⟨Z1788,Z5438,Z1788,Z1788⟩,⟨(R u49 Z2587 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3618,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1261 29),(R (R (R Z5201 u15 15) u79 79) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1960,Z5643,Z1960,Z1960⟩,⟨Z2764,(R (R Z7166 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z573 12),Z3827,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1405,(R (R Z5267 u15 15) u79 79),Z1405,Z1405⟩,⟨(R Z2159 u44 44),Z5859,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2878,Z7535,Z2878,Z2878⟩⟩,⟨⟨Z993,(R (R Z4234 u15 15) u79 79),Z993,Z993⟩,⟨(R u93 Z1529 93),(R Z5340 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),Z6839,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3030,Z7703,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1182,(R (R (R Z5065 u15 15) u79 79) u103 103),Z1182,Z1182⟩,⟨Z1825,Z5493,Z1825,Z1825⟩,⟨Z2633,Z7066,Z2633,Z2633⟩⟩,⟨⟨(R u8 Z372 8),Z3671,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1329,(R (R Z5217 u15 15) u79 79),Z1329,Z1329⟩,⟨Z1987,Z5704,Z1987,Z1987⟩,⟨Z2783,(R (R Z7247 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z711 80),Z3876,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u12 Z1421 12),(R (R Z5284 u15 15) u79 79),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2210 u44 44),Z6734,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1009,(R Z4288 u84 84),Z1009,Z1009⟩,⟨(R u93 Z1581 93),(R Z5358 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6867 u44 44) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3049,(R (R Z7726 u64 64) u128 128),Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3179 u61 61) u64 64),(R (R Z7778 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z1111,Z4520,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1206,Z5111,Z1206,Z1206⟩,⟨Z1867,Z5568,Z1867,Z1867⟩,⟨(R Z2676 u84 84),Z7110,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z476,Z3722,Z476,Z476⟩,⟨Z1358,(R (R Z5237 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u8 Z2045 8),Z5757,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2828,Z7345,Z2828,Z2828⟩⟩,⟨⟨Z906,Z4156,Z906,Z906⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5304 u15 15) u79 79),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6778 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2983,(R (R Z7645 u44 44) u108 108),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3237 u61 61),(R (R Z7818 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1135,Z4588,Z1135,Z1135⟩,⟨Z1753,(R Z5410 u84 84),Z1753,Z1753⟩,⟨(R u113 Z2554 113),Z6987,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z3575,Z291,Z291⟩,⟨Z1229,Z5172,Z1229,Z1229⟩,⟨Z1940,Z5608,Z1940,Z1940⟩,⟨Z2743,(R (R Z7144 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z521 12),Z3769,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1390,(R (R Z5253 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨Z2853,Z7495,Z2853,Z2853⟩⟩,⟨⟨Z962,(R (R Z4211 u15 15) u79 79),Z962,Z962⟩,⟨(R u29 Z1501 29),(R Z5322 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6820,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2999,(R (R Z7681 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3335,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z4668,Z1167,Z1167⟩,⟨Z1801,Z5454,Z1801,Z1801⟩,⟨(R u113 Z2602 113),Z7022,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3633,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R (R (R Z5205 u15 15) u79 79) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5654,Z1967,Z1967⟩,⟨Z2771,Z7204,Z2771,Z2771⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3847,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1409,(R (R Z5271 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2172,Z6715,Z2172,Z2172⟩,⟨(R Z2887 u128 128),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z997,(R (R Z4239 u15 15) u79 79),Z997,Z997⟩,⟨(R u93 Z1533 93),(R Z5345 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3034,Z7707,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3451,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1187,(R (R Z5069 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1834,Z5505,Z1834,Z1834⟩,⟨Z2647,Z7084,Z2647,Z2647⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3677,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1336,(R (R Z5221 u15 15) u79 79),Z1336,Z1336⟩,⟨Z1999,Z5708,Z1999,Z1999⟩,⟨Z2787,(R (R Z7271 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z819 80),Z3880,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u12 Z1425 12),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2230,Z6740,Z2230,Z2230⟩,⟨Z2947,Z7601,Z2947,Z2947⟩⟩,⟨⟨Z1042,Z4332,Z1042,Z1042⟩,⟨(R u93 Z1594 93),(R Z5363 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2476 80),(R (R Z6883 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3054,Z7733,Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3183 u61 61),(R (R Z7786 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1118,Z4531,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5392 u84 84) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z6954,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3533,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1210,Z5121,Z1210,Z1210⟩,⟨Z1871,Z5577,Z1871,Z1871⟩,⟨(R Z2680 u84 84),(R (R Z7117 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z495,Z3738,Z495,Z495⟩,⟨Z1368,(R (R Z5241 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u8 Z2049 8),Z5777,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2836 u103 103),(R (R Z7352 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z927,Z4184,Z927,Z927⟩,⟨(R u29 Z1473 29),(R (R Z5308 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R (R Z6799 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2987,(R (R Z7659 u64 64) u128 128),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3259 u125 125) u128 128),(R (R Z7824 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1140,Z4602,Z1140,Z1140⟩,⟨Z1759,Z5420,Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3594,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5193 u15 15) u79 79) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1947,Z5616,Z1947,Z1947⟩,⟨Z2750,Z7150,Z2750,Z2750⟩⟩,⟨⟨Z558,Z3793,Z558,Z558⟩,⟨Z1394,(R (R Z5257 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u109 Z2116 109),(R Z5827 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2865 u64 64),Z7506,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4219 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1505 29),(R Z5329 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z6825,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3009,(R (R Z7687 u64 64) u128 128),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3390,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,Z4732,Z1172,Z1172⟩,⟨(R Z1814 u103 103),Z5464,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z7055,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3644,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1304,(R (R Z5209 u15 15) u79 79),Z1304,Z1304⟩,⟨Z1973,Z5666,Z1973,Z1973⟩,⟨Z2775,(R (R Z7214 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z3860,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1413,(R (R Z5276 u15 15) u79 79),Z1413,Z1413⟩,⟨(R Z2184 u108 108),Z6720,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2891 u128 128),Z7570,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z1001,(R (R Z4245 u15 15) u79 79),Z1001,Z1001⟩,⟨Z1553,(R Z5350 u84 84),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3041,(R (R Z7712 u44 44) u108 108),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3456,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1194,(R Z5075 u84 84),Z1194,Z1194⟩,⟨Z1845,Z5531,Z1845,Z1845⟩,⟨Z2651,Z7095,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R (R Z5225 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2030,Z5715,Z2030,Z2030⟩,⟨Z2796,(R (R Z7289 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z3884,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u12 Z1429 12),(R (R Z5292 u15 15) u79 79),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2235,Z6746,Z2235,Z2235⟩,⟨Z2958,Z7608,Z2958,Z2958⟩⟩,⟨⟨Z1065,Z4396,Z1065,Z1065⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5368 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),Z6888,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R (R Z3078 u44 44) u64 64),Z7742,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3207 u125 125) u128 128),(R (R Z7799 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1124,(R Z4559 u103 103),Z1124,Z1124⟩,⟨Z1729,(R Z5399 u84 84),Z1729,Z1729⟩,⟨(R u49 Z2530 49),Z6966,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3542,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1214,Z5138,Z1214,Z1214⟩,⟨(R u109 Z1905 109),Z5588,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),Z7122,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z505,Z3759,Z505,Z505⟩,⟨Z1380,(R (R Z5245 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2068,(R Z5790 u103 103),Z2068,Z2068⟩,⟨Z2840,Z7373,Z2840,Z2840⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4192 u15 15) u79 79) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1484 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6806,Z2329,Z2329⟩,⟨Z2991,(R (R Z7666 u64 64) u128 128),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3317,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R u65 Z69 65)⟩,⟨Z1145,(R Z4624 u103 103),Z1145,Z1145⟩,⟨Z1763,Z5427,Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z7013,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3614,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z5197 u15 15) u79 79) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1953,Z5632,Z1953,Z1953⟩,⟨Z2757,(R (R Z7155 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R Z562 u76 76),Z3813,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1401,(R (R Z5262 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2136,Z5843,Z2136,Z2136⟩,⟨Z2870,Z7518,Z2870,Z2870⟩⟩,⟨⟨Z988,(R (R Z4227 u15 15) u79 79),Z988,Z988⟩,⟨(R u29 Z1509 29),(R Z5335 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3018,(R (R Z7696 u64 64) u128 128),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3399,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1178,(R (R Z5060 u15 15) u79 79),Z1178,Z1178⟩,⟨Z1819,(R Z5482 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2616 113),Z7060,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3653,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1322,(R (R Z5213 u15 15) u79 79),Z1322,Z1322⟩,⟨Z1978,Z5695,Z1978,Z1978⟩,⟨Z2779,(R (R Z7237 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z696 u13 13),Z3868,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1417,(R (R Z5280 u15 15) u79 79),Z1417,Z1417⟩,⟨(R Z2188 u108 108),Z6725,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2921 113),Z7580,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1005,(R (R Z4252 u15 15) u79 79),Z1005,Z1005⟩,⟨(R u29 Z1564 29),(R Z5354 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6861,Z2435,Z2435⟩,⟨Z3045,Z7718,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3495,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1198,(R (R Z5080 u84 84) u103 103),Z1198,Z1198⟩,⟨Z1851,(R Z5551 u103 103),Z1851,Z1851⟩,⟨Z2659,(R (R Z7100 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z447 65),Z3708,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R (R Z5229 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u8 Z2034 8),Z5740,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2804,(R (R Z7319 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4123 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u12 Z1433 12),(R (R Z5296 u15 15) u79 79),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R Z2239 u108 108),(R (R Z6757 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2965,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u93 Z1082 93),Z4452,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u80 Z1638 80),(R Z5375 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),(R (R Z6894 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3093,(R (R Z7752 u44 44) u108 108),Z3093,Z3093⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3103 u108 108) u128 128),Z7771,(R u65 Z19 65)⟩,⟨Z1101,Z4513,Z1101,Z1101⟩,⟨(R Z1654 u128 128),(R Z5381 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),Z6909,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3512,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1203,Z5096,Z1203,Z1203⟩,⟨Z1863,(R Z5562 u103 103),Z1863,Z1863⟩,⟨Z2668,Z7107,Z2668,Z2668⟩⟩,⟨⟨(R u12 Z471 12),Z3718,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1355,(R (R Z5234 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2042,Z5751,Z2042,Z2042⟩,⟨Z2818,(R (R Z7336 u44 44) u108 108),Z2818,Z2818⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4144,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5301 u15 15) u79 79),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z6771,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2978,Z7637,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3233 u61 61) u64 64),(R (R Z7814 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1132,Z4576,Z1132,Z1132⟩,⟨Z1750,(R Z5407 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2551 113),Z6982,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3568,Z282,Z282⟩,⟨Z1219,Z5163,Z1219,Z1219⟩,⟨Z1930,Z5603,Z1930,Z1930⟩,⟨Z2734,(R (R Z7138 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z510,Z3764,Z510,Z510⟩,⟨Z1385,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1385,Z1385⟩,⟨(R (R Z2080 u72 72) u103 103),Z5806,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2847,Z7489,Z2847,Z2847⟩⟩,⟨⟨Z945,(R (R Z4203 u15 15) u79 79),Z945,Z945⟩,⟨(R u93 Z1493 93),(R (R Z5319 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6814,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2996,(R (R Z7671 u44 44) u108 108),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3328,(R (R Z7850 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1155,Z4656,Z1155,Z1155⟩,⟨Z1789,Z5445,Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R (R Z7019 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z326 u15 15),Z3619,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨(R u29 Z1266 29),(R (R (R Z5202 u15 15) u79 79) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1962,Z5644,Z1962,Z1962⟩,⟨Z2768,(R (R Z7169 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z579 12),Z3829,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1406,(R (R Z5268 u15 15) u79 79),Z1406,Z1406⟩,⟨(R Z2160 u44 44),Z5864,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2879,(R (R Z7545 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z994,(R (R Z4235 u15 15) u79 79),Z994,Z994⟩,⟨(R u93 Z1530 93),(R Z5341 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z6840,Z2382,Z2382⟩,⟨Z3031,(R (R Z7704 u64 64) u128 128),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3436,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,(R (R Z5066 u15 15) u79 79),Z1183,Z1183⟩,⟨Z1828,Z5495,Z1828,Z1828⟩,⟨Z2639,(R (R Z7067 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3672,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1330,(R (R Z5218 u15 15) u79 79),Z1330,Z1330⟩,⟨Z1989,Z5705,Z1989,Z1989⟩,⟨Z2784,(R (R Z7265 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z712 80),Z3877,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1422,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1422,Z1422⟩,⟨(R Z2211 u44 44),Z6735,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2939 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z1010,(R Z4300 u84 84),Z1010,Z1010⟩,⟨(R u93 Z1583 93),(R Z5359 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3050,(R (R Z7729 u64 64) u128 128),Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3180 u61 61) u64 64),(R (R Z7779 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z1114,(R Z4523 u103 103),Z1114,Z1114⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5388 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6947,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3528,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1207 8),Z5114,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1868 u108 108),Z5570,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2677 u84 84),(R (R Z7111 u44 44) u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z478,Z3733,Z478,Z478⟩,⟨Z1359,(R (R Z5238 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u8 Z2046 8),(R Z5763 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2831,(R (R Z7346 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z907,(R Z4160 u103 103),Z907,Z907⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5305 u15 15) u79 79),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2313 109),Z6793,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,(R (R Z7651 u64 64) u128 128),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3254,(R (R Z7819 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1136,(R Z4592 u103 103),Z1136,Z1136⟩,⟨Z1754,(R Z5413 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6990,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3578,Z292,Z292⟩,⟨Z1231,Z5179,Z1231,Z1231⟩,⟨Z1943,Z5610,Z1943,Z1943⟩,⟨Z2747,(R (R Z7145 u44 44) u108 108),Z2747,Z2747⟩⟩,⟨⟨(R u12 Z522 12),Z3771,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1391,(R (R Z5254 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u45 Z2084 45),(R Z5821 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2856,(R (R Z7500 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z979,(R (R Z4212 u15 15) u79 79),Z979,Z979⟩,⟨(R u29 Z1502 29),(R Z5323 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z6821,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3000,Z7683,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3337,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1169,Z4712,Z1169,Z1169⟩,⟨Z1811,Z5458,Z1811,Z1811⟩,⟨(R u113 Z2603 113),Z7045,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3639,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1287 93),(R (R (R Z5206 u15 15) u79 79) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z5658,Z1969,Z1969⟩,⟨Z2772,(R (R Z7208 u44 44) u108 108),Z2772,Z2772⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3848,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1410,(R (R Z5273 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2180,Z6717,Z2180,Z2180⟩,⟨(R Z2888 u128 128),(R (R Z7556 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z998,(R (R Z4240 u15 15) u79 79),Z998,Z998⟩,⟨(R u93 Z1534 93),(R Z5347 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2393 45),Z6848,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3035,Z7708,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3452,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1190,(R (R Z5070 u15 15) u79 79),Z1190,Z1190⟩,⟨Z1837,Z5516,Z1837,Z1837⟩,⟨Z2648,Z7086,Z2648,Z2648⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3679,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1337,(R (R Z5222 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2000,(R Z5709 u103 103),Z2000,Z2000⟩,⟨Z2792,(R (R Z7272 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z3881,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z1426,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1426,Z1426⟩,⟨Z2231,(R (R Z6741 u44 44) u108 108),Z2231,Z2231⟩,⟨Z2952,(R (R Z7604 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u29 Z1044 29),Z4344,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1606,(R Z5364 u84 84),Z1606,Z1606⟩,⟨(R (R Z2482 u108 108) u128 128),Z6884,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3067,(R (R Z7734 u44 44) u108 108),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3202,Z7792,(R u65 Z27 65)⟩,⟨Z1119,Z4539,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5393 u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z6959,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3536,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u8 Z1211 8),Z5123,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u45 Z1873 45),Z5578,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z7119,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z3741,Z502,Z502⟩,⟨Z1369,(R (R Z5242 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u8 Z2050 8),Z5778,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2837 u103 103),(R (R Z7355 u44 44) u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z929,Z4188,Z929,Z929⟩,⟨(R u29 Z1474 29),(R (R Z5309 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6800,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2988,(R (R Z7660 u44 44) u108 108),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3260 u125 125) u128 128),(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R u65 Z66 65)⟩,⟨Z1142,Z4604,Z1142,Z1142⟩,⟨Z1760,(R Z5423 u103 103),Z1760,Z1760⟩,⟨Z2574,(R (R Z7009 u44 44) u108 108),Z2574,Z2574⟩⟩,⟨⟨(R Z296 u72 72),Z3595,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z5194 u15 15) u79 79) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1948,(R Z5626 u103 103),Z1948,Z1948⟩,⟨Z2752,(R (R Z7151 u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3794,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1395,(R (R Z5259 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u109 Z2121 109),(R Z5828 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2866 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4220 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1506 29),(R Z5330 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3011,Z7689,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,(R (R (R Z5057 u15 15) u79 79) u84 84),Z1173,Z1173⟩,⟨Z1815,Z5471,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z7056,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3649,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1307,(R (R Z5210 u15 15) u79 79),Z1307,Z1307⟩,⟨Z1974,Z5670,Z1974,Z1974⟩,⟨Z2776,(R (R Z7220 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3861,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1414,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1414,Z1414⟩,⟨(R Z2185 u108 108),Z6722,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2892 u128 128),(R (R Z7571 u44 44) u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z1002,(R (R Z4247 u15 15) u79 79),Z1002,Z1002⟩,⟨(R u29 Z1554 29),(R Z5351 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3042,(R (R Z7714 u44 44) u108 108),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3458,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1195,(R Z5077 u84 84),Z1195,Z1195⟩,⟨Z1847,Z5536,Z1847,Z1847⟩,⟨Z2652,Z7096,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z440 65),Z3688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z5226 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2031,Z5716,Z2031,Z2031⟩,⟨Z2797,(R (R Z7291 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3885,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u12 Z1430 12),(R (R Z5293 u15 15) u79 79),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2236 u108 108),(R (R Z6747 u64 64) u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2959,(R (R Z7611 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u93 Z1070 93),Z4416,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5369 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6889,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3080,Z7743,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z3208 u125 125) u128 128),(R (R Z7801 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1125,(R Z4560 u103 103),Z1125,Z1125⟩,⟨Z1730,(R Z5401 u84 84),Z1730,Z1730⟩,⟨(R u49 Z2531 49),Z6971,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3543,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1215 8),Z5148,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z1906 109),Z5592,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z7124,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3760,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1381,(R (R Z5246 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2070,(R Z5791 u103 103),Z2070,Z2070⟩,⟨Z2841,(R (R Z7376 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4195 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1485 93),(R Z5313 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6807,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2992,(R (R Z7667 u44 44) u108 108),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3318,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),(R u65 Z70 65)⟩,⟨Z1146,(R Z4628 u103 103),Z1146,Z1146⟩,⟨Z1765,Z5430,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z7014,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3615,Z300,Z300⟩,⟨Z1254,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1254,Z1254⟩,⟨Z1954,Z5633,Z1954,Z1954⟩,⟨Z2759,(R (R Z7156 u44 44) u108 108),Z2759,Z2759⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3820,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1402,(R (R Z5264 u15 15) u79 79),Z1402,Z1402⟩,⟨Z2156,Z5845,Z2156,Z2156⟩,⟨Z2872,Z7519,Z2872,Z2872⟩⟩,⟨⟨Z990,(R (R Z4229 u15 15) u79 79),Z990,Z990⟩,⟨(R u29 Z1510 29),(R Z5336 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z6833,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3026,Z7697,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3424,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1179,(R (R Z5061 u15 15) u79 79),Z1179,Z1179⟩,⟨Z1821,(R Z5483 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2617 113),(R (R Z7061 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3654,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1323,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1323,Z1323⟩,⟨Z1983,Z5699,Z1983,Z1983⟩,⟨Z2780,Z7240,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z708 80),Z3873,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1418,(R (R Z5281 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2189,Z6726,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z7582,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z1006,(R Z4256 u84 84),Z1006,Z1006⟩,⟨(R u29 Z1566 29),(R (R Z5355 u84 84) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6862 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3046,Z7719,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3496,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1199,(R Z5081 u84 84),Z1199,Z1199⟩,⟨Z1854,Z5554,Z1854,Z1854⟩,⟨Z2660,Z7101,Z2660,Z2660⟩⟩,⟨⟨(R Z455 u77 77),Z3710,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1349,(R (R Z5230 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u8 Z2037 8),Z5743,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2807,Z7321,Z2807,Z2807⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4124 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1440,(R (R Z5297 u15 15) u79 79),Z1440,Z1440⟩,⟨(R Z2240 u108 108),Z6761,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2970,(R (R Z7622 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u93 Z1083 93),Z4460,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u80 Z1640 80),(R Z5376 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2509 113),Z6895,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3104 u108 108) u128 128),(R (R Z7775 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1105,Z4515,Z1105,Z1105⟩,⟨Z1659,(R Z5383 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R (R Z6910 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3517,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1204 8),Z5097,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1865 u108 108),(R Z5563 u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2671,Z7108,Z2671,Z2671⟩⟩,⟨⟨(R u12 Z472 12),Z3719,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1356,(R (R Z5235 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u8 Z2043 8),Z5752,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2820,(R (R Z7342 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z883,Z4148,Z883,Z883⟩,⟨(R Z1462 u76 76),(R (R Z5302 u15 15) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2302 45),(R (R Z6772 u44 44) u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2979,Z7641,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3234 u61 61) u64 64),(R (R Z7816 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1133,Z4580,Z1133,Z1133⟩,⟨Z1751,(R Z5408 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2552 113),Z6984,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3570,Z283,Z283⟩,⟨(R u8 Z1220 8),(R Z5168 u103 103),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1936,Z5604,Z1936,Z1936⟩,⟨Z2736,Z7139,Z2736,Z2736⟩⟩,⟨⟨(R Z511 u76 76),Z3765,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1388,(R (R Z5251 u15 15) u79 79),Z1388,Z1388⟩,⟨(R (R Z2081 u72 72) u103 103),Z5807,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2850,Z7490,Z2850,Z2850⟩⟩,⟨⟨Z959,(R (R Z4207 u15 15) u79 79),Z959,Z959⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5320 u84 84),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2335 45),(R (R Z6817 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2997,(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3331,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,Z4660,Z1158,Z1158⟩,⟨Z1799,Z5449,Z1799,Z1799⟩,⟨(R u49 Z2590 49),(R (R Z7020 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3620,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1278,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1278,Z1278⟩,⟨Z1963,Z5645,Z1963,Z1963⟩,⟨Z2769,Z7180,Z2769,Z2769⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3830,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1407,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1407,Z1407⟩,⟨(R Z2162 u44 44),Z5870,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2882,(R (R Z7546 u44 44) u108 108),Z2882,Z2882⟩⟩,⟨⟨Z995,(R (R Z4236 u15 15) u79 79),Z995,Z995⟩,⟨(R u93 Z1531 93),(R Z5342 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),(R (R Z6841 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3032,(R (R Z7705 u44 44) u108 108),Z3032,Z3032⟩⟩⟩,⟨⟨⟨Z139,Z3437,Z139,Z139⟩,⟨Z1184,(R (R Z5067 u15 15) u79 79),Z1184,Z1184⟩,⟨Z1830,Z5499,Z1830,Z1830⟩,⟨Z2645,Z7082,Z2645,Z2645⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3674,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1333,(R (R Z5219 u15 15) u79 79),Z1333,Z1333⟩,⟨Z1996,Z5706,Z1996,Z1996⟩,⟨Z2785,Z7268,Z2785,Z2785⟩⟩,⟨⟨Z714,Z3878,Z714,Z714⟩,⟨(R u12 Z1423 12),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2212 u44 44),Z6736,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2942 u125 125),Z7597,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z1014,(R Z4308 u84 84),Z1014,Z1014⟩,⟨(R u93 Z1590 93),(R Z5360 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6870,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3051,(R (R Z7731 u64 64) u128 128),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3181 u61 61) u64 64),(R (R Z7780 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z1116,Z4527,Z1116,Z1116⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5390 u84 84) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6948,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3530,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1208,Z5116,Z1208,Z1208⟩,⟨(R Z1869 u108 108),Z5573,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2678 u84 84),Z7112,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z491,Z3735,Z491,Z491⟩,⟨Z1360,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1360,Z1360⟩,⟨Z2047,(R Z5764 u103 103),Z2047,Z2047⟩,⟨(R Z2834 u103 103),Z7349,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z908,Z4164,Z908,Z908⟩,⟨(R u29 Z1468 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6794,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,(R (R Z7653 u44 44) u108 108),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3255,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R u65 Z63 65)⟩,⟨Z1137,Z4595,Z1137,Z1137⟩,⟨Z1755,(R Z5416 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3589,Z293,Z293⟩,⟨Z1236,Z5183,Z1236,Z1236⟩,⟨Z1945,Z5611,Z1945,Z1945⟩,⟨Z2748,Z7147,Z2748,Z2748⟩⟩,⟨⟨(R Z538 u15 15),Z3773,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1392,(R (R Z5255 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u109 Z2110 109),(R Z5823 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2863,Z7501,Z2863,Z2863⟩⟩,⟨⟨Z980,(R (R Z4215 u15 15) u79 79),Z980,Z980⟩,⟨(R u29 Z1503 29),(R Z5325 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),(R (R Z6822 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3005,(R (R Z7684 u64 64) u128 128),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3339,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1170,Z4716,Z1170,Z1170⟩,⟨(R Z1812 u103 103),Z5459,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7046 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3641,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1292 93),(R (R (R Z5207 u15 15) u79 79) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,Z5660,Z1971,Z1971⟩,⟨Z2773,Z7210,Z2773,Z2773⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3854,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1411,(R (R Z5274 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2182,Z6718,Z2182,Z2182⟩,⟨Z2889,(R (R Z7563 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z999,(R (R Z4241 u15 15) u79 79),Z999,Z999⟩,⟨(R u93 Z1535 93),(R Z5348 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),(R (R Z6849 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3037,Z7710,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3454,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1192,(R (R Z5071 u15 15) u79 79),Z1192,Z1192⟩,⟨(R Z1840 u44 44),Z5521,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2649,Z7089,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z408 1),Z3680,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,(R (R Z5223 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2001,Z5710,Z2001,Z2001⟩,⟨Z2793,(R (R Z7275 u44 44) u108 108),Z2793,Z2793⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z3882,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u12 Z1427 12),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2232,Z6742,Z2232,Z2232⟩,⟨Z2953,(R (R Z7605 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u29 Z1050 29),Z4364,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1627 u16 16),(R (R Z5365 u84 84) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2490 49),Z6885,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7735,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3205 u125 125) u128 128),(R (R Z7797 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1121,Z4547,Z1121,Z1121⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5394 u84 84) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z6962,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3538,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1212,Z5129,Z1212,Z1212⟩,⟨(R u45 Z1880 45),Z5580,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2708 113),Z7120,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z503,Z3756,Z503,Z503⟩,⟨Z1370,(R (R Z5243 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2051,Z5779,Z2051,Z2051⟩,⟨(R Z2838 u103 103),(R (R Z7363 u44 44) u108 108),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4190 u15 15) u79 79) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1477 29),(R (R Z5310 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6802,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2989,Z7661,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3261 u125 125) u128 128),(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R u65 Z67 65)⟩,⟨Z1143,Z4616,Z1143,Z1143⟩,⟨Z1761,Z5425,Z1761,Z1761⟩,⟨Z2575,Z7011,Z2575,Z2575⟩⟩,⟨⟨(R Z297 u72 72),Z3596,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1251 u72 72),(R (R (R Z5195 u15 15) u79 79) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1950,(R Z5627 u103 103),Z1950,Z1950⟩,⟨Z2754,(R (R Z7152 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3800,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1396,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2122 109),(R Z5832 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,(R (R Z7515 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4223 u15 15) u79 79) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1507 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z6829,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3012,Z7691,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1175,(R (R Z5058 u15 15) u79 79),Z1175,Z1175⟩,⟨(R Z1817 u103 103),Z5475,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z7057,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3651,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1316,(R (R Z5211 u15 15) u79 79),Z1316,Z1316⟩,⟨Z1975,Z5671,Z1975,Z1975⟩,⟨Z2777,(R (R Z7231 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3864,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1415,(R (R Z5278 u15 15) u79 79),Z1415,Z1415⟩,⟨(R Z2186 u108 108),Z6723,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u49 Z2895 49),Z7572,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z1003,(R (R Z4248 u15 15) u79 79),Z1003,Z1003⟩,⟨(R u29 Z1555 29),(R Z5352 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z6857,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3043,(R (R Z7716 u44 44) u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3488,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1196,(R Z5078 u84 84),Z1196,Z1196⟩,⟨Z1848,Z5538,Z1848,Z1848⟩,⟨Z2653,Z7098,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z441 65),Z3689,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1346,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1346,Z1346⟩,⟨Z2032,(R Z5717 u103 103),Z2032,Z2032⟩,⟨Z2801,Z7309,Z2801,Z2801⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3886,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1431,(R (R Z5294 u15 15) u79 79),Z1431,Z1431⟩,⟨(R Z2237 u108 108),Z6752,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2962,(R (R Z7612 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u93 Z1076 93),Z4427,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5370 u84 84),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6890,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3082,(R (R Z7747 u64 64) u128 128),Z3082,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3209 u125 125),(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z35⟩,⟨Z1127,Z4564,Z1127,Z1127⟩,⟨Z1735,(R Z5402 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6974,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3559,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1216,Z5150,Z1216,Z1216⟩,⟨(R u109 Z1917 109),Z5593,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z7126,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3761,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1382,(R (R Z5247 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2073,(R Z5792 u103 103),Z2073,Z2073⟩,⟨Z2843,(R (R Z7380 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z934,(R (R Z4196 u15 15) u79 79),Z934,Z934⟩,⟨(R u93 Z1486 93),(R Z5316 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6810,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2993,(R (R Z7668 u44 44) u108 108),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,(R (R Z7839 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1147,(R Z4644 u103 103),Z1147,Z1147⟩,⟨Z1770,Z5433,Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3616,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u29 Z1255 29),(R (R (R Z5199 u15 15) u79 79) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1956,Z5637,Z1956,Z1956⟩,⟨Z2762,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z567 12),Z3823,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1403,(R (R Z5265 u15 15) u79 79),Z1403,Z1403⟩,⟨(R Z2157 u44 44),Z5853,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2873,(R (R Z7521 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z991,(R (R Z4231 u15 15) u79 79),Z991,Z991⟩,⟨(R u93 Z1527 93),(R Z5338 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6837,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3028,(R (R Z7698 u44 44) u108 108),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,(R (R Z5062 u15 15) u79 79),Z1180,Z1180⟩,⟨Z1822,(R Z5486 u103 103),Z1822,Z1822⟩,⟨Z2626,Z7062,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z366 8),Z3656,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1327,(R (R Z5215 u15 15) u79 79),Z1327,Z1327⟩,⟨Z1984,Z5701,Z1984,Z1984⟩,⟨Z2781,(R (R Z7241 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u80 Z709 80),Z3874,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u12 Z1419 12),(R (R Z5282 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2203,Z6727,Z2203,Z2203⟩,⟨(R u113 Z2928 113),Z7584,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1007,(R Z4276 u84 84),Z1007,Z1007⟩,⟨(R u29 Z1568 29),(R Z5356 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6863 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3047,(R (R Z7722 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3498,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1200,Z5090,Z1200,Z1200⟩,⟨Z1856,Z5558,Z1856,Z1856⟩,⟨Z2662,Z7103,Z2662,Z2662⟩⟩,⟨⟨Z459,Z3713,Z459,Z459⟩,⟨Z1350,(R (R Z5231 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2038,Z5744,Z2038,Z2038⟩,⟨Z2810,Z7326,Z2810,Z2810⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4132,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1443,(R (R Z5298 u15 15) u79 79),Z1443,Z1443⟩,⟨Z2241,(R (R Z6763 u64 64) u128 128),Z2241,Z2241⟩,⟨Z2973,(R (R Z7632 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u93 Z1088 93),Z4464,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u80 Z1644 80),(R Z5377 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),Z6897,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3100 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R (R Z7776 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1108,Z4519,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5384 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3525,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1205,(R Z5107 u103 103),Z1205,Z1205⟩,⟨(R Z1866 u108 108),(R Z5564 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2675,Z7109,Z2675,Z2675⟩⟩,⟨⟨(R u12 Z475 12),Z3721,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1357,(R (R Z5236 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2044,(R Z5753 u103 103),Z2044,Z2044⟩,⟨Z2822,Z7344,Z2822,Z2822⟩⟩,⟨⟨Z894,Z4152,Z894,Z894⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z5303 u15 15) u79 79),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2303 45),Z6777,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2982,(R (R Z7642 u64 64) u128 128),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3235 u61 61) u64 64),(R (R Z7817 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1134,Z4584,Z1134,Z1134⟩,⟨Z1752,(R Z5409 u84 84),Z1752,Z1752⟩,⟨(R u113 Z2553 113),(R (R Z6985 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3572,Z290,Z290⟩,⟨(R u8 Z1221 8),(R Z5171 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1937,Z5605,Z1937,Z1937⟩,⟨Z2738,Z7141,Z2738,Z2738⟩⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,⟨Z1389,(R (R Z5252 u15 15) u79 79),Z1389,Z1389⟩,⟨(R Z2082 u72 72),Z5808,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2852,(R (R Z7494 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z960,(R (R Z4208 u15 15) u79 79),Z960,Z960⟩,⟨Z1500,(R Z5321 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6818,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2998,(R (R Z7677 u64 64) u128 128),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3333,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1161,Z4664,Z1161,Z1161⟩,⟨Z1800,Z5451,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3632,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1281 93),(R (R (R Z5204 u15 15) u79 79) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z5653,Z1966,Z1966⟩,⟨Z2770,(R (R Z7181 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3831,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1408,(R (R Z5270 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2171,Z6713,Z2171,Z2171⟩,⟨Z2885,(R (R Z7550 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z996,(R (R Z4237 u15 15) u79 79),Z996,Z996⟩,⟨(R u93 Z1532 93),(R Z5343 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2384 45),Z6842,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3033,Z7706,Z3033,Z3033⟩⟩⟩,⟨⟨⟨Z141,Z3439,Z141,Z141⟩,⟨Z1186,(R (R Z5068 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1831,Z5501,Z1831,Z1831⟩,⟨Z2646,Z7083,Z2646,Z2646⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3675,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1335,(R (R Z5220 u15 15) u79 79),Z1335,Z1335⟩,⟨Z1998,Z5707,Z1998,Z1998⟩,⟨Z2786,Z7269,Z2786,Z2786⟩⟩,⟨⟨(R Z722 u77 77),Z3879,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1424,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1424,Z1424⟩,⟨Z2229,Z6737,Z2229,Z2229⟩,⟨Z2946,(R (R Z7598 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z1015,Z4327,Z1015,Z1015⟩,⟨(R u93 Z1592 93),(R Z5362 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2470 80),(R (R Z6873 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3052,(R (R Z7732 u64 64) u128 128),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3182 u61 61) u64 64),(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),(R u65 Z25 65)⟩,⟨Z1117,Z4528,Z1117,Z1117⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5391 u84 84) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6952 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z247,Z3531,Z247,Z247⟩,⟨(R u8 Z1209 8),Z5117,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1870 u108 108),Z5576,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2679 u84 84),Z7116,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z492,Z3737,Z492,Z492⟩,⟨Z1364,(R (R Z5240 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u8 Z2048 8),(R Z5767 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2835,Z7351,Z2835,Z2835⟩⟩,⟨⟨Z926,Z4180,Z926,Z926⟩,⟨(R u29 Z1470 29),(R (R Z5307 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6795,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,Z7658,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3258 u125 125) u128 128),(R (R Z7823 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1139,Z4596,Z1139,Z1139⟩,⟨Z1756,(R Z5417 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z7001,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3591,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1242,Z5189,Z1242,Z1242⟩,⟨Z1946,Z5615,Z1946,Z1946⟩,⟨Z2749,Z7148,Z2749,Z2749⟩⟩,⟨⟨Z554,Z3774,Z554,Z554⟩,⟨Z1393,(R (R Z5256 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u109 Z2115 109),(R Z5824 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2864 u64 64),(R (R Z7505 u44 44) u108 108),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z981,(R (R Z4216 u15 15) u79 79),Z981,Z981⟩,⟨(R u29 Z1504 29),(R Z5327 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z6823,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3006,(R (R Z7686 u64 64) u128 128),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,Z4724,Z1171,Z1171⟩,⟨(R Z1813 u103 103),Z5460,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z7050,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3642,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1293 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,Z5662,Z1972,Z1972⟩,⟨Z2774,Z7212,Z2774,Z2774⟩⟩,⟨⟨Z671,Z3859,Z671,Z671⟩,⟨Z1412,(R (R Z5275 u15 15) u79 79),Z1412,Z1412⟩,⟨(R Z2183 u108 108),Z6719,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2890 u128 128),Z7567,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z1000,(R (R Z4243 u15 15) u79 79),Z1000,Z1000⟩,⟨(R u93 Z1536 93),(R Z5349 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2396 45),Z6850,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3038,(R (R Z7711 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3455,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1193,(R (R Z5072 u15 15) u79 79),Z1193,Z1193⟩,⟨(R Z1844 u44 44),Z5527,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2650,Z7091,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z414 1),Z3682,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,(R (R Z5224 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2002,Z5713,Z2002,Z2002⟩,⟨Z2795,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z3883,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1428,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1428,Z1428⟩,⟨Z2234,Z6744,Z2234,Z2234⟩,⟨Z2956,Z7606,Z2956,Z2956⟩⟩,⟨⟨(R u29 Z1051 29),Z4384,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1628 u64 64),(R Z5367 u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2493 49),Z6887,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7741 u44 44) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3206 u125 125) u128 128),(R (R Z7798 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1122,Z4556,Z1122,Z1122⟩,⟨Z1712,(R (R Z5396 u84 84) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R (R Z6964 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3540,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u8 Z1213 8),Z5132,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u45 Z1885 45),Z5587,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2713 113),(R (R Z7121 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z504,Z3758,Z504,Z504⟩,⟨Z1375,(R (R Z5244 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2067,Z5788,Z2067,Z2067⟩,⟨(R Z2839 u103 103),(R (R Z7370 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4191 u15 15) u79 79) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5311 u15 15) u79 79),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6805 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z2990,Z7662,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3263 u125 125),(R (R Z7830 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1144,Z4619,Z1144,Z1144⟩,⟨Z1762,Z5426,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z7012,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z3613,Z298,Z298⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z5196 u15 15) u79 79) u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1951,(R Z5628 u103 103),Z1951,Z1951⟩,⟨Z2755,(R (R Z7154 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3811,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1400,(R (R Z5261 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2133,(R Z5834 u103 103),Z2133,Z2133⟩,⟨Z2869,Z7516,Z2869,Z2869⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4224 u15 15) u79 79) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1508 29),(R Z5334 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z6831,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3016,Z7692,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1177,(R (R Z5059 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z7059,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3652,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1317,(R (R Z5212 u15 15) u79 79),Z1317,Z1317⟩,⟨Z1976,Z5694,Z1976,Z1976⟩,⟨Z2778,Z7235,Z2778,Z2778⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3866,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u12 Z1416 12),(R (R Z5279 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2187,(R (R Z6724 u44 44) u108 108),Z2187,Z2187⟩,⟨(R u49 Z2902 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1004,(R (R Z4251 u15 15) u79 79),Z1004,Z1004⟩,⟨(R u29 Z1557 29),(R Z5353 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6858,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3044,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3489,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1197,(R Z5079 u84 84),Z1197,Z1197⟩,⟨Z1850,Z5541,Z1850,Z1850⟩,⟨Z2654,Z7099,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z446 65),Z3707,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R (R Z5228 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2033,(R Z5729 u103 103),Z2033,Z2033⟩,⟨Z2802,(R (R Z7313 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3946,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u12 Z1432 12),(R (R Z5295 u15 15) u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2238 u108 108),Z6756,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2963,(R (R Z7614 u44 44) u108 108),Z2963,Z2963⟩⟩,⟨⟨(R u93 Z1077 93),Z4444,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5373 u84 84),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6893,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3087,(R (R Z7748 u44 44) u108 108),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3211,(R (R Z7807 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1128,Z4572,Z1128,Z1128⟩,⟨Z1736,(R Z5404 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2549 113),(R (R Z6975 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3564,Z267,Z267⟩,⟨(R u8 Z1217 8),Z5159,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1920 u103 103),Z5595,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3762,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1383,(R (R Z5248 u15 15) u79 79),Z1383,Z1383⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5795 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2844,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z936,(R (R Z4199 u15 15) u79 79),Z936,Z936⟩,⟨(R u93 Z1489 93),(R Z5317 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),(R (R Z6811 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2994,(R (R Z7669 u44 44) u108 108),Z2994,Z2994⟩⟩⟩,⟨⟨⟨Z87,Z3326,(R (R Z7842 u64 64) u128 128),Z87⟩,⟨Z1148,(R Z4647 u103 103),Z1148,Z1148⟩,⟨Z1784,Z5434,Z1784,Z1784⟩,⟨(R u49 Z2586 49),(R (R Z7016 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3617,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u29 Z1260 29),(R (R (R (R Z5200 u15 15) u79 79) u84 84) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1957,Z5640,Z1957,Z1957⟩,⟨Z2763,(R (R Z7162 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z568 12),Z3826,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1404,(R (R Z5266 u15 15) u79 79),Z1404,Z1404⟩,⟨(R Z2158 u44 44),Z5857,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2876,(R (R Z7532 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z992,(R (R Z4232 u15 15) u79 79),Z992,Z992⟩,⟨(R u93 Z1528 93),(R Z5339 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3029,Z7701,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3433,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5064 u15 15) u79 79),Z1181,Z1181⟩,⟨Z1824,Z5489,Z1824,Z1824⟩,⟨Z2628,Z7064,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z369 8),Z3660,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1328,(R (R Z5216 u15 15) u79 79),Z1328,Z1328⟩,⟨Z1986,Z5702,Z1986,Z1986⟩,⟨Z2782,Z7245,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z710 80),Z3875,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1420,(R (R Z5283 u15 15) u79 79),Z1420,Z1420⟩,⟨Z2209,(R (R Z6730 u64 64) u128 128),Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z7586,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z1008,(R Z4280 u84 84),Z1008,Z1008⟩,⟨(R u93 Z1580 93),(R Z5357 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6864 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3048,Z7723,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3505,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,Z5091,Z1201,Z1201⟩,⟨Z1857,(R Z5560 u103 103),Z1857,Z1857⟩,⟨Z2665,Z7105,Z2665,Z2665⟩⟩,⟨⟨(R u12 Z462 12),Z3715,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1353,(R (R Z5232 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u8 Z2039 8),Z5745,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2815,(R (R Z7331 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4136,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1446,(R (R Z5299 u15 15) u79 79),Z1446,Z1446⟩,⟨(R u45 Z2297 45),Z6767,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2975,Z7635,Z2975,Z2975⟩⟩,⟨⟨Z1091,Z4488,Z1091,Z1091⟩,⟨(R u80 Z1646 80),(R Z5378 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2512 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7769 u44 44) u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40014 ok40014)
