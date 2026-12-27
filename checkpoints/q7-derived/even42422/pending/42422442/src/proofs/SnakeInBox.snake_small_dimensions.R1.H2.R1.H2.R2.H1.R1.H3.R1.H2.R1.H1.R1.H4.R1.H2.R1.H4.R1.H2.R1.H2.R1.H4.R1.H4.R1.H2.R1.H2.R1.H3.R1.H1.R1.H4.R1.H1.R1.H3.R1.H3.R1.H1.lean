import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s36046 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178761) (lf 8560262118987189125158) (lf 90117)) (node (lf 1384489) (lf 13691805772) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 9371810775139363586092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 2097307) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520455) (lf 3391821) (lf 140750777417798) (lf 11342520455)) (node (lf 1071952929991475342) (lf 1135001674567352364) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 9371810779537410097204) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 7674521149379438624776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 98966986522676) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 7527028273677414498334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 9371909865326282195008) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028021) (lf 1107986672799105036) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12819095703) (lf 810743593928343587) (lf 12819095703) (lf 12819095703)) (node (lf 9298023808193998979228) (lf 9371909846634584522782) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389402717) (lf 1130537656016338952) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812229816) (lf 17181098006) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 114362363281476) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 16643981379) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 7084360467899201519662) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 972885282054144068) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3473761) (lf 1108019661100728436) (lf 1155085)) (node (lf 64324987412517) (lf 1008905283047260212) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132676) (lf 139650057355316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 129751499767816) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2080563219) (lf 774708756708950046) (lf 2080563219) (lf 2080563219)) (node (lf 1116998273120780468) (lf 7084333437505344225310) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076770979996205891734) (lf 117661435084876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775538391) (lf 118756785979406) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 303139) (lf 918841538447507508) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7896026211044618059816) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 10403086356) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 1153035863883120662) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 130855843250256) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1144052852273938499) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 9298023799943902789678) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 140750777180230) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758603405) (lf 3195253) (lf 1153035867104346182) (lf 13758603405)) (node (lf 103915996881045) (lf 1008911880117026880) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 8265042165009354391606) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449976913) (lf 7969885227341442498568) (lf 7449976913) (lf 7449976913))) (node (node (lf 963857191810515078) (lf 1008893184392585246) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548467) (lf 7896026205547059920926) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 138552827412566) (lf 123709622509769) (lf 123709622509769)) (node (lf 9150697582724241866934) (lf 17181081620) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125905692598437) (lf 963870386754863158) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559295) (lf 8265060171711282511912) (lf 17248559295) (lf 17248559295)) (node (lf 141302345490641) (lf 138001058660388) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887615) (lf 129753378816036) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 134156391448686) (lf 4764917767)) (node (lf 1062944631225090188) (lf 900812294920405032) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035209) (lf 9150593962542034059310) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 140751985139800) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745222791) (lf 3441021) (lf 1153056758496673872) (lf 11745222791)) (node (lf 11437512784544503480342) (lf 14362574934) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564237461) (lf 8265042170506912530496) (lf 14564237461) (lf 14564237461)) (node (lf 9224480056519836713138) (lf 6051198665889813790732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302683) (lf 1116985077504344104) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 9298059819944828796958) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643)) (node (lf 141303956299961) (lf 828752501456273430) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88859811120685952352403462) (lf 963875884313002048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 98967589650476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 13288824902) (lf 1925349) (lf 1925349)) (node (lf 1157564759124410560) (lf 8560262117887677497380) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 1153051258119880742) (lf 1138821)) (node (lf 57727112224777) (lf 1117004870861127756) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 8265060173910305767468) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 138003206307928) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004101) (lf 3424599) (lf 1044953873154637912) (lf 13490004101)) (node (lf 1466419) (lf 900815593455288366) (lf 1466419) (lf 1466419)) (node (lf 114912724082885) (lf 9298059832039456702516) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 9002749773083725561864) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 112163273539660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9297915704756752678942) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 9372062987713613070400) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 82472901722126) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592727) (lf 918829992434565166) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362592287) (lf 9298275992726942973982) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 698136016963354636) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 1044936278686892054) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 17181474884) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 17046683715) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 9297969756748374245422) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 1130537660042870852) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270128132100) (lf 3260771) (lf 8560181070686570725444) (lf 9887797121270128132100)) (node (lf 11363716799950764785684) (lf 864791194482769974) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8707854107422429315212) (lf 9371909858729212428340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 891813890416492552) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5838725143) (lf 819744752982736926) (lf 5838725143) (lf 5838725143)) (node (lf 516157) (lf 8264925058224903012382) (lf 516157) (lf 516157)) (node (lf 53332287348809) (lf 139651667968076) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204444672183) (lf 1153040261392826382) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1368227) (lf 963869287243235380) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 105564391079976) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 140754333892628) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345000124) (lf 1153056754604359702) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 127557845188696) (lf 13221666949)) (node (lf 59926403915789) (lf 810734804814692382) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 7896125293534955274286) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 1044949473161969744) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3252619) (lf 8781695123058330501190) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 918844285615964232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 9298077847537477845046) (lf 16309215443) (lf 16309215443)) (node (lf 202317522370664) (lf 7969930263337716285448) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7896026205551422750854) (lf 1135014319085289502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 9371765731446508404766) (lf 1564851) (lf 1564851)) (node (lf 16711950553) (lf 139653010145376) (lf 16711950553) (lf 16711950553)) (node (lf 66528440393833) (lf 7674728321559367811092) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125906229502117) (lf 1135007172595253302) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559289) (lf 139649252048936) (lf 17248559289) (lf 17248559289)) (node (lf 15101305041) (lf 1130511269750145062) (lf 15101305041) (lf 15101305041)) (node (lf 9445881521099197104318) (lf 17181212708) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 17181868148) (lf 11208302727)) (node (lf 25841409253391) (lf 1008898685977493544) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 9372080992216517935150) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020816129425576) (lf 1130537662727225452) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 783713206178758790) (lf 3383707) (lf 1153052360986968152) (lf 783713206178758790)) (node (lf 105015777091751) (lf 17046929534) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443285653) (lf 7896125303430559924288) (lf 16443285653) (lf 16443285653)) (node (lf 112434676557187077582389300) (lf 90169349013516) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12684861589) (lf 819749701120606252) (lf 12684861589) (lf 12684861589)) (node (lf 8389107765) (lf 8265060166213724373022) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 882790748243132424) (lf 1827027) (lf 1827027)) (node (lf 141303956283625) (lf 8781388851895389683734) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 100616656707719) (lf 1135012667535679552) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 9297969755648862617644) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 14496784472) (lf 1925351) (lf 1925351)) (node (lf 1157563659344150720) (lf 9003056033251550101540) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 14497022040) (lf 1138823)) (node (lf 92919941079177) (lf 1144026468625399884) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 117659287601196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 135252279517302) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3277145) (lf 140751985377368) (lf 1006739467)) (node (lf 12148170899) (lf 1116988375569465390) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871693) (lf 8265060178308352278580) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 9002758780282980319240) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10537312403) (lf 117658213859363) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719529) (lf 7527046288075924013086) (lf 106115288719529) (lf 106115288719529)) (node (lf 118211661586583) (lf 123158724870216) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618513076) (lf 7231862345302922264590) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1581215) (lf 1116988376039227438) (lf 1581215) (lf 1581215)) (node (lf 8523341879) (lf 7379472340983537303592) (lf 8523341879) (lf 8523341879)) (node (lf 1810589) (lf 10403020812) (lf 1810589) (lf 1810589)) (node (lf 2056427) (lf 140749837615126) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 129755660517446) (lf 4630618117)) (node (lf 3154485291) (lf 1144031964036055126) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 8264961095818015064110) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 936857584546742342) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988683) (lf 3260777) (lf 8560226106682844512324) (lf 11610988683)) (node (lf 99517816152213) (lf 963870386285101110) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 9372080995515052818484) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 140749837500424) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488019) (lf 900827138461597726) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007677) (lf 7527082316872943042590) (lf 1007677) (lf 1007677)) (node (lf 8120901719) (lf 9371909871923351961676) (lf 8120901719) (lf 8120901719)) (node (lf 140204310421719) (lf 90169885884436) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29140078370853) (lf 1135006070465912884) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 7527172394363048755240) (lf 175926223028284) (lf 175926223028284)) (node (lf 1144037465621446814) (lf 101165137092630) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 14093884496544902529118) (lf 7969741127546529169444) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 17181638744) (lf 1006706695)) (node (lf 11068532865973856010252) (lf 918821195871780894) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 123156980039726) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 1130538760359821392) (lf 8121032777) (lf 8121032777))) (node (node (lf 25840603750411) (lf 3449251) (lf 1153056757825585222) (lf 25840603750411)) (node (lf 9002857885867424645268) (lf 1135017067730141256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449555) (lf 136351656640566) (lf 16443449555) (lf 16443449555)) (node (lf 1990771) (lf 8707836055084459556872) (lf 1990771) (lf 1990771))) (node (node (lf 5972860937) (lf 783718705078321192) (lf 5972860937) (lf 5972860937)) (node (lf 1466539) (lf 7896071241543333707806) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 9298167937122211463254) (lf 761939) (lf 761939)) (node (lf 1693419988264583256) (lf 1153030366190682132) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8412526040113757855906) (lf 900827140743299136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 9371954888128416448552) (lf 614467) (lf 614467)) (node (lf 17248821465) (lf 1130533259983028262) (lf 17248821465) (lf 17248821465)) (node (lf 141304359002305) (lf 7305793448880598712356) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 972885284000301124) (lf 13355835527)) (node (lf 96218744414351) (lf 810742501396086828) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 9297978767246163886132) (lf 15772262603) (lf 15772262603)) (node (lf 1117020815994978472) (lf 140754334695542) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1712271) (lf 3506559) (lf 1153052362329145452) (lf 1712271)) (node (lf 135802102669479) (lf 1144031963566293078) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070428668052) (lf 9371864829330008408128) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 139104933028083) (lf 9002749775282748817420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8117414155484147122316) (lf 11544059948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 117658348077086) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 936833943771676680) (lf 1728715) (lf 1728715)) (node (lf 136905641238713) (lf 108861718052886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005875364007) (lf 13423108168) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758931077) (lf 8264961094718503436332) (lf 13758931077) (lf 13758931077)) (node (lf 1990891) (lf 15838961772) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 114360350015526) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 16376070260) (lf 1204363)) (node (lf 128104447402121) (lf 15033720928) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 9150593961442522431532) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 891820488761327684) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3318163) (lf 140753327554668) (lf 11476787339)) (node (lf 16308920467) (lf 864790094971142196) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323533) (lf 117659824472116) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590573) (lf 108860778528776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147990677) (lf 136350381867128) (lf 12147990677) (lf 12147990677)) (node (lf 136902151184565) (lf 9150359766565317345310) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116066455) (lf 9150548940839411433544) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440148023) (lf 9076536752677232869390) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15101075613) (lf 864790095440904244) (lf 15101075613) (lf 15101075613)) (node (lf 12953575607) (lf 9371720700947792756776) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 747682759824424974) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 7674737329858134196246) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 17181491270) (lf 9463472261)) (node (lf 15772000427) (lf 1144037461594194016) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 105564793733166) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 1044943975603830854) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246853) (lf 3408241) (lf 1153049061109858372) (lf 10537246853)) (node (lf 134702859493557) (lf 1144014371380248630) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 9150449851752004452406) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654017663150) (lf 8560172030501967134728) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 118208171532423) (lf 10940039198) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007679) (lf 9371756724247253647390) (lf 1007679) (lf 1007679)) (node (lf 12691900407449987498056) (lf 9372062994310682837068) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310192311) (lf 108861583835156) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274414891845003001860) (lf 864791194952532022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 21475369022) (lf 9150485872852442087464) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457348688) (lf 140754333909014) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 115457101795695841518534718) (lf 108862657576996) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3522875) (lf 17181769832) (lf 1543626759)) (node (lf 130304812884133) (lf 1116979579476443166) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 8265105211006091182126) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 1130531064315183192) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1215997190170861574) (lf 3219847) (lf 8781695128555888640080) (lf 1215997190170861574)) (node (lf 11437260579116744491030) (lf 1008918477186793548) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16443400341) (lf 9371954895824997842998) (lf 16443400341) (lf 16443400341)) (node (lf 16443662515) (lf 1153051256106614792) (lf 16443662515) (lf 16443662515))) (node (node (lf 153937533632520) (lf 918841537642201128) (lf 153937533632520) (lf 153937533632520)) (node (lf 2056363) (lf 9371810767442782191646) (lf 2056363) (lf 2056363)) (node (lf 1007711) (lf 2056219) (lf 1007711) (lf 1007711)) (node (lf 136905775554793) (lf 1153040261795479572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1368103) (lf 12886237248) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9297942734051098345516) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1507451) (lf 942181) (lf 942181)) (node (lf 141304224751809) (lf 1153029267752779812) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 972886383511928902) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 11544002604) (lf 131404458746023) (lf 131404458746023)) (node (lf 1679437) (lf 7896071253637961613364) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 828743704423596040) (lf 15906726059) (lf 15906726059))) (node (node (lf 1712265) (lf 107212988186654) (lf 1712265) (lf 1712265)) (node (lf 105015642742935) (lf 1144050655263965304) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254343) (lf 138551351017536) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 114358605185036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399830) (lf 1135001675037114412) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 139648580960286) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 1044920334828765192) (lf 1663131) (lf 1663131)) (node (lf 141303956054201) (lf 129752439291926) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8486322024707362447522) (lf 963880284506996808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504451858498) (lf 105564659515436) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990819) (lf 16375832692) (lf 1990819) (lf 1990819)) (node (lf 3416479) (lf 135251071254566) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 9002983976757023670310) (lf 90119)) (node (lf 22542605918217) (lf 963882483530252364) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 7896107278036934131756) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 2097403) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004103) (lf 3178833) (lf 972891881070067792) (lf 13490004103)) (node (lf 1071961176664260750) (lf 1144008873822109740) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827885064449117683724) (lf 109963242962996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 90169080578056) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 100066498150454) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 92369580261406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 9150593972437638709312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 1153040261258608652) (lf 16712114405) (lf 16712114405))) (node (node (lf 14966579351) (lf 810743601377476654) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 9150593953745941037086) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1130538755527983112) (lf 8389369933) (lf 8389369933)) (node (lf 9187586568371679461560) (lf 891813891356016662) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1089541) (lf 3359007) (lf 118760409858116) (lf 1089541)) (node (lf 828755251310133384) (lf 16912769148) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453641) (lf 7527082325669036064814) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 1130522266879852612) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217674757) (lf 3490145) (lf 140753998643318) (lf 42334217674757)) (node (lf 64324987297813) (lf 1116991674104348724) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117504253868195217548) (lf 8265105214304626065460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 130851011411976) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5838659603) (lf 783715955963707422) (lf 5838659603) (lf 5838659603)) (node (lf 1116994424628740264) (lf 7527055295275178770462) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9076798002144061472918) (lf 123158993305676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775538359) (lf 127552879132686) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 319523) (lf 12080930868) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 8264961092519480180776) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 16845537300) (lf 6376054815) (lf 6376054815)) (node (lf 141304224653501) (lf 1153040261929697302) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 134154378182736) (lf 11074117765)) (node (lf 1417261) (lf 756691609286148126) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 9371810776238875213870) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 140754334302278) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758734477) (lf 3277173) (lf 8560262136579375169606) (lf 13758734477)) (node (lf 134702859460773) (lf 1116998271174115392) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761491) (lf 112162400469046) (lf 1761491) (lf 1761491)) (node (lf 7449944145) (lf 8560181037701221892104) (lf 7449944145) (lf 7449944145))) (node (node (lf 963870386419851410) (lf 1116982328389730334) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548459) (lf 8264961087021922041886) (lf 1548459) (lf 1548459)) (node (lf 136904298930391) (lf 139652339056726) (lf 136904298930391) (lf 136904298930391)) (node (lf 9372063017957162926262) (lf 936849887495585812) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517145063557) (lf 963877534855512118) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559225) (lf 9298077839840896450600) (lf 12953559225) (lf 12953559225)) (node (lf 15101321425) (lf 11141341222) (lf 15101321425) (lf 15101321425)) (node (lf 9445881521099734106334) (lf 130852890460196) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 135255903092846) (lf 4765048839)) (node (lf 1062952877763674252) (lf 918826693429919784) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906121) (lf 9298167915131978907694) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 140754334449752) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745353871) (lf 3506557) (lf 8781695132953935151192) (lf 11745353871)) (node (lf 101717107957927) (lf 15033663584) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449493) (lf 9150485886046581620800) (lf 16443449493) (lf 16443449493)) (node (lf 2007157) (lf 6051207673089068548108) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 1144006675268616232) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 9371846796239801221150) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 10402988040) (lf 1810635) (lf 1810635)) (node (lf 136905775456473) (lf 7231862349700968775702) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100617059377319) (lf 963877535526600768) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940559313576148996) (lf 7896017206044386557996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990885) (lf 16845946950) (lf 1990885) (lf 1990885)) (node (lf 9482770506747171569856) (lf 8781623046772594769956) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 13154844740) (lf 1204357)) (node (lf 1333122667058085924) (lf 1135019264605519939) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1035945575462789314) (lf 9150503889449974857772) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 138004280049768) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111941) (lf 3490135) (lf 1071975470918910040) (lf 110512261111941)) (node (lf 3691421747) (lf 11678220334) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323595) (lf 9371846808334429126708) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 91268592222216) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 1335452) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 9371702681051725103134) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441649815) (lf 9372081002112122585152) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 6125057700878335901710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140077751713934) (lf 11678277678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 9372062969021915398174) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 698139315498287116) (lf 15101304989) (lf 15101304989)) (node (lf 2072827) (lf 1062950677196406806) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 114362497499206) (lf 4630585349)) (node (lf 1044936279962468488) (lf 17047249022) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852101) (lf 7084369475098456277038) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 1130538759554515012) (lf 7047274535) (lf 7047274535))) (node (node (lf 1207006484530044938) (lf 3342691) (lf 8707755023276515573828) (lf 1207006484530044938)) (node (lf 11363716799950764670996) (lf 900819991501799478) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8707854109071898083468) (lf 9150593965840568942644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 936849886690279432) (lf 1957999) (lf 1957999))) (node (node (lf 5838921751) (lf 864780749256523806) (lf 5838921751) (lf 5838921751)) (node (lf 499763) (lf 9297942726354516951070) (lf 499763) (lf 499763)) (node (lf 66526963769431) (lf 8265105227498765598796) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775440087) (lf 82473304375316) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1400995) (lf 1008905283517022260) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 7896071247040891846696) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 10403102742) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513899808129212) (lf 91270471270436) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 129756868477016) (lf 13221798021)) (node (lf 11068532865973856059428) (lf 819742004069449758) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 8265060175009817395246) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1130531063778312272) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 3277175) (lf 1153049061244076102) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 13423050824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9371864823832450269238) (lf 14430134419) (lf 14430134419)) (node (lf 202317522370640) (lf 8560226073697495678984) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1543675913) (lf 1144003926154002462) (lf 1543675913) (lf 1543675913)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 16711885001) (lf 138555109113976) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393817) (lf 8560172037099036901396) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125905692565637) (lf 1135007169977540662) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 8265105207707556298792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821469) (lf 891803996086911014) (lf 17248821469) (lf 17248821469)) (node (lf 9408965512754617893054) (lf 891813892295540772) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 17181884534) (lf 13355786375)) (node (lf 61026049777679) (lf 1116985077034582056) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 7527091336166825705524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 1130537662861443182) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722761) (lf 3408255) (lf 1153056759033544792) (lf 9597722761)) (node (lf 105015777091735) (lf 1008923974744932438) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269854691524) (lf 8265060184905422045248) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13724936103172250681396) (lf 828752500785184780) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12684861581) (lf 864785697394393132) (lf 12684861581) (lf 12684861581)) (node (lf 8389107757) (lf 9150503881753393463326) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 1130511267736879112) (lf 1827019) (lf 1827019)) (node (lf 141303956283609) (lf 91269531746326) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 127005875314855) (lf 1144019866924638272) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713432342661) (lf 9371756731943835041836) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 16846094424) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1153051257985663012) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 15570763880) (lf 1204359)) (node (lf 128104447402149) (lf 14362632278) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 123156845821996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 17181376539) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3359067) (lf 1099005864776204392) (lf 9597722763)) (node (lf 16308936883) (lf 1135002774078980142) (lf 16308936883) (lf 16308936883)) (node (lf 121510062301381) (lf 9150503893848021368884) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 1153012773199069192) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147925139) (lf 117658684194902) (lf 12147925139) (lf 12147925139)) (node (lf 136902151184567) (lf 94568603549726) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068487) (lf 138551887888456) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 7305649321597894688782) (lf 2023543) (lf 2023543))) (node (node (lf 1843359) (lf 1135002774548742190) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 7527046293573482151976) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 16845471756) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 7305793441184017317910) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 130855172161606) (lf 2483200005)) (node (lf 3020251147) (lf 1117015863829921888) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 9297978763947629002798) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 1130517868967493702) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472331) (lf 3309929) (lf 1153035866970128452) (lf 13758472331)) (node (lf 134702322573477) (lf 1008906382558887990) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 7527136373262611120182) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663206) (lf 7305793433487435923464) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 118208171532435) (lf 918823944785068062) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 98966650126366) (lf 516147) (lf 516147)) (node (lf 6510288969) (lf 9150593979034708475980) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421687) (lf 828752501322055700) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 24741763391493) (lf 1144013272338382900) (lf 24741763391493) (lf 24741763391493)) (node (lf 175926223028284) (lf 109962437656616) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 138001058545686) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 9002758795676143108132) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 129757942218856) (lf 1543577607)) (node (lf 95119232770189) (lf 10604478494) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 136351119769646) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121032745) (lf 140751448268880) (lf 8121032745) (lf 8121032745))) (node (node (lf 1215988393071165446) (lf 3506553) (lf 8560262142076933308496) (lf 1215988393071165446)) (node (lf 1499191) (lf 1144024266984898632) (lf 1499191) (lf 1499191)) (node (lf 14564352149) (lf 139650191573046) (lf 14564352149) (lf 14564352149)) (node (lf 7986913395) (lf 1153040260990173192) (lf 7986913395) (lf 7986913395))) (node (node (lf 153933104447496) (lf 810740302842593320) (lf 153933104447496) (lf 153933104447496)) (node (lf 1466523) (lf 8265006123018195828766) (lf 1466523) (lf 1466523)) (node (lf 761931) (lf 9371954913417183887446) (lf 761931) (lf 761931)) (node (lf 1693419988264484952) (lf 7969930269934786052116) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 8412490009117514285188) (lf 918839882200670272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 9372080988917983051816) (lf 680003) (lf 680003)) (node (lf 17248821457) (lf 1071947981182058534) (lf 17248821457) (lf 17248821457)) (node (lf 141304358969569) (lf 7969876235535350530084) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 1044942878038360132) (lf 11208417415)) (node (lf 131403384971431) (lf 819749700650844204) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 9371765743541136310324) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155209) (lf 3539327) (lf 1155209) (lf 1155209)) (node (lf 135802102669463) (lf 1117015863360159840) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269451923604) (lf 117660629778496) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114419) (lf 9076536751577721241612) (lf 16712114419) (lf 16712114419))) (node (node (lf 1302559) (lf 963864889196724268) (lf 1302559) (lf 1302559)) (node (lf 16980123837) (lf 123155906297886) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 1130517864806744072) (lf 2056403) (lf 2056403)) (node (lf 136905641107641) (lf 114359276273686) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 127005338427527) (lf 13422362691) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840311429) (lf 9371765739143089799212) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 16846258284) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 118758396592166) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 16510287990) (lf 1335435)) (node (lf 101716168319113) (lf 15033172035) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 9298167914032467279916) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1130512371275055172) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3375457) (lf 1099009163311087726) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 918833290499686452) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 123157382692916) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 114358336749576) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147925125) (lf 138549405122684) (lf 12147925125) (lf 12147925125)) (node (lf 136901614280873) (lf 9297933719155262193694) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061571270) (lf 9150593976835685220424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 91268994875406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843393) (lf 878307492533633076) (lf 1843393) (lf 1843393)) (node (lf 12953575599) (lf 95668786282536) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 10403037198) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 8560181045397803286550) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 118761215164496) (lf 10000343173)) (node (lf 11745452171) (lf 1135043456478969976) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 7896071250339426730030) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1130531063107223622) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 3457393) (lf 7969930297422576746566) (lf 11610988677)) (node (lf 101716973625493) (lf 918839887569453120) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 9298023804341949300790) (lf 14027432137) (lf 14027432137)) (node (lf 139654017630382) (lf 8707745983091911983112) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 118209782210711) (lf 10603749406) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 7084369466302363254814) (lf 417835) (lf 417835)) (node (lf 15101272279) (lf 9372081008709192351820) (lf 15101272279) (lf 15101272279)) (node (lf 9372063017957968363734) (lf 114359142055956) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88255274414894044026257412) (lf 878307492667850806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 21475369020) (lf 9298059825442386935848) (lf 21475369020) (lf 21475369020)) (node (lf 1585320401457315920) (lf 11007123492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358953199) (lf 114360215797796) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 130857722298476) (lf 2617368583)) (node (lf 130303739076749) (lf 1134993977985957918) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 9150548926545760272430) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915945) (lf 1130534362850115672) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671480971) (lf 3375485) (lf 1153049061915164752) (lf 10671480971)) (node (lf 11437512784544503578662) (lf 1117004868243882060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16443482329) (lf 9298276005921082507318) (lf 16443482329) (lf 16443482329)) (node (lf 16577880275) (lf 1153052355618258952) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 11275624488) (lf 1269787) (lf 1269787)) (node (lf 2056347) (lf 109961766567966) (lf 2056347) (lf 2056347)) (node (lf 680011) (lf 1269883) (lf 680011) (lf 680011)) (node (lf 136905775554745) (lf 1153049057888632852) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 30239724216359) (lf 12885450816) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 7084360466799689891884) (lf 1728707) (lf 1728707)) (node (lf 843811) (lf 2056376) (lf 843811) (lf 843811)) (node (lf 141304224555201) (lf 7969885242734605287460) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1122313) (lf 3260743) (lf 1044943977549987910) (lf 1122313)) (node (lf 131403384938639) (lf 963864888726962220) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 8265006135112823734324) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 7674512142180183867400) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358739894408) (lf 92369916756008) (lf 114358739894408) (lf 114358739894408)) (node (lf 135802505322647) (lf 1144052854287220860) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 139650862661696) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 118756651761676) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960982613777399822) (lf 1135001672419401772) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 8265105202209998159902) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956932425629850) (lf 1130531058946473992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136904835801273) (lf 130851950936086) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8486285992611741450374) (lf 1117002671837872200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 7896071249239915102252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8929278100447367282850) (lf 16846323828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3449251) (lf 17181229094) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 1153040263003439142) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 1008918477656555596) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 112161729380396) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 138001864130628) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111943) (lf 3342673) (lf 1044949475108126800) (lf 110512261111943)) (node (lf 1071961176664227982) (lf 819750800162471982) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947084) (lf 7896107282434980642868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 828752500516749320) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013723795) (lf 105564056289344) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 7895963155152276619294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 9298167925027583557696) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641205941) (lf 1153049057351761932) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12819095695) (lf 819750800632234030) (lf 12819095695) (lf 12819095695)) (node (lf 4362592311) (lf 9298167906335885885470) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 140747891343368) (lf 1843421) (lf 1843421)) (node (lf 2056315) (lf 936849887629803542) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3408159) (lf 127556503011396) (lf 872488965)) (node (lf 1044936279962468516) (lf 16912449603) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745223) (lf 98967723868206) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455))) (node (node (lf 1206988890263601156) (lf 3514795) (lf 7674737355146901635140) (lf 1206988890263601156)) (node (lf 11363464594523139899412) (lf 1135006072613863476) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8707800064226900869260) (lf 9150548929844295155764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 135249057988616) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 2080563207) (lf 810737553727979550) (lf 2080563207) (lf 2080563207)) (node (lf 1116998273120780456) (lf 95668115193886) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9076798001593970114710) (lf 136353133035596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672231) (lf 17181032462) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 417827) (lf 12080144436) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 7379562412976084877352) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 101165472841748) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131228) (lf 1153049058022850582) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 135253889826896) (lf 13221601413)) (node (lf 24741897609229) (lf 774706007795662878) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 109962840309806) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 972891879123910736) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 3309941) (lf 8781623065464292442182) (lf 95118293049477)) (node (lf 134702322458773) (lf 1135012669683630144) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 7896125297933001785398) (lf 1990867) (lf 1990867)) (node (lf 7315726417) (lf 8707754990291166740488) (lf 7315726417) (lf 7315726417))) (node (node (lf 963870385950048390) (lf 1134996726899245086) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548443) (lf 9150404802561591132190) (lf 1548443) (lf 1548443)) (node (lf 136903762043081) (lf 136354475212896) (lf 136903762043081) (lf 136903762043081)) (node (lf 9372058511608756486326) (lf 972878684514615316) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229469349) (lf 1008906383028650038) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197728441) (lf 123156577386536) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821471) (lf 16845684774) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106302) (lf 134151425392676) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 17181818990) (lf 9597689991)) (node (lf 1062952877763625100) (lf 11275567144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560262142083443769540) (lf 9371954891426951331886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 1130533264412213352) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938911371) (lf 3539325) (lf 1153049062452035672) (lf 96217938911371)) (node (lf 101717107957911) (lf 16644276344) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443482309) (lf 9298059838636526469184) (lf 16443482309) (lf 16443482309)) (node (lf 68727597867061) (lf 82472767504396) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269899) (lf 783720904101576748) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 112160789856286) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 16845438984) (lf 2056413) (lf 2056413)) (node (lf 136905775456441) (lf 7305649325995941199894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 96218610196615) (lf 1008911880586788928) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940561512599404548) (lf 8264952087519248678956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876163) (lf 13959913552) (lf 1876163) (lf 1876163)) (node (lf 1157564759124213952) (lf 9076770951952484466724) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 13289062470) (lf 1335429)) (node (lf 1333122667058085896) (lf 1135019269370642508) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 963880284776317062) (lf 9298077842039919706156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 134152767889524) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490266249) (lf 3539287) (lf 1098997068683182168) (lf 13490266249)) (node (lf 7717953587) (lf 963865988238589998) (lf 7717953587) (lf 7717953587)) (node (lf 130305886871749) (lf 112162266251316) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429645) (lf 828753600028393480) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3556941843) (lf 1278019) (lf 3556941843) (lf 3556941843)) (node (lf 101717107974313) (lf 6715389548831227346974) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415255) (lf 112163608428616) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 90169483231246) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302685) (lf 13087653934) (lf 1302685) (lf 1302685)) (node (lf 4228309039) (lf 9372080983420424912926) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 738675560435449868) (lf 1810637) (lf 1810637)) (node (lf 2089211) (lf 1071957876451164182) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 118760544075846) (lf 1409392645)) (node (lf 1044936279962452104) (lf 1117010368419266646) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874309) (lf 100067235512366) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 140750642962500) (lf 7986864231) (lf 7986864231))) (node (node (lf 1207006484530044932) (lf 3178857) (lf 1153030369411907652) (lf 1207006484530044932)) (node (lf 101716973740197) (lf 918834390011314230) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 9298167918430513791028) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 972878683709308936) (lf 8523735087) (lf 8523735087))) (node (node (lf 47830836371475) (lf 864777994370547742) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 9371729702649489375262) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 9150548943038434689100) (lf 6510288983) (lf 6510288983)) (node (lf 136905775440055) (lf 828744804740546580) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1466531) (lf 1116991674574110772) (lf 1466531) (lf 1466531)) (node (lf 9371810785588483047582) (lf 8265006128515753967656) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967038111) (lf 16845553686) (lf 14967038111) (lf 14967038111)) (node (lf 9335178535360133824700) (lf 828753601907441700) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 130856380121176) (lf 7231862348606289805445)) (node (lf 11068532857727317475340) (lf 864778000343236638) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107668906183) (lf 9298077843139431333934) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 1130534362313244752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 3342711) (lf 1153051260267364422) (lf 7527046286980775231620)) (node (lf 9002839869819446395028) (lf 963880281889751112) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 117659958689846) (lf 16309182611) (lf 16309182611)) (node (lf 202317522337872) (lf 1153035862943596552) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 5972877333) (lf 1144001175226966046) (lf 5972877333) (lf 5972877333)) (node (lf 1564827) (lf 7527136360068471586846) (lf 1564827) (lf 1564827)) (node (lf 1117015867454570696) (lf 139654620758136) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440295513) (lf 7674737328758622568468) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 125906229436549) (lf 1144014371850010678) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 9150593959243499175976) (lf 565315) (lf 565315)) (node (lf 141302345441489) (lf 1130512369261789222) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304359002361) (lf 972878685588357156) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 891820490707484740) (lf 10134610055)) (node (lf 11142328850567594852390) (lf 1144006674798854184) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443769480) (lf 100067638165556) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 1130538762373087342) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171597) (lf 3441023) (lf 1153051262549065832) (lf 1171597)) (node (lf 135802505339063) (lf 1117010365802020950) (lf 135802505339063) (lf 135802505339063)) (node (lf 990910679371776148) (lf 9150503900445091135552) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13724918087124272316468) (lf 7231862344203410636812) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14832345229) (lf 918828892922937388) (lf 14832345229) (lf 14832345229)) (node (lf 12953559221) (lf 9298077834343338311710) (lf 12953559221) (lf 12953559221)) (node (lf 2056415) (lf 891797947497889800) (lf 2056415) (lf 2056415)) (node (lf 141303956283577) (lf 12349259798) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 127004935774343) (lf 1144021520621748288) (lf 127004935774343) (lf 127004935774343)) (node (lf 15369576645) (lf 7084369473998944649260) (lf 15369576645) (lf 15369576645)) (node (lf 1892547) (lf 15570526312) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 9076897052742051069988) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 15839199340) (lf 1335431)) (node (lf 101716168335497) (lf 14362001475) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 138550008840236) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 17181376667) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3391835) (lf 1108013064030961768) (lf 11476770955)) (node (lf 12282388627) (lf 1144009973333737518) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323589) (lf 9298077846437966217268) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 12349145096) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626117) (lf 123156242333792) (lf 99516339626117) (lf 99516339626117)) (node (lf 136901614297257) (lf 7895981169550786134046) (lf 136901614297257) (lf 136901614297257)) (node (lf 122609976533143) (lf 139651399532616) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827109511255) (lf 8560027918612425900046) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1581213) (lf 1144009973803499566) (lf 1581213) (lf 1581213)) (node (lf 8523341871) (lf 8264916056523206393896) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 101165472776204) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347548) (lf 7674728322658879438870) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 134153707094086) (lf 4630683653)) (node (lf 11745468587) (lf 1135030262339436640) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 9371765740242601426990) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 972886381565771846) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093899) (lf 3285391) (lf 8560262135479863541828) (lf 112710479093899)) (node (lf 103916265447589) (lf 1116992773615976502) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 105565330604086) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 7674728314962298044424) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145171) (lf 918821190502998046) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 8264952079822667284510) (lf 516139) (lf 516139)) (node (lf 8120967257) (lf 9298167931624653324364) (lf 8120967257) (lf 8120967257)) (node (lf 140204310323415) (lf 91269397528596) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078338053) (lf 1144013269854871604) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028284) (lf 7896107275837910876200) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 1130534358420930582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 12349374500) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 130857453863016) (lf 2617319431)) (node (lf 130303739125925) (lf 963857192145567774) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 138550143057966) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 140754334384208) (lf 7047028777) (lf 7047028777))) (node (node (lf 1215997189164187654) (lf 3539321) (lf 8781623070961850581072) (lf 1215997189164187654)) (node (lf 65424633258007) (lf 13691486284) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443400389) (lf 8265105215404137693238) (lf 16443400389) (lf 16443400389)) (node (lf 16577896691) (lf 9003056017858387312648) (lf 16577896691) (lf 16577896691))) (node (node (lf 153937533648916) (lf 819747502097350696) (lf 153937533648916) (lf 153937533648916)) (node (lf 2056371) (lf 9150449838557864919070) (lf 2056371) (lf 2056371)) (node (lf 1007709) (lf 9298276023513268551766) (lf 1007709) (lf 1007709)) (node (lf 1693419988130267224) (lf 8560226080294565445652) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8412526037914533249156) (lf 918841539252813888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 7084333445201925619756) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 1130534359494672422) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358969537) (lf 8560172045895129923620) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 140750643200068) (lf 13355901063)) (node (lf 131403384971407) (lf 900814493943660588) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 7527136372163099492404) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 78074452492296) (lf 16040960235) (lf 16040960235))) (node (node (lf 14026907785) (lf 136350381572163) (lf 14026907785) (lf 14026907785)) (node (lf 100617327796375) (lf 1144037461124431968) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854576788) (lf 123158187999296) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 136905641320629) (lf 12349177868) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551816850382935736334) (lf 1008900885470511148) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 136350046027806) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 972862740790706184) (lf 1728667) (lf 1728667)) (node (lf 141303956185305) (lf 118757322850326) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 127005875298439) (lf 13423370312) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 7379562415175108132908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 15973179502) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 127554489745446) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 2097336) (lf 1335443)) (node (lf 128105521160357) (lf 15033983072) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 9371954890327439704108) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 936856485035114564) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3408225) (lf 1108016362565845102) (lf 13624500363)) (node (lf 1482805) (lf 12080873524) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 136351522422836) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127393965) (lf 118756383326216) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 810733704834072708) (lf 139648916750462) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184553) (lf 9371720695450234617886) (lf 136902151184553) (lf 136902151184553)) (node (lf 8191327264458147414166) (lf 9371954905720602493000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113038991888536552793096246) (lf 12349194254) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 123158188507292) (lf 900827139937992756) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575583) (lf 7084360464600666636328) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 16845488142) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 7969930271034297679894) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 127557308317776) (lf 11074084997)) (node (lf 15772016811) (lf 1144050655733727352) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 8265006131814288850990) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1071965573368102982) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472325) (lf 3482023) (lf 8560226107782356140102) (lf 13758472325)) (node (lf 134702591025317) (lf 12886179904) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 9371810780636921724982) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 1153029265873731592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145159) (lf 13087522846) (lf 118209782145159) (lf 118209782145159)) (node (lf 94905178124558540946620442) (lf 7527091324072197799966) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384969) (lf 123159664394326) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957968363702) (lf 118757188632596) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99517413531813) (lf 900819991971561526) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575609) (lf 9371846801737359360040) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 16845668388) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358953183) (lf 118758262374436) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 135255768875116) (lf 4764852231)) (node (lf 846771849111306380) (lf 1144001177240715294) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 9298122879135705120814) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 1130537661385048152) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222795) (lf 3391869) (lf 1153051260938453072) (lf 11745222795)) (node (lf 11437512784544503578646) (lf 1135019266753396812) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832836757) (lf 109964048269376) (lf 14832836757) (lf 14832836757)) (node (lf 16577880243) (lf 1153056753664835592) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 963862690173468712) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 8265042151815214858270) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 104576584825608356753915930) (lf 1130481580922486792) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956300009) (lf 1153051256911921172) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88859811084653856798556166) (lf 13087801408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 7379508371979579588652) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 13154607172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956119745) (lf 8560181053094384680996) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4899282953) (lf 3293511) (lf 1071965575314260038) (lf 4899282953)) (node (lf 855780147877691534) (lf 1008900885000749100) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388872717) (lf 9150449850652492824628) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 82472499068936) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 94568940011564) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 7084306415907579953182) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 8265105220901695832128) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028069) (lf 134149814779916) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86441664369572064459407374) (lf 1135014320024813612) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 9150548917749667250206) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1130533257969762312) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360920) (lf 134150485868566) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8486322021408760414342) (lf 1144024269602144328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736542807803314182) (lf 8265006130714777223212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 16510050422) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 1044936279760633894) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1106053) (lf 3293449) (lf 9003056034351061729318) (lf 1106053)) (node (lf 57727112241161) (lf 1008918479804039244) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007083520135) (lf 7896125292435443646508) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 138002669437008) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342520453) (lf 3359063) (lf 1107999869891428432) (lf 11342520453)) (node (lf 8781505959233624260750) (lf 864786796436258862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 8265042163909842763828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 7969732104954111623176) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 109962102800456) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8264898036627138740254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 9298276011418640646208) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114357) (lf 6051207674188580175886) (lf 16712114357) (lf 16712114357))) (node (node (lf 14966841503) (lf 900815593925050414) (lf 14966841503) (lf 14966841503)) (node (lf 4362592303) (lf 9371954882630858309662) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 140754333794312) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 972878684648833046) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 130855037943876) (lf 1409359877)) (node (lf 1044928033423917192) (lf 16913031292) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166964745) (lf 8264952088618760306734) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986815079) (lf 1130533261996294212) (lf 7986815079) (lf 7986815079))) (node (node (lf 1207006482449645572) (lf 3539297) (lf 7969885260326791331908) (lf 1207006482449645572)) (node (lf 11363716799950764785700) (lf 1144013271868620852) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8707854109071898132620) (lf 9298122882434240004148) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 17180983304) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3691241495) (lf 878300893987373086) (lf 3691241495) (lf 3691241495)) (node (lf 1116998273120764072) (lf 7895990176750040891422) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1777753) (lf 138552156323916) (lf 1777753) (lf 1777753)) (node (lf 140204444672215) (lf 140749837549582) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1351843) (lf 13087703092) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7527136365566029725736) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 138001058529300) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131196) (lf 1153051257046138902) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 17181573200) (lf 11074183301)) (node (lf 59926403964965) (lf 783713207050420254) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013063) (lf 112161863598126) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781959) (lf 1130522267685158992) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093893) (lf 3211639) (lf 1153040265150922822) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 1144019868938387520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728659) (lf 9150503894947532996662) (lf 1728659) (lf 1728659)) (node (lf 1657385143260479568) (lf 1153030365385375752) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 963870386419851398) (lf 1134993975838007326) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056381) (lf 9297978755151535980574) (lf 2056381) (lf 2056381)) (node (lf 15101272265) (lf 138553498501216) (lf 15101272265) (lf 15101272265)) (node (lf 2039929) (lf 7305793440084505690132) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499013) (lf 1116992774085738550) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559293) (lf 138549740404776) (lf 17248559293) (lf 17248559293)) (node (lf 15101305049) (lf 101166211096614) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099733975230) (lf 135250937036836) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 135256305746036) (lf 10134560903)) (node (lf 1433647) (lf 963862689703706664) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 9298276001523035996206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129425608) (lf 140754334580840) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 96217938911367) (lf 3359103) (lf 1153051261475323992) (lf 96217938911367)) (node (lf 135802102669491) (lf 16912711804) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832672917) (lf 112163071557696) (lf 14832672917) (lf 14832672917)) (node (lf 13724936103172250681444) (lf 6125057699778824273932) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312397) (lf 810742501865848876) (lf 10537312397) (lf 10537312397)) (node (lf 4094074925) (lf 7896125284738862252062) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 138001058430984) (lf 1810587) (lf 1810587)) (node (lf 136905775325369) (lf 8560027923010472411158) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 127005338443943) (lf 1008911876090257472) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758963909) (lf 9150395803058917769260) (lf 13758963909) (lf 13758963909)) (node (lf 1876131) (lf 16846028880) (lf 1876131) (lf 1876131)) (node (lf 1157564758855778496) (lf 1153040262869221412) (lf 1157564758855778496) (lf 1157564758855778496))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 13960151120) (lf 1597573)) (node (lf 101716168335525) (lf 1144026466477916236) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035937878814244998) (lf 9371864818334892130348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 138005085356148) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812293645844612) (lf 3211609) (lf 1108004267937939544) (lf 900812293645844612)) (node (lf 12282405043) (lf 1008901984512376878) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 7969741112153366380552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626131) (lf 1597596) (lf 99516339626131) (lf 99516339626131)) (node (lf 136901614297269) (lf 7084324430306089467934) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116164807) (lf 117661166649416) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547829) (lf 828752500919402510) (lf 16443547829) (lf 16443547829))) (node (node (lf 12953313437) (lf 1008901984982138926) (lf 12953313437) (lf 12953313437)) (node (lf 4228309023) (lf 7084324435803647606824) (lf 4228309023) (lf 4228309023)) (node (lf 2072797) (lf 1130493675819008012) (lf 2072797) (lf 2072797)) (node (lf 2056435) (lf 1107986673470193686) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 127556637229126) (lf 2483134469)) (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7896026214343152943150) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 140754334285892) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246859) (lf 3211625) (lf 7969930296323065118788) (lf 10537246859)) (node (lf 101716973740181) (lf 12215091254) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 9371954894725486215220) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 1044936277747367944) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447049751) (lf 900806791725080606) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 7084360459103108497438) (lf 499739) (lf 499739)) (node (lf 5973401673) (lf 9298122895628379537484) (lf 5973401673) (lf 5973401673)) (node (lf 136905775308983) (lf 7674521155976508391444) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9150449844055423057960) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 101165472858134) (lf 17114587295) (lf 17114587295)) (node (lf 2089087) (lf 7231871364596804927524) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3424567) (lf 135254426697816) (lf 1105927)) (node (lf 11068532865973856059404) (lf 900806797362266142) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119310502125705) (lf 117659421818926) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 1130537660848177232) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3424633) (lf 1153052359779008582) (lf 1171471)) (node (lf 9002857884217955877012) (lf 1008916278163537992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564352197) (lf 123157516910646) (lf 14564352197) (lf 14564352197)) (node (lf 202317388120144) (lf 8560262102494514708488) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 5972877321) (lf 774711505823563816) (lf 5972877321) (lf 5972877321)) (node (lf 2056383) (lf 105563719991326) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 9150593984532266614870) (lf 778333) (lf 778333)) (node (lf 66528306077785) (lf 8560181044298291658772) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6641602578041397330052) (lf 900825489529700416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 9298167911833444024360) (lf 581699) (lf 581699)) (node (lf 15101272273) (lf 1130517866820010022) (lf 15101272273) (lf 15101272273)) (node (lf 141304359002337) (lf 1044936279626416164) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 936856486981271620) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 783720903631814700) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443753096) (lf 8264961099116549947444) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020816129196200) (lf 140754334629998) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1171593) (lf 3473791) (lf 1153052362060709992) (lf 1171593)) (node (lf 101717107859607) (lf 1135024764311535702) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691476) (lf 9298077853035035983936) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13724936103172250566708) (lf 7969732107153134878732) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14832607389) (lf 918841537910636588) (lf 14832607389) (lf 14832607389)) (node (lf 12953559213) (lf 9371864810638310735902) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1130512367248523272) (lf 1826971) (lf 1826971)) (node (lf 136905641238745) (lf 107762206408726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100617059360903) (lf 918844288233209928) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369609413) (lf 7527091331768779194412) (lf 15369609413) (lf 15369609413)) (node (lf 1892515) (lf 16846225512) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 12349390886) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3244303) (lf 15973417070) (lf 1597575)) (node (lf 128105521160359) (lf 14362894422) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 17181925560) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3539291) (lf 140753059119208) (lf 13624254603)) (node (lf 16308953267) (lf 819754098697355316) (lf 16308953267) (lf 16308953267)) (node (lf 114912724033677) (lf 9371864822732938641460) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 107761266884616) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10537312389) (lf 123155772080195) (lf 10537312389) (lf 10537312389)) (node (lf 106115288703145) (lf 8264916051025648255006) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804653068439) (lf 8265105225299742343240) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827109511223) (lf 9002749776382260445198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1843357) (lf 819754099167117364) (lf 1843357) (lf 1843357)) (node (lf 8523341855) (lf 9297933724652820332584) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 891797947766325260) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675347516) (lf 8560172038198548529174) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 135253218738246) (lf 4630814725)) (node (lf 11611234443) (lf 1135030264486920288) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 7527136368864564609070) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 1130522267014070342) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 3375473) (lf 1153040265016705092) (lf 112711552835723)) (node (lf 103916265447573) (lf 1135007172125491254) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513262256791060552) (lf 7896071254737473241142) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 131407344877742) (lf 7969876220142187741192) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488007) (lf 918841536971112478) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 9297969747952281223198) (lf 516123) (lf 516123)) (node (lf 8120901705) (lf 9298276018015710412876) (lf 8120901705) (lf 8120901705)) (node (lf 140204310323383) (lf 12349243412) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274378863047984037892) (lf 1144021519816441908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 8265042157312772997160) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 140747891458070) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 107763145932836) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 134155988795496) (lf 4764803079)) (node (lf 130303739125901) (lf 1008893188419354654) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 139649654702126) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751456828358694338600) (lf 1044953871208480856) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1215997190170861578) (lf 3187075) (lf 1153040265822011472) (lf 1215997190170861578)) (node (lf 65424633159703) (lf 963882480913006668) (lf 65424633159703) (lf 65424633159703)) (node (lf 14161584277) (lf 9150593966940080570422) (lf 14161584277) (lf 14161584277)) (node (lf 16443662547) (lf 1153049057083326472) (lf 16443662547) (lf 16443662547))) (node (node (lf 153937533648904) (lf 900812295390167080) (lf 153937533648904) (lf 153937533648904)) (node (lf 1400987) (lf 9298023791147809767454) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 9372063005305799114848) (lf 761883) (lf 761883)) (node (lf 141303956300021) (lf 1153035863748902932) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8412526040113556504708) (lf 12885426211) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 8264925065921484406828) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1507483) (lf 843877) (lf 843877)) (node (lf 141304224751841) (lf 9076680879959936892964) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 936857586492899398) (lf 13356032135)) (node (lf 105015105872015) (lf 918828892453175340) (lf 105015105872015) (lf 105015105872015)) (node (lf 1053954476615417994) (lf 105565196386356) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 81372987424776) (lf 15906726091) (lf 15906726091))) (node (node (lf 1712269) (lf 89620802142238) (lf 1712269) (lf 1712269)) (node (lf 135801968418967) (lf 1135043456009207928) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 136352327729216) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 108861046964236) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960965571011592206) (lf 1116987276527599660) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 138549069316126) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 1130522262853320712) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 127553416003606) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6715398561535624495238) (lf 963880277192015939) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 7527136367765052981292) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 16846274670) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 134151559610406) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597587) (lf 3473689) (lf 108864805060676) (lf 1597587)) (node (lf 128104447385737) (lf 16644333688) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852103) (lf 9372080991117006307372) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 1130517868833275972) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 140753461772398) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 963869286773473332) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886822541) (lf 138550545711156) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 127552476479496) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1237015) (lf 756694358199435294) (lf 1237015) (lf 1237015)) (node (lf 864792845495992488) (lf 6641611579735509680158) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061571222) (lf 9372062992111659581512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672243) (lf 114358739402766) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1335331) (lf 918833290969448500) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 7379517376979811090472) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 891797947900542990) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719085) (lf 8560226081394077073430) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 129756331606096) (lf 13221568645)) (node (lf 15771984011) (lf 1144052854756982908) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614661) (lf 9150449847353957941294) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1130537660177088582) (lf 15638257831) (lf 15638257831))) (node (node (lf 11611119757) (lf 3178869) (lf 8781587036667273412678) (lf 11611119757)) (node (lf 134702591025301) (lf 963875883843240000) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 109963377180726) (lf 15101206729) (lf 15101206729)) (node (lf 7449976937) (lf 7674737322161552801800) (lf 7449976937) (lf 7449976937))) (node (node (lf 819742003734659206) (lf 1008895937332641822) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564861) (lf 100066161770526) (lf 1564861) (lf 1564861)) (node (lf 16711885015) (lf 136353804124246) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968232630) (lf 127553281785876) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 95119098552453) (lf 13087719478) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744825) (lf 7896125290236420390952) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321433) (lf 101166076878884) (lf 15101321433) (lf 15101321433)) (node (lf 141304358887647) (lf 127554355527716) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 17181802604) (lf 2617434119)) (node (lf 1062952877763674276) (lf 819747501627588648) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668971721) (lf 9371909855430677545006) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 1130538760896692312) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671480967) (lf 3416479) (lf 1153052360450097232) (lf 10671480967)) (node (lf 11437512780695877238806) (lf 1144026466008154188) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16443449541) (lf 7896107289032050409536) (lf 16443449541) (lf 16443449541)) (node (lf 16309182643) (lf 6051171644292049518604) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286299) (lf 1008898686447255592) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 9150485867354883948574) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 1130485978969063432) (lf 1827037) (lf 1827037)) (node (lf 141303956299993) (lf 90170020102166) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88859811120682653817520134) (lf 963875879145439267) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953832472922519257092) (lf 7527082324569524437036) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892581) (lf 16845930564) (lf 1892581) (lf 1892581)) (node (lf 1157564759124410592) (lf 1153030367264423972) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 9740205152082650513412) (lf 3342663) (lf 1107994372333289542) (lf 9740205152082650513412)) (node (lf 1071961176664260774) (lf 1116987276057837612) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 9298023803242437673012) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 828744803935240200) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 95668451639342) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 7379454321087469649950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 9150548936441364922432) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980582645) (lf 17181016076) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671546511) (lf 1144008874291871788) (lf 10671546511) (lf 10671546511)) (node (lf 16980091037) (lf 9298122870339612098590) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 1130534357481406472) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812360888) (lf 135249997512726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8486322024707295297670) (lf 13690830915) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 9150449846254446313516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 16846340214) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 140749837746214) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p36046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ada93ac3cd00560f8a903c23d06b921b6903886ca4e700ac92c5271834618d416b81dea4df068c31b81dea36f18fc8db526d8c721ada935c3cf034618dc0ef83ff05a613dc3a0526990fa49740ee526781fa0512932c3cf0c6613e41ff52638da61c72930c12b07fd497e8aa8876a4bb226441d525b8ad6128290fc6410f76487c2f886bca4b30f3430583e28a471e8c1ae45218a4215a4291525780ee45da92ac4c30a3d494e36a861f0bf5490616b9240a4a318cc27f83fea49f2264403524d80ce023a183c64700d61042182c30506920c1a925c6130ede19b2924c6130ee219b2920c1a32481232641c88179192205a923c50b082149160058007027d490e0038140a48318ac02f81de8eb71b543ad874088170f5c20542d180e2103a166c2d106820b3291fc15d0f1216741cb87b5220605e28a9c07722a531fe284840a97d3115430a866697b72fa463f836b17b52fa61b2836106c62fa20a3c5650abe0e943e34143828e004c0a1523d8e5246ca91dc1a70086073a354c0ff02391a9635485e10d4948e625c8587095548de3148656a46b188c0eb523389ae15ea918c6d50e210bb636a861f0e210b9e17682e706b948be1d082fea45b03fc0a0522b8c36451a0dbc1a1005e09240db522982320b2a3a1c78d0f161f8a39fc73f0bd61d0a913d03f20821afc81e48dd867a237446d41ff8c9207fa912c39b22d12166479833d10d22162911c2dd244323b4427c8d1109d487e32087bb0e7948763e0839b0d69486e26286e0918321dc46c88c0a43306ac11b8020a407015c90152178bae176c0db52158c6e0ff61e783fca14342843a7908ea4270f3c03183fe906320c4461c8b511854846147835ca41f1d2c844520d835219142fd520ba2222002904c2150c8a01a40fd482d905a481e46c8802a40b44444564883a3e6220a901c3cf07fa01fc43a88d71001480621d84211add47fe11a827ca3fb17ec3c786db0af547ee22c8666a3f318e433448dd91d221423fcc8dd0ff247de44e85b6919f0e1c1da47fb8ff6233a8fac3650f2d0f861e683e087f30f3c1fc51f391ae21d28f8c5670af2128a8f7c1a1036d1e5e3c38796a3db1e1c1b48796a3d718e433351e9879a180c21683e0a3cf203c41751e58c0610c432b51e38e1a1ea28f0c5af07561f228efc5530b6d47762c683e70945476e3c685ab0e721f1a8ecc7c505e20a128ebc15d071e049c0bc51a5870e46928eac7090dee17ea8e9c36b0d1e1e6a8e8c5b90aa70edc243c8a3114a2192241c4830aa6121a8e7c78b0b1e1bfc3d6510b8b061a1c88551cd873e1f228e5c5032393222441347ab8b261eaa8e3c78b0f521eac36a86190bf51fbe0d3803d0c420af410d81d48fdb00143f787eca38b19ec23b441380ea104a8e1c78d0e3e1f1c2b486e0a38316e43db91bfa202226a8dec159113e2076468881c88270f5c28c8647082546ee1d487caa373185c109866aa36f06a4177821703f946d630281b6a31f0f5c8c751b3874a1f128d8c5090821139626a84e50af546be3098668a35b0a5c1ae51ab8b1a129a8d4c7070f05469e1478300a34b0d941db5087a10642143a69086a34700640a051a181fe05123e5c78d0f9510361eb840ca33f0f540d3804b00414676261857aa33708d412e47f58fea23128ccc62300960fd28cbc89910e1465646c882c881b142c223840ca32711248c8c63d2311463e285844708214636080835c813f059404f4891916a22428c5c3d7081946261eb840ea30f1e7c3f45185835246128bbc3d722ed46160fe863f0c9611aa8b6c59f1825208e8b68822a3071aac14147958f0e1e528c0c019027d45fe33a86b2a2fb3e048bdc3c91ed945e63c681ff0c8a19243e551778c96103a8bac64903f945ce0d481fea2e3041409f516f81fe04fa8b6c8e9113545ae08b8111004145a611a8282a2cf1634276516587ae104a8b1d1510b7145861eb864b0825457e0d4864b03fd45762c384b90945456e26184f2901f232440751598b0e128a8abc78b0f55455646c886ca2a7192c0fe488791d2221a420c8df10814546884889c9117229444548898ff622228a7c593095145361b79134911f21b446c888e8f8b1e343e2514b90da236445751498dca0da43cc51478cea1a8245bc8b70d95451642588d111c1450e32086b2a28308d413f513f8c76199a338c2350d36070412f466f8cde177c338513d8bd617c4359513b8bbe178435948e78c821cf245bc8e711d222da45dc11b07e213d23fec7fd117544e61848351050d44de0d581ad06b944d611a8262a26720d446b886aa26311cc2bd512f8f160df434e87ac8d9b194c366512d870a444a895d115076544a60de912786ea0972892c2a92247217c424c8df109144861ec83db0af5447e156911a917322e4367511d851e446e11a837506b944660858154a22f1e1c37283b30f2e4456884885ea2270a2c16e511191ae20d235dd0f907711ae635c85e90d75219e42e83b28fff1ffc4334847917a211a421c8e91085443e07f8020a21b130c277510b8d961e6c45cc8b92213237c46e510790ba44164748822a20723c4414c8a51051440647488e6a1ff0d0418050fd86ea097a87dc3b721f3239c474885c8777167c5ba43b987760ca41dc50f782ba167c1c481788b7b11c425045bb8b7a153c2dd50f5870a0ee2879c4b31a49) (ReplayFast.packedGroup 6 0x2c011803f00723f447ec814102e64bec98285d71e193b9e8aa83de8baf017497f8ee722ea18fc0fd826701b2205440b915510f20ff42eb86331fae3bcc7d7c47d07c13b9e02e8ee71f5e3f5404880d3260f205440b915510f20f842eb83fca60b019c7e888e91f713f6e308866a9fb3019c7e888e91e1600fc7dd8fdb25623eec7ef84171fb14c0e3b784f29fa3019c785800b02823eec01f8fd12603063456552ff80ba485443c881701a64bf60488ee89fa3019c7e852fb810e3c2a7eacee708fa3eba7e8d18b1faa3f742168fd09e17019c785808f25df08847da4f0b80ce023c033918b25de03cc78592f9842a3ed297bc097091e4712978d15525a14bbe033918b24cf4bc47dd4f0b84023ee47d58f0b25de3cc416991a09e173c2c1e78f0d1f563ba40d1921525de0244016887f05a6499c3fb52f5a20a05e2979c62907f94bc67dc84211f7d4bbe90a92c9a4ba49ba87fd0ff07954ac62e8926b8eea1532934c5d11f91494e3088666a4a311f48f44fd58842105c7ea520f8c360fd28fdc02d0fd91d8e33087630ede1b842fd51e3815e00828ecd13d0e75474e89d91eaa36b44f496651798c7245fa464c0d5119207728a4c64503f53f6e8a48fdb082e3f4a8a4c42b083e3f42885c64b082123a631e841091bf018c93546e788661b9a46cc7872215235e1d291d891a318bc93448cb88b24ac245ec1a922f1125e1ea849685fb01cc17e48bb884a4b2245ac3d524a522ae1e7925091531d2490741a1834246d2452c78723a5228e3c591e2913318548fd48978b1a22ea0bac15d02e905ee0ae817a8f3b1e1c3ce41bb834206ea0dcc1a103710f7e1e683de87cb0f341f2417d82ba05f20bcc15d02f105de0ae817683c3068c0f043ff879e0ffa0eec1a303b91ece3c487b28f731e243dc47b58f121ed23d8c7890f6121a63c391488f331e1c3cc43fb879e0fea200c3cf08011e6e3c3879a8f6f1e243db4035886200d2410c8691041216e45288a28fef216c3fb480990b620223f9c8990fe521f644c887c90232264408483f917a20fa425c8d11095215646f88548fe3237c3f8488191be220242bc8e910ad2136474884c912b22d4465480d91b220323f5c8d70fd5177645585dc912722a42ee455d912e157242bc8930ab9215644a855c867b215c19e485390aa0cf23f8c853067900163f880048fd71fac00247f38fe600123fbc7f700094bb62f886a0a553190c205528180ba4aa2937c06324dd48d6213928085a30f5c168521b834e48d2904c1a9241118263c7921a836f18240db521580c648528e2c3d923891eae3c587aaa39b1e348e6440d80ea10328c7c075231d46e631f91b88213058c08446e18f1e1b82120c1ab04811f0e3c687c28f8f1e343e347c98f1a1f220fdc1a903f507e60d481f888ef0f6423b417182be05c20ebc1a703ad07560d381d483a3069c0e841d3834e074a0fbc1a903ed1a063c886808f531e2c3d447a78f161e9a3d2c78b0f4910461eb8410853706b414d41cf834e073a0c5c16103151eb63c587ac87eb0f541fa517580e645d28dbc073236d476e1d291daa3c31e348f0515f80ee457a8ccc3d5233144be2c9912e9e1701740318f0a892f125c1fa52eb86a20d2c18052e98986146a973c81310d54b963f386ff0fc9481610a91528eb71464323826585e61d6a0efc62b034648140ef426184c20d0c13252e3888a4622970c06b23110f8e04880d4806b00d41f152df80d64b763219188860f113c1eb8509060d4b6e33a869ea50f497c1fe5261830204fa43ac61b250d20d60d18629079e48dc45688d7106a21d493081dea23b0e8488e4279820a05120fec21500d206a4904864504e609e40fe42fd81fe0bf296cc069042a49e241ec85b10790bf617e8144a5af11cc25341fd83fa4b56171835ca59b190496652c78b5646ea902d2050cad45d60d482fd22e949e60d4927898ff191c63f43e3879a180c1f15233879e4b1a273c4e724654b4e0d1826b03b94b461e683e2a59f068c0ef526983464aa41359268a59b1eec39d41ff80e606a417e81fea597059c08e52c98c021d3c91b51538352454a963c4fb07fd4b1615f83c9064d454e1779152a58701c48b252798c9249e2960c6750f761aca95fc6770af5461e1e49186a57b22cc403c899100e01fa8b0c07722c14aee3cf869e8a1f144c287524780ea491a269c4d30af54ae62c684eea38316748e052b78432023a95ac18d0d514ace30586eca56300fc047481391ae204a957c03b011d4ab60bf814090a323a4428833ca4f718f493d52aba53e4aa631783fc881f0f5c31e8451081d4a9e0d4915290e31c74438883c89eb1cbc18244f189e2158427a52a586de0972951c72f0a414a861fe929f81aa4a7640b8878a537178435b52998ae215ac28d529786a209f294ac34304f949fe22e927ea5270bcc0a2528787aa0114943529185e60c92947c327064a0e8c157c2b7055e0d72923c63d07ae1134923528d898e15ea945c5ed0bde008292ed25d10f94a261eb8611008a110c943c49f07e9127624e848f0af549ee30a927a8a1f143c2bd51b187ae18ec22691b0a50b18fc33452838e3e17ea940c05724c91b6636c835c919b1e7c3f0487190b623323fac1a903f91b9e01592590dce1fd4438527f8c2a19b293ec6750d4549ee2218666a4f30bc40fe52778cea)) (q (ReplayFast.packedGroup 6 0x4d4e03692aca6a3040c08e534f8c0a00a44018801232a44440d081b91dda0d9c118826e90a7014c03f426f8c56015477692cf05160e34137884710a54d362d487c6a69701c496e53498c46114c24b4ee180de3b829a3c04303a520b641681b8a65f011c9974eef8c1e3bba9a2c07305de1fd29a1c0470c420b140ea52f1a5e2200a9a0c85f07694cfe33e8240a67b0094028807ea677083c8a95339857a075299bc5070a0a15ea99ac26b1dd94cce15d811ca663185422a8497808a125a94fc615253d4cbe10e8617265b0aec0ea532b8c261da4333532980ea4642993c60f07c14be631e92f8a41718c4012920a9f5f183c7d753258c5e4c8e01292028d0311c43405321851e0c0a98fd2d110e6202403f531d8c620154905c26b00fe482c0ee531b8c5e480a97ec77b08be19ba97cc44905a14a8631e877b089a19b294fc44307e94a7632581faa50318840ea5267851e0e8418152338abe147a90ac5df2311482601e808ea36b0dd489a51498186129289cc069011d3f9631c866a9fc7185c0e94fdf90d647cc90a4fd781e6129a7e9c221011d3f3627d841f07fd3f2e31181d49ed30d2c1314f658c46074a7b1c06b081d3bc603591909ddf00dc9684eed8c56081c0ee44ab8fd21f7c1df87ca894b12942b184aa9dd71eec8da4ee384f619148b94ee184f64522269c4dd09a5363e030923287c71bc42fd402d805a3c320fec1730339035636992590e3a2254437402d9fbe482410c806901e618fc0fd8267005a11742288463082a3eec7e9805d1dda3da41f180d51dde024423e80311f95035603482190c7e07ec13380f307c601747b191391dc636346c783fb10ee21e48aa881701aa05340008ee124b23bc47758771057e07f41e183269ec70174048803101aa3d9440b84fb10f20fea1f1c05d1ec60f8c94e83fa9ed33bb47e9805d1fbe482410c806901e618fc0fd8267005a118c20a8fe300ba3da443c881725fa0352776cfd300ba3eec7ef9209043201a4079863f03f6099c016845d08c610548db91751dda3bbc7f280910c664a82776ceed1dd601747e64eed80ba3bb47eb8091253e49927f1cfe31dde4a04048929e9fa7482401684511f713d8e7e984fb1ec548267df9267005a4be47ef8fbb00ba105431483fd10f2205c07992ef1dd24824048826701a949e612b867924f14c1e1cc83caa5ff16dc42a889c9f9b0244018847d1f994be67df9267005a01747ef8069082a18a41fe8879102e4be4322808d01e607ec13380d501223baa97ccfbb25df1b0c7e152e7852e18221f1cf631dda01641f140d9847a17ea06bc0d90006035a7b4c05d25020fec27d8f68a50f17a434f43c585720f141935279812a09027efcfdf1e19476632091d89fbf3f7c7d551fb8e0e13aa7efd267005a10548fd8f5f1fbe11747db80f3242a21dc0d1805d079e4bfc7748091006204843f64fdf805a10549338fbb00ba49e47de845b01e63f7a93cc02d082a499c7dd8fbf07ee47ec7af852708ca49e43a78fc509d24c6a93cc4fb082a485402e887b112214e43628fc110f2205c0798ee9012203541358fc30cea186c43b880d096602ac12183e70d4547ee90a8877034601741e7806701e64bfc7748173012248b40a08f3101fa47ea933cfbb005a3ee4228806b1f7e1b0c4558fc2a4c705cc928c5b303393cce31c8f198c2219a278bd215110612da78ac6130c761d643344f13874a0d72788c12719993c3e89e87449e0f16243d24edf80ce48b2455c64322c9205615f84ea8baf1614276412d8b0e1282016cfbb0bae499c0168069221604b47838f1300c220540478023007e00e401d8f111dbe11f49288f150c7e3ccc9258f0f1e2e4b643058f1907ca497c455525180c24c2c27f8f1924f23c3a40ac2151e1d04b67dd85d724ce00b4034910b025a08640478023007e00e431f81fb04ce3d9401d88149f9b035497383de9e6718fc10c8f33249213c2799cf33029a3f3240ac0591f6e3ba498d809108fa492c06a8fc5102a182c8aa83e49ecb3d947b18ee300ba024423e8fcba60e0352096c02d00d2442c93385d71f7604b402c8fcb011e00fc01c8fb91fbf3efc7db92871dd13f2e97c802c9ecf044c0844f6180624942096c069221604b4047803f00723d9a096c2151ec100b67868fab1f96175c933802d25de485443b887f107a3d7c07992ff1f6a343c31b81a300ba0f3c27f812d025e07840688ee91f8e1fb498a80310c2a3eda7e5c02d11d24bbc7e58fdf1fbb1ddc337402d9e1a499c2eb8fbb1fb203cc7af8fb91f6a3eac1e7805903463f7490a92ff10ee21ec43f8127024204a444a883d03c203447df8ee90fda4c2c0168fb71e6213a47e292630e9e13847de52639a323f243b092631f8d4c6e7de814d1e614c465da812915fd4ac63bd866ea4cf4c4493392b11f91001600280d4a63300fc98bc61507e9499e7ec92669fbb18ac31b8fdca6233eec7ec9310a62b18ec3b2866ca62721f40948400a6233ef420f8fb8a61f313c0978c2ca61b0a540844005902e0012985c0310c52494492f83fea61313b4982c57109454a1e01892510c524a1a7b3cee31ece3d947b1862900ba00c49439250a5f70fd430f84eea2733b8c27d8eee9fb301ac8c548e980d623a27eac5af03153f46239809e9e170e8489c4ef386a20c223f9c7f31075175e7dd80671e16) (q (ReplayFast.packedGroup 6 0x36842238ddd03a236446fa847f007a358c92584811bca10bc9928a771bc11206308845f0ccd11fe22381d10c22013423192a0888f0744308804b007e01246dd8d631b42111c240845908fe4a869258666a31f0034007861106a615d44b6c6750cce1d8c335487d8846480a417c7750f5111fe6d08d6302c2189431f863d1b86378402a814b1b5611fc27b924505a649bc41d887d080111fe0b181610281111e10082031bae370c8db863f1b56111c0a68de8888f11643bd866c83a325b40e88ddd009600fc6dd8d630902111c1008209040637b46eb8dc30c2a11643bd863f0cd9111e1a2835704c625b46f88d9103a23774240804b1b7609240248da1007e358c01181b7105e20cc407924f254237b42238de508fe10ec054800300fd111e6f68dbb036e20cc9278d6308a6111c5c88de100ae10a403f4b91a31e181a223cded1ac62e442148de1088e1afc6fa4b919b7609246b1816302c22e440a59419027e36aa950c04b1b7637c46c881b7105644440248da1007e358c0b0943514ee4a846f0863f1b8649bc0a582d3248a36aaa1acd911be236ec1248da1068a0d5c13185790ace0d4c2538de508fe137c6fc82cf05462f7a950cbe924971dd47004a77a48e181e0a58daa890300fc6b18049249636820e8cd911be225b41a2835704c615e42b383dd0c0e12042548a77049236ec01e80471ac636840e8924b82a237a20e8c047007a358c1ee80230ace15d492592a107c221ac888943503a218842795435808e368401e8d6302c60584100814b1b56375c9228141041e0b4c2858dc324de3782950c415086a1074a1a8deca49700f46b18047068a0d4c0e181cd288610d420e8ded1bc218f4950924b0595510e0af8ac9008e368401e8d6302c6057c0b0814b1b56375c9228141061615040ce524b882a10cc9258de894ef159c2bc83dd095236446f88481068a0d5c1318a76a86b46446f041bb837650d44194447888e4b72a20c03f287f00ec276543d8c261dbc3334a7782be29daa1dc5670aea13caa1cc2ef248950de31f81faa86b465c1f2543382ca0584074542b81d2366a4b6c34506ae098c2bc81630ace05946f88d91285636ec124896d286612a24b6cdbb0492058c0b2896d08fe12046f28ddd07aa00840d485e71b860fd422b84551ac6089c101894ea85736446f8834506ae098c2bc81630ace05940d3919f286a00842548ddd04020f5c240860700623784a1b89ef07c202344398d63101250aaa1bc41b083a37b410f8d62a86b058c0b281d3034e1794010496f87120ed24b6c16302ca25b44b78020a8670f544b88020a8634624a17c4450886089aa16c08d044d50ae02b807e82ef04a40bb48a38b1e0de44515429857a0742a13c61b0c3213aaa12c581275d508e1c282d928430ed44278860a83f1e4433d857aa83b06ac0d4827ca83704cc09c8020a83307ac113541784760a0aa0ac6f90e1617eaa09c59d26ee46fc2db54118b361674680540f88de119c31e9164a6ef0e449bb540d904616eaa05c0c702e10cb62b8856b0a3d094641185b6849b0944196824ca8130e741d587e6a80f42c4765841d2179501633b8476a8070dfc3d454018d5a416a9ffc64f044d4f3e2cb93cea7a30d8c9e8539d86860cfc0f2939ca7fb18840eb53fb87524fe639382858b561f1a140c28506960a029fbc1e306094fd61d081e327e74bac13f53f18c2e075a2aec7ff0ab94fbe1d487c8a1f343e43da4485814212129f0c58927c107e632481f8a7db160443453eb899604229f4c37322ad4f9e35693e5872e16943db53e3a02a1e7c80c53e18fb6455a9efc5830f354f763c48717051621643da53db85de01cc8b75183819e460a9ecc61d03a1451639487c6854f451415347b38d5a1eca9ebc1e304fd4f5614582a6a7a7188430e87aca6ef16749bb53d18462093a3cec68f0b061e729e7c37f22ad22962c188a4a79b2104424824f06760aa29e5c7d727931c043d4527d8c3249f29e3c1ef245d4e6e2d0939aa78b0e2c3da53c38d0e1e6a445c88b0a05234e42d88d2a74716241be85a90f9e0e948ab87c70f921a4c9d153bb81764eea9e0c23507520a0a9dfc63f0ccd4ef635687b6a77702c401053b9837a088a9dbc28f05954ea637f93a8a76b15ac25353b3823e0c129d8c5a526f14ebe1d993ada22a1e6a9d5c571094d4ea61be87d70b121ea2910c2dd24421ed29c2c369270a1e629d3c84f104d4e9632281f8a74719048e353a1a2021eda7fac2031fe94e7e0f7939d81c209f246ac7ff11a94e6e38a87b4a73309749cbc61d03a922e645c8794a72b06f49c9879f04bd4e4e0de82c8a723130c28e42db83b60b6a9c7c06f004122de35688b6a71b238c42d85b4a717030c13148b7916e1eda787c6411e1d4e2629585baa70f191c2055385a28a0aa29c1d10910d119fe131809d0cfe11da9c0c35104bd4dfe26184ea89a313442bd537d8e361ed29bdc12b05b94de61c893778e2e1ed29bac0e305053f9689d8fe4a6e718fc0fc488b911623c29b8c62103a14dbe470936d8ff61d529b5c4770af54da611c869ea6cf13bc9b2c4eb0092483a9a8c04726a1073e02381cea6c7047c3898302a6c3078c13e535f8c2e07429aec07523154d6e30b9359807a074a474c45111d14d5e40091f307f9443e036910ea6ab18dc0ee410182020a6a771c06f1dc5) (ReplayFast.packedGroup 6 0x81c6dd803d1ac5056e6d5815b0076181e0a68da082b7056c6d544118c4e1d3432b415b829e358a01ac03f0076377401a8da08117103c6f68d9102c2056c04584111bc218a43038d63007e00f46ee8dbb0836081407c8dd71b86379496c8f61287237f44358dab23e6018427f83fe8c0f08241038dbb1bae370c0238da102c250e430344118116056c2078ded0dd2358c10484111b76011c6d046e98116056c6f4840f1bda00f42278dbb040a45dc6e144118412081c6dd8dd71b864cec303408b881e37b40ad86e91bd207441ab8345011610446b18435087610a46ee8de51bc2012c024849504ba36845c888738bd21a8a208c03f1bba10b407c8de48117056c6c8857902be159c208803f01f237746f284a308fa298c0458ac88823103c6f6815b12ae008c6f48d6310e6104403f49578c0618146ee804b1b751046401919522aa008c9688ddd009610446dd4909a5a2377246fc1c704b921ce0b1816100ae01540298de11b8636ac285814905de375a374c15b0046103c6f681d102c217f430d861d0c32377446f86e91ac6013421a92d110e620246eb807f00aa014c95646e98ace15d437448df9b76159c2ba82091ac61ba601d84f282b737a40b181650dd200842f2816502c637a4374802107ae37840ad840f1bda07443058ddd083603e46b180570c06364401885670aea4b44439880900fe080410488531bae36ec99c84f290a708041048dd7265a36ea374c15b081e37b40d38dbb0352370c102815f01f2089c47d460b8c36114c223c49507e910460dc84e109be36841518df882b707442078ded02ca058c22380210bce17d41a28357034e09746dd860b1bca11fc1a986a11c021e7c6fc815b082a10843288de109c210446d082cf0a7e0a8c4d6415b9bca37b470086c3034e36ec0d48dc3040a36440178d5b02b61ba46b1805500fe03ec067934e8dd337b40d38dbb0352370c102815f02c2116c4ab82250dcf17441e4819c8c1715e42b386e6888f37942078ded1b2207442bc8357068a159c1ea83d70bca17cc6ee84a31ec210b423e886f13de230c23486a30d3e380412e87930f3e37e4223821b1bad111e1ea8ddd0c0617944ac81d50ca60a7450486e90ebe1b4c6fe440f8af2058c2b38165088e103c01083d50c1637942518d9107aa377423e815f1211182e6c8816502c6111c207802107aa377401883d71bc217cc2fb847f03a218441ab8345231e37a420c860b04ba36ec351860f08f20f84435911123e603e46b192351bfa375c3b286690402085c46f8dc28c17214c305866890a7375c1ea85670aea1dc4275460b843a375a207c44708fe07443088357068a159c0d385f504ba103c6f4860b08be1204350882fa87a20ba305c40f1bd20d141ab81a704ba17d40e886110af2159c30586e789461a8a305c1a71b760d140af835309c2368426f8df9059e0a8c480440f9b22069c6dd802f068a0d5c12e85f50352111c23f81d10c22103c100860b082a1a8c23c885323e250bc22e8de11ac6015c373880100fd214e20a81a71b7611542248ddd1bc2183c373886b07c1182e0d3834506ae09742fa86110ace1a8433386ff0f521ddc6eb440f8c16358c429840f1bc1214e223847f03a2184442984150cd5214e293860b1ac636440d38dbb005e111c23f86e710d6375c4298ddd1f5e49646f28df908c24922429c47f0ace15d493f845d0ee24abc27746e78352370c031863702c605848f98d8f24ca0ffc6d58dfd09ee05241798dd68c17069c6dd81a91b86057c10188fa88ff058c0b2928a888f07443088d9106ae0d14007800d088e377423f820110a6358c9258de908661b9ca15860b0bd21a8c12e80471dcd182e6b18ddd1bd210cca1586110cd619a4224860b1bc219d407880571b360244a1a542b8c2250ac25d866aa86b366c1ab834d1bea0a0c95581fb04d6370aa15c357069a18e431f863d1bea370c13f8de100aa50cc6cd8091254309ac95546e7888e492c23f820103a24a84a15460b8bf61a7c3a386d10f261bc46fc860b0dcd50ae30885670aea19a4700876909d54a86429942b01f5492e23f8201088e37746c881d106ae0d349508de523e211f492586390c7e50ac6fa8dc304fe366c1358c46a49718449258668a8570d5c1a6816502c218e431f827f01d14a8610092fd1bad214e23f8201088e214c6f48463249619ba353c5e90d4d214e01d85670aea149c276447f88fe37a42238ddd1b22214c6b192a11bca3b9c219802302c2011c6dd8faf10e6202403f814f00aa375c956cdab27b6370a950c4471bba11fc6f488531ac610cc01181d11b220d5c1a292a1008e09746dd860f255a200c8aa927307c237e423c86a50f3e3802956cde902c615bc2ba8161267a366c0a792f91bae36ac956916f05e6146a950c47f1bd2214c6b18ee782a23682429c47f088e159c2ba943e88ff111c6ee8d9106ae0d3423f86390c7e18f46fa8dc304fe37844298d6301f2118c6f291f108fa105c0438bb090a7018c0b28161083a482ca15447f888e377401181d11b220d5c1a2847f0076011c6b1825d1b763b9c6fa88531bca463e925848090a710bc9928faf1bc221cc923880910a636aa773c6110af2159c33a918f0d46117c251447f888e377401181d11b2211fc8c78415089a117c2318de11bca358c02b847d14ef01fc773880288ff)))) (q (q (ReplayFast.packedGroup 6 0x944298d90900f37f43199202900718e49608e008edf11544f746e9882a10742118a088903008c6f88803090237a421c84331bca51346ee44819006105437480711b360f5c01194351b860154303808b1be225b46fa84811b2202444644481882a0f5ca1a863d00f6057c0b292891bba10bc6f2849909021dbc066877b04b6088a401c6e900e2366c1eb8023286a370c02a8607011637c44018de9089a25b46fa920b288a364441d8853100d200e374807511a11ba61eb8023286a181c31e8df102c6059401a802114c64a246ee86e910062052468c14f1b5520566eb8de9102a3b9a401cdc3069a0d4c8d89247089a37f41848dab05ae26f2374c611082a10bc2198de51bd21264374869e8047181c6f88007006a01146ee8023083a10bc2198de11bca37a431e918e8047181c6f880231b16375a011c8d11bc2001c01a80230c0e022c6f88dc3100637d498e80ed1b35200e31e8007006a003400786110cea200a468c007006a00340078df10c0e184404580571bae362c4ab8dc31bea25644688d9a9b1718fc10b94489b1303b401a49578cea18e4401c5fb100619d4006800f068a159c359928b1b11200e34f80c90d41181e6f886071006105443a944a9007200c6f64909834e010c01048038c0e362c4018045011637744ab80ed1b36014498f48038c0e362c8f4890907ae50d40458d991be2200c8aa8d94a3d324241eb94351b16181c045815f02ca033412191e9034220cc9278d9980fe015402880ed1b3147a66f8816502be033412d8dba9b17181c4298df09213181c0458df102be05946f0805710a601fc4019155232a362c6ca80cd008a255c4844d9588f2126424f8de523d237726c5c08b1be2090c12d81a11b75214e0af8165004600ac0148ddd1b76127c12d80cc8c0f00d4429806f1b86181c99c8ded1b1600946c84d8b8c56022c9018de090a7181c4298de09b1315bc1a683530aea1b843cf87c690a700d40278007011637b42148629264618a4214808b1b124d5c6c58d948c0f00d403d807101f600d403b8853069a01c41ab827d000e022c6f8924b289a181c6e1544d887e27ba303cdf50c0e00d402794451076493c03f944b9bda10d46ee54458c6207741358d9aa66710fc6d04d8b80fe4cf46c54853806a01c403d8ded01f6364401a80711b3601dc6e1804f011637c4999920b10a637d2999c415086a36846ee5163a2c61e6a6d0c4952331214e1a6803500e20d5c03b827d249637c2373c6430d6d022e6f886e701164ccc1008da1262a00d403988529b4337b41048dba8117022c6b148538dce08046d58ded041236ec30e9315006a001c429814b1b411b9e6eb94450dce3802a22d4450402184498a8035000e07546eb82bd265e15d42b384eea893511c700531580864c52a22c08b288a50faa23c6112885511631f86110402375c70094438eee19a2a1fcdc31b76080c6b153158c3a096c0e9530f810650ea045c08b1bad4ac60758034a54309ac9878b248117022ca1d80671b55022e0458007007200d222bc16302ca115a531c16302ca17cc2fa802081174a84100943b00d2022c531861100d601a403292b101064c52a1dc0f300694ac62b7811f0aea14941a6835704fa366c6f08dc31bea37f413584ff189d022e6f6808b1b854a8607c820106ae15bc1a6861d0fde07540e982bb04b600d4032806904fa50ec95892a10cea1ae4a1e87c70ace15d437384eea54300d403280691b3637940358035009e36446f68de11b8637d40488421254150f632086b6a563159c2ba845d256213baa1dc2bb0fde50ea978c41525e12016053880f100950e607b8034a86b058c0b281a900ee0082373c15f02c21b9aa19c20300fd50ae03d80faa76301cc17781f6919309ac31888c8a69f16940bd533ba20e0ed299ccded0852378294ec07725394cce6e182071bd94c962d293b12206475a956c42326494a2e96091c6a4db18ec3b2866894c7005400b863914c525b63088015002e0d4c2ba863912d9492e3219276a3cf466424a8262a33f033c07d51778e4e146a6c5c16302be009c30393331b153ebe2e987a888af17942f38020888f186c01f8457088d3cce15d84f29bf319d49364d8d82c605941ea803f004125661ab834d12b13616077827c9ab7184433a86390d421ba6374866697231bc43704ac9842619a2531c61106a615d433a8f330bf61dc43b286e092b309fca19476f8c220d142b3866b0cde17a43b787750f521a7a054d1e7015120d618782ca905f20bc213841d1c4120be70c84331c691ba61a28567105d181e01480251b19104631c86b2881f1dd46c241df8c824b020e8c0490d51056e33a920c806b00d46eb408b840a36ea01ac08b081e37b40e8816302c2056c0a0813f05a60bbc1798dc31bfa181c4ac86e912ae1d340ef841100aa22bc6b191550069181e2ba85270ade146c1eb8dfd0e9a058c0b28a630042069c6dd8605040a077c02a805b1ac603bc6cd415b8116058c0b28dab02b6181c1ea8835004206a46e146078a4e181c40ac16302be159c2ba8815023920d66d5805f081e37b40e8808b02b6298c0b1816507aa467c0108dbb0c0a0814564814f029a358c6d0844509d237846fc874f10692b260af890694c710542188437141337746f289ef8c36111a0adc15b0115256621e84311ac600fc6ee46e9840a) (ReplayFast.packedGroup 6 0x4faa68d1f90cd2533e31d87caa99b0d4412e53138b224c4aa65c66923f218ec3e2549b8d56526aa64c2b106b9531e1478729060153160338144a98700e412e54c1850609f432294bf80d21fd2a5ec6390d6952ee20a8656a973440c9f254638752518aa5bc7291b2d52d61d3911aa967049c16e53578b224d5aa58c5a523ad52861479491223a1e3ca5054af870a0ed2a56c23904bd20c641886ec917b16bc1d588bca9570a4407f82c6a9530d4416754a786ca1e62a52c7390f95528e0ec828094fb0d8c53e47b38e2e1ecaa50c28f223a0e843c892aaa93f06f4130549d8d6246eaa31c6b10d5e518a0a3c7cd0e52051c3d453d18e0a07141665341a7a20d8c4209340a9371c4c3e5537383b64dcaa3dd121238d22f645e947b26b552663cf82cca6e73fbc9b99012a92f440c0bc53639c6a4d8c0bc5495835a519a8c1d3e523064d3a9dac55f2769524e3c8823906b952461ba81c90e0a0b22a47c64f045551860659460a91b1b8c90540e782c60a4488d40e581ce0392a45c1152815522603981fa821f043c08a8020a90f441c0ba54858dc61d429c7c58d271d520e1c4933b1b9548a61bb9228a9030e1c1c48b28a8ff19d412f547d86ea0d44158825c917b07fc45e806f14ed4a6e2ef929aa8f73b8c45e8073031551e60958154a8ef0d441a1835701b151d61a88343059103960728020a8e711b424a846aa8e333540948b42a8df0a4c370546d85920b2ca35c04703a530263448c08a8d30a4c37a91c2a58f1c9c963546785220082a32c7050efd518e1ba911b226e0a4c2fd53198b1a0f9c98c84eaa8c316540b8545fa62a0b3a99cc737267151760f280e70501514613f94510505516e2388473048151661d4878d0e6e1ccc06c5457808a11ba06cd13701b20d72a2ac389070a2d0aa29c0431fc5512e1c3944aa8a301bc3fa544fa74e0b7aa26c1bd044d512e1c28c30a8930a4c1ae54458bc6177c3a0537d86ea4df2a1ac073117950a699d91d6a84b00640a254038db617ea9f0d43d1b2d4f7e0328a76a77b11bc232806b22c907de03481f6a23f08d41ba8023223e09729c9c33b04d94e3e1f384a0a7030264120537d84be4d86156835ca6b716bc1d587caa6af04640b853558d6217ea99cc7330bf54cd626284eaa64f08e434052b18a964ac2895c38522554c8e3ff83b4a63f1abc340531d87460d7298dc12f0b4605e298cc57109414c4e1ba8119019605c2988c68727bd4c3e0e2822ca61708d487e52c18d5609b2958c3e709e14aae2fd872d03e20c02945c1c50bf51cb6391872d0bf54a260de822ca50708d412f48b7872a22da8e0c789238120ee3b5883aa4e70d94a12524b80ba4aaa917c421261520d63838834a4370e549de48158c022052403c60d100d05de2d18176a4170dd49c94fcd80c23f32901c05526690f163b683c49c6b169471a4e21872238828f4c037264d472e0319354a3631884a145117886649ca3cec36b0f3931fe1eb8c7ea1430d9488b508da1421d243a6908c94c71874531518f87ae50d27b2c04b1ec9442e1b993e0a1f3165ca014fd5843e4d6a791c45d26313c6e03b910a9de3012c90d4eed872e441488085a51c6a05e4389811f0a3d3b9e1d486b103ce450273ac57f096616e271ed19910ea097271cc11702e120d61478119106938d61cb87b49c63078c9174e218b424df270cc5a107161c5487c83b89bfb16a41d287c69beb40ec0a78f729be316742db4ded8e0e13ba6f4c37502be02fc88e856502e1378609390f69bbb472c0bc4dd386960cfc12f4dcb8b4604a40bc4dc38a5a16ea6d5c59f0f1216e48e0889b0d56441491280cf02f5367e2db91bf0f69366e1d093609b330e2c45b4d978b5e0eac3e34d9586a20d040de825e9b2309fc1418093271d362e1ba93810591356e34e87aa9a2f1c949414a7787563f52531c04304b6075a170c48d093615ea16fc2e106660b7a504c0551dd927be22e8ef0919701a410c88ca931b019c8d0496d9cea3c8c1038f1a92b304a40958b4492af14dc29a85311a2d24260b1816512112346284873e919319d4429c6430d6520ee3cf85cd0fbd205631387490cad201e15181b890070f9c23747638e9e195a240c6ff0f5111fe24a869e881f01b407440238046358c20780652561103e2078de908fe50ec034806b01f2103c20a8df10ade21d46f2804f082a022c6f8841f086e367c6cb8dcb1c72024424088c91c7915be2b78e351c6210ac70c456f8ade388420f8e1c8adf106420b8e4488ff103c045943b0ade15d40b0806b0106019c040851d262236aa207c47f081e01aca1d471f81861a7a207c47f287603e4207871f011637846f2842101022eca207c40f1bd91c7e987847f8046358a207c023081e118c6b1440f9be21844011847f0c7e19ac3338219081d11fe6f8861108fe18e42408d5b0cd6199c01a825b0ef6181e079822288ff37c4308802301160d5c1a6827f06a615d46b18de11bea370c303871f006a256401c8d9b14c611fc135866b0cce262c4c687628e3f37840318df502c201940338d9b288a36ac135883b26262c92374c02b14ed181e31786371ba5120600a80170c2219d431c85fb0cce1acc2b7834d06a615d438f87c726561b82011c0230c0e022c6f884811bc21ba440a88531bea200c40348539be2205401184811bc21ba4045931a902b)) (q (ReplayFast.packedGroup 6 0x4bac6cd5625a7260d729e8c31b27a1588e2c884ecac431b1482354b7875652dc9fc8144ac3f0bcc190539385ee4e4a896c385225958762d587c8a8074484a01857aac3706b400e801502820c2237ec6990dfa1e9aa3dc1610f1a44dca3d56198b564fba9c9c1050dbb1b7414d42dd871e0b726ccc6831b310b6e0ed939305b5585e2c784eaa8c30deca305615840e3fea71cc327203903162c8837b018a38e2b09c07322e156162d69254a6e30e84ac241cfa6e24f6491d8ef1039e5572b08d37127b21e9aa7fd4ff02f1583e3978140ab7f0e64adf560d86e612023cbc6890f2d582e1358ffaac130c8480e560786c20aa2b02c6892141580e16b8178ac030d943cd51fd8c8e47f2affd4b10e2e57f641395fb909e52caafcc38f072e3362afbc23106ce1fc23cbc6e50f2d52ce14594b2abeb047c78554fb82160aa29cdc39729f64e6aaf9d10926210a8642087f10542092a604cc091a6a1a2c60d4c098d0e30226adc37d1ab503260df80c8abe30df437887a8abdf0df41ae55ed862a0c02af5c26910a157a612e86752bcf187434f55e5813611daaf1c6930d324ce2adbc7272b6d57862c6857b091e13caaefc1af0d060982aeec64f00f6089aa3cc53128f1576e35b935a8193032412e55a7873e1f54ad355d98dbe132c14d55d7aae21e9aaeac10b0549555e1cb9556aba70a5c18055d183c60e848a0553f871654fa266c4cd0dc1508e1459422ab9f0e9c2f785f50d6654f27abcecd1eae052c7d055cd8f1e0a641ae55cb8bde17d435955c9a20a44048c155c78b4234f2401c54b100557161b094f6ab870da498855c1834e06a411255bf86260f2a240c58f090156f6adc8d48ab7706fc0648260ab731ab462855978256565aadbc53f24a95626ac4885cab6b2174880939a8fe70f3c3f955b3870a0e2c66c55b182520552ad7cd172b4b164cad255ad8456104414055ab8daa1cf2ad4c58f0f51569e18e83caab4b1a5c37e87a4a94b0e94a5243e38b261eac3d486910d2e0f8a188c39906220f2aad1c63d0bf5568637f87a4ab3f1f34a5b54eb874653aaacec1e31e1554a60f18d9b05020d44a9447f380c61fcc8e5559b8742078c188959b105223c471a93e50e261aac9f9559b86220e5c2d2934f02f2033c08f827584ea366aaccc3a50e521f543e350ff87321f5439490fe84eb0d44718409984ea0262acbc3910e36488c710559584ba561e30e9586ab270bd413e5591852a0d72ac7c25f0086563630b81d4ab171bcc3045589a20a4d3aac3c03d03a95616882910126c60d448c154218c2e0982896d4212259560e38186f326a956060d78260aaff217ca575183872e460aabec03b02394c6e1c7931aaaf7177c388557980963f2a9d3c01302390b7609785a305ba4e9c0bc55778c261c42abac39b079555ce38185faaae3098c12f804325011bbe1ed83d509d51bae3758d570e32354a375c7170e36353a2ecc6ef0bb21baaab7c36304954d563579354aadb04dc53b556b86f254043d655698596011c1645567829e4042881d1032961559601d8222aac716941cb8178aac30de4386858f0f594d3e1cb934eaabf0fc408d9166aabb1634254857109e5556e01f84a4aab317ac3345557876a441ca5855558ad2062aaa9c40308d9554611d80b51fa1091e1238796aa9f08bc143554d8256049c5bd554b821605c2aa4c6ab019e0a02aa3c53d098655161f39166aa8704dc9e355418c321a8208ac115039b0734166553fa1f61edaa94c7bb2a5154f60d581a904fd54ee0f793c700da0a02a9cc7fd0d9154de2d587caaa6b40547da82491de954ce9d382d8aa63082474a552f858e54240e954b9a97252c2a96c61d0d411ec60f382808e0b1aac3d846f5851e1c1437a92aaa40f1e44903552b8f760d74a94c2730601549e261853d2a4b16341f384eaaa47184433494e58bd21a8216ad10129ca1e241c7815d220a44049a782d5019e21441178282aa4304dc0988020aa3f545ca8ec07304f9546e2c694f285ab0e442d28e3505aa05e2a24c78f2891546602080430599545e141827d267f19143fa519d8b1a467204cc099267d545638087cd21f151ee2c987ab0d2251eaa45c59506ee522a9bdc71926f5544e26184f309de14f443a5511899615eaa87c363076d48a63869228a5830764960550d904e20740aa550b940a281c01055038e0e1644a815347aa124d1c16353638b4a0e5c882910126c545161d29144aa130b1c31082caaa0f01d40a2531d851e4c72a82c2c906ba06bc117824aa517046491482cd05264a2aa81c11929e55406164861d28d953fe413881d02a553f6a2d835ca9f723c44148dcaa9f318748a354f787160edaa7ac113059553ce29f910ca9e316b40c551e98e520c0a23dc47b23d153be2c684a0a9db194436754eb8b5a04ec0c554e78ae6159427654cf8c72533a6eec5a31bb93fd6a738fbf1fea3a7aa73d4e7040e08247d542b386a20acc12f547b8f16365c8f085af0c8251ea9bec78b06ea4df412f8567057a1eb23d9c38d0f6553a67538ffb04063f22a6bc375055a535aa73ce83040a3a2aa61c375038e530aa72c6ab27c9538e31f822ca9c3132439086f528dd537e8f0935b0ec21fa2a4bc3970b4a525c9f254dd88363afaa6dc28f05fd4f7e03393dea9b33a9c7a0814b1f01535e12a835ca9ab440471054d380ce) (q (ReplayFast.packedGroup 6 0xf5cad14dd18c7a08aa6e7c7492e6a137c7074dcd9b9e37246e693331ba15d0628487449cb339642148d76ae7f390c6c3ce2f083a361ab9ed73d1aee38dc20e8e22ae7b5cf46b584271c355cf620c84331add5cee285935cae735ce4210842d1c355ce6719841b1c3d5cde24b8262ae6b1d3470457338436376ab98cdf70d86379ab97c6c31bc6190c6fb572d8f221e3c0d383d50c4617eab95ce3b1c4a10746bd57298c06180471447db86e61f6ab93c01108ed5c9630f910cae4712cc3439162ae43180c20d9236ae3f18e43228226ae3b18ac32b571b8eb248c2b8cc58d260b4c14279426987120d8414583b104d22172ac9c3512b255ba61c585812dd15c5e35691c0ae2b0dac3449162a8c71e34a3157138b3e458a747c3a11d1d4f2e1bc858927955c46093950d23ad06ee30781baa70f0dd488d94930d6d472e03392ae9073472cb888ec68a27144c9c3480f901e20e286bd0d7218242b421590c6ae2342b421990c6a397472c769841d216d472e20c84271d79435e8e590b7082e435a8e5c3f7083e472ab87c0c1094950ce0149432a42718dc909570da0ee106483751cba1661064860513384ce472a1f2c3e522660782b85d07920da10cc75457098eba1d9480e4c03adce300ab83d0fb278959462ce965127895c1674b84191d315c0e2cf85b9237e38d2b80c1b11f69158e2b8856309d55bfe2d39390adfb161427596fb8ad21752b7cc0f309495bde2c684eaadeb01a40fd56f3818609825cbc68b172d5bc625e858724b61752b77c3730f4d5bb6093838f04a11f6e3ed87a8a21b161429d910ca57f509c34f8791257d5bae1459596ab1356241dc56a78b3a0d94b5356e986ca154c6f856e786ca4eb634493ad2a1d4fa63ec93e8adcb1c04b5755af8d961ff445055a18f9a56846cb86912b5d5b8e29a85baadc30ed4b238864ac1b1f64b0647c587521f12b6fc63d08155b762dd96db890e53dab6cd1bf0b755b5e2a5865908c91a063488680adab1a5c38487acada70d841da56b58fa2476a42cc7890462216490d452b8b3614ac2db55c7ad6a10d4214901ea98f0c3ca6346fd86fa1bf298fc59d2b8d20d611e931e900f0ddc41a44cd8066201a14cc29909995b461ab80230d060d14131426f840e09ba6d5c3971b553646a9e8d90a79b0d9c9e653dd87224f729cac375272903563a580d4a2c716048b156cf86ee043ca4a82ceab9b058cae656cd870a49cab65c72f0a354e862ce93a10b6d30d61c58387070a30d2b64d6851f9e593675b842d1d9d3c86790964d1fe55b1e1b58798961716742cf8b0a970316742cf859b17015b1626f82caad870e246e556c180e648b2b5fc2930df61b82b5ec3ad06b93c4e78985b8ad77192c2fd56b98a6a14cc68f56b7a2ea146a83dd07b086a402ab5ad025083a40ba83dd073083a41eab43d6851d6e5a1c76756b39d3e3a5c20d8e98ad6315c42b184eead5f0de43d65651aca223c29d0d3a111355ab62ce93c4ad570d2419f82c8ad531674b53c38b23a15a962dd96a3890e0ee2b50c2930c115a7e38384f2ad17069cb45569d8b2e1eb2b4dc54b08d95a6623483d507d217eab4bcff5056a37bc6b282071b895a561c591c0ad2716045685691a2be08aab47c00b0522044ca97535786ee4d5a7b3c4c71ecd05262638148accb0a4cb32568d886a42ba98ec16126395a16b4290b5083a430ab45c1ab04bd5a26b428eb72d0f106c7605685885210d4853568386ca53dab40c683004559fe3098617059159f638b871b19fd59ee1cc839b22bd0ace1ba82b2acf30de4a0a87ac9b3f16746cf56778b261282b3ac377292a0b2c16481a7021d59ce1c98250a003069c800567187ea00342fd566f817a00827b3c2911ecd59b630e93588d4f177c353566b857a13cab30d1992cc159a638782c8accf16042bf8adcaccb1bec3044d198a6a14b42998d18acc73d94b30c4ed058a13aa26dc6fb28d9134626d84d0a9eb1beca7a5361867e1f2a800c1a904453ff61c98c369f9f42ec86984291d913ec61d287332ba53eb61b1836515013c4e411817884a3167c12881789d1f4ce43e542b5856a4d82746c78d051e3c4a742ce8f1d0a08141048e8c9d0b3a141038fac9d1f3f3c7fe82031d5d3a1e8008e87040a08247474e879d0e081c7d850019fc23b3c1019000acbf14d42998bb8acbb0d441a182ceacb73fbc74a8207202559662c0857f16d9595e1b1836512f159562c0857f19dd594e1bb815f28cf44dca33835caca3216c2dc564fa22a0ee2b26c26b20993bee77d82491f79592e2dc882302f5592699d817a9e7b3dd474e814b1e79591e42d85ba9beb37d474d56458a6a1d4ab21d0111d2a054479b56418a5a14d467f542580225092b1fc1bd2955460e8809105046a0e848c142698726057413455738de655caa76c4b129d951ee1d5947aab43163cad0563d87160e245c34845825214c41c98844ac770e4c6e5562582c258940c55639aa7223ba93ed0f924fa4f3a91dcf6527b248ec252563783623f22b1ac58f23aa1ea2b19c5312c0704a4422d50d1b9509a6882884d10a205d413482d884db1ab42d2815d05160e443c495f7046223ac412826c8f73130c776426d908a1ee4b01826ca9f71b8ca7d5631851657dab17c35d05c609f2b16c719194551c6aa69470ac5718448a356298c421c42b13c31503c6) (ReplayFast.packedGroup 6 0x10441ea878f0c460d6c906972d0c7e103473386c31cdd10362e8874286b7359402b8d6b0822114cabc840d0f1a37cc6e293151ac2364c23c80251afe37bc41b835b00fe200488891330d7135fe6e2878b0f1a376c7018f170eee16cc3ef4d7d9eca030c8cc4d7b8bfe4ae26b9c5ff09dd35ae20884531ad63d943418359068e098c0768d7686b701ec1ac835b069e5a5c6ed4d6b8d8237da6aed2572e8910462088d6a89431e3435944118f221e346b984111bde35742508d610d8a37ca6bbc79106b20d3c3c686b30d72191413e4d739bee35742508d730d8235843618e649ae7185c3c8878b0d3e1b046f94d6f8a96151c5e64d6b9aba379a6b0c7910f16579a6afc78b0f1a1f7a3a1c7790e8535767018ddb11a31e2c3c683c90ba61f922ffc047265917763568d1481eb0d641a380f4881b105420685dd0bfe23448cc973d1abe35846ae8d869ac33584211841d1c3d35866b984171ad5357e2ee841511a2466420685ff2e7a35bc70d842f1c66390c6aec5cd0f161e346ae44a188a615dc2b284a3262a12826aec7750fbd23462ee840d11a25cf42ff8453082a19bc3ba973e91a335742ff8453008e185c0e985dd081a10541ac834709c223446af8d6f1c6610e471b4d5d8bfe10542298d5d0cdd357e6af8d73083e35da6afc423084e391a6aec5ff0bba103422985650ae62054abc93032e7920561a3856506aa15cc38384ef0ef60b2a2ffc5ff0bba1034b958d7b1c76109c2118e590ec6392a2ffc40d0bba205420a845306b20d1c2ff973d1eca4664468c0c323cd20569008d73085238ca2ffc40d0bba48042ff8429083635ac3b18d728bff10342ee92011ade38cc21a87631c3503d607a82628bbb10346f185dd081a03e44689739002e1e443c781a70bfe185c40a85fa91a303e42ee840d2e5a2056032806900ce378c40a8dad107715b41a7835904fa1e3435c818b06aa15cc6f78d9d1b8a37dc31d83090a4a4a8240ac4211bcd1d8e22992371ec917fe71284171c95177620a8814892f125c2ee8e37082e391a2eec42b083238ca24bce1b1c3e107c711440d882a10346ae847f88a638fa206d2030bba105421d843d0bfe11fc2068207092e495c6e44497834e188c4688dc488ff114c3a3847f1eca125c3a48dcf0ec6393c91b8e5c892f15b41eb81a70aca1e442bb835b0c4647f42298f651cbe48dc728447f8e8e1e3c3c68e2308fe125c715447f8e8e1d2470287631c5110361eb83f708a61e442bb835b0ada15940d38ddf0c4655e4b9688d123fa0a74321883b08fe393472d8e6d09be39ac36986ed117e4444920840d1b6911fe31186bf08fd20ee6e686bf1ba917fe2ee83f70f1a17fc6af8e1f1c465ca4713883b1c5d357e22995791cd20af426f8e089abb17746b5972d0c8635fc20a8da91af61b0c6b984531eca188c1ac834726665cda2eec3d70f220d642bb878f06b615b41a7856506aa069c90184350bba23448fe85fb0c8635f403a807100d6357c18482871aba35846c18d7f05ae09ac6164d7da40610d420a8d65102b114c90445dda40610c421a84150c4218742ef8603079a0d3c1aa82d1242a013c03a807700d6357c6b08d771afa36046ae862b2e8a35fc339826b0346360c40a82ff1b41068e0d186d305ae177441e81e0a40736a46f74e3f80d648226d4c1a70c2e568a6d0c78f0f1a191cba048d18f221e3c1eb96ba91771384b62447f8f221e2c6f9847f1bcd20de3618df688a7114c1078dda88a7114c6e248158f1e1e343b384968c1722bc8aa860a88a75ccc2298d648ec71e3c3c5974a892f191c284873a88a75d2440a9111115a114c1008ddb092e10a46ef88d12e4237ec3a3874911765d0c6ff4497ae92114c2148815222222b46ed82012e5a125c45d8dfa892f1e3c3c582bd2c52480c274876d1b52398a229c815222222b441b91552e92376c1008453092e36843b14da982a236a26d0d2d12e59125e24b87638ec6377c6f591171bf51d8e3c7878b057a58a43b68e2f0c17180c93a4497895a125c9798e68892f4bcc315860b092e10fc6f1460ba666368471f8e37082a1d8a24bc62306b20d1c2b28573092e13bc131974688a75d2495e804b2e5a4b44229860aa5a35cbc6f352bd9bb6480c40a883722aa5d24b948ddf24eb10d493a4815ae92205420a843b087a10d42148deb257a070c6ef8de70c17182c6f18df32e8a1afc6fb52bd9bbe379c778923780960d641a393489cd317fc3008e691c9e4ccc71f52038f1e1e2c15e87732c5123460159236902b08046ed9749240618ac02a92cf05a61e3c3c68ddf0056180c91b8dfb257a195c40a87470e9e37fc6f5873d11a222ec6f152bd80564af291bc6030f1e1e2c15e96290e8e4b448a5971ca4075d246ed82010f2215dc3c7835b0ada15943c581a707aa188c901923723fa37fc40a8dfb057a58a43b68e02a46f480cb968de311764bcc6fd48bb8f161e343008815117648dc6ff8deb0e8e19047018df70fbe1b0c2e68de6a5e713a426f8da302a237aa901d72d00aa22b48f992031bee190c9798de2a407480c6ce88b3249e015403f802501da364aba5c2bd2c515d266ed821d1bdd5d1e15d8ef08e870f243a157458f220d641a7878d0c864d2c13e86bca6934d243058262ae871e3c3c6873b0e7a13dc16992c8ae6b174c72352c9a592484aad1c7910f1e))))) (q (q (q (ReplayFast.packedGroup 6 0xe244dd4fdf832a243a78bc7d5073e396e1b68e5a9387475c6e589c29e270e7c394831306060d0477bc7d52b7d3b46af9885e9cb30dec72c4eb788523ad2506c7cd1ab5280e1c48a0d140639be296812904a139b60948a168aa7154c735c5350b6d154e1b285529cd30e242a94e4b8232392a733c3ab27f139969c1889c9cc7226c2dd4a0d8b0215fc5064e618b3e24f272fc58d09e5397629a96ec9cb70c641e54e59817e44d272ac159103a21841da4e53ad8604a4a864e51a70a239419993229c9f03042514e4d81824d5a3cec96f222a1e72725c3d507b61644b4f4e478b2a03040b84e4186c2520a712c38b1c4938fe1ea83db2c4538ee2cb80f71c6f0dfc0b84e3387524502717c30b260d38b61b294829c5702fc9ab4e1d86da3872714c28f074a47a2713c3d507b61c342c784f29c4b0d84ada94f685bb0a2c38c82dc9c47163c2764e1f8f16057c2cb91209c3b0a3c18582ca9c370d94a574e0b851e0c2c703c39905fd381618d81bd059937de32996449be75b6c6f84ddf872a4e826eac2150fe9373e08f87130a4136d61d294c69b3b46fc2da4d93843e07526c3c5890b521f3c2ea4d6b82be162c6b54d77832e243a6b6c0c3094534362d3851a917722ec8164a378b4e14722f2d0311f72092477b45c7873647fa007ca370b8e10541eb83d51aee003c6c3841f1ada34342f2970c9b0f35b40078d77146e171c20a83d707aa343483685e58bda17946c3400f946e171c20a8017001e10642158d6d1b6a023a6c3c2210eee19b26bbcd6d07ae0f5486b4d0d87ae0f5468690a9086e4292686c425083e42c251bc3d51aee35b468685c7146e08848388417210536063ab91e09aef0f5c1ea90a71a1a171c6b690bb085a373a6b6c0f90b8d35a61d295289a1b171c20a8017001e023a51bca37215e106c8694a378842105c85a482fac8e238a2e3c82f0b8d28be811841d2059281e3b28d968b8f281c2e383d707aa41e420e9070940f0f541eb85c7084e5c2c417c3d507ae171c37784150bca17b4333877710711bbeb428427087a10cc85445f38b5615ea2e5c419084a3ae20ddc0370375171e20a85ed07ae0f542e385cb2d1228bc76745cb8b8e34341ea83d7082a17b420c8431145e3b0a2e3cd0d0b8e17cc2f283d7105e172c20c85290dde35a4503869f146e1a1c76245cb8dde10542e585c7098135a61ea83db2c2d20be2f285ed082a35b41ea83d72d123b3c33385f307b61bbc275855f0b1e1a7c7688d69105d35b668685f30bca0f5c1ea83db083235b437784eb0b1e1a7c4178ec49adb17942f6841507ae343420c84311d86199c1ea83db09d6157c6b4d7090a3534361ea8e96945f4cac41c482f94061a1c51745c98b5636022e3c3d507ae5cf42e38d0d105e10642138d690b9135862188ec2905f171c68683d507ae5cf44178d6d0b9120be2e38d0d07aa0f5cb9e882f0b91171e1ea83d72e7a171c2e585c987b20f6c2e445cb87ae0f542e58eb71d82105c76445cb87ae0f542e58423085e429a2e5c3d707aa42bc20e90ba8b8f0f5c1ea882f1ae915be2cf838f1e25125e2e583d707b20f6c24b8d9d0ba216fc2e384171c82390c2bd44978b960f5c1ea84971ac215bc25685d31b26106472044978b960f5c1ea8497095a174c6c384191c8535861eb83d907aa0f6c6bb90d70b9317242e1857a8b970f5c1ec83d507b635842568dd521ae172c2e284970ade15ea6eac3d50ba216fc2e38e2f1c5a44826dacd0d07ae0f548528431217a088483b4d0d9a1a0f5c1ea8db49b9f430c11090789b9b10d4a6e4dc98b1a128a6dacdb31d66107c75a4db38856106475f4d0d886634326d4c375037a52a48944da186de569a6cec5cf0ba216fc2e38e531caa44826c9ce450ba639826c3d7351cc5360e2c684bb094536061eb83db22ed35fe25d84a48ddf16343774d619afe174c2e48d609aff0f548598e1f1c3a35de2e285cb224128b629a852d145935ce2598a009ad71e342d491209ac30f547168e2f0b864482686c3d707aa10e421390a4979b15c4a7740398072515a45dd04f09fe3dd2439c0f920750ba617492d4906f19d433c8282902b177c43947db80a210ec03f47638122492a3a1d185074250da2b2d5c72d6511fe1b586890b021e6a23dc7570c321e7c9184453a5f613b2223c4b31a19104620b8fdf08f50d1e1a38bcd0caa346a1a3c6530ca22eda07ac5890fb5019603280f51c0e0d1c22984112af2188c2b285730e850d6e395851a81eb11fc22984112af20d6c15e93431b4e1d8c22984111eca111c07a476382a2359a23fc45306b60d1c2089579057a38221adc45308220d1c6ed86230bfe15942b984ee868f114c2089579068e0d5445d840d00ca39543b1841080cb1044229804b06b611fc40a845b011e01946bb8836902b376c1ad84110c46114c2b28573102923062228fd89077378c6ff84f91bd5200603186d324ca2304376447f86b6104422986230aca15cc23f845b100220563f78d7290030d6c208847f08ba382a23fc35b08fe1044b9684532af2012c40088152396023c0328069107636ca40ac34706aa0b2c383866f1c15200620884532af2188c2ff8def102a19ba23fc411088a11fa1adc35b1002480c6f1480186b6378c208972d0c8620da1adc41108a655e431185650ae60d6c6ed8743857a35ca1adcddb0f22) (ReplayFast.packedGroup 6 0x5572890c37d2be21bf48ab86930bf5287632091570cea2872887c07123153f7e33a86430bf53f2e1b2896e9d5f169c974473b8e823a3439d40978cee025c23b400f801e443a747c00f2b4139c60078e8e9cdb003cb384e61801e59d2727c00f2d9d392e00796789c87003ca4a4e3f801e519a713c00f2ca5387e0079634821f003c0874e0f801e55ca6ffc00f2bc537ee007952087c7003c1f146f5801e1bd26f5c00f26a9378e00795829b9f003c94540e5801e03926e0c00f28c5036600780d89b73003ca3b4dad801e52826d1c00f2671364e00794589b23003c6c84d17801e345a484c00f1211056e007815a9aef003c955472d801e1cb26b9c00f283535ae00794149ab3003c8b54d1f801e4eea622c00f27452ee60079218945b003c9064a2b801e475250ec00f238d17ee00785fa8043003c0104a17a31217a423b4a11a326001c94f4a0980d64b8a4fec30f234d27ee01e8d9293f316042ce8e6c93db03fc96549a786ca44aca5348d18ffe52ba176c75705da13b241dc7692aed1e160328dc11c1e0a8c6d346578c221a82266c01d027d128631f8219297d00a60148dda881b0154a19402980522344701426f80ca36f2014c9a71bde12844d380291c050686afb885e80535cc46f78de7005210dc13740299bde01946de8dc5040a379c3c780292e8a378c0d092c909ee4b34206883a834337bc6f3802903421e3c3c682d311ce37fc3a6826f881a37aa0d0c0291bde01946de86051b8a0814315878d1772347c32b8227115a44448f981a125be378a0d0c78f00c60ffc93784f70e364b346ff40299bde01946de86051b8a081431586ab0e8e1db43b086571bf637fc45788ad232a444426692411b4636b407f80290076472c033831b062a4ad409f40299166493c4569111115e46546f780651b7a18146e282051ab21e143c58d65044e00a45048bbb0fb606840dc823106d609ba250c9ed0c8a1e4425049ed934e5cc46f749dda2de0c3435449d1842a44e206ac0f304b900de01b80d4934f269c70149b79a861ab462745dd8bba31124d3c78b0f1a1ddc1e487e093430884337499d898614ec275404582e213b427780450c3e123c1fa497d873e54da49ec35106860b1a498c04b1eca46d47e5424d83620932493c00f016659ba487c00f0172478a411cea91d5e108475545f7801e18740ad45ed801e242401a44af8016490a223c4b5088d125e0078fb126a90f6e071819c87af0d84b6e43d58fce228a007c90f001d005e07183a722d1003e7ef89dd002e0f5c6b58a1d07b616443c6815f224216ac516800f242a35ccb52400f802e0f5c6b58a1d07b63f7c007893113a20f544fd43d79fbe35dc0ce43d58f1a057c6b58591224228742d5853507aa27e42dd88232d85003e00b878d1fbe003c24b8a1d033a0f6c0af8e4e802f3f7c4ee801707ae14ec50e8fdf0a4e14f40ce83d50b76229c3ff8a2b071612bcb7483b506c20d8c2f68926895f149c1ea85bb114e1ffc2fb896e87ab12b41ea84ae8bef0d941b08363134e17b69ab8119017e389c4be43d79fbe003c6bb8a1d033a398471f8119127a0f5c4f689b713fa0d8490a8a110afe25bc243923087af24f47ef8d77033a2874730801724120e5c71f81191aee287400783d70952217444d85ed2da626722f6d215246215fcae289a08953441488090f71b9e4f1200bc0171279007e2c0836523bd005e50b85a324ea005c50e85490a8e125c4fd939b13f9005e2d1801f002e05047ef85b3033a16c40af85911c3e44842f68e4b095117b67ef85ed07ae17dc3f1873b1c8636e427f8e70a4eb3f7c6bb8a1d033a16c471f8e1f023212a2925c3a726e948de2d487c2a46335cc2dc521589760f52904cfdf13b9480e1cb8dcb0a5a50328c2c3992309480618591a6a3ff167490d4395872a5c5a4ddc39f137547f6792960b20c947a61cd9140a3cf02fc12e51cd824e15ba6cecd9d26ed46fe3e891cca30b0c2c9905177872e372a899c5812d8d44561e49012a1770f241164a0194023ed242cc39510b142be124903ea14f03b41414e6d8ff21e6a717c42108763aca500cfef040a404a4fac0e329d512be50084af13e924de1b68e2e87b33af47368ec687ab0f641ea8936a09f0e24a874e6d88363b5a727c591224216ac2a64a27817e05c2501c6ab1385278e07b825c93ab1f446ad49c3ab5e16ea4dfc379279126ee1b987d1079524de2ca8e4e87b70f6c487c18d121d17261b2931087b7005c00f85c9027e0f6c7ef89bb0f9a24dc4dd499b86c252ba49bc5b3129206722e4c9bf1fbe0e9439485c927f21f1c2cc893d126e12a24a4c37f090124de4d3801f002e05042d9893713c614b40948f911f4606743b990f8926f0e241b083b310ba441473690f691f30c549fb44a993362524493836911f25c8c25489368b9326fc7ef87cd0b9224f44cdca27121e270c1b283691335270e73084a92e46280c4ea44a987b20f5406085950952128c34184ad22c526fe7ef801f002e26fc3e689c3003e005c1878e290282172629f85c8938704fc1ed89ba937f270c1878017003e04fc1ed89be93873f7c00f801713860e9409f83db114626ea1edc3d707b616ac3938524a0631604b7649c3803e005c9fc81411c5226fe7ef85b3137654540ce49bb9cc224f44df9107137526fe4ee89bf1c36289a4ddd1d71386)) (q (ReplayFast.packedGroup 6 0xd4066856700461a0c3d687ab0af217bc4af932b09760f9cb3b495f835606b41b8837306ba159c01186830f5a4fa483d800d0036005401a80cd0f56442c2bc81a7079203cca1c90bb222a59dc4b0895f09be29821b8c37112e138463db86c10b7123ee0d481a725690dc647d8371035600540d6943b06b90dc61e388fb06e203cc7084e138d122722708ceff034e09247e44e0d9dfa09247e248fb91f638341e1901c9c1b23ec0d581ad1c020d7247dc1ab035a0f1c1ae83c9034e06a4a1f815f200223ea1b8c02306e244da48dc0e304f923de0d38fc886e30dc41b688f707860f1c48d8e0d036223f2706c1a71f6938260d481a71c0f3ed474a82031fdd246e0d381a90322066c4d594e9034e06a45008201001a00540478463123626b4530c5352021246e49285f50bce005400e8a61132e04fc35081271f1523de7038e0906e20d7c48d808d0322066c48388f7122a12d4b894e078352069c7038e0986e223ea703c3c30445371e0d581ad06de5a2cb40835c946728cc4d586e5146936fe34f968a94c306a400a801d035a0e6453081a9035a381a6d8c7d31ccd1ee61c895fd29611e160cb819b03260074006811d1202241447b854906c21ee43c28da7a906244a3dcc3610a921f4c2e2896f2906247442e87b912251e162c285f50bde179c2fc85a70986175427684bd097e39b217fc4b90ba908a637f94f2831346cc48082ff031208a448287851c2e44da3c2c015003a0e7409f88f7024e3db2114c189003a0bfc0d58015035a385c1ae8229123a0eac1d4813f11ee23fc0938db104d108a61b0955711ee0d8414581a9074e0eac0c288ff123a08a4240891a84531e241c28e1b1c263ffc79395eb10b9062600e800d2366047417f81ab035a1e141ae822903122472114c39f1b7d0626b75891307060a2c2f785e7001a130c29f818929e613c488692b90abe24541fa859d1b4e110c50482289b4f146c28e8713023e48820c4c53f09860e0c2f78015003a1b8c37f87570ed2246c1148189141213b42af8da70a3e24141ce813e8313005400e85210a36062409f42298352069c742822911f5369e1b4857d0f32359e47287ff2da51e162b9878d0ada369c3c280290eae1dac48e8e0929ce5bac0a889131ace111428d4dbf875636be3e9819c9b4b16acadb42ff801a005400e816102be46cc08e82ff027e48946d28925024e36ba6d2c01d002a058417f813f0352069c6e38dbf1b5e369416b82a31c2238343ab8e14a44b0bfc0af890285ff0d340b081a9002a00740d682fea36706b40d38707059141ee0af878b06fe44da7a1c689135d3ace42e854f25e9121e24383b89baf25dc4b386e512f136563ae86689763167c2d28d4885ff0bfc530d60f060128b66d191b293871ce42d586091bd646ea3eec63d25850d560f191a68563058c0b280211b125072037cdd700de030c1aa839b046a270c87e81c900de039c0218d911b821aac3ee911d03220ac42598cc316ca52e469442b1846a0d54037839b06da44dc07382b101e603b407b8d1f04fa01cc7c28f4302963aaa4e1c06f073608d41b694490562096c166861901da208e141815b04f91f7603782b107360db41e587dd1046096ca4c4823aac21f76037839b06aa446c144911d06da44dc07382350796298487e8d950392010c6c886ab1b82208c51687dd0eba1dd40c880ed1a3e09f44e180730a423524a38949716f6565c5a14823846a298487e81c900de0d541cd80e7008636446e0836d226e0f2c411819b0fbe03cc07b8d1f13865a6a411c23514c243f403783550736446c6ca8d7d00de03b41cd823506aa447488d806f14c236540cd827d2a2e01a403b819501ee2b3c83d882294c301bc06182b100de096c166861907361a7c076883680df0d5488e839b223608d41b6912904ba071c0378e4301ba545a037c36d046a0e6ca24806f01c217da037d22500de47a2516d28523f247a2158c23506aa0db41cd82b128fa5b441ae49c380e201dc13e42b1873608d44e190fd06da0d541588dd706b9270e02083550736039c11a8d9106da1a0c33a80232892270c30d80ed2555270e07b83550d06008c88e825b07360db40b38235079628b42ef861101da09f44e18bb1297e4a9c235911514c236ce37796c91b662ede2e58eb2976328b43088bb0938708d41cd836d145a1a6c076827d0c22177c1aa86830046447402080e71b220f2c12d86ab13862ec607992889387174429394bf254e11a488a856517622edc25989c2a22b4454a988fb4945b0e6c1aa8683004608d41b694490082039c6c88675145a03b42e352bd850654f4072435586da0d5403282c907360f2c3c5878d03361c1c3ef52b5844a28044a752ab945a09f2950d6ed14e54a2e99d8178a2bb16141f3915d0a8e15c427652758c8612fc8c44681847a1a02921c52d0b6d490650e87c6a463132c099851ea4331cd439885fa890f121c2db521586ca4eba906c37f0b2e045ca0545f7846a17da904c23522d217de13e91350bee0972902c6832ac1074627781d109d5478e2d587c2a3ab0e244d4d50d02f125ce1bc87a884b346dc902846483ef0bbc0fb425584aa09641ae495d92ba25cc0d889a8812749b43b29444801f024c020800e900b0244402933ca38f1c34a899560a32b17a4187828f0bd6177c6bb516b9eca59b4252512b9eca) (q (ReplayFast.packedGroup 6 0x69c3e694b71b2e29dc3b280ef044d23fe1b195cf186a0ed442e910111fe47fc48e48fb803a0a9c006831b031a04740b0878502fa17d42f381a70702216435087e520d23d047e4905f05463d0a46ec7671b2d23561f3856323b921663c683ab226d05ae0b5835c854f0a9c3f8d0012b8217bc2f388dc8ea7165c71b4371876a23543a942a7ab82199480e87690eba400400a801d01f20a9c1b8813f032606348078915096a27c21b8d5c1203a1d743328769200203e40d481ad034e0c04b558785201e27c425a8a18854f06a4006801500360c1426689bd054e398448142a78f0a271425a900e84db167c0c4c36b2e4505f61b8839902fa0a9c19f831904da06540c442a784da05f41b8839b07320e7c1ce85ef002a00742fc873d054e252c4ca813f0352133418b88fb12c50a9e2fc8371073e0e642f7873d04da05f41cd839d002a00741538317027e06a43f888590e2e250c4c888fb83b6049c7b5485983523fe47bf81db024e248a3f8c91f12c21c5c0938f7e854f17e41b8839f073217bc39e826d073a06a415384cda0363db416b8fee854f0054266426d82fa0dc41cc833f035a069c1368955062e0b1c08c890284db0cfc0d481ad034e09b418c82c914021da480e426d867e06b40d382a704da0ef416442a7834e3f241df8fb484db0e644e385f9073e17bc39e8201139a0e740d48015003a069c1368205078253a480e906b20b21c54924813f13821144231852084db06a47fd83bf1fdd05f61b883990bce17e40d3817d0fe21e4c42c826d0e220a9c4b4899712aa06c47e242a790b20dc41cd839f11f626cc153897e91f7179c2fc87f10f2609b43888371073e0e642f7873d10b205f41cd839d034e23ec4b28983132225440d887171fd923ee2f385f90f261c4447d891f129e25844a9815d0b4a0dac6de48fb8352076c7fb426d90b20dc41cd839f124209b44bf896511f6253a136c92110b20dc41cd839f04da26cc153c9951202258a136c7f106d624843c2885902fa0dc41cd826d130625444c7828b03620a9c899426d924209b447dc1db02fa0dc40d48ffb077e23ec7fb426d924221641b8839d123e09b44a948fb924221643f8817d06e20e6c1cf839d070617d42f781a9034e1da435a8a0111f6247a490c85902fa0dc41cc81a9034e25a44cb895503623f247e283bf0ed2280242cc7f10f260dc41cd8399073e17d42f785e710b225a44e689850d6a384c350940091bb023433348b986d61a2425a916290b328ec0ae87f10f2605f41b8839b07320e7c1ce83830bea17bc45c8785063a1ad4ae0864f0cca237447d8965131e261c2c0885891bb28e44d988dd12fd23ee2fa85e70f261a840ae85a511f624847a1940092430a2c49048fb91f61ab4832876920c124863c395f711d6486a45cc5ef0bce17e439e871120ce06a47fb8015003a0b5c09f8f7c84db0dc41c1826c90b312d434488b88fe30dc41ce87f10736248c490817d124a0e644948901123e007400a813f073a0e64494839f03520ef47f785ef2b823db480c82d720361d64ad547f18fe22162480c1a9034e076c0d88faa90b30dc41cf839910b227323f8c3710fe20e641cd898510b30e7400a801d027e049c1de8f6c8fe30dc41cc87f110b2371400e8399002a0e7409f85f9073e17bc39e8383120226b438b8127077a3e3a480c78902ba0a2cafb95ff12ed21663f8878902ba0dc41cc838310b258344bc9631135d2166b0689c88fe306a41b885a511d60e0c412817b019e0e0c3db83c11bdd05f61b8839b07320e7c1ce838310b205f44bc8a3f135e25144e4826d132505f60be837107360e641cf83830f0e28ec0ae859f120226cc4bf89cd132a0da4118828b0fe220948eb4901947624041b88dd707320e6c4c2839d002a007409f8127077a3e426ebc17d1476167c6eb921a9bdf1aac8fe4ddb8a665bb26ebca3b06e20e648818dc5832a240a51dc371073a24e2480c3c106e123761b58787139a2654145847f046223720bec17d0f0a0dc41cd8399073e0e741c18975147224fc4e2898f04da26aa42cd60d02f909b6145815d0f1257dc41294b082fb1b8c1b88399073e0e741c1885901ea05f44bf896712ee24844b489750e2e4ddcafd88ec82fb1b8c42c8371067e05f41e087a682fb21642fc8371073e0e642f7873d07360e74341817d135a28f44a189c704da26420bec6e3067e56a41ce839f07320e6c37180f512020e0c2fa85ef03520efc90e8a3b136627344a5899506ce0a2c0ae859f0462406c7f790171bb20cf413582d7105205f251dc7890b3a28ec4cb8929130a486c1b3815d04620a844754a3b8e2e406a480ca39127e27144c78dc5135521661b8839b07320e7c1ce8dd714762164341839f07320e741b58e151cda376c37289b30b4a4de447591090f36160448081991465376e6f789ac869f16341a7834d098626742d382e090b317e41cf83990bde1cf41cd839d1d0a0dac70a8e6d0d12057482e8ddb135a28f44c8828b0b4a2162742ca3f135e25144e4826d132539b64e386e5132d385e267849c9c2b250c37289249bdf1b9450f4ddb8dca26cc38b8996947728fc51d89af128a27244c98dc586ce05742d28dbd84624f721b8c3711c060f246ed837094c317bc2f3866892bf06a40d38def1b7a08146e2437186e241ec006801b002a06ac0d6837306ba) (ReplayFast.packedGroup 6 0x17bc1908e0d07421af449990648197256c0688e85121617d42f3837b019636fa742c95b01a206ac0d3825d06f6242a736c72726b539ae8ed83249cc306ac0d392a502f938de8eb910721e938a61bc8326805f02440174e19870a5b9a70ac5832429384e2fa85ef0d6d38363c683a5226d37be0af837b226d375e1ba8e8c9b9b130c29d851e9b8f0e9c4a14dc583824a0a6dece0f1b5936e61b295569b5b16446ac94f29b4f4a9cb5b4d7b8b261eb26bbc1c71c8530d6115803d04490be6801879f2009016617c82f506b9001602c809100092f1e14a93ea976700fc22d9138947f18e45f447978dca4dbc3cb4a3d86fe5a72249c3f509261224267857a94770af49404a398016001c0a24a35807a44e2171c2ef05c60422519c5cd08be49aa518c7ef043635ea511c36b2c9e1e6a50fc3892a1e3accb734a1982c6347cb684a138b3a54fa507c85d2da528161d0823504fa07bc3c5837d140a347c0b19590940b0df43c583a1046a5b448d6920893f716ac39387cd07521f1a4f8cf4502963ab24f6d0af1df1279606594610d3a44bc9a182608deb0c3c37a425580ca09524f0c58f238d27660b094b48b97109c2e549cf885a37324e6c3492b250d3e2c2834e8453163c11449c98a763aba4e3c5ad246127161cc9200933b16144ce49c1808227b24dec30f1c5126e62c996d49367184cb8d435986960d6204bc491012d26be30b89fa935b1a5499342a186ce0a824ccc3a12c5d0b6e1c682da932f0e846bb46f587421bd24cac38726811e5e1b3879693270d84896499186c2508a4c7c06529ad262e1878dac93130a4ca7a42b580ca0ad24c3c38f2965261618990fe86b30d646dc4983896a2eca4bfc5ab23761a0490c49798b5648643e349778b5625d61b9839f12d71f4492091be92d31f342404967a6e221724b2c39f0faa4fe24b1c7e923b5258694e830492ab16045e34953898e13b24a8c1a92c35252e1be869d271525160d581ad0f1a0e7c1ae49438f1657ba49fc3a906b91c7e1bd91e6854f0a9c4b740a98bea179c0d581a704ba1c7cb45402f805e02a48f74933835237bc4c548f7835223dc7fd820520b124ae2f785e7288524a66e3817c923b1aec9f349198516581a489c1a91ff63e0483591fd05ae2612482c1a9034e03cca74490387ce4ef247fc2bf064123f68ee800d003a45741f3811d0e1a158a47ac9051232247470c8912918f4f2c3c247ed8d5a525a3dbc6532c724f923cec5811cdd14ae2c384bd0ba90e0e15c910c86ab0c341aa41fd875e07f2153c85d220a4404490428da2a214aa0cfc7790eea5702086c7690eda5702068c1a9034e0a9c08686e3121606340cb80d106360c543b88773044e023437f8a19033e240c47e83b510be442449c88ff1391067e00e8015027e05f44dc892b139e049c2998f7481a3242c0cb8a190f3a05f4485818d021a179c2fc8711054e0dfc190907b07060e944ec88fd0dc60ed4432885b01a2250c4a589450b3a042c4948e47126503460be890b0f3a04342f385f90e220a9c190907b07060e941d089d911fa0ed442e9101220a217c16981a9033e069c0ae859f21ee05ec02c893f12ee23d44d68a3d1322520c0908789278a1edcafb80d10c5a09ac146871d1f56231c0da87ec927f05f4485879d021a179c2fc8711054e0dfc190907b07060e941d089d911fa0ed442e859f10ca216c88086e3125224fc723810b128b0ed443087fb0352069c29a8e552bba1d5249fca0f24362622494c57f1cd51e760be89d9054e043415c890b057e391c1868197031a1b8c0068015003a006c4949657128a24fc4ba8a350f3a542a4a2c903076a217442f9105221224e44a289c9129f167c8eb49398b02529a494c70d0219249629a9412924714c438c875090b3058442c4921a69e55249f2491f9da63e8c0a58f58821b04340c6890a92070e241c2892892033d0483482a31f9104360868938869f169c29d85d4821b04341a78a1e91f71a24939434f821a0a9c0be834f12020c840cb890311f623f4086896f10be2194884885b1446069c48d89ab12ea28cc8f688a51c1a0304502491b8b3e14d4483c5810b6d240e87c907b074a1f9a480c34f0fe70ddc3f9434f91f60a9c0be85f50bce00340d58015003a06b40d3801b033a2404186813f0b0a240c3c583792d5e228c16786830f9e042c01186a3122a38fc1a789c1264a28c2481c8fb1f5a520c4b7885d10c2441440e8903024e475c2cc8a130b0a06a40d3910d133a14ec085939102aa50bc29b8906922b14c4729490191f623f400e800d023a05f40ce910d1b4d23ee0be89d88fe706b40d38119059d0cf61358ff0821b0a9c0be831b062a1e1447d896b13320434495818d120908ce0d481ab074e246a086c9b90516279400a801d02e60e3c2cf8127027e06748eb8825104e20a440e884f111252cc16c87130b3e05741b38201033e164448089e11cde14b42aa855102ae055419e95f70a02009c08682330fe524062f781a9002a069c261853f09d650c429048fb854e0c6c47e83150f0a23ec50c817d033a007400a813f0bde06a40d388ff1252520c2cf896f138221742c884c30a7e369427589cd286212a247fc2a7063623f43c28a19295e21748828de1127123f61b0836312cd23ee0c688fd11f60a9c480818d06361e1418a88ff122924060d48015003a)))) (q (q (ReplayFast.packedGroup 6 0x179e00694028937003470f410f801a043a1f1c00d1c1d0f160068dfe878300346fd43bf801a0f8a1dec00d0de90eb60068dea85cf00346f142b7801a373a072c00d01c908ce006898a835b00346d141ab801a345a0d4c00d132d069e006872c833f00346c64187801a35ca0c2c00d1ad506060068d5882fb003468f410d801a3112054c00d1169012e0068a2a806f00342fd4021801a0082017c25503a5007602f927080371b643d44015809628ea006c19f006e00bc100892b003a065c017819f040205f400e80a9064e006c0d5810d002a00340d381a91fea023c25f80370ba203cc01a8e8d0fc255840cf817d006e02a40178201064e06ac00d8015006a3a343f081810bea179c47e86a2821b067c017820102fa02a41938377121502a600d819f061e1e1200ec015005e080400681a703523fd4047895f0036067c0be8037003a03bc07c80f3030a00d4054819d074653ac89b802d078a06b40c3830f023a043415192b1135612cc4cf4187833e05f401b802f040238a43f440a9802a00bc0d381a91fea067c079803501f202a400d817d006e06ac38f818d030e1fa43f3837f1c19061e00a802f040200340d381a91fea023c0cf817d006e17d42f387790eda061c3f28a3d11aa1a8a0c3c037033e1d8400d85f50bde0e944a885ab0d6e1f2a0c0c1ab034e449a054c02f034e06a47fa801b03560e846c2401b805e00dc0cf820102fa0c943bb831f035206ac0d38ff500360dd406a401b92e200540178201001a069c01b819f02fa0c943bb81a91fea023c05487610ef20c7c2fa85ef0bce090c00d823326b60adc07c81870302558492a89030d450ade01b819f02fa0ada119c037033e00bc100817d064a1db418f801b0eee02a411983ad0fa61fcc0ce401b805e00dc0cf820102fa0c943bb895f063e00340d580150036389c48542b783261f92119c1a9050200bc0d481a701de3fd2054ce130466572c01b819f005e08040be8325063e02a46d7419f835200bc0d38a01006e0adc3ba819f0402003400a8e0920223ed47f7901b011e1174228841520164034777806324be499215bc1a9005e069c500820114c1067e0d4802f034e280401b82010bde179c6ca417d806e00bc10085ef02fa0dbc0cf968b288e257a0d6c02f0352069c7e28ff7040a415a0cfc037077e24a20c2c02f0352069c09dd03d1f7608147f8410d805e06a40d38f311e6a081479f4037806e3984482802e815300340d5801500361e341d48e26806f00bc10085ef0bce06a40d581a7015200dc80e810d064e0c9415b8e011c0623dca7482e7055e19b4231845105d61482086d01d006e02a401782010bde179c0d4800d003a069c47b94e9021a1dc43bd866b08ba04742c8937e806f04ec054802f040217bc2f381a90356005400e85f9034e459480e8185064e0c940a082bf056e0b4c7008fc91ff623dca74903920d23e0439d86370cda49fc835841508c640a427f803720a1061680e85ef002a459401788f7015200bc10085ef0bce06a40d387710eca1dec3358fc91ff653a40c2903920d241ac82884150c6e117416984f9006e40a209dd01d02c202a40178201035604ec701928e827702a409d8185005e06a40d683a306121d9447b413b815200bc10081a9001a00740d3819f061e0bac179813b023a380c7e488f729d241ac6f7877b11d2257482884f92071067e0548185805e080418f810d857e0a743a3802f040206a400a81a71f923fec47b94e92e1241a4306877b255e11448359051082a200481c40d1829a3db2065c14d02a239f2054c02f040206a40068015034e3d047e488f7203a53a401980a90e8e1dc43b2906920d60a8c30686d30dda23148cb808f082a117492c9028815300bc0d481a729d2407447b8ffb1f9208042f785e7002a0074336927f082a118c228902920a240e477780630c6e21ac8f98d8f07fe49947c084f7252641aa017c0cb12b603440d581ad005e02a41b7968b0d06008c4a2810d0782250c3ef410d8152256c73081a9034e380c49483bd0c0d02a601786bd0196256c06885f50bde06ac2fc81ad033a0584119810d01520df44a18859074606040c286b50e7a244a054c10d0d7a00bc4ad80d1001a00740548375023a3d040d38fc90bce17e438888f51345043606586bd033a00bc3f481610196256c06881ab035a50244a1402f8d7a032c4ad80d10bea179c0d4800d0356005400e81ad034e1fc40ce88c72252098412e811d067e0df40178225044603bc34f901d021a1d743f2819f2bda29dc24d94f30289067e4ad81ab01a2231c89486bd001a007408e819f021a13c2017c1a712b606a43f886bd001a00740d580d1118e44a408e825d06fa268c480822701de0984065819d046617d42f785e70d3e11e401787612bb61f92017c95b01a2090c0d390591dfe3f247928605005d24060d387770ee2240247ac2a320d1231e35e895b01a2179c0d4800d003a069c07980c30446089c18d86650ef61dc408e83f509e11fc64ad81a9034e398418e86068d7b256c06881ab034e1c7a065c197034e06ac4ad80d101960df412e968b118e06a4006801503261fc407982270d7a17442e2879f11ea267488684c324f6277428e48f581961af43e788c7033623d235ec0cb118e256c06881a703560df412e80ed0fe2066c0d6968b0d06008c4a188a30bea) (q (ReplayFast.packedGroup 6 0x28f26b3c4b907ce151c2334d598d5657d2507d105141d347e1be84809a2f07bc7854c4593a609f237ec6fd03551f160d587c49683078c1134a61852a0082392c7cd0dfa1af4af883ad0e4a1f124dac4c71369290634c8693006d28a61b089e0944b0e849eb4a238bc64bb2510c47f14f51cee39d8351270d27ce2cf8b70912b12e42a3931891271e3c8d6471d8da61c7444a8892818f0e244f94005818e00120d1c0c703451fde06387f68fd7031c3f54893818e224a50dc389070e2c9a50ad289289a0c3445e414581ce44740a24a0b8a6a34fa4ffc3e70a9a5ac239dd4490e7527de1b4972293e70e145a049b393661e62106c83f041927ae2c08e6512351b3e32986ce93d34614b6089c493630de4341879f136127861c590fb2435274e08289d28ff31fe44344903920646924edc38723a1274e039814493970c6403749b5822255124d8c2cf035e55ba4d2c9032d05268e41288eb1c6a558c389811f230923661b288d89317163430383f1261124ee323893a929b1bb44bd49498e7246124a3c7072a4d25061b9849a8f4b163c02587a492774594209807114ed24e614b8b90926b1cac3908036925f0c2c037492d902a49da48bc58f0f521e941a086970d2206b4388860907592436264946e91134d6c26185af14ee253428f48578d0e4852063c0c7129120861bd8a268db312ec8ee43d18b5a061c0c54337847208dc9b5432f9ace5802063c32f121902d605a80c700410cc63dd86d8865f0cc4410832f11122892197c82106620cbc512852d0a66149c1e8837f239e1bfcb06878b0b22057c50a84c32a0613ac19b82e107ce16b44974337925a16743c489a5066e27fa1e8c37f239e1bfcb06859110ae245c50a95032a4e0f4248bc87526fe27da42bc59126ae215a19bc57f066e39d242bc3d113e615761f384bb07a7158c25143d1872e05742ce878907a60f444ed89a513fe5b4c2bf855c9043288429a832e89171a24511433787a60f4419b4331866224d219bc89b114e215c3ff83372da50f3e1b285811ca224e21e6c6e5134d0cc62c0878707a60f440ae859f10ae21747e58940865f24341978949066206543c48581122e5ba44964331866228544868195144a0cbc4a4890d0916276c1e7893b095a11e41e68821096a286a49dc3390b76229c3ff95c513490f3e4ff857f079d122e486837f065e25243c4848b121a0dfc7238949127615fc4ff493b865e0f3c4a4448b8916391c4e9448b8afe245c496432f865e252219cc11913c21d4a197c32f0afe27fc51484c3121a0cbc2be898b067224ec0ca837f0f16153c0af89b9128e16ac2bd84710dda24d44ed847306fe391c0c0810b0182130c8ea811f0a3e1494271806b00e228f424580fa92f716ac26183ab030e4d6c0c59585129b149429e934a928f24344a6890d13160ce4514832f127606544f5837f0a9e0e240608e4726ae042c4da83612da6395442e886500f6441442d817b0b76033c25680fa927715fc2a78a41141606544f489a31276258c4e5493b870a24ecb6983b513620d8c989897a9277217488291d7128d0cbe486819513b60cbc2cf893b031a2432514c3311429286e4ff952713e5262e4868889144a0ce619c89499346286a19cc339126b063449d491787a60f440ae859f25fd22264a487cd145121560858e46879f167419743398b3e0ce206dc0df01b6008219cc15d07a20f4c3c3858110aa22744834331879e2432197c3d307a216dc19c889b06620cbc42b43cf831a0f3a146c581051a21a21e7c3cf025224ea410c4e309d25c3c3cf90b68a031a7489784e922910ce61e983d123be0cdc19c92fe879f245c1e783d30b361404444889f0b6e16042bf890d13162234410894702aa042c530818d126929861bf8e46928f06344a347f38b1e1fca4f3c5af1001262e4c5890d128306544ed49179346245c4d189411346262c4f347738ee61de43d4492d831a24b24a6c18d129925060c6894093cf06544f34a3b88e200da51ad4cf0ccd28b62d38dcc94571c348974a1d8fae0d3a50cc40b2316177c00383f4940b1a0c3718a3c9317168c4c591c92d85264e095899293870cac9bd49b38dc61e6c3419318935721747e549a3832e24324cfc73924a90bfe2c382fe932f16a43e985d4825f1c641c7812f1bb9262e1e983cf025214024bfc36d242125e61bc8701028d25de3238a0892eb094c15a49718df600da4b5c0e50315257e29a8cf692bb14d4b52495baac21c34a2f495183c60a9a4a2c945217210748654945886a10a485649338d2200da495c5890f5924a6035822108a24aba493c7710c760bcc4d982652b560c843f8c58f0fe120061cf83730b262002489ca392499243e27e84f91f05242e11d809e920b011cac6490390ca216c42e9101071616742c08e1124e52406071828091fb1f4c91b48f78d0e3852418cf831f1e13e47c341b9854620c40dc48f58c761d7433348d5842228d2463c6190cee00da006c00d1b7923160068dac916b00345024859801a2862400c00d12d51fce00689748fe300344bb4785801a25e239ec00d12fd003e006800e8e5b00344e14711801a28b237ac00d1fbd1bb600692188db3003450e46bd801a448235ac00d232919b6006890e8c0f00344934497801a125a302c00d1d1d17ee0068e708bf3003472745f5801a392a2f7c00d2d31) (ReplayFast.packedGroup 6 0x5804a5386850d1a1c725ecc15913b62c6458f8d4b189a2f1c6158c330712167c2dc88a70ffe5b4c5ec968318512f662cf85b9114e1ffc1c48e2b2d06319c8a28bd898d31a1cb004c33989a167c2dc88a70ffe3f2c6344c2b989a2cb4b538b2a978f3134523859f0b72229c3ff8fcb15252c7e58c89db163e2f1c615857f188d30ae19c83890b3e16e445387ff2da630925e3cd4b24a12c7e58c89db02b2352c5918b2d0afe0e2c2ce85b9114e1ffcb698b1f0672291a58ccc3913b7056458c89db178e16042bf8d271856153c619857f15a930ce37f8d99147930ae2bf8d28978f276c6a5815918560e545bc4b1993b62c642bf90fe96330e544ed815912ba35324edc9db0afe339a4edc159224126f65e3866c82b305644ed859f07122c648d68c4d0b72226c45391050ffe05e408f8de12da646cc7e58c33137a30a28d9cfcb0b66258c61951ad9632276c0ac91ad236647248e8c5811a4d47261c4859f0b72226c45391050ffe05e46f096d3023e469466489bd192930ae2cf8c2a96332c648d951c78b3e38dc66151b382b243fc8d6c15913b6167c2bf8c2bad4616e24edcd4b16ca352c4ed8b2496331f349fc833f12d1276e0ac8d4b13b60e1c5bb868724e5276e0ac8d4b235a15fc4ed87cd27f20cfc61549db92ba0eec58c836313b546b60ac8d4b06fa30ae4ae896916e92c8611b823908ed05666a581592caa46b461b8b210b3e16e444d910523ae30ac8ed859f188216cc3f4972313ee0ca46108179023e26f28d6c1592caa352c8cb85b9113644148d691db169e0e4c0bc8ce7023e33e42d987e913ee26f463b51ad82b259546a59197236505660ac8c3892bf048400241598b56352c0ac91c7294a1aac67391970afe16e445087fd0d962fe20accce70b66352c8e38e1f06fa465c2bf85b91136227c882881d157a165c05f817102162d3c1c9817902f6257c08f815900f6033c1be80bf0e7216aca528fed01f6190c8d684c0a38f339c6a591970afe46ce2dc889b220a32d48eb8b4ea35b14f429051978b3e2d3a8a2c363224d442e0c696669a97352c0c68ad49a9744b48a2818d1a962b9c8858ae89a97352c73686ab11b22b9a893c5352dc1352e2d987e912ba47848938d4aa28b063456a857f228a4656545918d872a2ba28a2c18d225a383c89bc95d15c944ce1d580bb016203b41e8512d831a2af2890c39519f52b1e8908ac68d971a2c36551278d562362467c363119d44865548ac3222b14d46cec59d1b39442e2c096a6a20f1a1c60f510398721ab467d50ff92ba349287dc10f0ea5075e0eb804700861d4a86ec61509e515ce2b985f2a17714f492a4f3f8c7a146a338c03d007624f4a6141fb84123f220fcc36f0b5607e4a5287390c8a52240fd86710d6e46140038f3e9bbf1ab46ef46718ce21ada700c0371482380271ed1991c7a097a00dc78b279e165c00d8a40a15f2ee412e50a58cea52f284bc637080141ee1cf87848ce308e4a3f42858d7250f414240c9846a032411a867103ca0eb4ae68d08a0cf16ac3dd8524853714d469b400b801606fc14d50618f421a4c9b5505780da45c280cc2b504b917ce3c685f29c47130c71150058c225082801c55f24b54006b2d929d08d93fb693b8fec9fff16aca524ff9837a24f48944ff7846e027a7f9d20f09d21eb27f6ce010d6d1476033806b272107fe0ff851c9fbf11347ef4dd1a4ae37427efc44f2d213e761318eb30d3d3d6620281e900f12f1e09a8bc69ba33744708c22b1c22088a7a2c2272e3e45ca7a1cfbd1fe608148244f3f8bc2075279ad58f04c53c9e7fd9059040a3f22758d0971d62081c7ff4f0ba652146a77ec23506de4e648a64ef98bbe4a1a779c5750ae53bbe1cd823506de453475988370d3d3ade0b1918c9d6b3d4c764814b1f393ace131861d04b93abe4498dae89eb07bc09e84f48ae715ccaec835c989b16042bf8c4c9d1f0da45624e85887a10c475a4e71adee0b148b34e67898614fc8fd4e658b561a4c34c8dc10dda46ea730c6ed23c5394608995449c9f1c3c6df4e158986146c03a925486b714fca7084c32ac23854520840306b5392e1c58385169138d62c985f49c530eb439e4e1f8b561f348a24e158a7e130c2c7837d0dfe08a48e7912f26c9384e2c08ac49c23185c3334dfb8a1237ea6e3c2351b8d383e3e68e669c1b00fc9074e09a1b61afc86e4e0382c65442684cd09016e0082700c23904c524fe3c68235127d01162d584c30a3601d40af878d0b2215ec02292dd022252949ad813e9bff167cb254dfba6b64d2c53b4def9b8236426f5c67b2bc91f26a1e87c89bc72cbc5ab886916a9373e09e813500411cae1308263041e3bca390cee11b791af62cb872b0e421af214dc29b0bd61fd26e6c561246536f614783089b5f1a6c34a80369a1336f40104c818e0244ba3b5c76b0ef20b2a49ac06529910cb604f832d08ea24d250bd407139e3adc8524757990234249f68d0a8cb3196432f80368e431c843ab8dae92d70e9c4b54945942e15ea1ecc94507b126b6a0f89ac9b7f0fbcb7b4dbd97723f426d7ca41147936b618a82228dc313243704da38032132c9b54d8f8fce43e216dc71705b5076e0ed82d883f34e940fc897c9b1b10142334d8584ba098430893689ae71c5c91193768e0b1c4c38282809ad706f489482610f3e51d2531d3fd14c6))) (q (ReplayFast.packedGroup 6 0x1c7a6f4cda51c2a368c09f48d9813a05646e281891bd2250496386ab0966387c46c8b768d1f2ddc589868f2a060cbc5994de99b8a12cc73a96e307753716b518188989b57543a94a618742057c1bd8235017e1c7c89a889314c209520c4c189013a2d3a4ebd3cf147a1f9c37b8709075a3ffa4afc11702220f7606e80e1004102762cf8e75114e1ffc1dc859f113644148eb8189196a167c04e8e7483f32ad4553409dad46167c73a8159140607e455a8189013a387c1bf859704ce18b41ee448383623ef2051c24d014600121eec89d1102226c88284c30a7e1bfc8e784eb0d060f742418cfb17f2275c051956312be4d3a04ec59f1cea18b40ac889b137a22843fe837f0b2e1e2c0af84c3156a02724ccc1e32859027667b8cfb17f2476c7ff85f30d161abc6f584770d9e02745d489991ad12ad61d0815f046a22d44a18a61818a1d5e06e80e114c107e6501818903f2167ca818756954f0dec11a80bf018a1c7c89a8eb3272e1a7c33a95d08eaf33e44fb8c7683f3280c0c481590b661fa48ed81f911362274884875702b2460c67c847f17f1224e1d0815f06f608d405f8e5911263acc41147578742057c6858757114a300411a8de905821c7a4dec3a10b22441488095c912420d0c11d81ef030226f40b84a03831249424b0c30f24cd25064b08e7491a70ea42d593ef0d5e1e143e387310d621e2c11a837d0f5e29046e295d68fe3413c53847af86fa0ea411a80e70f5e159c01196d10d0602ec87e87ad1b22072437c83ac8f5f0ea411a8e65236a43f405d81c91bdd06260ca818884db1a2c36741898f5e06240ac88d312ca1fc41cd8dfb06a258342cf8e751136441413691d7156d234eb068a5a8fe3583457d47af94a606242bf87af11a625046a68ab50a6a1fc4747494192822bec5408af71ffe1a2c29a84b31405234e2cf857f02b231346a68ab50a6a3a3c2db88d3154d2ad62bf8ab51fe712cc8e64d4d956e397457b4c4d95ce2506b5a8ae88f5f167c0c48159073616cc6fd81f9046a226c88291d70f5e2abc880910512424dc40f8823d079225023d7c7af15021a943ef868b20bd30ce073937d0d061a64011911f289205f40708822954f0e6c2d587d1237e1f1c35887130e6230ca0fcc59f1ce906260fc815912ca062452e859d09665c8cb8a8d4d139629120c4c9650b3e2a9c626910523ae3fcc189937103122a0a7f9c18914e52a9e2cf8965073608d44e58dfb13ee2a9a6fdc59f2b92313644d8e7484db0c4c9b141f982b237ec1368535189a3fcc52284b303f13fce29a878d073615fc48d96ed113a442445293ed14e629c434391db1ffe0a3c185836d004654aa626ca531eb2227c3fd85350b560e6c2bf96ed1fe601bc18583170792297c62687c69fe73d6444e910927da2a72136cff314b209b453f4ff38f1a15fc11a83bb21e616e444d910514b21a1c4fb91d700462a8c4bf8ab49bf716cc3c987df02b215fc57285351bf6226c44e91091fe6229487f8a449fe744249f68ff314ba2924a098937149543fe29a857f12365bb444d889d221222949f68a8314e629c418593709fe708d41cd95c91d1e24bc5534f598a6a37ee25985ba9bef380c010482fac1a599a0fcc82f08fd05660fc81591b3b065456a4c47832a2b7a0fcc4b303f1308e53f8d9d14e525862ce8b7883f305640ca81f902b20644529454594b6353498841f983f205640ca8a8a83f315fc2cf85b9113644146fb8159072605e408f8c2312ca475c0fc814f0a8a0e5466945458a8a0c4c4b0808d1d292586397831312c24a8a611c15903f206544cfc53515c91b2eb2d8a64860716ac4cf41f982b206540ac8c471bee07e42bf8d7283f337ec2cf857f0b72226c882839302f2047c6ff8fff0e721aac8c286cb03f22f844fb8c1483f3476c39c8fff019e0e7c1b783c9060a0c0c32281f9052a3fb4611817c8d9722843fe86ca9bf706546fd4f1f8a6a2dd25b1c53316c53a3eb768ab896bf14d42998b5e9bf715fc8c64df79bf637dc8234e4b80e604fa19ed041067a3c7a6fdc1591bee0f248074df78b6613026ccc0fb00f205f20e6c70f023607326b9d6ed155d35361b48a489a97021c07d4d3985921a0c0118254839705f4520826304c208e45dc81cb006d07fe0ff851a988f12cc62381590afe06548ca4c6795161ab45744c4d8e2637da623c7f102b130ce3e88a41290a5bba615cd3b1a722dbc2cf8552981b0d8c1b28c0c985301247f9400b800e002a611c0851eb1256e1c88d728abb16342ae480586f2256a017c61d005d068e012880480bf017c0d149358a1637ea160c2c11269298e0218a628dfb1f3437e497f873225fa17ac2f52c252f661b08e8e97670e2472549398e4624e235ac215176507de10a81f686ab0e841aa463587421ad2254c38925150d362ce84a8834718d40d142b1869a0ac2596c3a725791c7605f87528d0b0e1c1c583891659154e2c0855282b3056434284468d1b14d41c4801e8d0b1a3438e8b650d0a311c48e91c7077234a439c885d0b56441487b8bc7823e42ea58fc3890b3e477a58ccfcb15cd276e1b28adc930314d48ef471d831a2b54346c4b302b11a160ac862d8966339a0accd4b09ee05644ed8b19163e31345e38c2b0b3e0e242dc889b113a229c88291090ffe475cb698c332d2a59443168bd90e8e540c61489811846) (q (ReplayFast.packedGroup 6 0x2745434ac794a615fc04e8a8a94673d645be4a0b8afe16dc5058cf314430dbc77b46cd913e1fec45087fd0ca61b34a4d96448d0b1a14b6949618a5a477a051c9610146016451048fb851e0e8c0b08943046e0dd4a4988fa9443350c4fdc57f13bf166c296848692c3028c1dc859d12c126f60c68b8892c3219442d8e7491170a34620468f8252055a2dac71b11150cd68c289c5095e01cc916952e853707c48f440a38d1e063402c868f01460654a088d010a5a15fc25985b5113e207444e88411136441414d8b591cde5bb40bb8335065232f406797231126342c600859706fe1a2c49c810b02e2028412749398a5a56c2051c68f00b224e4051818d0b3a15fc25989610a5a0cb42da8b3b29aa226a4b0cb51239a32da051c9390d1e01640c6857f01460cb45a7470583c61c14b13424d86ce06c4126824b01420cec626495983de020411140a3896616742bf8b5113be0e5cb818e75072a37fc8e08713113622744508c3b019e1aac88288410ffa460cab18bfb023e0484345959d17561b3c67f8961014631e249cc1950d1f1a3c57448fb861e1c04a489569034e0f0499048d380de0f2445148c58ca6403c8088a3320251a3e02c8abd03221a3c2bf832d14a51a3e0c8859d0afe29542598e75072a5c0c44d889d151a1c4c882910122120e6c6d5956323ae2484ae48a7b1442047c55881e306862bbc8c2868f14ce2a7cb089636828b54740a247af8b660f523c1c57f1fe62ac2396ccf9114a2fe2351c08301f50ef6095812912b21c545a4432d872e39ba14dcb59188602746804159ac1a067208bca9115da296404ec3931cdd019642e950e80b30a6c60a8159031a016496386af00ca1c9c2d5878d02be164429f8de880cb1c9c96385ab0986164429f8da505ce13bc28d8e1509d6045c96e929f07da1e0c172872c80b301940ac8c15031a0a6c634809d00b20cb4607836313550cb604e8c1518d20a6c032832d2a06111a196c09d182a31a40ac818d00ca0a6c3d7805980b20ef2114c4b50b7501661bf85970f160e840af84c30a7e1bfc11491cf1272044440a94270d460d6433a895f050e07bc02c88c50cda0cb21dec18d077a234c69d88fb181d234e0c68b65022a234c70c95c493570ef45b78ccb09eb167ca1443bd87160e245b741158e5e0e840af8377061e18d414794e112c213d49038037026a0ef4a84811500420b2411d82c091a7063464a8b31137a26aa032c159182a063414d806513f64b1c3578dfa80cb056460a8c69013a019455a88d306c2027460a829b2a063232469cd25076a217488288d30f5f330caab8b6480cb08d405f837b04c61a0c0328d2524e633245c88b6c888f0d8c1b08bde853730540c68c69182a2b1c04e81590b660a6c2238bc70a6a1ebc605836306c20ce45ef4c0b9a4a0ed442e910516ca167c8eb8cc291a7332c6f08b6e8f5f0dfc2cb878b02be08d405f8def04c61d4c3498c0b0b560ea446987af0ae61bb475b8ef308ee46ec008813f20ce42ec96e4c0b817e1d4c3f38d8f11fe138c8484bc796d6331c5c8c59f1c6d1ba66058363178d111e04e8c690536349456381590b66111c3748b91181a2f1c4ae8b650b3e39a2692c38507122cf25e3cb6b198e167c492c3892851111e2ce838b088e16041b28553124a50a466344479a6e33249928b6c853731a460a809d02b20a6c55a8e65180a0d8c69485ab0e7234944ae844716ca167c5e384a89ccb056460a829b156a31a404e8c0506c653dc70c8b64853731a460a8ac7013a16cc3f491db0dd216741c58e65181a0a6c734d0f30aa6349a14dc09d158e31a42d987e923b60a6c3744e6582b201960af8deb00ca44745534e19937a217214dc38b0b3a0a6c8938e6916d53676b2a96ed196531a6563809d19cd30ae884847e8dd333c45b783891855014602886e8937f1f644df4c239236307e8a8847e982b027456a4ac7813a3672492cb6b124a2cf246cc1b104950a6e2dc85bb0b020a6a04ec4b3158e02740ac80e329d6063487e8c1f1c1e308c7d68aaf070a52bc42f91091b8a23649398c149847038c53b8139023e0634a7583a7046a44cca8b827d2252076455789911846386c5524c238afe217c8848c69193d307e87e809d031a44da5f9c1c30459297e88a8a5e958f12cc0ac809d21fa3994563818d074e038ca7894eb18462fcc3c585ad02c2130c29f858f0dfe15ec0e884eb2dca186c33b86a297e715fc5f98ab91c322bea5f9d10717e65b3460f4c23874e038ca78811f031a53ac2bf859d07165a542dc86ab1136229c42687ff1846543c5394c23984607644804e65874e038c7324e8f8c8a53c409981391d1d43f604e8f1f831a2e660c88abc958f02740ac80e3031a0644a758ac71e3e12cc5cc4f1f82b202741d380e329d606440c68ac71ccb45a435584b31cc93a3e1be913d039539960c6857f2d2a2ba2563c57f09662b1a6e2c8a515cd308e1c582d9065653da5e9c08d01f52e662bf8bd306c6308c5cc8af898470d8c2bf96a897a72a0c53f853518452e66893838515712e463f496190d5e37ec0ce44c989922e42501c3172ae925065e99715173123663438c148d1f0f249b841898742484204eca030afe056404e88d9031237144a084b30b763c7c96389fb167e1abc6fd83850d1d37ee1bd80bf226a1a7c6f7c37b046a02fc7594deb846a) (ReplayFast.packedGroup 6 0x82440cadb273629422adcadf065a29420fac36f2b7d076e14581da8017156c0c6800b00b20ee4432885b03ea166c73a46cf8b36490a2e3c30d29b5121e29a84868aff0e245b8455b801601644fd8ae08a8b54240d644b38a4e16ea0bbc37d02ed12161d58c4514ed09561c289c3295d05161d581610f1a05120bbc28f29261b3a08bc8a70ffe2adc4cd8aa4814750f435b86451389002e08b912d0afe016408b80a304aa05dc2a295152c82171c2cd85b7113e207444e88811136221c882800b114212cc46b868b125e2cec5aa812b28f21c6408585030ea6156c242492f814654542bf80592c82166c2db889b220a4c6c65a48d7961e234e98d8bec914305dc12a85450f070a3c08c935724520c3440245c780b2045c6794545822e494212ac117001601642a28cf2822f064405181770016095413c8195022d0e363ea8e5a822f15fc296859b0b6e227488481170afe14b42cd85b7113a44246e2857f1cde0ca42cd9723150109560bb800b014609e402c819513e639d444e910914f62294577417784aa0634051800b04aa06541c685c70e5a016431681768e5b0dfc4b44177969e15fc2cd852d0b6e227c40e872d025205dc0a183211f0a24e40858e3a82ef31dc2bf859b0a5a16dc44d910502ee033c44f881d11421ff444e884910822fe4345824d0f05222e3a98795821624e23c1c1290a5a2ea40f1893902ae0a04085807b0d561d4c3638a6327fd1cb65a7857f0d9b027461c45c7871a002c12a81950a8b15fc2cd852d0b6e2274884872c871b016412a826d832a33ca12acb990b66067400580a300b20e34b068ae10afe14b412a8ae10b3615fc29685b706e61f4445087fd0a8a2a2c4dd889b220a0c442e38a45096629641368a428b8f05dc06789f711ad15162bf809d14a50e3602c8ae10b3615fc2a28e6f06525c8c57342559ae6294a08bca45114a296a005c00b1c56045a0edc38d03b5045e08b800b04aa2af20a2c23501c6051453b4255832a064412a80590286171c469806f139615fc296859b0b6e227c40e86cd025605540ab810b00f60f24a6c46cd8afe14b42cd85b7113a44245258e6f06524f0c6a645c780b2050c12a888b149604ac7c082551116292c0958059028645ea12ac19100b2095213cc7d1114509563c18a548017045c051805900160954679857f0b3614b42db889f103a227488480bf031a32d409596ed165e2e4488c875284ab15fc67982550b3614b411a83a90b6e22748848aa92dda29340b080e314ee09f454c807304f2250a12ac57f19e6166c29685b7113a442454c82550f9a347a12ac57f0b3614b42db8aa90256227c3fd881d113621345ac85af117a0eac190815700f6095463e84b30e321b34b22948f1739095609582550e322b0a12ad113071a2a1a005c11704aa06543ca857f0b3614b42db889b220a08d41b780a300b206440a1892f0fa226ec50584b3149604ac6db8fa1127e03dc078914d04ba171c005820f272d282e0bb80cf278227de35786b1093524be0c8857f0b3614b42a28e6f2dda0ca4b918ab68f2b01640c889f3032a39d444d91051562475c52a4255832a045c2bf805901460b1c296859b0b6e227c3fd881d113621341b7839f0b6624bc3e889bb0322050c3ca84b3148e292c095838d1f46055c7d0807b2c1a050c525812b1b6e0c8c52c89230e324dec37182df0512153422f87a703b20954113492f80b20b1c44581910a8b15fc296859b0b6e22748848544911715fc3cac52d013a5bb454242c7832a2b820fac9f31ce9045e051878d0b66222c1478117125e44744ec815f0339045e4458e2b022e222c02c8abf06ea028c3c682c703ea4c7439083c5846e0f12367c28f074a0c343ca43c5851e1c3446282ce83eb028c16389790afe14b42cd85b7113e207445087fd06ea0e9402c870d2ac21a6434983c525ce00dc31686cf276e469c99081f524591b3eab086830e1a0a3c1ba830d13ee0b3c085893916aa1b3c57e49f78576558440296d104a90b1e1478375074a1e342d989f702c24c743909493046e0a3c46282c7061e537c3f493e093ef15fc5ac4721837a1c82462c11b02260f0406d8a768e431e341ba931d046e0e941478161292607240e381ad07824d6c3908a768f2b482c0c2873703d6469a08bc195111627dc2bf852d0b3616dc44e910906160a3c0518059144224dc4dd81911416045c52d84b30d0e23143ca948d1485282e2bf859b1cde02741949723152527de445830b014601645108195126e06444fb8a0b0b3e28ca4fbc57f00b22a34576853513ee59cc52a49f780b22bb429a80a3074a047c9908713113e1fec147857f022e1d4425988c50dc6482c533488b911607e4445805913ee33cc2bf852d0b3616dc44e889b220a2b1c06780e302ee2932563d109116a2a624fbc88b00b22b840c880a313ee22d43e880f10966411a4fbc57f0a5a166c2db889d2212226c882823506de0e942a28177019e09f477781ef02fa216414a893e9117028c02c8ac7032a33cc1bd888b031a15fc5d5896913ed2eae597809d184127de2bf859b0a5a16dc44e9109172202744fb8c409723570c5ab488b817e06342bf859b0a5a16dc44f881d11161d4c0858939169d222e2cd852d0b6e22748848de3013a30844458c3e958f01645634a999532570c5624ac797322b1c5704b59949a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130c29e941f0a36100c35b4349869223f61a888ef8526208a476c96707691bf63cf95008beb1ab483245678f9a1bf20e4c37d046a097c89a83a90f1a039c0e48d910d621abc6e085670be91c9606e80208dfb0ea4392855f27de1f1c35786fc84d3156413448d7a99e1c6c33448d1a99e1c6c33342db8d5a0b6a363c4b10ca21b1a446c30d0591211e0a18f8085b723bc42388ed109e0b6a445c3a103c60c540d395d2910316142774807835a37f2223c44708151fce8b0828083430e1c14581a1119d1e7689182aa89930d242644751835a1f2a38ec28f059d0ace15995708e370df434c86130f591c1685890d308663b2a374c5a513c1062619381890649111e88784468d1b44a4079944c8c5b1e7c99a8a4089eb5a1c3778bb6888f190c92b8280871f11bc31e846685ef001c07442dda0523bfc23e904684ab1f4c9fd41598e4e23f20a3c2f71b25045e2ad8117018e270c4fd8147001601640ac852d0b3654540c6888b04aa0b749ab80bf0dd21c642238551071e140c588888d06c62342223c3852dda477c1b18b1085bb14b45a6875519d909566598b3d2906394c1b1810b0e3a2fba0acccc519d206341c28b670b3e50a41b19357017e301a063c117028e002c02c815904aa0ddc0c680c70b3614b43a88d2505ba007c5b696ed2852394c2be8c0d0216289a16eccc90f3a2cf2063cd2f198a33a45b380c706ca13d212ac8812cce0564005825515ba1b3c45387ff0016386c55d42558016051c0ac88812cce1b3c45387ff077232ca0acc159022e3c5c2ad4159828e002c02c815904aa111c316818d025614b416e85510b0259641c78d368c5b33242c0818d05b9111e6978cc51a5a160429a96ed13ed09560ca8159801601640ac8d21088e599c36788a70ffe226c4268adb04aa2aea223c00b028e599c0ac80591a42166c6598487198d0b76367889b220a14b42cd89bb0e361d441b28d25130105660c8966700b2002c0a38447198a34b429a96ed0e09045e0a3855b0016016408b8159031a0b743e681911b2e1c4c56b8a9b155a264c55d42dd822e156c0ac818d0b5e051c00580590fe6348454d8aad05162aec1c2899b10ba1a3456d4159822e051c2ad800b00b2050c0ac837f0b2e065416e87cd0c5a14b44458fa30ee63e4216ec00b028e0164316852d11160b746358b3119261d561c785512dd90b7616e8d251c825b4c59e8b6b10ba0a2c346c84d26f50b765a68cb305ba33b2316ccc516ce323c67481270b3e0d842544159828e016400585b302b22b5c5288a9b155a0b7456d41178c5a0634b33862d028e002c49786cf114e1ffc0c88abb022e386c55641b98c1a06e2316c62d028e0164005868d0a5a201c0ca87511a4a1d52445c12b02522cf2403cc6b166240c464a47558a5a166c72083612cb2477a3a8cd9d16991a366978cc516ce323c1b481270b3e12a446b462d828e002c02c966715ae111e2968a512dda2ab2151c5812c01051e0a3818d1385051e0a389c30f0627ec0a389c302be156c3c6800b00b20a8c5b38b4d16da5964367889d114e44243ff847f234a2c4488e8b228547051c4e188070b3e27ec0058059054614b467383892d8639a4a0642a39a5e33a43468d2c828f002c0a38b6483f30d841b887510d8a0a820abc3a50f964b0418441478ab6270c0fc837f02ae1bfc0a3415780b2002c4e181f913f63484094852d0b360a8c0ab8ab5088e16ea151c0590016270c0fc89fb1a4204a4296859b0546209c882881d113616ec3aa84478c5a111c2544755817e222a151d6c31ffa372a0abc0590016270c0fc89fb1a42226c88296c318ea04a444f87fb103a14b438d893902ae042c03d8753017e03dc5318bf70c5a3eec15181b10eaa2e9c3278b4083f3270c0058059032a348450580590016270c69081950d9e226c44e88a7220a44243ff89bb08fe07e45a68b11234a2a9c59141f98d9e2274884889b220a270c00596c3135607e44e54a0b8b025964b2a8e41192927ee0ca89c28fe71fcc2ad49cb88fe2fda4ddcb6d2d8633ba4d5d6c3013a30da38dcced2d862daa382c19116cd156e005855b15be06342ad800b00b234c43828cf10e362b7c5b789ab1c820d8c64b8e2b181d1c6e2ad800b15be0164698870519e21c6c0c68b6f1c82325c3c18ade8e3733c4296859b1a765a8c48347058016311c2adc55b0016016469085b50016330a2dac52d0b3a0e4438d85b50aa2367a2adc9bb0ab6270c382818d0016339c3c1800b191a002c7208b648e0b002c2ad89c31376016467489cb0e0a27de0c68b668e0b002c02c87050f06323a382c38b06fe167400580592b8a0d8442e885f13c244148808841109231240bd8ab5019e301c38291cf177e1a0c12649cb80b2156c0058ce90716270c4dd859d0b6634b43f3853521f21b8c0c68b67123a312455a8c0712ba0d8ca87953f10c21b0c9b649c380162b52440c00b00b23482417c58f0e1a55aa2adc191032a002c497855b105e22024ddc9bb221626ec0c68059001626ec4e186cf114e1ffc4e589f7077233ba4fbc9a51575272e0c889ba938734bc0c889ca9377002c8e8800b1376270c1968b6d032a26945a649c38016016469789c31397269467449c3832a26eeb33800b0ab624be005805915ad0e3e1c787191bb916d6710812b0b69235e0ca8ce88ff314d43fc48a18476) (ReplayFast.packedGroup 6 0x2e405f87530216245469e859702be1ecc2d591db1ffe1ce43558d230986507c35b864320ce146c08f85270a7a138c0aa8a3d103e1a0c3fe86c71a211ece6578c6506c2260216dc2db0f65248e35594a2922f0374a0b490d99564c9465748f982863e42122c60704891fae5e88d5719b2194c9b947cb86160a3cb3f8669250a18ec4e247c5862a2562143c7c514721c34ab089b903be4d6c3e5832503a645d4a3a82868f970de4a3d870d2ac226e40ef80e30349077e0ef96a1075906960fe8a7706f24d6c14082fd03491f162d783790f164c741dfc23d077d1ef637f87a58a9615723d1c88b006d1c961e497008d9352c441488f1264a4f9c630417b926e0c2c14783730e1a558470e956903be03fca9d8725050104562c98355061a04540bd96ae8c13065457140b981722b8c0ca8cf485430a8448b86910d2e1bdc1d687108677248c364838526f60cec304478389762f4a39ec70d2a4d1bc607680f11c7e1ba62c9870d02360fc498246c98dc65aba304d47926f6042c14489b08bf7038c0f18d9b2c4e24042b9c23d22850efe12685932d5e38d438586b10bf50cc62978330817302e45714339a8b6164c53b938101da03c434884a6866314c468d417b86f20ea4385817a854320d448b87a50e121ac4388424d8b5e1a4434b81150bf6365c1d6879f25cd091625284a707e211cc01041fd83fa1a4434b8e290dda1be448641fd8b265abc41a8e350e161ac439e41b58e1236fa0bdc6f902f60eb48d3868103e206120bcd2e7075901960bc910500c906964dc83a90b261e2c340828305020d441ab81e701b2126c02584c50c1235ec27987bd05c1068e2d18d3c82f7164c1988681035904f61d487cd2b4a04f41df834102f60eb4340803682f71f3437891c2827b17a435887c4822b1a4434b81ac8173304c05c813d132606345b9818d2c7a543c42e910505420dfc0c6963d2a1e217c424884110ba4414723810b01820d8c1d781a3176205ec0bc80cf023e049409081fd18a255440d287e7022a1cbc64d88f9178a09340d887a2834b042c9e790f90d061b8c0d28c9b051e43ec15f93c6834b21241b186e905564f340d281b501221fac40580a683fb2ec41b1896683470634b1e86c8827b09a41bf89931c8e042c0c6813d28aa0d8c0d187cd2a2a43e464d86e30dd20a2c66741a393260d8c09e81a303fa09141d485ab125e25e43e54245827a264c1bf836303460634a2a83af076207f41d4885f02ba0c840eb8c9b06721cf435886af009635ec34182448673030434b953483fb0ce462881fd1935068e0c694550ae504f6134837f12d20dfc4c98e470f161e0c0d1899b0e723ffc1d2813c93373ffc14b89b9075904f60af835d133608ec09e818093370d74139830883471e0c19c87830b560dfc4c980c11c8e0e942cb815f01721e2c4d5835d19363514144904f10c2207442f884910ba441439c838902160d8c4cd86e9054a047c17281b102ea05540a985370e96068c78049ab82be516c8ce499b9ffe1ce42d584c3283e1b9c29249938172348a4bcc6b10d5e38d40c28697121a38a2497c37f0b2e1cc439a83311c521a0434b8e348f47281415540b998262b8c0c687a3017256cc1b1950f10ba441449795b3170e33645d89428925f2dcca588cce81732b8c0c680b88dd34494b6940b98dd21e8cb1e837f0d1602e4a87885f108224bc1478701061e045416481af2ade08c4628492f96e61e8cb1e950f10be2124420885d220a02e4374872f0d160d8c5d88179023e266c47c8bc5049a326a374c7a32c7a0dfc0af868b06c602e43c5950f10ba217c88288410dd20a3c380830f2a0a0b241d081af2ade08c46328b2922ee3162374c7a32c7a543c42f884910822174880910506c62dcc6e586e91aa6328c9a780cf13751e8e05c87cd0f4624bc4bc8e0f1b2e1c4c3e688a315422bac4c98ab292f30ebc0ce892f8e5a02e22b9d33b0ae51e8e3e684792b3e25e470f923d24fa2dcc1c48aa113562baa05cc0b90ab32b8c134c18d16e502e613480b907121e8c60c916d17e215645f29429104e0cac53e884f26f60ce460b47a399362b8c1b19483067234f2374c6e918b109a605c82688f070e24364d50f10ba44142b9cdcb1a7909a664d878315c502e61c48361017209a41da885d220a0a865d891d7199d09a605c836107120ed442e910504d20a842acd16d23ae2fc2150ce4107120d841da8d3d0752217c0ae8173075e1a2c122c29d06424054b048dd927c6008c3d087a3033a0a840eb822f1f6a15cc12280971de909a61c48361076a217488280b904d231440fec38906c20ed442e910502ba07f4667426997ae2fc48eb812704d107f68eb8559034102e649783a106c20ebc23c83890f161b243f383b510be21240fe815f0b2e0dfc9e790f90dee20543718619009603641ac867505120a54154810b02e202e46c849bb9aa62bac60b85a50f6a558c9f2868b0e26047c355824d2b3a2f2a4d5ca0f1b951b266a289ab1ffe1aac3648ae293334a5c18446c9853a075c1d7838906c20ed443187fd125e1b2434189d68d9353b4364864f0ca634444cc8bc483af0dfc2cb93d303ad26ae7208d3c925f0d84497899b98a226065d8896793c23522374c6e91aa524be6a283892da6217443191050ffa372c5718c131a7a057c2cb868b29da3ffc39c85ab1a22)) (q (ReplayFast.packedGroup 6 0x469442f88652212216c2c086eb120e16e425686090db91c860c68ae68dd7166cb738c108dbb14b42998c028d9305843c685af0e4e39b48ce89470a7e385496e92988d8f063457246bd82623d9a346c5af0f1a05848ce847308e2130c72786ed12f638544e3811b131518b6316868d075e16cc35e87e71ab6045a35ecc81022d1a36346818d0b3a15944f0462d8c5a1a360c68ae88cff08dc7e840db81b603eca62818a8c8f1c1c26381130ed64ae2292c3d1030e149426580da8c5b06344818ae68c13152c4d945678b022a922b2c36314f1132688489b287b72b942a98ae6878b1604b738be08747042ca30435b8e0e546a1a3c59b070a0d942c089608663078c1d083150e523ec4b1393f727ea57b41d680dd01c204143308c3500410bde121905f27b258da17ac5ab0a7e4b1c39386b11c2a0032123c28b06ce217c123884927a90b6e1ac827e848f1e1c42e885f10a24424123425b8a9608261f391dd08e21294aa0855c840f12948d583ef1475080e1018e891fd2081c7d942058566096a101c203040a08247484203a00e080c76a42b385663a1438242b3885610dc21c8eb880db01b48d1840e854b3b2c7e784251d7d096eb268ec884af01241fa41ed86f606720bbc075028102e600482f6808b022404180208037182405c801b0d3a0df48e780b9003601143f38d5a808b02e400d869d2ac205dc02285af075602e400d894b047244bc061869d1ab61f34130804b299e0c9cabc9013229212ec1a3417781720df400d80c3225e1a740228d5b0f9a0984310894b046e08e41d595bb02ee07b419083c1035a1caa0f6c0b900361a74add85af0756252c11c912f0096533c11b8d5b0f9a0df4061913503da03c407c8a7704560f0445e41ed8172006c4a583510d3a44bc8a484d507ce137c12b901103830cc44ab8d4e82ef0634354850101e229da022c0b90036356c89792e50172006c6ad87cd0172006c061869d008a527c0bb40458172006c022817793ca0672022c0b900361a74061912f12960d2c11c8237008a0c84025819d0ea60604274808103da453c115856b299d011605c801b01861a7413081c1129608e41a58351225e06b402581eb25d60c240ce87530172006c061869d04c2087410d912f2b760df428084e309d21aa425d804526ba1594688401b81720df43c5801b054a05840bb82352496038c1d38dc7289217dc13e80e7017605f432281e500e629044b582b30abe5aba0bbc2a50322006c0bb88a281973cf40658f2b029e39da0bbc2a5031a2a3c05c82a5031a006c0bb88fb04b62acc3e682a5031a33d487a885d22022bd498f921a84b716b41ad4177803605dc451425782c2250c12b8237030d095e08480db031505de00d870d02ee0b6c19287e7054a16bca0480b9031a22f47f7858f11ae404c1a384150036558417a829314820a4434183a3038e096c77a80db1e3a095c355826b0ec64d6c323900c874705dc15287e705b622f419285af281202e40c6801b1b161e8446b8a0114d10b6e05c837d00361f9c15287210f160f1498e4257958229a457983b90ca654e443141778172006c1be878b037a05dc380831b1c0a51d4b558eb70acd05de00d88a30172006c152817702c20df43f39409117a16bcab083a304ae512416d868c87475584386858f0b5e06f41be912906a20b3c08d811301b62ee49ef8a1501f6533c468876f08be18b216dd4cf148105de0b083a302ee1f9a152c01b01720df43c582a505b608d4037839b18650b6e00d88a301720a941ed801b09921f643e882db240a19fa16dcb29170e2e0c16d8b428cff19fc3648c6507921faa33fcc3119ae33645d186ad0f6d0b6e16d8b0689930c5c33f8291099119fe18b8d6b037a482c9ca86f90e1608e401b80f329c64ee22cbc34b04721e122b3c8a3099355843868d6b241605f41498081148207b49dc43db8172006c14782a506160e6417ac37d0e1a34e4ab042a5833a006c71580b884d328e435441af800e047200dc60919ea006c550801b017209a41528567035e2acc11a819d2496038c1d3827d03b23a3c4c8812b1a790a9600d8269035e0c8415287e71566067405c82352496038c1d3913d11ce09f48518e8f0dd50a96134801b035e2acc64d8269075202e411a819d01c629dc13e811f03b226420d7c0b907b622d200dc269003602e405f8753046a1c7c0238def03aa063455a837d226a0bd464d80b9017e08d438f81af0ea6042c1b0828b054a2124abf42f58ace515411a8c6f168633641b082a7076a39040f3885d19aa2904ae486bd0991006e05c8269046a1c7c0d7818d156a515405f875302160c8433f801b1b1e1b8c2cb890d1669006e05c80bf0ea608d438f80471bde075455a818d02be0df43c58ee7075224fc00d8eb70dba257c8b4827d0f7e076410882f501f6130485d954d13223e3cb168caa8cff057c1be8c6f06c20ed42cb885f0dc621246c782a5051224fa134c26919e915662bd90610cfd09a664d8ae30d8e156405c80bf0ea6042c1b0944b2da6217c4248ccf12321b8c87c87cd04d22604632955718611b1e57182690172156405f87530216512cb69885d10be21844268849103a333c0938919130e35143a581548b2f0d843ce83b48ab315642cb8cf50b4a56e448e953f06c2309a2cbc59701720df44b48d488b2f156467a8d4515c6) (q (ReplayFast.packedGroup 6 0xaf407d91cb059d0f562d984bb0a9a0f521dfc1150322077e192901c834b228c08ac115022d06261d684c50f5d06161a8828f0909045614e808501c60a7404285b303221fa43f38189022a164c1bc804d09ee0e9c0b08a770e8a481c0c296af0d2e077c0d241858e161be40c283ad0f61062614e808501c60a7404285b303221f9c2d787e906f2357c02684f702c21edc19283bf03111ede2d987e714ee1fa42c98379074e1c34ab089b9145655ac12689d30f6d070e0e1956512791ede1a88293075a09fa3d7ceeb2d7e0eb23a2c351188901360c8804c8677130c0b0858d0be611c419d472186da280a38cca6d14be29aa32bc0e3074e458448085f784fa44f489d864306b117be1f38058802f038c1d38161046a0dd400b80c3289217da0a2c8372a8101360c68145009a2b8215ec3e7056e477425284711446550435097190bbe184408d81130bde0f04a624059897615ac80184a301e620dc32b8468809b0a7404280e3074e05842d6805929e204e40998607056e0f44128829d010a016430386c9056e142c0268d4b05791b2611a837511bd0af630382bd005246742c6824502360fc4238954122b50af61f58045094a548c234404d80b216cc3f480f90b1a046c1f8915b009a0af480e43d58976346482842c7a8ea09f2143c04508cd051608b85b307aa0b1c1bc829d010a038c1d3947b14ee051414345b180ea1b22163c29d010a16cc02c81fd07a90ade11d8fd084a3130caaf42418bc6177c3a2408584a21c8405180c70f5e0e4c04e8dcb105223c42c08117010a1c0478b819523fe2bea05acb470b6a2e32042c1170a5a0db405a809d0b02021418582c7276e1c347268ae6810b02d427b8143013a160408b84f70b663d9c08c88a30fa20904515808484830e4c6e5882911e247fc55c873b15f104660ca8ab70e762bda05ac1170b661f3405a81191456090208cc0b50f9a045c27b85b3023209063ef893682330c2c147858d06da1e2cab0870d137255ac34186911c3a55a4164811313d20464705922d00220904011897e823307a40f580210bda11cc2d885e6816b1f3429684f70b66050c39f8119016a1f7c3df85811bbe2d2409587191f5102d627b81431ece045c2d98a2b010a02d208ccb450b6a2e2a05ac0b50b6a292a05ac7b7169102169ab80b5291604649ab836d1146558438689b907921a4424c849f059a074c15b84f10a9a3f7c04247cd8f9a1604367889d022e09e488487d9022e4c4c52947d99c9a1e523e6c27916ed1efe27b8143168e1ede095917c8e7b38ac0ce43db86ee391a19cc4b519c90b1e08583930b3604a44d4400b88f2002a128c721058e1c843d780a3032a094419c873d00b214cc1ed899e8e7b16042cf85b7113635cc1cc828f06164d8c5744339832a2b9c02c859f0e7a55843418acb15d212d445b425180b206542d587bf01865b443db83390b020e4c128811f129235ca19cc527098616344d684c30b56393c376833912f91efe53c87b712ca267c2c0859f183e16da3dbc0590b56200457347b38d5a2de23d7c721018e065452947a7a2be07fa3d0c58114b51e762c08aee8f2b291423f8a5a8f0f12d45ad476b8b0211fc25a938c8ec7167c00f40a3984a031c051872113f61c0478b8b25032a1d8c2968a8d032a27ec299876a8ec731542c0859f0b6e1d8c44d831907320a3c9b18a948ed7251c5444763948e2a4c8188a848147031c3908c530b662c94051876b0fbe24dc0ca87628ed727ec515878b0a6a0654ab086830d221d8c1cc828f061620bc011897f270249e43c18a9515124d8c25a8e628ec72a149928a94814727ec5928535032a1e343b585812dda1d8c06196d1185a1e1c0518a8c8f0f246c44f881d113a44242c08e6f06521e6437187951c391dae13c8c548ec7308c5374755895a132239dc1290a6a1d52395d40d129d028e0518ffe810b197404284688e43031c08b8e4d24a11c062c989be8dd717acabd46e99f0240e427f906a8d9324ec455935a8a4b15c429246c781f2556a346c12b0e32140a304c1c52cd114962c689ff09e5028e051867d12fd031e0638f1e87b7251c56543718aee53f219dc3f107de253219cc6b70c86146a063c0c7031a2a7206fc0df2ad9031e063818d15150a167b38113020e4ae2063c0c7022e0a141b8853514560de41ed947b0b2606341d5816112ba0ee42568861103a0cec1478e8d0672516c08f813702620554303810b094e1ba438682cf276e0c34017433b877221843fd881d10be210442e884d15c22abc19d8a7886e30f6c142895d095a0de42d783ab0f1a058438695611372467430495270d1a1a44239811b126a1bb4292428587b60a140c683af0b661d1c3f491e11b2e19041d5878d02c20dc41ba873a86e314d41d785b30e8e1fa46cb8713070e3eb4390895d24e61b141b846098b261b22142c3db075e16cc3a387e905090f6e1ed83af0e8e1eba1edc18d0e8e0e1c30483da8c5b160436746098b3a2ba2063c62d022e031c51580c70c121b1a364c70d2ac2130c170915a8c130de438087cd0f4e4784a3d892c818f031c304837507561e341d781610b661b243f491e11b2e1904142873a8d931c843648581031a4694432885b0dbb1b3c57042298a6608a2304c6090d8d0a168f085af07561e340b0919d08e20a12304c0c7031a1b241c387211f5a) (ReplayFast.packedGroup 6 0x25f208dc28f07360db44e2918503e207bc09a80d90c0e00d208ac5bd0d65036ea9382bf2a8d024ea65809325fa184480187c6809b0eb44be4017822e0a7404280170099035e2a5952480f302040f28078809b045c026811501b6035c3bb8a0681af0a74042804d0f6e038c06d8a77022a0c3c383811b050a53141d3831b2a3e06442d980d729be09cc35785b1026e054c3b081ab0a8a0fbc41c8bb5173e2e941a38bba82a70a7404280e301b629dc02687b70b62045408d8137074e0c3c18d8707050a5314a8f81910b66035ca6f8273031a59941d683ef09e20aec09d8acd14ca14b4743413bad0e13d437785cb1ac104de1f384bb08c9046e3bc88dc81b7013408a831b061e0a7404287b701c60e9c0d2813701b6179c3bd863f236e19ac0c585691c9d036e14e8085009a045418783a70f6e038c0d281370b66064406b87e50e0e046c18d818d02760a143be80db1e1e090448081d300d207ec0a98a670a52414209dc29d010a013408a830f074e1edc07181a5026e1c1c08d80d7063604ec48989d103160a0407980f922760f5209dc29d010a013408a830f074e1edc07181a5026e16cc0c880d70fca1c1c08d831b02c204ec256818503f612d40a941858b1a0ab415d802f1eca2f34279413b8b66064406b87e5027603dc823413b822a01343b3829d010a0c3c1d387b701c6069409b85b30322035c3f2870702360c6c0c68161030a04ec0fd86e914cd04ee156813a830b0a7404283a7009a1c1c187811b063605843a2951f027659740fd84e107b2054a09dc2bb005e44aa08dc58d07e2046c51c955509e504de2a583e70976119423384a10bcd035e026811506360c3c14e80850f6e06342c680e30e0e1d1c1d3817302c2099c3c9878b06f2228cab0896913721a443b987af0ec21ddc0d288fd112e036cb32835d005e00dcb2e81f30216035c03c80f9010604dc09d84b502a614b47a1413b896a343a09bc13b02a6299c294903a81af047ca629473026e127c24c8db302a625b410185d9117e204c06b41538df22ed209bd47301f612b424a81370b7614b42998acc826f227c40e815302aa1bbc2968acc822b0a74042804d0f6e06340718707074e16cc22c8525026e29dc0c29425022a08448f09469075a18249e8939d234108462d7878d074e1c1c07184590f6e16340b082bd0042191c2638113050a0d0caf092b109e64f44249821101f50af69ce945d0c120eb43dd958a822b0a74042951f0686117cb478115298a01cc3654137874e1c1c07184590a4a04dc3db858d03221f9415e82c706a20a443a2827d031607942b580210c0e027a163c3a70e0e038c22c85250f6e0b1c08992b1059a0b2c1a1827d050646e43d842c781c61af49ce82c68d7b0e9c0b0920705960b24160823b0042020439f452581c60a3c35e9543058f149401042bd857a492c1a88343058d0af615e87b0826f0e9c38380e308b205843c58379114655844b489b90f5e23f409b835d04760084040945d0e1645fa22cc58d07e2046c0e684590f0213cc26288228f6f14fc12883d08f633c3c3bf42c7a8da0b1c12094648f5f0a44323478187e2046ca8c955c8e7f517438586b284230e9c13e8d9b14ee08444c682cc8e17079c32d822a8dfb108c86146f9973e16d45de46db8ac24eaa32bc35928a117de079916a8bdf07ec2a282710569179e07183a7120209f431c823d0d6507ee82c81fb1d4d1516753961520b10f4607183a729e204e409983d10a4b181c15b44db810e2fca242c28104fa18e41ac445f86a20d0c163445986a20d0cab443d5a28e4ed2163d67f28d90af631c962b1fca3c3c359878108be11642de41458942087c163413783a61bf4a3a88ee822b545c06d83512ad1036e450951680b308f4141405186a218241ac404d853a0214071829d010a045402c804d09ee0e9c0288a770316195c06d873f114604dc08b855f074e005c2f7413789ee16cc0a240db861a09d2028c29d010a045402c8201009a13dc09b82bd0f1a47846cb86af0d621d0437d811709ee1d0436d94451472060c2d983a702c211e42c683d50bce149407f898d01b61274275854d082a014215ec117009a13dc14e808500b216cc08a83d5057a14b482842bd8b1a04dc39f9665074e153404683e70cae11a40e188370b79070e32e8663006d01467928ea700a240a209bc1e31b3604dc18681310476070c01041a5a2c217dc1404059853a0214071805914ee04546cb819125220a7404291e10d5e013427b81850d621e344ec83a722ea09f41a1823b034a23142a241a5a88a136c3a04059853a02140718117053a02141d382bd031615ac02684f70cae06940c881150b66005c1ea805906860a0c8ec913b228e4e3c0a2cd190a9a3e8c86384ff21d501667b384f7074e005c1ea818b0ad6157c2b4865702c216cc0a2828f240e1214350942707de01642a64485848a46ac0f780f300f105162b584f70b660c940a28351050644ec8a3938f1a3215348484145828a51b4a8083ef200505162b58145200646ac2749346857b0af408b43bfaad207344b842bd834a045402684f7053a02141d3801707aa0af41a1827d050601cc3229517268a04c430382b701f60f04363916b0076051416642bd853a021402684f7022a06942c6801707aa0e9c0b08657077e0a3c09b8131240e091430381452a5a)))) (q (q (ReplayFast.packedGroup 6 0x1a32122c58d04890c2e1d093f286130db43e542b38a4e0aca16ac5e311150b3605d86c88347167c0d1427b8146309a042c29d010902de05b867e819309ec06442cb8f1641820dcc201200102b60b18da2806700cc0dc40ab815a000405542c993da3eea163c3432b910af63d98b2485633bec8254293870e2caa142c37f279e1a4424d4279967247fc0514241850607c41ac41cd839a2ba2108c4b519b9080e4f08ae883fb0e9418441fb83f60b9c9ad41fb85ce36020e6ce2515c90716145895a831347fc5454185902a494a0bdd153236e11aa0a9c57906e1051e25a8aca825f1a0c01182e082370e145a3411991a62fea089c4cf05c1036e109848480df3e0482884fd20d501363c683a901ce0dd4061804d2da224fa026c375046a030c0d286c904c63acc0978020802f16cc14e8085002e013408b873d06ea08d41cd806f01865b4480c40b58716007a053c0451b19013608b8e4d002e16cc0ce829d010a0134053839b0719029e05380b501b6044c5418a810b020cb453d411381b6029c0898afb0b0211fc471885b0d9e350a089c0db016a013418c80a7002e0a7404281132b36268c10891090e2611fc91f812915dd044e1cb829d010a0e6c089858108fe0dac73788db05aa2ac2089c1130f3a16d455b4113872e39bc57740db816a044c541829d010a013418c836d02360a3c06d959b0231046e02680a70e0e549c540858114e6376c53a4113816a0134a70829d010a044c31a872f01b600dc3c8811a8227167c02680a70e0e549c08988b91595044e0899693156e14cc25a872a82270a142998ad0816b029c00b80b5148a1e840898a5a816b02d4147804d06320db414e80850e5e0d5406d81198e0e51b206dc72f051e0c641b6967f0a7e46a205ac017014e1e8406d80b502262c5458685b51639044e23f88e310b61b3c52a40b5816a2dfa06dc01701b629142ce804d014e005c38395270f0e5c5452d40db802e2972053c1171c9a0134380801724a1013602681168127131c728404d809a005c14e80850b661634726819d0e42024c33780a70a4e3464b2f82510986598c0fd91391e4d029e02685b30126029c2a69050814f0a74042804d0b66005c726819d0e42024c33780a70736228c06d80ef01e603e48b594c1047a04647938112823303cca5f80690bbe023c35086c681b7130c14e8085009a16cc00b8e4d033a1c84049866f014e0e6c1b683cb1146163406d961d0b561abc3e3907b0e1e0fbc72784f30a120aec1ec81fb173e2bfcb4996ec81b70a740428093009a16cc00b8e4d033a1c84337839b06da0f2c06d80e101e236242f781139306411a06dc29d010a024c261804d0b66005c726819d0e42029c1cd836d0796163406d866f0b1a12b407d80bd130607ec0e986230c423cca06dc4c30cde228c00b829d010a036c08c8007022607ec0e986230c420aec8ad41198cde1fd42ef811303f63d94a35966a8227228c4aa871881b716ec44d9101050215143558b0b16064f944a04093853a021402685b3002e39340ce80a707360db41e58721034a0f9c25d80db02863d9c02280930a4e0e3c23786690c26184498c4093809a414414e8085009a16cc00b8e4d033a0e6c1b683cb01b6069405381431ece011425d83e70e42044c049846922c215145324113802e0a74042804d0b6639340ce80a707360db41e580db1146044c2c0879d02321e82089cb810b6e35cc0c2889c814f0e841b6830b079501e640780a680a312ec351404d9c9a16cc6af8017053a02140ce804d00a201e414783c907360db408981e306aa171c6b48609028e03846c44113851e0e6c1b681a52d1e08443dd87330e6e54ec30380350042073406c40798b660a7404280171c9a0674026828f07920e6c3ef882f03c60d540bd85c680a30a3c1e4839b06da06941208fff1292054c35783bf1b9d01362d980171c9a06741e4829d010a0e6c1b681a500a2149c0268d19028601e41f384bb1ece09e4022820908ce11bc076916104fa0a041a8967f031101361e4839b06da357c26182411c9e013408981fc834b08ec06e84730166027a097c0e111f9014600b8051053a02142d98e4d033a0db41cd83c9028601e40a28279034a35cc2a885810f3a2adc0978af6834b1e840c291f6828b166c4f940799ece357c3ef95610e1a0714341882f2ad20b2c1648023058208ec01080e1034a01e2028c5b3002e39340ce83c9053a02141cd836d0b1a357c261824102a60a4c0fe81130bc60734304814500a20d4c0f28e3f08e617ca089c1530226199a0fec15307360db426d820301de020407982b1056e38fc010898900a1044e0a981fd073612eca93853d2a8e1bec104825102260eb41ac8d9085270a7404285b3002e39340ce836d07360f2412081fd009a1c3ca9382930b760af42cf85b7096a5a4a15ec7870b750a4e00b889b113a44140c282930b02253c55b4293a5420a162cf96ed156e1dac5554185a2121e52026c153030a599402642419abe1f7cab0870d0d061a4401181c5105e55a4165835d022608ec01080e101020794ad641c5aac21a0c01189b906a223f406e80e10de105160e282250446184c077814484230a3c1b6833484070db41d484db261e08ac0f282b104060a4c72183ad122d080e0a983a901b20d74398827312f906161d487bb0e62195a0a9c6b10e6a) (ReplayFast.packedGroup 6 0x4f02098c1170222037c396818d001a0a7a08dc16906b9044606f81170222003639385ab02be1e34261919d0a7e146c23884731c2a00340c0864326c2391a088c18d0221046625d825a822304440ae811b19e605741b485810d9e226c44e889f220a442440e87990dc604c423f811701be0574587811906622e3c49c8203021601f49588bf482631604367889d221211fc587809d17a9046e088815d19e6057408b80c106d20dec2c086cf113a44243cd8683226a1b345a7411181be1cb40d540df8222037c57241118236037c08b818d06fe391c08883611372057c3c6813102f20a245be85ab233a0ee4238847310ca1bb40c0885b096638520bcc0df031a04441b0813107762494254811f02f2149c69f830319a105e6088836112de219442d80df0236063408b83bb071259241bf8e47021639542dd807b054104c6a418b748223092c06fc11b022205e406f8117031a257457081b50a7a051a06fc11b022205e43c9818d02ae038c53b859b022e257425683b9090e21742a88887066a2abc06f824d026209120dac5af02c21e34261919d036a11c423986ed06764d6c94c85630c86012a0bcc179022108c60ae8abc82f3057489641118b6605740ce811702f208c4088895d0513030425687870db211cc1e78b708223046c1bf81171c8e05e41498231022248340608289034a257c010895d00a21e1a144c59b022e03044ae83b9090e1e1c592885d10be15542a885570db20e1c4438335167e2c4c1d295f70512054a149c361021614d408b912f0a021b8c2569127052616ea118c23102f10a8608b84ad0182467a0bcc17902ba2d3a0bcc11b022e0dfc0ae91971c8e042c4dc80c10a6a5c440bc811106fe26e4906815f02ba1e3467985ab0986467423884730dda008470a84e3147a43e465a8fff1b9e4b9c37a906682f314d4b88811702ba24e409496331032206c40e832906660e4c4438849113e0aa436793890dc6154410885030db21c4c2b58cb5187205e48dd4293913a0ccc424960684630d8408b811b01820dfc723810b0a6a0e241a991271caa033c256942a83b71b6423983ce823708c40c681db02360da4118815d0b660a4c150845f07120e144b18b4488bf045c06083690b0216541da832f10be2194341910910b61e641dd86e3003e16e429384ad094e15c422f952716bd117e2d584a9023e147c39a8731040d0a862c0811702ba16cc5aa89631972253c09396ed104a15bc2938533221212b44d98ce28527076c08d8369049605141498581022e1b3c48385b916fa149c68c84ad12de132442f4293914e1ffc7e58b7483b708c40c6811b27da23943ff89eb02ba0ee45a7411b8462046c4de815d0236341c1b085b30b3e390449281db1aa9046e118818d054206ac1b08231022e05742d9829312c6046c89384ad034a117a08dc38902350a4e1498361224e12b408b85ab02be1e348ce847308bf0dc41e7d5470a7a0f9c4da80451b1a0602149c38905250a86118818d05410f2e410895f11250a860d5829f96ee39046a0423184622b9214dc1610b561e348ce833b0ac6459c08586e3079d0a362c089de8497057467b423195ce05749f688e50ffe0ee455e41db92c6336a0d5c15d19f106a6928815d82ba045c0c881950352030c02689d503b606ac118856714922a8c72e8a968357030c0ed823506de098c34a825d1d6601341cf87d51b4206ac3e38efd2af2157c2b58007094603c4a8b4231832a06440fa8117035227541e541db873e076c358829a835306a408b88010b560654570815d022e04f43e8819503220a845298ae50e762aba0d4c017032a092c4b281a90ace08c414686cf113a30ac538428d802e3262118c2310353092c4b28195079616041b486dd0b02092c4b287d5022e06540ae819111362274882910908fe1e6c3cc87950d061b8c4a7858d106a29cc77b89851e2656643948313068207bc916856925ce1dfc86e81a88497005c146819116662f8464f8c23002e3272118c017193d076e11a836f229a5b44757415d82ba06540428a9c82bb076c0ae89e7022d05764fd81db100216ac0ca8ae12c1a076c0ca89fb0fa20dcc3d586831ab6294c545815d013a0e4c2aa8dcb15ca29e4412963306ce08c442095f7053e092a0edc085032a2a740ca81db051a2594570428d83220f2c0ca81f595ca27ac52941db83220f2c2c086cf032a0f2c2c0828d0faa14b444e910908fe076c5238a6f2dda07d454241db913a442444d884d0faa02743ca8da103ea290c525812b03b50a361e5819505190f2e0ca8ae6851b160414683ca841312ec10442038a5a1a3a0fcc63f060906860338140805b03bc0164157822e031cb5186cf0aae15546e184ad040616bc2968ae71516051c302838707ce2b94b6983d910ba217c4308a79108620743fd8231034257dc0fc8aaf05121c4c06f8d9702ae047c09881550c0e0914085879f2e31080e06383610b36080a22cc387003d0f6634e91488207030c34e837d226902f608180bd02390f56a41891506be21521e5ca59013a2a421dfcac31be62be21c6c38d16ae4e6c683438d9c8238945c443798ef23f221b8c4b51a250d56b0c86af0f090d4e2cf83892c910d262c784ef185213aa101c20315150d0e5158a9c83931e341d482cd01ce07241ee86830d320d24011911a81b7185c06d43358a62)) (q (ReplayFast.packedGroup 6 0x219442d85bb0a662d6a0a2c09d16c65a9209ec09d0ab602140d280c10ea606044af810b031a031c03c8111013a2e04ae2885d22024f143898861103a0d84a9f86ab010a2dc429696eb02aa2cfc08f8d1680f3031c1b0896f10ba02742ad808500f205140ae813d0a7e0d3492b82a6827b02742ad814502ba031c1b0896f10ba44042cf8079278a1c4ca9f86ab010a0e24b2480cf0952047c4928017027a334465f8535096a0f5a0a2c0c706c2167c4928e41199a02742ad80c706c225bc42e91010b3e01e49e287132a7e1aac1c480852c92033caa884a9023e0e8468b8181058e391a09ec3af0712567419388ec80f3031c1b0859f0712592406784a9023e2494720809d0ab6021403c815719a6049629f815d07421cbc9519257133101e604e855b018202142cf80c706c20e24b2480cf2aa225bc432885b095204944928e41075e002c13385b30fce055c0ae96b9003e16ec1b882850ea643e49e7862503021b8c27184e903e601e2063c195018d04661e48fc881bf551ca7d9526818f031c1b4813d01be1e4c2ce809d0ab605140c48533018206ac08c8cdc835702742ad80c1010a06942ca882102f2257c0c0868300a208448b14189827a031c06f8369028a16042ce809d0ab602142db89f9113a1a0c88487990dc603043d2821102f25c545fc4145813a156c04280c1028a27e4341868917fe05e61bd9134818f06340bc80c719f202742ad80c1027a1d4c085818902ba2d3c0d5853319b906ae09e859d2e2232d20c4c59d013a156c5a88cb70f725c44b3e85330dfe1e9466f4179818e02742ad808502f233e406081a506fe48344dc87530dfe473c0c08691034e4b9c01b8cf30a7e373c20492a282f3002c04e855b010a16cc3f3814519f2013e06081a505a6099c14290f9279e1d4c31281f10dc613a4271895f0302013c03c4145813a156c29a85332c8205746714079a16e3c0c17c8f29012200c403c81e0818f04f404e855b010a5bac0638cbb0206063459d939b028a32e2063c18d0a5a04f404e855b0b2a005c04280c7034a03041e5814516ae075c37f8753021606043e28afd0f4a2d2c25a807d237a16ea0a2c09d0ab60304901814502320ce20a2c0c10dfe1e9410840c7827a5bac2968017001602742ad808504ce16cc3f3838d21f24f3c6ad828506fe075c371862503e206940608e470302138c274804f1e063f9c17c90b70062183c1f240a38dc60742042c179010a031c0a281ab2b8a028c42e9101031106ae0d58c3883b70d846f941b595ce037c57241ab810a06440a28085018e028c8ff88f303531ffcae28abc82f306440424145813a2ba4051c18d010b02140518a52810b065404280a3028a2cbc04e86bb04f105160a2859d014602740bc8195169d05e61b082bd2a7d05160518111813a2de2051c0a3028a2a2a051c1450222028c2cf8117013a06540bc81a902ba06ac1b0868510ca54fc42d809d045217720d5c195187106a60ca80a3013a30ec1b089b72a7d05e605181699c8230e20a2c1450b0204441968085022e05a454e8c9902ba06a20b4c14502221604196811706d205a48ff8ae103ea0e540a388eb0a7e1d520b4c581065a167c0428117032a05a40ae89a504220e520b4c17919e5044604e811115d105160d58169028a2b9c042809d0d7247fc5708a9d0d5a23c4479885b0ffe1a1455e960d15ca14d4b7181470a7a43a41e4908a835705a404e8ae882d304442cf8085022e05a40a2817902ba28a40d4cc8323fe14cc25a96d882f328a464c4169832a045c0a2826d02ba1ab41088cdd27ca14ccb6c414582521fb2088c195010a02740a281111942045c04e868510ca216c0ab815d045234520aec0c10976076a0abc09d1a85051604e813d1c82328209ec1950223027467d40df8b0216743fc40b79b9e147a04ec017016e2a7405b809d031a2cca04ec0b70222027408b80c901be0e240984111816e2a7405b818d1666027408b8103027a037c05b8be106c6520c0a240df82ba02dc63b409d816e02140638b3301be02dc051808502220272098c3c5193d027605b8a9d022e02dc64f8581013a003464c40df816e028c06f80850222167c1c380b7193e154c64e41118222021405b872d1539044608880df010a045c05b80a3026205162cf8e37016e2f8464e8c6d19320d8c4ae87390b5612a425a811f2176320a098d63b220a21743f888cf07aa2f9a088c0df022e021405b8a0d022e164c1a18c9d10422574256850081bf02dc0ae808518ed02de0ab8117028a06940988169022202dc570811701be14fc261829a816f04c40a280df03f605a40ab85810916038c08b81110d9e0d1c44e910905461a0c53c80b7155d055e0a280df022e04f40888ae6828b044406f8117026205140ab8ae0828b16bc0b0878d0289055e0b481570222166c29684591515055e0bc81310b5e05840b481170222037c3c68157028a2bba0bcc131022e181406f41458e4e051473640b7816e29dc06183c107e25574023826082d304441184145a33a14fc23886e7253104c60d48111831a04440988793022e030406f829d001a05140b481790192046468785330afe007a0bcc1450b02045c060836114365b4c00f885f0a4e14cc88487990dc61574687416982620a3408840c987521654060837b104203146f58235226a257c9cb827d0192) (q (ReplayFast.packedGroup 6 0xdd41ae8e3f1aee02ec23f44838eca49ea23fc3412999032602680c888bf09ec0f28e41077d002e00594808383002c0e04459801656f200dc00b00350fc60058d6e87cb002ca3843d7801658f21eac00b2bf10f3e0058c08879b002ca2a43cb8016512a1e2c00b19a90f060058bd6877f002c59443bb8016318a1d3c00b096d0e560058d348723002c691438d801634ca1c3c00b0a710e160058c3086ff002c66043738016305a1b8c00b1a790d4e0058b7a86a3002c695434d801633f21a3c00b1a9d0d0e0058d508677002c5ae43398016295a19ac00b16d10cb60058b348657002c5a9432980162e0a185c00b1a090c0e0058cea85f3002c67042f78016340a163c00b19210ace0058ca28553002c63d42a3801632b2150c00b17e10a7e0058c1a8537002c58b429380162ff2146c00b18310a260058bca850b002c5ca427980162c1a136c00b1759096e0058bce849b002c567424b80162b62122c00b15e508c60058a688453002c5e042118016351a102c00b15c5080e0058cce83f7002c5e241f580162a3a0f9c00b18b107c60058c5083cb002c61e41e1801631820edc00b1935075e0058d4483a3002c5c241cd801631920e2c00b183906d60058d1c8357002c68841a98016346a0c4c00b190d06062d28389024e555c8eb832b2a6505e652e96c315e105767a48f5508363d320abc2352bd244d205bc739016d055639a949c828f13b423384c702ed05161ac8282827b16243eb85d482631e3c3c88036824b160c1c28856822f053c7c0411187524d32080c6171591036619f8f68818f1fdc44240c58016304a05ac00b16e5028e31c830a813b161c6b64085810a423484940858dc622a4846909480f3081415980790e0a10bc85a407988765a32028c00b04f631846258c3118c6160c1e6404f801633d200fc1012d79005e6a4800b802e007c0058a9c803f01e400f85330a5a014405185270016013c56583690b02045c005808509760f9c4d988db11ca1ffcae280c72a4e027455e87030de60e6c0c883592b92294a051c00b15cd027620196d680f3007c03c852d022e002c37f8533018e549c5654079803e0146005899e803f013c2ce807900a2045c0058085018a007c0c88130803f014403c804f018a1674005808517b202d41c885b501b2007c1d380e329e2047c04e8e132a7e248c4c8409d80a2013c03c80c5016a16741c8801f010a0e9c2da80d901c653c408f81c500162f6408b809d0b6e37cc1df889d158a44242c684c30a7e028c3cc401f8016296c00f8a4c81b3002c577801f157d02d62ce800b156e02d455440c581b216743c48117001602140628557024a0e4414585b5018e04441d380e307a253c408f895b027a0d84ae2953f1322217435581d92a9e214209ecac309860fc437f853f2ded031e0058ae0818b167400585b70352229a03cc051001601e406380c480f3013c02880792c1a002c092932515c904960058aae818b002c6b94051809e014406281250322167408b800b010a04c652d87a106d227e42db8683113a44243ca80c32299049604280c500a2013c2ce800b024a0c4c9b8889b018e16da092c04f00a2002c0da40c580a2013c00580c503b6031e2c08ae680a3014406380d983220442063c0c7022e01441b989b9010a040c027859d2b36073c06c889b0b760214acd800b15c229940a38a790a7a120a06cc3970f160e8488291012b921ed4490835106ae08f438981f101b2012c97340c780a2064408b804f010a040c028960d018e04460058a52818f002c042920302524e6cacd949714fe073c53586c10e4a0bda028c0c7010a002c02889f515c1031e08b80850206013c2ce800b013a031c37f80510bf6073c06283612b8a54fc42e88650d56440442d86812d5a16ec38992e7028e29943618a790a9619640d88fe0818f002c04e81cd018b002c55e40798016498a028c00b24a1013e04e8ae9001702742ad801700f2002c2968533018e14d40278111024a16041c580512dce0312092cca702ba3222028c085013a156c00b8079018e002c29685350a66013c08880c1034a1654410895f030201444d28c8882230304088815d1905044664287bd194903165f1815d17b9013e654815d1915002e06280c7009e0e2c0058079002e04c2062c04f001602742ad80c1010a069403c8595002e06344108deb079603140bc895f03024e5c34181e5027a0a042c086ab166e52e4638404f801601e400b809d19621604027818d0289013e00580c7013a156c2ca8085031a0f2c5d98110801701e400b818d16660494042801700f2031c0aa83632aae31b42ce809d0ab6069406087530302257c085837f1372065400585b3009e07bc3f391cf0d22069c5098d5923a9055604e855b02062f82092c085013a156c060875312be063408180c7032a01e400b800b0b662fac59c904f0b3e38dc42e8c73220a013c87b96c30fce047c0928ca8828b065400b807917b6031c04e8b1f167104f60638079002e37c444e910905462cdcb768c708223031c03c8017013a2ce43b18cb0818f005c0ca8c7700f301e4063809d0ab604f40c681110b3a5714432885b028a13dc0ae82890b7216ec2c0853316c1051606381112b8a219442d813d031a01e45b8862d16ed04460c68079022104f603c80c7013a156c0c6813d09ee057414481452b8a) (ReplayFast.packedGroup 6 0x38fa066c49d019a041c985405983360064107831b01ca03ec24e80cd020e374c02c85851c05041e04b84e52219039650e827701da09c41ae838104c20b8430d869f0b0a19dc70140e38326013617791b701ce026423680ad03ca144428a846f00e6058c8b9804d07d60fa424e82e101c604cc0c380e5056d038e17780ad0a32145403987f522e646dc8b8916f027e038c2ca8e0302e211c41e18377006e0c8437087830eda3b8c1ab40e3820e1e0a056c161248a463a02cc4770cf60162026c1e5236e039c04c846d0a2a11bc0b182ef00e645cc02680e3031a45c409f801b032a02b407d816d1c064bdc04b8180815b3b8c13b827106ba05bc70180ad0cee0602071d1b701ce0264236816305de01cc8b9818901f6038c82b810784e2041a0c4d1b701ce0264236816305de01cc8b98039090a0bbc0399171027e00640668235020d06063f28356820f06741e1967b06b9026607391b70132041a0b5d72507e9041e92b82ef00e6058c3fa820f009a07940ec811f2602491409f810700321c4c28b81810312293c569816b155506260cc858b0baa1d8419095ab0bf1060619d81b506fe05ae2d2944f23ad058e073804d03ca46dc177807303b2554c3258649054a041c2d692e8820f047c09f81070a3616642d3833b036a0dfc1ea91d7104e213c16f82d903520a2c0c4831903020be2073c1e5236e0bbc039821503ee4cfc9a281631b4e157c2b685a70b5a534c922916f249a09640b580e71bda0c92073c01b0736039c1f386a707920d5a0b5c01b0bd2177c191954509de1db434f835682c7130c0f2404d83ca0bbc03985ab02c605546ea804c82c716ac03988bd0f4e041c09f404d83ca05ac2d582ef00e605543fa831b009a058a04cd2570549013602681930131058e0b582ef00e607941d481f50f1a49148b7813f0032058c083824704e238fc71382b9221a0672123c78d0752039c0b180190b56091c0ce83db1c4e03ec11e816d0159091e2d5878d01f6065c066849d0b0e13b20fac5ab05de0e7c18b943502aa4d120b5c1e502d616ac177839f286a1e3403983c907864fbc3e38ee304e61abc9c996250dda0d74922845682d70794177832102d636c4242416b8b561e340399171027e058c08387a707520954963819d1dc609cc0b580fa83cb0bbc0a181c983261212028c793053a1d1c23a81c90b02117c0f98963039207941e5838503ea1b943a383690f260a74a5789a700a2217c2ab8849048e24641d183c088eb07d423f818d08e911fe0c7819508eb0efc0e685a506d2079422c953e839306540fa412580e222aa026c3750f1a0b341d4804d046a072407383dd22d211d4357847f1bf616dc294819b15aa2af45738125155d14a6166878d0752039c1ee81c9009a45a43578dfb040911fe42c847e86d70d941b582928a4b0ea41d682da854b0a9429485250a6a3b022e5d05d20c61b0482245c7845a4efc11144c9899210b42108f928ae704a40958b3e84fb09f42b982808b77414c36090548b13162400d45b98b722e5c5e145b98d121a1c5c945b787424e7a2dac19b0b67065410245b1874226622d7c63125a5034680880d11e6d0d5e1ab8e090d821b0c876459f9f0241440a68f408b3b41e47c1814f1d5106a60d481b50e2e0dfa2cdc6971265164e2c9906f20e210dc83945938b26420c21690888b2710c421590848b0306340fa457f8fca093622c824c8af3030c25d82068adf0bdc0cb8ac28acf2944b618ad68ab719a41c7866e8aab3e9476b814b1eb5154e7c586c11f1915467c28eab029e420a29ccb9b0d5a2f22299c69b0a65129e33d84a68a6b14a42108ece8a670fa491c452d8ba2436a294c2a50a4a10dc20f8ec28a4b10ec21c86fc8a1b06b418044b586ca12d2152c2a51f9e10f421390bc813b12f404e4503889e3f62280c3750e390b3e167828f064913d61928dd7064d13ce487907e89c70e943a844db895e4932259c4b3142e273c71744c99f3e3e6c20b8f96896f187c49544b59da23f2a259ca17096610bc20b8ec289673ae421190a886af43c487786c521bd0cde1ab833688eb08dc058809f08ea3e720acc5850b52056439389971c2a49d44e4449b8b520d2c11a82390f924d3224cc715093112063eb848089330e2cb8344938b1225ca242c18d0409103600d821087e71a2482f43d18d720eae00d87e5056b005c2fa81f0849b1ae48324245a0be588482c423f843212120c8c1912e0a3a720c8ca2f0866109c80f418b8a621e5a0bfc5df29c904e673f8f8702a23cb208ad17f0229026600d81910fd2077c00d81910fd2365c39891e10c820eac3c68161031604e4a7880e301da03c404c9277040e1fa41e78fa721323b6419082af02963d7209cc18b003606443f48d9709ee063428c850d047e22f409c83cf0d4a091484c90cd21ce3b648048537064205449098f5d10fe0aec404840d1fd504e611f88bd003606443f48d97026605fc09c818b23c20eac0b086070c821e0c7088321287a178433e8667056a3d1211fc01b03221fa46cb850d0a3204cc0bf813903161cc48f0818d075a08fc303878307a20fcc41c824c847f006c249418b803606443f48d97075616b407780f3010e062c0c3823f07a208ec1e786a504fa4b6484c423f8fd2365c8f084931fa208fca1e44938fd2122e1e786a520bd121e00d87e888ff))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae451587ef135e06aa01dc01b015a171400a80ef01e616241be878b007602140438081011a063404c81a9066e44a412e89af0436164a042c03b015a006c2e2801501e65b440c9858906fa1e2c28e84c3066e5104131825d011e1e7c0da9587088a44349c889c905820bec8b7403b8076006c12a819715c900ee00a80970076033438680f3015a006c2e280bb01de095404285631fee011401080991fb2020429b86510cde07d2042c01b002a025c066870d015a17146c380f32da209541be878b1e46139c590825d057602148ec81aa812f0334386801b015a17146c3801501de03cc0c9825506fa025c04d84f0819b005407980ad0036171405d8d8701de064c12a819706fa55f404b809b09e21c243cf826104c607540408bb881775b442c4837d0f1600642638558815b006c00a858906fa356c2ea85a7015a021c04680991fb206a486b40ad8036066c12a88a31c71026e00d837d0352026c2b884c71fee011204dc58906fa1e2c27783370f3e098a04bc0bb010e022401e803f095e097404c8fd90cde08d405680cd0d7205340df904c802b095400d8589002a025c03c871b01d2026c27884ed01ca1e7c07080150036162404b809b12a6388c0c980fb02fa06440a380750265064600a8589012e026c4a98e2301ea095403c871b01d204e410b82592dbe366209cc13913e205340a78e7881c303b4130821d2c85026e00a809700f2162438d825501d2038407a825901365b7c099c191013103d637b933481d3156c03c40e1802a006c04b80e10136162403c871b04aa065c1be80e901ea17c42f486671c02503c05d93a681eb01e407a84eb0dee012c0e1863d0266026207ac4c526a2070c2e340e98b12558438681bd24161a4c27585c70dbe03d204dc0e10136162400a809700f21c6c00d85a7069e267426181b5272228b437b8f1511ea070c12c840510b2507c74a95670aa5026e04d80e1012e37d2070c0e1002a0f642c4801b06fa1e2c2d3899d098606d438683371382098a070c01b012e064c00a8255032e0df491684af028601d435484670e1a0a3c0cc888d048d026e2c48015012e01e400d81931c46026c0a380992652064204dceb504e205340a88e80812f162400d837d0f16026c07d85d10b7e455c3d48683012e008c26840b98c9618fc09f409b8136038406e801b002a0f6412a85890a76151c223813f0e36199c2f484770b7e21642c4801b06fa1e2c26880b88137006c29d8547221e162400d837d041e21640c9878b01d2026c2e885bf0395083e2c48015027e1c6c00d854704aa199c2f483d906fa1e2c008847701da17442df96d1039713443d441bf857a04a44db40b98ba21ea200ac01509be072a00ac01500360df405c81bf125502e600a80b90036083c2e280fb0f161a0c04b802309ce590a107c01506fa16243d481bf89d2590a07ac1c3045902e605c95610d06008c00d80151456228c2e296430f16135c273809b059502e605c80ed06fa006c0c99579016200540cb825d046a08dc0748013023a590a058c0bb016102e600d819306fa03d405d80b881eb03b400d85890326005412a80f50d3a040c1f392d701323744207813281eb005400d837d03520fb407a86f71c0219740b1822b2aa6458207ac37d0036162400a87ad0f5217141079642817306fc058d19b0171005600a81cb225e16241be87ad0f52006c05885c504aa03ec07a820f09de131c88693530195083e34180230036065c024811d09ae006416540f58b120df43d68683004644bc3c580f50576097459084e681eb16241be87ad0d06008c00d80f51b520c94280898f05d6032a058c015039616241be87ad0d06008c34c86930f52006c07a912f04aa1e2c058809710ea03b42e282cb09ce131c262817d006e101c0b1863f03863664193832505ca20120e5c58906fa1ea42e8801a802b137c30f8015018602ec27483f509aa1c3437b827304aa0c9c190825902c6072c107825302fa01d40654253a61a0a54175825283970df4113941900ee0b8c0e542738336006a129c25902c6089c03a82530bda250a12cc37d043a070c34994ac802b006c0c9825506fa03ec0cd825904ba098c00a81bd09d21a4c3cf821d0642012c1a781630c8601c4ae880e90032050406542719ea63cbc0a78e7a84b3006c0cd80fb0b12064c12a8235046e08e405c80e900e2058c12c879f04c2087400a425986fa455c6ad920f0e1a1bdc0e1832684ab4ea400d407980f211bc04c4247813219bc03c41f7896202620d5d0130356403a0fad0b521a6105c86141e5843e19ba0dac99d0f3e0d3a0d5c6c3202d06a690784b707e906660de81c70cde493409f418d8ae2132c7fb8020831312248ce4187890a06720c0c14307ca3dda0b7c14307ca3de20b6c93104c101f603e809882c711b4152809882c30b8490740338da600ca0aecd7d28a604fe23484b3013104ce2ce8551083e108c756410789864afa073c38b2306219a04cc099035503962b096fa81c704a40938ba0815b05740568f4f082e3d2a056c421015903362648f9f1f2a106c7cc40ad885a3d1a04cc197159501662d08498809b039c8db809908de058c02683ed0261013617791b701ce026423680ad03ca144428a846f00e6058c3fa820f22e60134071924522e245bc09f8019032e066c02c8321019a03ec13b82710706) (ReplayFast.packedGroup 6 0x3f241e4808d06490cee3a7833a86930c647e6433b89d23f1219bc04d1f56018c191c27706330c6443d42f9824a023400e8fbd05f2049419184511f7e1d3c7e28fc90e9a3f1c7da875b1ebe0534798874725890c8e7dc83230c6618dc7e38fab25b23ed2191cfb901e63edc07c8fbb1dd211f4018812504e221dc8aa82b684e300b4138812485f30be47db4307860e0a2a17cc02d01f23eec092801d1f7a03bc0798f0d1dd211f412f8fb905f221bc18cc8910515097e02e833504bd00b627b802c860f223c15b4027803a3ef427c84fb004e3f1a092c01d1f7a04947dc81af066d0bee2d3919c824b0cdc00e8fbd01ba05dc7db89ef1f7d046600e85311f7903ae0728a36804f0bcc7af401d803a009c7da84bf00363f243bc80b987921fa2013d2691f6a0bec0138fb706463efc7dd80b9115e45547b080ed1dd102e617d80eb1f720c8c7df8fbb01723f1c284812525dd02e61918fbf004e3edc30180b902323eec00e862729761d243628fc91f8a461c7e042fb8172009c7db801d01d63ee42278e8300560c8c7df86031f763c3497887da823300741918fbf0e8e1d9ca5d86271f8d02e600e80eb1f72113c741802706463efc1008ff501723ed49a28f5f023203ec2da81c9033a059c18c41199f763b8497740eb804e0c8c1fb813f005a009c19183f7027e13dc7db8fbb1f7e03ac786805d245e03cc77440eb803a13dc1918fbf0c5203ac7748f6110d647cc13840279f6a0de400e845b1d0611047dc8fbb0646138426f8f311f8a009c0a58f5f060e046417d43079d063efc314820110f90bee00e83231f7e4a441928fc705de1d247fa83f0803b0c8c7df801d1d06083c7dc833b06463efc00e8e8304aa0bea00ec0f91f6a0c8c7df8fbb045a06f47db8fb909be00fc35a830700d63f140478fab1f8e1d2436982010a060c8c7df862b09ee142c7af801d05ae21c219dd73b1ebd0cde07c8fba866b220c15c4323a4d23f243ba8fc900361fa41e48fb48633052c79842fb82963edc2708f3085f311147b18fb71ec23efa17ac2eb055d0b9e00d87e91f910b1e1c48a5084970b9c602824b058e0e240e48334858f02fc1b283b710be21242c8935710420b1c08590a10dca577c15542e7980a00541ca42cd87ca09ae7b58f7b04d63c22147c831051e41e427f908e851f13ec279402f851e0dd4b688235059a46d41d0802f04b904b67b2812d262a4562172c16309be04fa171c36b0d120a4c1b9948305350b7e1b8948301690b660fb815f21a50b5630a91ea859740f40d7902e81b30d2caca80d880bf19cc02f416b807e05aa164c58508a50ac616482b1035e1792160c3dd12150aee27884c325723c8a03fc41500fd0ae620a83a6856f10541ef42a5882a0f82145c415070d09de20a83fe84e710541fe4271882a0fe212fc41507f50266219809884b3195404c4255886a0262129c4310131091e29b8098846f10bc04c422d885a0262115c4390131086e2978098841f10a404c41f5884e02620f2c4250131072e2118098837b108404c41af883e02620d4c41d0131066e20d80988333106404c4191882e02620c6c43d013105f621d809882ef10dc04c415f8ca202620accdaf0af105561b388d8828f0e9428640b78b5602da09dc00d12c500b607c802c81eb163c07a405b80b616ba080c63f020104e62f882d4823b124c00d411b8b560552086c5892d5d040e1cb88ec800b2474002958881c3185412b4013802606ba006c0e1001903762158098801b0814006848501ba4b1c35785ab0e4e14fc92a8e1523020bd206ec00d01ba14fc0af92c70d5e0ea42d587270f1a0b9c92a84c305ea16444e6823b023613ba06ec00d258e1abc06e82f4801b006c1088103090a002c47b8391001a0812081c965009d03a692a84c31e1503862a18158819b4bac4fe830106823cd205dc7d7003502b645d84fb09f23dfa04dc63b1b29025e7b888bb09fa40da00cd2270b76489c36186c520b5005600a80f90031012e04380810041007e3b889a08033006c00a84bf013212f40cb837d0032026c04b85d30326228c056801f095e06a441c401f8036065c00a84bf0032026c04b85d3114612f4056837d0b121ea48ab869300961bdc34c80f72da203c40c985c3090209cc04c878b027230a426c813b066e44fc31f863905020c143e1801e815b462c9ae8013000e047409c409b803600542e7801b0b4e006400a84bf097a16241be878b0902130c1a48337017638f4711809b1ba24d0c4f1409b8132146c89f813a8033006c00a858906fa3ebc00d80150b86026c38680970036005425f84bd032e16241be878b066e38f427680ad0d061a4c011857b08ee002400c811c815b162400d801506fa02b205dc01b002a12f42c4837d0f161a64310915704be170419b409b802a006c2c4837d013602b62e99156813715d4139801500361e7c07b80ad0136043424d84f522520c82056c79f1a3d026e00d8015012e1e7c07881930dae290413984bf0132228c26184c709b213541908327116a07ac35c809b0a6e14bc8fe8c5a8137247c0bb8838812f006c2e78014807705f4857401586fa162400d803b0ba21ea46ad85bf002a03ccb68878b012e097459084d0812f0df42c4801b007617443d480150fde006c01d85d12039021622e81e48077006c6c3801500761a74081912f2de6)) (q (ReplayFast.packedGroup 6 0x99681381912065092e2e880f302f508ee11d819103963aea11dd0ab046e3b120eec4e7030b177c0c280112311075e1678326836f39140be8e5683635584386936682bf07dc0af852d05b1063e19088f8831306240c881cb1d7906267638237215906162f083ef08ed060e7bb8f7302ee3dd20bdc033204640ec11b8e9c82e724dc0ce416d853638b41b94151827607441dd963b0685053624280b5024e080a0a4d4ab1c950466814903903523a9a016c1630ba600b408c81f5041e4392092cecd0352430208ccec72182432c2e7818d218d045e74e81a9204503fe19f929481c73e0427d903881a70f9c2a583e30b1a0f4a04cc30304960e3204ac1b1000101ceb6983b106ca0a8a02dc14f20a1015eac086e506d221a4155857d2a95014e2d385432d9501460b684a4809b038c582402d9da63b5c0f28ec6805744340a48880804f01440f0400f804e5b7c0139329001e00ac12384c3005a01346e68a2d00a64cc4275877103ad014e516826100a6015c1468777022d015e0008249029e3de2029c14f1dc901361238027001e00b499484830132053c7b7402da652358c6b2802d0eca144c02680531aca358c31e91890022015c28785850981015e23b85e1227d014e3b284c32dee184c89f404d83122842016ca2d005a075a007c0270066003c30a863d0eee199a019c0330456037474b40339d360264810402b804e00ac0268e9b01ba3a5c43a863d0065013631e822b0132408443a803385a203ea015c6110c7a199c3bb8ea7013200ac24a9028805702640a8814f005603847a0402ba6523dba013c01d004e07d40cc8e970c2a00ac24a8033030a199c024c0151df100ce0fa802c8057009c0fa801d00023a84015802d8eee3a9a015c1f503323a5c9988e730c2a28fc751862f227e199c3378ea50c7e080427c8e8b036e018c41591f30801009e00e8e990132407c30a80270eca44fa013c099203e18541238001206e00ac3b780491e7240e47ee87770402199c2f48027006640d2015c099203e4cc413085e520721ddc2e9828c804f125495d401d803a3a6c0fa902a803b06bc1158e98801f3a9c1159046800300747de802d1d0600043a3800f031a08ac0fa80991f7e3eec7dc8fb70c7a2fa2007c0010e8e00b4741801d1f7a05440a78f311ebe3ed40158fb9001e3f1c3a6874b246a3efc7e48fc510fe46dc1e482bf107a3eac47f832705a60804937400f805600b4741801d1f7a05447988001001e3efc19d846a801f00b4741801d1f7a3ed40a78f5f02a23cc40078fc5057e249a007c02700563ee40008119003a3ef40168e83029e3d7c7da91b71f5618dc13b887f107a21dc8aa82f302a23cc43a391171f923edc1e48455064a3eec10081dd04ce487c7e192ad00b63ba40078f0c805700747de802d1d06053c7af81511e6203fc7da802b1f8e14641799506805700b47418dbb04de00747de802702a23cc40a78f5f1f6a01d40268ee9004a00043a3874d0e963efc7e48fc5088611241e482bf1f6e3eec193847d04020adc436807e804f00040168e83003a3ef4029805500ae3d7c7d58fb91f6a46dc7df874d024900060168e8300023d7c00e814f1f7900060168e83003a3ef40a88f311f6a02540168e8300563ee40008fb700e63efc00e8fbd09ee13e47e3863b0eca09947e2911710de230c01381430e821b44959829d04d2063cb0f409580563ee40398fbf236e3eac31b802d1d06015c00e8fbd00023edc1918098805700747de802d1d0600047db809900e63efc1378dbb00ea11247dd81511e623ed40268ee908fa00aa026c0ff008227040108095055e0bd4930402b805a3a0c00e8fbd00023edc04c80731f7e112403a940f005a3a0c00e8fbd00023edc04c802b09ee0c1a000c0731f7e00b4741801d1f7a05340398fbf08863ee422a817b003a3ed40268fab0c6e00040168e8300ae09ca000c02d1d0600747de8fb503063f1c17981511e6203fc02b887910f621fc40b889110120a2c03f84f70002050c9a9817301a63c320c1c01d1f7a00b40c18e8282f701cc7df8615005a3a0c00e8fbd040205ec2218fb91f6a49b47e38183a46a13e418c417b805a3a0c00e8fbd029b07d49948fb880e70534039802d1d0600747de83e7031905360398479005a3a0c00e8fbd031a3edc0a6817b0056180c8f2914b054901ce0168e83003a3ef40398fb7029a05ec30591e482f700b4741801d1f7a063432782011fea05ec7da414d8c9e00b400e8e831f7a06342358627024b104c7e34073805a3a0c00e8fbd00e613a40a88f3080e73f143008fb500e63ee403a802d1d0600747de818d087e193c0268fab1fea015431594bb115a22c48888891259e05441698f31234213dc1454073805a3a0c00e8fbd031a193c1378dbb07ee015c314816302a23cc47da804900e652ec456911123e648d413b8fc709ee009c07882fd284a050c7868fab0306016c7e191c509cd01ce07f82011fea01cc17793b127b64cfc010823b165900b600e8fbd024a03e401682f908ba11147df8fb90c523ed40a68271066e3d7a138c14d024a0be42228fb908ba3efc314802d01f23eec00e83491f7905361388fb5024a0be422e8fbf003a3ef43a7874d1f8a3f1c27482f31e6205347af4271824a0be42228fb908ba3efc314802d003a3ef4138887b11220a2c0928fb50e8e) (q (ReplayFast.packedGroup 6 0x241438f41399bf248f2066c055090a03c408b83a51b6a1ca42d9801b027601b40ce80bf04c20334ac689050eee12bca6c40f18b6602641e840dba14a0eaa04cc5b3090a067408b83a105e606a48bc914080db16cc242819d00aa045c007831501320dec05f819304c601b417982b480db02642d98485033a02fc1bd811700aa003c18a819304c6196c332801b00da1f9480e406d890a006c09d87291f620c146d7806d098203ea04cc11700aa36b418a85b3090a006c04c83d102761ca46da8305095e4fc204cc11700aa36b432d8665001e16cc00d83a102721e8c12d833101b60d643f280f101da0b4451280b90cf646ac8cc40558b66121c08b84850036067402a8099091603040b6813b0afd05b62438eff203a006c0c5800f043a0b9c055824920be05fc350866708e21b62055c01b02d9026602a81170b66006c04c813b031602ac0b6c29f02da0a4a0c5c487090a006c10882ab05c6417a055c5b30036045c04c813b07420154243864f001e0adc05584970d5e0eb418681ad052e07f43e3811f0b32071467c82a905ee062c1a641c5890e121400d806520be0b8c0e840ab874209fc11e87108133045c1d080550b66006c04c800f015607140bf962b14460b6a0e2c40d0d12121c82f40ab881a0dac24281c505260a9c14d40998b66103402a8485033a121c00d82ab04a6417c80e809907b61a2499794e9050901562d98485033a38ac2d98485033a02fc1bd8243090e045c169801b1ff63a9c80e8eff00aa0c9c0128201043a0b9c6c284790156202c40891111066485c96741178b660bf424382710b660bf4242819d090e0bbc0e6801b0b560a942458ffb1d4e4074060805506420c9477f829d07b6080410e802511fe0b9c08b807f20d2183441642a586f602fc80285970e3e098c15286951bf23982152c2a5043a407217ec5b305f10bd6006848505e90bbe2d982ef05f312140e6800d05eb050c1f28f6d0eee09c2179c01b035203247198def25b50bbe24381cd05de0b1c00781de85df121c13842d9801a1f5413842318d721164118831d213d0b3e2428309060a12bcac641a7890a069a166c777090d0b1e1d48354856f006c0bf8a230a490ad68bc95d084b7006c0bf801b29f254b451186790a4a28940e642298036096c343868904525bcc14242afa9d21ddc70342ab8036548a152c01b1df23c62146c7232ba509d6718875704e9040e0278103002d0a2e7c28f8902ee3e1a0b6c48502d909a62c8916912be20820edc1bd20910556a418370821f031445283908207121405a8103081a0d945d889e103e1040e206818706ca073400d83a111260a2c5d881032a7e0a9c35581e303de245c0aa8327021e0f6c1294155874209a41b283b510ba5724117885f10820a9c0f1810311260c3c062868903f605540ed428b890a02d213dc01d1d3a072c81642779d3640ec0c6801d2dbe40f2139d0471d4e05f40e590592dbe40e20e6c04f081a0d9424281cc84e312141f2884684df001c98b420781e6081a134c48507ad099619a827284573a7c81e822b2091094e3f2848a83f308e40fc8666849742240de9078847319bc007913e836f06dc11c8e49031a35c211cc22b02ee35e20dbc1b71ae902e60c480b8821b166c08640658712019208bc2390cde003c1d4913f022e1f0a11cca35001e19ba0e6c017009e080caab80b48353072472c819c834f0e140f081cd264a0efa0c9c239034e4baa0b3c4c30f4d049616681f0815f02bc06e8253207902be81081772049009e1dd802704f5029e05780a70cd90466337800f23d5045e31c929b0ccd02b605687790ec2025a056d00d022e3db204bc0ad012d045e27d84ff20221d7c80d411186c20da418540998fc638e2031c58725ad003e031800f0132403a05cc1252165018e07c800f0c2a402c331806324ae003c74a81a92019018e00786630cc2177c708405f81fe55d2019c063212d003e11080990c2a198c00790210066379481d8e9b1bce064c9238f7302963cec26e824b0c2a0884331800f0066026481d86612042184c8218e9b0326491c7b9814b1e7617f43088217207e177c2528c7f02ce0b44b6f9189208a004c02f831723a62674444819c801f02e411086170cc6003c30a81170cc2184c2ef918920a2174c00d87e9062e065400984f08173185430986630cc217842ef80b92dbe462463f850702224a6c08c85cd003612aa08cc5e10cc2198c30986150172177c8c48111253631fcb6f91e30b9e0ad2088d6df0a0e141463f92f9042e044414084c123a6006c1d487c70fd20c5c0ca80131cbd02e62e782210c2a198c3308119003602e208bc00f022e40b202fcff1067a017c82041118b9a0a044298c7f0221092e30a85e10bbe00cc81d8e9b035240acb6f91892e4e4cda0c9ce9b035240aa04cc4ad0c2a184404c970f0326081211dc6890189064e3088099095a185425286630496099204cc23b0f26198c0fb86110cc216d40c980990fd20fca0c9c5b50476198c0fb86150c26065c0c98abb06ca065c16383b3133a217488285668477103433181f7095a1854308861304763c1c69384a504cb03cc81482371d4d08ee33181f7095a1854308823b04d2349a11dc4ad0c2a184433185df0f9e44ec11d92e10ba205ea11dc23b044209943609014847708ec3609027046e3a8a134c24b0949) (ReplayFast.packedGroup 6 0x12140a183e50e8e000413881811eda1de43b687611efa3dfc3008627033a3dd40008003031a060c07c8e7c8007015405f8ee50402090c04694bb1cfa22bc4598025101a493c052800300fd0256043848502860f9418f8f6c810f16cc242819d1c56015202fc0ef2cb5015602a85b3009d0156062801b0422121402f800b075e543c42e910506c6006c02a93ad0a9e02d40aa91d70276080a02fc055075e006c02f813b0156121405a836300aa006c1d7805f0276061c1c481a32a1e019442f812922120d0c988835101824d5c1599605068e0cc40e7809480bf121400d805f010e0f9404c8a1f00ca168c1a14099875e021c1388487090a050c1f2805f003607441a98689015a08140b78f6d0d4a05fc3bc876d01821574205408780be01541d7800d090e40740c38321003608441b18485079a0ecc42f91091c9a043a02fc48505360a848b68e3680ab006c1d787e509160ebc00d87e5081a0dac00b81cd0afe017c11d805480bf000482c848520ca1b0c05a90470976254412c81fa80b71b0c832405580361f9489d914720bd00062d9805b00aa0004007863f039a0264036808700be16ac29e8166810f0264243808700b612141f2818e8133016c17c408780b6021c0e682f500aa000410b806f010f01540008213090a016c10b836d0292026202dc00100aa016c00080550b6607a410c8217090a006c24387750fca199409d8f1b2c8648b42ce8e9503ea404202dc217203900062d9800100b601be243901c80b7000480e80552e12006c3f2800d22c21dd4000821103b2193c242901b2022403427c834d06a60a241b283890766068c43184a9029e0832000c0550c7e0b349a2805b00020c3c3b2877b254e1484138400180b60a7402a82cd0036084431f81010cd23c6430a800120be40a434386890375016e02a863f268a0b34193877b00de021cb7a8ea700b63e02037c3270ef6015418f82f10c7e4d14166935f1f024144037814f012a167c75389292545021e04380550c7e3f6c0d44087863e01540f78859046a0c9c31f84850cbe04c40f682e880db19bc007866680bf003424382c680ab01542d9808680ab017c02a80f300da028c1b795bf07320c4c3ae92eb234e26bc12e40a38146017c036805501e640140778485033a0dec44980db04c2098c4d7830f0325028e02f805501e601b424285b51b6a03c40ce82f3135e0b3409c826080bf01b402a80f3200a03e4077805f003619bc8fc866908ba17a431d80a3014e3ffc27187110abe15ac24383c70792128c1678d84814f0a0400d87df020647f44e28026814701b402a80f3200a017c334863b0bd203bc8fc82810cde118c00d80a3035a1f7c0d340a3850212141f281431eea09ac0f9853103c1021e02f8485039a045c00683e5028609c41668f6c80bf121402a822100be021c078800d028601b46d0865b01de03cc0ce82f306f63fb4092408780be015410f8221001e01b404385b30399021e24281930e3e06741b780d480bf015410f808d0442003c03684850036199c11c8639010e1f7c02f80a325d61c7c0b9802701de47f2043c00f00aa023433386390bd208e41108485035a15340e08087014e03340a34087890a0f940a18f7480db015400d806d010e05340078221011a199c11c85e90c7218f40bf816c80bf006c3ef81cd01de017c0d3d1fd034d05b600d816d035a1f7c82f80f920ca1b0482341ad9cc225f4243416d890a050c2a681ac829b021c02a806d1faa121400d866f05561184228845d0106118c0a6814322de000408b816d0fbe0e7c2d594d10c260aea0c5c0f31afd053602a806d0cde118c22e845108c20aac0438fd5003600040b687df03160f3c0a68f788317045c1cf866f20065344309931882db40a47fd905f208e104481c4117890e077a043c05500da006c04380a70cde0aac230845d0b6a121c0c3905f2e1e0f3a04ac28906e6025415940a7801e088404681f8810f01b404385b5090d021e02a806d003616cc04380a3031604ec05340a380aa003c110808d0cce08e405140a78b66006c337818b0556094c0c3846108ba118c09a80a71afd021e2d9824d0036122c0c391db018205b2036c06d022e0714043831107320d04b8495ec810f121402a806d044207140788087003607f413a857e83fb121402a806d04420714078808703fa04d439783d107ba589a0fec11700aa121400d8edf03fa0cfc2458e47030d07f6242805500da08840e280f1001e0a341e880ef047d03c639483a5001a03c418241c5822e01540368221090a07f40e281cc83fb045c02a806d0442080424280ef032a017c11881c5801a0f9447c4117840a065402a806d04421d7410281170eea121400d87e5001a23a40a181ad899a025c1e24117890a006c18281950fca0e9400680f18602033614a81a080db01b41024099829a3db2036c05501320334036823b081903362ca80c1003618440bf86a10cd619dc230845d0945026600d83cf0d4a01b682f877720290156242801b0b66045c02a819d00da0264066935f1fc636d4a458252819b03342d9806d0132006c1088055022e12141578229050a09e4136905f143e1ddc3ae93b2819b16cc0368099003612140ce86110d4a05fc35080c108e21b64335409980da16cc242819d00aa045c05f9005013203c46da80cd02721ddc3ba81932c86)))) (q (q (ReplayFast.packedGroup 6 0x414410d824718b502963b4932b0f3e19bc0bf8ff90dd502160088009007e014c0778280805b18e400880091e46009c066856b0146001c8bf8fd6804f007400480111e46072401384c70342063c0688777134100ae004801103920074474803f00a6001c790833d04d606bc0df907c804f00440048f23005204bc00880091e464ae40c78769010a00240798007003a23a415882610022002479192b9031e1da40048025002200fc077805305aa0a0400e8a8b1e42086c608401d80120044081801d1e46072428e84c3033e00a40b7802b01d25ac423880a4803b0044013801d001200fc081851d011e089426180a902d6063c014819f05c201fc0e4816507de061c6e79171014615ec23881170b6a001c016818506b61bec16187e1006e046c0a987c1003100b60048011004e007401f81030a3a023c11284c3015205ac0c78029033e0b8403f81170146001c176802c80ff0054ab08ef0804f040c0088009015205ac0c78029007e16d405180070a3a130c08b83ef011e067c2bd81650eda061c17084711b9e0c84ab08027005b00b403f8018804f1bb401340a9803a040c0128011001200fc261851d0392023c014802b233208944ee81810012004401f8103098614740e4802900560fd40cf81dc8057040c28e803f02ca061c6e7916e803b130c0088009007e01a4047801d03c60724015916f03ce4b840c0402b8022002401f8069011e00740f181e70392040c0b580a3034a008401484cb1c0611c4970802d030202a4015401d8012004401f8069011e040c26187a703fe07ac970400980120074b6f800704f609da00ec0070022007407d800910ea058c038d2a9003101be4db82bd2206002e2b2948280130044003801d01f6040c261800900de0662004c029001606dc24e8008803b004400380ed003a4d2c0388035001246448878103005246742468018814b18ec0544099936e015a00ec007003a3a7404c80af02fa01c4003919104550266003902d039640ea008c0c1014a004404c80aa81830294057c0072075029605280ab800e05ea052c0a5000e3d8c06e40a5800e02ba04ccf63000e026400f89a10eee0442029c069256d00460038195045a408a003c0c50182005c0528007002228448c996df0272385426187590331004600381c901f2005c06080c50266038498b80cb095e491426180530331001e095802501f2029400b80d501ee0304062925701564aa46ae92dd098600440038173238a004c2bd96610362008cb68943f044e16e2055c0a50156005c06a80c1018a06a40d68023009246242058011020e130ca02878b0af506b682f81a9a0b21afc832412b818a005c07c800a824f04ac0938a54834f01b431f8639050247f4627407b80f63d5c0be8554834705248c5419ba04240940de901e816340ac0cd9020807702c401d418586ea19c4047963f00410026004826f2321002650c80290986040c06a81b70af606141fa8257000e00220cec1c909b5002606a8173036e00244a241658146059489841078206041a0ccc10300da08e479f4193898605c20c3c18712ee0532083c0d5020d02660c98199035e02620ccd06f033241da06ec19d035e037480f419da05606648104197832e067486a81e5217d06760bb81bd2189065e87190c9035e43620cac0af2091064e83c9083032241c2000c8950001018e0318000831f14ac000415f82be00020c6cf07000105ae0b58000830f5bfc00040eb81d60002096c12d0001060651b800082e70b2400041718bae00020b7c2fb0001014e0298000805700ac000416d836a00020b3c8070001056e17f800081cb03940004157943a00020aac533000104f609e8000813b02740004151a46e00020a7c99700010536516800082930d3c000413ba2ba000209cc99d000104966c38000822f44340004111adfa0002087d6f10001042e6fe80008207169c00041018a760002078c5490001039e2a3800081b7150400040d58b0a0002066c5a9000103263e78000818b12fc00040c1897a000205fc4b9000102d63e98000815b175400040ab8ba60002053c5c5000102962e180008147161c000409981ba41b2024c049102902562df8000810f0004322858702b6129c01b407f8c862822039d2c30fe501be00085a7069e1d740744057a1d2437c0d790ce80ab00042c386391bf216f435b404f8002161c31c8114805b3434000402786360c5c3f04025832e000200dc5d10001005e2e78000801700040b184ad0059000e6b380018b66013c00083d10002073402a84850006298419c4003800210341b28017039a039c02a40018002002c00680550006288404384850036074467c82a31c820d0a000c0550006002c510800d090a0004195836505bd000602a8003001628840c380bf06f6003400d80250222009c1c98057069a58ec2c8882502e2442408593110606168c09480012c0653fc10d807b0976200a02bc01b00aa000c0058a21004a0444006848505bd009e02a8003001628840c380bf06f60e9400d81f104d203240ab40258016003402a80031442021c1548e2d0565002e10281950006006c09d8055017e0dec04384850b2229840b8802702160094005807310ba217c8828849221205441b2815506520cb4850868300ad0096242856f065621141a64003810e000c2d9832100dd000e16c800d012a) (q (ReplayFast.packedGroup 6 0x26402280f3013a0264017804501e602fc051807900720fa424780b3008645847fa404581321134221863d1ec600bc05f80a30402011401b85bd0cf219d4334805100ee4a743a190a680a33d8c15740458c26184400040438206554c20281311bed00be017803d87ce0262017c2010132017c01e80bf00a2177c20184070bfe00bc34193150116360c2b88473008601e49ac80452b0e07241488109131e0bac0a140438402177c2018407005e17fc05f80f1008646c491d817f00360472021c201262a360c23985710d06022c2da8327064a071c4c782eb261a0082017c5ff017e35fca778bcd0086023c484847303aa074c0788021055a25d408482eb005e0c92028c201013202fc028805f006e18746bf808f089e027606d9161013d0146051805080bf02fc051863d0886185c01b805188e216f498a8dc8807b026405f8201014a017c02881b9088a00f404e9149272e15c4738405f9eca17dc03c4051813202fc10080c300a205546d786f50c96017c14040a58132113c06d916100363ac204ec0bf025a111404e409f8036151204cc201012f0064004408f81e601e2043c02515a90216073812480b7411c02d905880ff038c828407d847204640a8406d8c7a01b203ac5e32ab101669cd805906ca2dda038c6110c2a062a037c007029101a6079808905820112031d0d121c2072c76e40539d7a05f485c402f873a050a016c47108e600dc20480208057039c08840278206036c056401f8146190c08a4011804e004400f81cb1dad009e86d90c1041e3b3200fc1bd0021006607880e70cde006c07885b5005a007c0138327064a0fbc2678053012a001c07380d5005200acb6889ad005e044c0b386b9003100ae07380f1005a006c00f80270b6a00a427084df012a001c7b281d7068a044c122401f81ce00ac00f804c80af03c4337402b80a6006c003810101ce443c01580fa80a716d4016809501e2039c061805309be13847b2802703ae00a41a28e1680a704040738053000e5b7c0388053000e039c00d8101012a00b4b6f81a300ea00a407986830922008c2698f570aaa01ec1168ebc80a7007c07380f3000e00b4061815d0b6a0254078813f05ca133c2708027005212741a281d6809b001c00ec01d03360644116902e805b006c016804b800e411a016c0f101ce19bc00d8101005a012c026825920b1013601281c903ee276c5df94831601012e07880e70cde16d4003852700962ebc0af8ba6809716d407880e70cde006c0e4810100fa07dc12c8ce9169a04a476b819d1f4900b6078801b0b6a228c1938026805701ac0d140278036407200fc0f101ce19ba00ec007016240f2008d0cb02fa3b1a004c01d0012007c0128007002238348cc8fd901e60ac41308a78803f002400e8027014e3f64015802d003e002400e8fd9000e0b2a016c00703ca05dc860402b8012007400f8fd910e6076c8164027800e002400f8027002200fc016802b00d2023c10a81aa80570024077804b003a0a04015404b801203bc14080250095002e01285b50fc20af488189b7002a002a016c009000e00747ec801f004e065c07780250146053c01688d5050226dc025c21b1e422a2a016c007027a028c0a78009003a3f6400f8027032e063c0148011007e03bc07980250b6a072401686830c361234011857b098e13140268ff71a1236bc02580690c9a0a043b08a010a7101363508679013e0084034828100dd00b600f80070031009e0c78007001200747ec8011007e03bc07981c90146009c047819f00ae1b6c031941f004200b40a7913b227a1ae435980870c8203fcb139135028601347b38ef100a500b6003800901e600747ec802d04c20ac40128a78805b00747758007001203cc36d801f002200942da81c90c462354518807f0fc202140a1804d005a0a2a042c295028d015e0088009004e067c01f808f005203cc0778007091a0b84263804b1a120b0491581250d71014e1588c10805b049c5584027801201a40c780ef0392028c00e8007004e053c35c802d1e1e0e8413e402d801201a403380ef0b6200b4026c009003a3f6404b402d803a2dc40048067003a3c4400f80070305009e004806900ce020407980ef0b6a072400e8fd9003e001c77580270d721f842d88015064a45ac147828b14020132013c01d1dd600240348067010216d47ec801f000e1f04013802d00a60c9c6de832480a7092c843402d812e34fa013c247043634fa00fc009003e18e40088f23000e028c08c814f22fe44f4103401f801203bc00480270472072400e801f1dbe2684474828f0012004401f80530502009c00e802b80563c841238d3e8057007462740278022002479181c9003a007c76f80a311d200fc0298007029e009c0158281010a26dc2da802d00ad02160048011007e014c0e4801d003e3b7c013802b0502086c59281291ee900b605d875d0eee0c141478c5d185e317c61d8db9164d00ae0778008804f002407782670012001c0088f230146053c0e4801d003e3b7c474803f00a600ac79087770436026200fc01100123c8c013856b0146001c7eb800900223c8c01385692572007c0168085019a0724051801d11d200fc0298007093e02942da80ef015237b404c821b1e422c940b48c2481530044004803f1e46009c2b492b9003e127c05280ef005a021402991fd003a) (ReplayFast.packedGroup 6 0x28c01281c9000e0f4c05080f30186000c1c7807914f258ac4ca8073148d005e00480e700021a0c01296c3002e209453c9109018647d4371855c802700b4009801f004e006c05380090b6a024c01587070df61f843c6802f0106022407780f31a120822017c001000e00241f3868300460e3c463919d1a8100ae00483e7004a04e45774027803e006c009800101460024003879f07ce03d41e9810d01e60e3a00fc0131146028c0038009004e003c00080e707ce00ac0228003071e01e438386fb058a0afc8b081590446548a009c02d00021a0c01180a3004a07240048007003e039c1f3802f0066029c009803116fe1e2c3cf803707a500c600483e700020724003816d16ed007e0168001004a0724004800701ce0f9c01780a70066004c018816d0272130c23d851f023e45bc35481351382022402380fb0412033c01d835f003d00ce017800907ce039c00080070276551427880f3098a1e7c41d8078806300241f380e7004a001c009940f004a00bc00480e7000203cc2ae879f15dd00be00483e701ce028c0128007001e009c0228013281d00b6016802f0712000434180a3004a002400380e707ce00c454f96d310be44248fa86e309e25bdc05e83d2806300241f380e7071200043418025000e040c01e81930272130c371847b23ea147c46d811f0d52270488281750112467a017c36500021a0c01281c900120f9c52a8a4902721b8c8fa88e111ca212c3ff80df06665b4a016c79300021a0c01180a30b6a00940e48009000e00bc07383e701262954081803d0272094473384c30fc2186437d878d0be600b40b28286805f00241f380010d0600947e5885f221247d4371813915c1000600480e700120f9c0004029804a2b8200ec0250392294a000c007001235fc0798079071e043c5e680a30b7a009400095450ed246bc0e186fb0daa2704009814d281d00662f5800b0091005e2d1812900c90046034800980120404003802f04e6003e00780090022117400380e5039200d4007800700390046003904720b2001c007800903920074019801101ca005c2228170802f001c00490390c52013423c824501aa016c024917f019a02b2008c0ef1e49003e02580f300520044007845b01b6118c04181c901de050479280fd00ba005c85c8f05006211f4048804d00320ae2014c0ef00223e04007845b08c603cc02580611e4a005c85c8f05006211f4048825f009a0ae409180198bb6031a00bc0070c520b740264011801e113c81c400f801e004400c80168023003c033802901e203bc008803f09be067c0378615119607240a081430b6a133c04a913f0532042c08c81a702c2010c8fe818d1872314c02c8c568023003c00c804b01e22684008401980ce006201ac1710067052476f401d803a03ac0128ae100fe0076007844b08a2023480e85b500b601ac228844b048a190c8b288c9001a39aa008d081032241d2007c00f002201ac00cc0070345003e00480f1000e00640088f8100de00740e4809701de003c11081f90ae6069a00cc007029200440148019001203c4003803f1f02072404b84cf012a03bc04080f3007200d430a8fd3047204640fc807d02c2069c1de85ca803301bc460401780720022008c009002e0064019864f0022052420540338032193c004803304aa05f402890b28067193c00886431d9a1b0c76d401980123e040298ed7009e18fc31e863b1d263b1c03184ff05ae00641008032809f014c76b80091d9a013c02a8188809f014c0278ed680a7002402990db00ae13847ab405581e22262029c05300aa015e02780b880ab072c7c0800909c203c40a5806d1ea1014e11b805300120146270807a809f0524b6f404d80ba0992022c0e701ca459a01ec10301b6056a01cc029009a133c00c8017012a006c008803f0102067c0b08244806f03543038491251900ce937925d006500be00d8008803f25bc1c4948680170264005801f0005002e0e48201000e025c00f800b008a00f2005c2010016015c004400b805e01c41008039000e03cc2528dc908c6028c2b580ad08e2196402a800b0792017c46683d280170804038800708c6028c01c80f31b9215ac056809b08e21964017804f094a47c402880370ae2015400f85b5051e002c00a87e1299e0cfc1a580d91ce20972005c6a101921e7c0058d3f2116426c3a5909c80a3080423885770ad600e400380550286068408284e30b6a002c3f0869d28b6405ca2382eb0a4605fa027c201000e007c0278039008a00240388103014602b404d80f325323722027c2010032002400f8136807b0f9c232402f807a00ba021c28107420902017c099003e0804003802f00321192017c007005e00e622e8096805f00e401780ef0502128431f83a1028900e630896f8805f0eb4027401f81320f9c10080990072010c017801f0c86192c0228a010402360c2b584710bbe056c05f83c900be35fc2b880a300a21e7c1e9405f816a138c19240518fc21db406b40458402006200fc099007235fc1008043005e02fc2cd8045003e014422780db258603ea028cd8308e615ac2b880bf040201e40ad93bd14020f243f0805f0649007e6c184730ae202fc1009161254e036c03c8051003e017e04480b680a302fc05180271ffe16d43f040459b0611c405f80d2808718f42218d831afe11c432c8f188073))) (q (ReplayFast.packedGroup 4 0x4457240098012036c081801d0b6a009400387e115f603947764011802a0094880800f003a00445748c6727c9004601285652202003c00e801300222ba49928aae8027007401286ab27ca2ba2008c3a10012036c0819105003a0094003891715d2558c9a78eed054e047c0678571099607bc00880210196010407d4005803a000442e91052d86218c41f885f10824404012800f03922bbc2b3817915da244400a85a5264a558c9a793c527ca4f9c2b28a791562047c09080cf0e261aac546868b2b3a0e84153828314ce076411786530416093c0d98004801f00740128013001e006c0058aee8037004c00cc001004a072400c885d10be441488485c90acd004e00983b880333f2c00e4017803a009458c4013800e002406d81250002009442f910915ce172456a400f8012001c04240038b6a2af2000c0250b6a2af400180010012001c07383e701ea166c1c7800f01e61e7c2ae40038026005c27b800300175b0c882885d0771000e00483e701ce0004051800700160f4c07980790c22000a005c00907ce039c00081c9000e1864001808d1612002c00c86f300ea4ef2001c00907ce039c00086830392001c001838f00f21f7407d80a101862c6c8a3899500e62caa00bc4f700021a0c00b801b0dc6593c8fa401b80120f9c07380010d06) (q (ReplayFast.packedGroup 2 0x240068007001612d456f400b8002021c00e85a5000e0d944f08025000a555c1c485830d0e5b9c1978023153a2a2c557823314f1001e0128007000a00240ab8ae6801300740058028800b002400c8004801316d400780050f261f840374005804a0074002904f14f2005400b4005804a003c42e80050012) (ReplayFast.packedGroup 0 0x25000600740008025000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36046 : (runProg 6 (evenMask 217) (s36046,get4 s36046 0) p36046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h39 h56 h64 h72 h76 h80 h88 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36046 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,Z7612,(R u1 Z4 1)⟩,⟨Z989,(R (R Z4592 u39 39) u103 103),Z989,Z989⟩,⟨(R Z1791 u39 39),Z5463,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2524 49),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3672,(R (R Z7704 u28 28) u64 64),(R u72 Z173 72)⟩,⟨(R Z1197 u88 88),(R Z5100 u14 14),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,Z5607,Z1943,Z1943⟩,⟨Z2731,Z6771,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R Z4138 u14 14),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5199,Z1408,Z1408⟩,⟨Z2211,Z5742,Z2211,Z2211⟩,⟨Z2985,(R Z6990 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z756 80),Z4369,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1552,Z5302,Z1552,Z1552⟩,⟨(R u45 Z2332 45),Z6020,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3101,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R (R Z7644 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1035,(R (R Z4639 u39 39) u103 103),Z1035,Z1035⟩,⟨Z1824,Z5510,Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z6542,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3761,(R Z7730 u28 28),Z247⟩,⟨Z1316,(R Z5122 u14 14),Z1316,Z1316⟩,⟨Z1971,(R (R Z5631 u39 39) u103 103),Z1971,Z1971⟩,⟨(R Z2782 u120 120),(R (R Z6824 u24 24) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z513 12),Z4194,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1462 u76 76),Z5224,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2239,(R (R Z5790 u39 39) u103 103),Z2239,Z2239⟩,⟨Z3028,(R (R Z7111 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4436,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5357,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),(R (R Z6186 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,(R Z7376 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R (R Z7663 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1091,Z4731,Z1091,Z1091⟩,⟨Z1846,Z5540,Z1846,Z1846⟩,⟨(R u113 Z2612 113),(R Z6598 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3843,(R Z7775 u64 64),(R u72 Z288 72)⟩,⟨Z1350,(R Z5143 u14 14),Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),Z5667,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2843 56),Z6849,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z560 u76 76),Z4235,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1485 93),Z5252,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,(R (R Z5826 u39 39) u103 103),Z2273,Z2273⟩,⟨Z3049,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3049,Z3049⟩⟩,⟨⟨Z922,Z4490,Z922,Z922⟩,⟨(R u80 Z1642 80),Z5385,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2469,(R Z6360 u28 28),Z2469,Z2469⟩,⟨Z3246,(R (R Z7507 u24 24) u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R (R Z7682 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),(R Z5078 u14 14),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1863,Z5578,Z1863,Z1863⟩,⟨Z2669,(R Z6650 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u72 Z332 72),Z3876,(R Z7817 u64 64),(R u72 Z332 72)⟩,⟨(R Z1385 u28 28),(R (R (R Z5166 u14 14) u39 39) u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2177 106),Z5712,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2942,Z6903,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4302,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5275,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3085,(R Z7309 u28 28),Z3085,Z3085⟩⟩,⟨⟨Z962,Z4530,Z962,Z962⟩,⟨Z1735,(R (R Z5435 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3312 u120 120),Z7546,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z7626 u64 64),(R u65 Z20 65)⟩,⟨Z1005,Z4612,Z1005,Z1005⟩,⟨Z1811,Z5476,Z1811,Z1811⟩,⟨(R u49 Z2529 49),(R Z6508 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3719,(R Z7712 u28 28),(R u72 Z180 72)⟩,⟨Z1254,(R Z5105 u14 14),Z1254,Z1254⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨(R u56 Z2749 56),Z6803,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z455,(R Z4156 u14 14),Z455,Z455⟩,⟨Z1412,Z5206,Z1412,Z1412⟩,⟨Z2223,Z5751,Z2223,Z2223⟩,⟨(R u106 Z2989 106),(R (R Z7056 u24 24) u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z769,Z4386,Z769,Z769⟩,⟨(R u29 Z1556 29),Z5310,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),Z6030,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7347 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z1039,(R (R Z4647 u39 39) u103 103),Z1039,Z1039⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R u49 Z2578 49),Z6560,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3771,Z7735,(R Z270 u8 8)⟩,⟨(R Z1330 u28 28),(R Z5127 u14 14),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1975,Z5642,Z1975,Z1975⟩,⟨(R Z2786 u120 120),(R Z6830 u28 28),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z519 12),Z4206,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),Z5230,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2247,(R (R Z5795 u39 39) u103 103),Z2247,Z2247⟩,⟨Z3032,(R Z7157 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4446,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),(R Z6232 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3207,(R Z7397 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R (R Z7667 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1114,(R Z5060 u14 14),Z1114,Z1114⟩,⟨Z1850,Z5553,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6606,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3854,Z7783,Z292⟩,⟨Z1355,(R Z5148 u14 14),Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z5678,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6856,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z564,Z4248,Z564,Z564⟩,⟨(R u93 Z1489 93),Z5257,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2280 106),(R (R Z5831 u39 39) u103 103),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3054,Z7249,Z3054,Z3054⟩⟩,⟨⟨Z927,Z4506,Z927,Z927⟩,⟨(R u80 Z1651 80),(R (R Z5396 u39 39) u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2476 80),Z6412,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3261,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u65 Z117 65)⟩,⟨Z1160,(R Z5083 u14 14),Z1160,Z1160⟩,⟨Z1867,Z5586,Z1867,Z1867⟩,⟨(R Z2676 u120 120),Z6680,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3881,(R Z7829 u64 64),(R Z352 u103 103)⟩,⟨Z1391,(R (R (R Z5171 u14 14) u39 39) u103 103),Z1391,Z1391⟩,⟨(R u106 Z2182 106),Z5719,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2968,(R (R Z6947 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u80 Z709 80),Z4322,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1507 29),Z5280,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z5990,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3089,Z7316,Z3089,Z3089⟩⟩,⟨⟨Z970,Z4547,Z970,Z970⟩,⟨Z1750,Z5441,Z1750,Z1750⟩,⟨(R u113 Z2511 113),(R (R Z6466 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3316 u120 120),Z7554,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R (R (R Z7636 u24 24) u28 28) u88 88),(R u65 Z24 65)⟩,⟨Z1018,Z4620,Z1018,Z1018⟩,⟨Z1815,(R (R Z5482 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R Z6526 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3729,(R (R Z7717 u28 28) u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R Z5112 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1960,Z5620,Z1960,Z1960⟩,⟨Z2768,Z6815,Z2768,Z2768⟩⟩,⟨⟨(R u106 Z492 106),(R Z4165 u14 14),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1444,Z5213,Z1444,Z1444⟩,⟨Z2230,(R (R Z5763 u39 39) u103 103),Z2230,Z2230⟩,⟨Z2994,Z7085,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4410,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1566 29),Z5317,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6054 u24 24) u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7352 u28 28) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R (R Z7655 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4690,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5527,Z1832,Z1832⟩,⟨(R u49 Z2588 49),Z6570,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3797,Z7742,(R u72 Z276 72)⟩,⟨Z1341,(R Z5132 u14 14),Z1341,Z1341⟩,⟨(R u56 Z2042 56),Z5652,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2831,(R (R Z6838 u28 28) u64 64),Z2831,Z2831⟩⟩,⟨⟨Z550,Z4216,Z550,Z550⟩,⟨(R u29 Z1472 29),Z5238,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2252 12),Z5806,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3037,(R (R Z7203 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨Z894,Z4463,Z894,Z894⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5373,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R Z2433 u103 103),(R Z6251 u28 28),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3232 u64 64),Z7494,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R (R (R Z7672 u24 24) u64 64) u88 88),(R u1 Z89 1)⟩,⟨(R Z1121 u24 24),(R Z5064 u14 14),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,(R (R Z5561 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u56 Z2645 56),Z6624,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z314,Z3861,(R Z7796 u64 64),Z314⟩,⟨Z1359,(R Z5155 u14 14),Z1359,Z1359⟩,⟨(R u106 Z2165 106),(R (R Z5684 u39 39) u103 103),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2893,Z6864,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z580 12),Z4258,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1493 93),Z5262,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z5855,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7264 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z931,Z4516,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5411,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2480 80),Z6432,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3294,Z7522,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z7690 u28 28),(R u65 Z127 65)⟩,⟨Z1186,(R Z5089 u14 14),Z1186,Z1186⟩,⟨(R u109 Z1905 109),Z5596,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2680 u120 120),(R Z6712 u64 64),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3885,(R Z7845 u64 64),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1395,(R Z5182 u14 14),Z1395,Z1395⟩,⟨(R u106 Z2186 106),Z5724,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2973,Z6956,Z2973,Z2973⟩⟩,⟨⟨Z722,(R (R Z4338 u39 39) u103 103),Z722,Z722⟩,⟨(R u93 Z1529 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z5998,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3093,(R (R Z7334 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z980,(R (R Z4558 u39 39) u103 103),Z980,Z980⟩,⟨(R u106 Z1756 106),Z5449,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2515 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R (R Z7570 u24 24) u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R (R (R Z7640 u24 24) u28 28) u88 88),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z4630 u39 39) u103 103),Z1025,Z1025⟩,⟨Z1820,Z5500,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z6534,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R (R Z7726 u28 28) u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R Z5116 u14 14),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1966,(R (R Z5626 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2778,(R (R Z6820 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u106 Z504 106),(R Z4178 u14 14),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1452,Z5219,Z1452,Z1452⟩,⟨Z2235,Z5776,Z2235,Z2235⟩,⟨Z3009,Z7093,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z819 80),Z4426,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1580 93),Z5326,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z6118,Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z7362,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z4706,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R (R Z5534 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z6578,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3827,(R Z7758 u64 64),(R u72 Z284 72)⟩,⟨Z1346,(R Z5137 u14 14),Z1346,Z1346⟩,⟨Z2067,Z5660,Z2067,Z2067⟩,⟨(R (R Z2837 u103 103) u120 120),Z6842,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z556,(R (R Z4222 u39 39) u103 103),Z556,Z556⟩,⟨(R u29 Z1476 29),Z5246,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2263 u42 42),Z5815,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3044,(R (R Z7229 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z907,Z4470,Z907,Z907⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5379,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6292 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3237,(R (R Z7503 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3596,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z1139,(R Z5070 u14 14),Z1139,Z1139⟩,⟨Z1858,Z5572,Z1858,Z1858⟩,⟨Z2662,Z6632,Z2662,Z2662⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3868,Z7804,(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1381 u28 28),(R Z5160 u14 14),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2172 106),Z5701,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2928 113),(R Z6877 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4280,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),Z5267,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2304 45),(R (R Z5906 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3080,(R Z7277 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z936,(R (R Z4522 u39 39) u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5429,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),(R (R (R Z6451 u24 24) u28 28) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3303,(R Z7530 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z139,Z3645,(R Z7698 u28 28),Z139⟩,⟨Z1192,(R (R (R Z5094 u14 14) u39 39) u103 103),Z1192,Z1192⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R Z6753 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4124 u14 14),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1403,(R Z5191 u14 14),Z1403,Z1403⟩,⟨Z2197,(R (R Z5730 u39 39) u103 103),Z2197,Z2197⟩,⟨Z2979,(R (R Z6974 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z747 u16 16),Z4362,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),Z6006,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3097,(R (R Z7338 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z984,Z4568,Z984,Z984⟩,⟨(R Z1786 u39 39),(R (R Z5456 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2519 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3331,(R (R Z7576 u24 24) u88 88),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z7615,(R u1 Z8 1)⟩,⟨Z992,Z4600,Z992,Z992⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3689,(R Z7705 u28 28),(R u72 Z174 72)⟩,⟨(R Z1198 u88 88),(R Z5101 u14 14),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1947,(R (R Z5609 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2734,(R (R Z6794 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),(R Z4142 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R Z5200 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2212,Z5744,Z2212,Z2212⟩,⟨(R u106 Z2986 106),(R Z7021 u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u80 Z757 80),Z4370,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1553,Z5304,Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z6024,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3102,(R Z7344 u28 28),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R (R Z7645 u24 24) u88 88),Z35⟩,⟨(R Z1036 u88 88),(R (R Z4642 u39 39) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1825,Z5512,Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z6544,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z266,Z3762,(R (R Z7732 u28 28) u64 64),Z266⟩,⟨Z1327,(R Z5124 u14 14),Z1327,Z1327⟩,⟨Z1972,Z5638,Z1972,Z1972⟩,⟨(R Z2783 u120 120),(R (R Z6825 u24 24) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z516 12),Z4198,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1463 u76 76),Z5226,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2240,(R (R Z5791 u39 39) u103 103),Z2240,Z2240⟩,⟨Z3029,(R (R Z7112 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4438 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5358,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),(R (R Z6188 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3199,(R Z7382 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R (R Z7664 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1095,(R Z5057 u14 14),Z1095,Z1095⟩,⟨Z1847,Z5541,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z6600 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3847,Z7776,(R u72 Z289 72)⟩,⟨Z1351,(R Z5145 u14 14),Z1351,Z1351⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5672 u39 39) u103 103),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u56 Z2846 56),Z6850,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z561 u76 76),Z4242,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1486 93),Z5253,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2274,(R (R Z5827 u39 39) u103 103),Z2274,Z2274⟩,⟨Z3050,(R Z7240 u28 28),Z3050,Z3050⟩⟩,⟨⟨Z923,Z4492,Z923,Z923⟩,⟨(R u80 Z1644 80),Z5388,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2470 80),(R (R Z6402 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3258,(R (R Z7508 u24 24) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R (R Z7683 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),(R Z5079 u14 14),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1864,Z5579,Z1864,Z1864⟩,⟨Z2670,(R Z6652 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z334 72),Z3878,Z7819,(R u72 Z334 72)⟩,⟨Z1388,(R (R (R Z5167 u14 14) u39 39) u103 103),Z1388,Z1388⟩,⟨(R u106 Z2178 106),Z5714,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2946,Z6918,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4310,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5276,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),(R (R Z5982 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3086,Z7310,Z3086,Z3086⟩⟩,⟨⟨Z967,Z4532,Z967,Z967⟩,⟨(R Z1736 u42 42),Z5437,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2508 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3313,Z7548,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R (R (R Z7633 u24 24) u28 28) u88 88),(R u65 Z21 65)⟩,⟨(R (R Z1011 u24 24) u28 28),Z4615,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R Z1812 u103 103),Z5478,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),(R Z6512 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z183,Z3722,(R Z7714 u28 28),Z183⟩,⟨(R u29 Z1255 29),(R (R (R Z5107 u14 14) u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1953,Z5616,Z1953,Z1953⟩,⟨(R u56 Z2750 56),(R (R Z6806 u24 24) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z459,(R (R (R Z4158 u14 14) u39 39) u103 103),Z459,Z459⟩,⟨Z1440,Z5207,Z1440,Z1440⟩,⟨Z2224,Z5752,Z2224,Z2224⟩,⟨Z2990,Z7082,Z2990,Z2990⟩⟩,⟨⟨Z776,(R (R Z4390 u39 39) u103 103),Z776,Z776⟩,⟨(R u29 Z1557 29),Z5311,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z6034,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7348 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R (R Z7652 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),(R (R Z4648 u39 39) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1829,Z5521,Z1829,Z1829⟩,⟨(R u49 Z2579 49),Z6564,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3774,Z7736,(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1333 u28 28),(R Z5128 u14 14),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z1976,Z5644,Z1976,Z1976⟩,⟨Z2787,(R Z6831 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z522 12),Z4210,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1469 29),Z5233,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2248,Z5802,Z2248,Z2248⟩,⟨Z3033,(R (R Z7176 u24 24) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4450,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z5367,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3208,(R (R Z7489 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R (R Z7668 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R Z1117 u24 24),(R Z5061 u14 14),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,Z5554,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6608,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z293,Z3855,(R Z7786 u64 64),Z293⟩,⟨Z1356,(R (R (R Z5149 u14 14) u39 39) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z5679,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6857,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4250,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2282 106),(R (R Z5835 u39 39) u103 103),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3055,Z7251,Z3055,Z3055⟩⟩,⟨⟨Z928,Z4507,Z928,Z928⟩,⟨(R Z1654 u88 88),Z5403,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u80 Z2477 80),Z6414,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3263,(R Z7513 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u65 Z118 65)⟩,⟨Z1167,(R Z5085 u14 14),Z1167,Z1167⟩,⟨Z1868,Z5589,Z1868,Z1868⟩,⟨(R Z2677 u120 120),Z6692,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u72 Z380 72),Z3882,(R Z7832 u64 64),(R u72 Z380 72)⟩,⟨Z1392,(R Z5178 u14 14),Z1392,Z1392⟩,⟨(R u106 Z2183 106),Z5720,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2969 u42 42),(R Z6948 u28 28),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R u80 Z711 80),Z4326,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1509 29),Z5282,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z5992,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3090,(R (R Z7320 u24 24) u88 88),Z3090,Z3090⟩⟩,⟨⟨Z971,Z4551,Z971,Z971⟩,⟨Z1751,Z5442,Z1751,Z1751⟩,⟨(R u113 Z2512 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R Z7560 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,(R (R (R Z7637 u24 24) u28 28) u88 88),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z4626 u39 39) u103 103),Z1019,Z1019⟩,⟨(R Z1817 u103 103),(R (R Z5483 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),(R (R Z6529 u28 28) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R Z7720 u28 28),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z5113 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1961,Z5622,Z1961,Z1961⟩,⟨Z2769,(R Z6817 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u106 Z495 106),(R Z4166 u14 14),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1446,(R (R Z5214 u39 39) u103 103),Z1446,Z1446⟩,⟨Z2232,(R (R Z5766 u39 39) u103 103),Z2232,Z2232⟩,⟨Z2999,Z7086,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4414,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1567 29),Z5318,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,Z7353,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R (R Z7656 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u29 Z1050 29),Z4698,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,Z5530,Z1833,Z1833⟩,⟨(R u49 Z2589 49),Z6572,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3799,(R Z7747 u64 64),(R u72 Z277 72)⟩,⟨Z1342,(R Z5133 u14 14),Z1342,Z1342⟩,⟨(R u56 Z2044 56),Z5654,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6839,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z551,Z4218,Z551,Z551⟩,⟨(R u29 Z1473 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2260 12),Z5808,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3038,(R Z7204 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z895,Z4466,Z895,Z895⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5374 u39 39) u103 103),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨Z2435,(R Z6252 u28 28),Z2435,Z2435⟩,⟨(R Z3233 u64 64),Z7498,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R (R Z7673 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1127,(R (R (R Z5065 u14 14) u39 39) u103 103),Z1127,Z1127⟩,⟨Z1855,(R (R Z5563 u39 39) u103 103),Z1855,Z1855⟩,⟨(R u56 Z2646 56),(R Z6626 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3863,Z7797,(R (R Z322 u8 8) u39 39)⟩,⟨Z1360,(R Z5156 u14 14),Z1360,Z1360⟩,⟨(R u106 Z2166 106),(R (R Z5686 u39 39) u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u49 Z2895 49),(R Z6868 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4262,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1494 93),Z5263,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2299 45),Z5856,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7265,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z932,Z4519,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5417,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2481 80),Z6434,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3296,Z7524,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7691 u28 28),(R u65 Z128 65)⟩,⟨Z1187,(R Z5090 u14 14),Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z5597,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R (R Z6719 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3886,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1396,(R Z5184 u14 14),Z1396,Z1396⟩,⟨(R u106 Z2187 106),(R (R Z5726 u39 39) u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2975 106),Z6957,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z724,Z4346,Z724,Z724⟩,⟨(R u93 Z1530 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),Z6000,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3094,(R (R Z7335 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z981,(R (R Z4559 u39 39) u103 103),Z981,Z981⟩,⟨Z1757,Z5453,Z1757,Z1757⟩,⟨(R u113 Z2516 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R (R Z7571 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,(R (R (R Z7641 u24 24) u28 28) u88 88),(R u65 Z29 65)⟩,⟨Z1029,(R (R Z4631 u39 39) u103 103),Z1029,Z1029⟩,⟨Z1821,Z5501,Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6536,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R Z7727 u28 28),(R u65 Z233 65)⟩,⟨Z1304,(R Z5118 u14 14),Z1304,Z1304⟩,⟨Z1967,(R (R Z5627 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2779,(R (R Z6821 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u106 Z505 106),(R Z4182 u14 14),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1454,Z5220,Z1454,Z1454⟩,⟨Z2236,Z5780,Z2236,Z2236⟩,⟨Z3018,(R (R Z7095 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4428,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5332 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R (R Z6122 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),Z7364,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R (R Z7660 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4722,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5536,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3829,Z7769,(R u72 Z285 72)⟩,⟨Z1347,(R Z5139 u14 14),Z1347,Z1347⟩,⟨(R u72 Z2069 72),Z5661,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6843,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z557,(R (R Z4223 u39 39) u103 103),Z557,Z557⟩,⟨(R u29 Z1477 29),Z5247,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2269 106),Z5816,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3046,(R (R Z7230 u24 24) u88 88),Z3046,Z3046⟩⟩,⟨⟨Z908,Z4472,Z908,Z908⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5380,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6354 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3242,(R (R Z7504 u24 24) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R (R Z7678 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z1140,(R Z5071 u14 14),Z1140,Z1140⟩,⟨Z1859,Z5574,Z1859,Z1859⟩,⟨Z2663,Z6640,Z2663,Z2663⟩⟩,⟨⟨(R u72 Z328 72),Z3873,(R Z7807 u64 64),(R u72 Z328 72)⟩,⟨(R Z1382 u28 28),(R Z5162 u14 14),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2174 106),Z5705,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2933 113),(R Z6880 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z618,(R (R Z4282 u39 39) u103 103),Z618,Z618⟩,⟨(R u93 Z1498 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),(R (R Z5907 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3082,(R Z7282 u64 64),Z3082,Z3082⟩⟩,⟨⟨Z941,(R (R Z4523 u39 39) u103 103),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5432,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2498 49),(R (R (R Z6452 u24 24) u28 28) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3306,Z7532,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R Z7699 u28 28),Z141⟩,⟨Z1193,(R Z5096 u14 14),Z1193,Z1193⟩,⟨Z1936,Z5603,Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z6756,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4126 u14 14),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1405,(R Z5192 u14 14),Z1405,Z1405⟩,⟨Z2198,(R (R Z5731 u39 39) u103 103),Z2198,Z2198⟩,⟨(R u106 Z2982 106),(R (R Z6975 u24 24) u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z748 u16 16),Z4363,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5298,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2328 109),Z6008,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3098,(R (R Z7339 u24 24) u88 88),Z3098,Z3098⟩⟩,⟨⟨Z985,Z4580,Z985,Z985⟩,⟨(R Z1787 u39 39),Z5458,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2521 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3333,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R Z7617 u64 64),(R u1 Z18 1)⟩,⟨Z993,Z4602,Z993,Z993⟩,⟨Z1800,(R (R Z5473 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R Z6496 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z177,Z3696,(R Z7706 u28 28),Z177⟩,⟨(R Z1199 u88 88),(R Z5103 u14 14),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1948,Z5611,Z1948,Z1948⟩,⟨Z2742,(R Z6795 u28 28),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z446 65),(R Z4146 u14 14),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5202,Z1410,Z1410⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,⟨Z2987,(R Z7026 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u80 Z758 80),Z4374,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z5305,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6026 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3105,(R Z7345 u28 28),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R (R Z7646 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),(R (R Z4643 u39 39) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1826,(R (R Z5513 u39 39) u103 103),Z1826,Z1826⟩,⟨Z2575,Z6548,Z2575,Z2575⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3763,Z7733,(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1328 u28 28),(R Z5125 u14 14),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1973,Z5640,Z1973,Z1973⟩,⟨(R Z2784 u120 120),(R (R Z6827 u24 24) u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u12 Z517 12),Z4202,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1464 u76 76),(R (R Z5227 u39 39) u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2241,(R (R Z5793 u39 39) u103 103),Z2241,Z2241⟩,⟨Z3030,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4439 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),Z5363,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),(R Z6190 u28 28),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3205,(R Z7387 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R (R Z7665 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1101,(R Z5058 u14 14),Z1101,Z1101⟩,⟨Z1848,(R (R Z5543 u39 39) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6602,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,Z3848,Z7778,Z290⟩,⟨Z1353,(R Z5146 u14 14),Z1353,Z1353⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5674,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u56 Z2852 56),Z6851,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z562 u76 76),Z4246,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1487 93),Z5255,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2276,(R (R Z5829 u39 39) u103 103),Z2276,Z2276⟩,⟨Z3051,(R Z7241 u28 28),Z3051,Z3051⟩⟩,⟨⟨Z924,Z4494,Z924,Z924⟩,⟨Z1645,(R (R Z5392 u39 39) u103 103),Z1645,Z1645⟩,⟨(R u80 Z2471 80),(R (R Z6404 u24 24) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3259,(R (R Z7509 u24 24) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5080 u14 14) u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1865,Z5580,Z1865,Z1865⟩,⟨Z2674,Z6656,Z2674,Z2674⟩⟩,⟨⟨Z340,Z3879,(R Z7822 u64 64),Z340⟩,⟨Z1389,(R (R (R Z5169 u14 14) u39 39) u103 103),Z1389,Z1389⟩,⟨(R u106 Z2179 106),Z5715,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2959,(R (R Z6920 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4314,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z5277 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),(R (R Z5984 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3087,Z7311,Z3087,Z3087⟩⟩,⟨⟨Z968,Z4534,Z968,Z968⟩,⟨(R Z1737 u42 42),Z5438,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2509 113),(R (R Z6462 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3314 u120 120),Z7550,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R (R (R Z7634 u24 24) u28 28) u88 88),(R u65 Z22 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z4616,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R Z1813 u103 103),Z5479,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6522 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3724,(R Z7715 u28 28),(R u72 Z186 72)⟩,⟨(R u29 Z1261 29),(R Z5109 u14 14),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1956,(R (R Z5617 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2751,(R Z6807 u28 28),Z2751,Z2751⟩⟩,⟨⟨(R u12 Z462 12),(R (R (R Z4159 u14 14) u39 39) u103 103),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1441,Z5210,Z1441,Z1441⟩,⟨Z2225,(R (R Z5753 u39 39) u103 103),Z2225,Z2225⟩,⟨(R u106 Z2991 106),(R (R Z7083 u24 24) u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4392 u39 39) u103 103),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1564 29),Z5312,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6046,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7349 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R (R Z7653 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R Z1041 u88 88),Z4684,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1830,(R (R Z5524 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R Z6566 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3793,(R Z7740 u64 64),(R (R Z273 u8 8) u14 14)⟩,⟨Z1335,(R Z5129 u14 14),Z1335,Z1335⟩,⟨Z2030,Z5645,Z2030,Z2030⟩,⟨(R u56 Z2796 56),(R Z6832 u28 28),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z525,Z4211,Z525,Z525⟩,⟨(R u29 Z1470 29),Z5234,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2249 12),Z5804,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3034,(R Z7177 u28 28),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4458,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5368,Z1604,Z1604⟩,⟨(R u109 Z2421 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3209,(R Z7490 u28 28),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z87,Z3572,(R (R Z7669 u24 24) u88 88),Z87⟩,⟨(R Z1118 u24 24),(R Z5062 u14 14),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1852,Z5557,Z1852,Z1852⟩,⟨Z2626,Z6616,Z2626,Z2626⟩⟩,⟨⟨Z298,Z3857,(R Z7790 u64 64),Z298⟩,⟨Z1357,(R Z5151 u14 14),Z1357,Z1357⟩,⟨(R u109 Z2128 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6862 u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4251,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1491 93),Z5259,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u76 76),(R (R Z5836 u39 39) u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3060,Z7257,Z3060,Z3060⟩⟩,⟨⟨Z929,Z4510,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5409,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,Z6416,Z2478,Z2478⟩,⟨Z3291,(R Z7515 u28 28),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R Z7688 u28 28),(R u65 Z125 65)⟩,⟨(R Z1170 u24 24),(R Z5087 u14 14),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1869,(R (R Z5590 u39 39) u103 103),Z1869,Z1869⟩,⟨Z2678,Z6696,Z2678,Z2678⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3883,(R Z7836 u64 64),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1393,(R Z5180 u14 14),Z1393,Z1393⟩,⟨(R u106 Z2184 106),Z5722,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2970 u42 42),Z6949,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u80 Z712 80),Z4334,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1527 93),Z5283,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2320 109),Z5994,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3091,(R (R (R Z7332 u24 24) u28 28) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z972,Z4552,Z972,Z972⟩,⟨(R u106 Z1752 106),Z5443,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2513 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,Z7564,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R (R (R Z7638 u24 24) u28 28) u88 88),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4627 u39 39) u103 103),Z1023,Z1023⟩,⟨Z1818,(R (R Z5486 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R (R Z6530 u28 28) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7721 u28 28),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R Z5114 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1962,Z5623,Z1962,Z1962⟩,⟨Z2770,(R (R (R Z6818 u24 24) u28 28) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z502,(R Z4170 u14 14),Z502,Z502⟩,⟨Z1448,Z5216,Z1448,Z1448⟩,⟨Z2233,(R (R Z5767 u39 39) u103 103),Z2233,Z2233⟩,⟨Z3005,Z7089,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4418,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1568 29),Z5322,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),(R Z6058 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3179 u64 64),Z7354,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R (R Z7657 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4702,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5531,Z1834,Z1834⟩,⟨(R u49 Z2590 49),Z6574,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z282,Z3823,Z7748,Z282⟩,⟨Z1344,(R Z5135 u14 14),Z1344,Z1344⟩,⟨(R u56 Z2047 56),(R (R Z5655 u39 39) u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2835 u120 120),Z6840,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z554,Z4219,Z554,Z554⟩,⟨(R u29 Z1474 29),Z5242,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2261 12),Z5809,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3042,(R (R Z7215 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z900,Z4467,Z900,Z900⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5376,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2456 u64 64),Z6280,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3234 u64 64),(R (R (R Z7501 u24 24) u28 28) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R (R Z7674 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1128,(R Z5067 u14 14),Z1128,Z1128⟩,⟨Z1856,(R (R Z5564 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u56 Z2647 56),(R Z6628 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3864,Z7799,(R (R Z323 u8 8) u39 39)⟩,⟨Z1376,(R (R (R Z5157 u14 14) u39 39) u103 103),Z1376,Z1376⟩,⟨(R u106 Z2170 106),Z5693,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2921 113),Z6871,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4266,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1495 93),Z5265,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2300 45),Z5860,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7266,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z933,Z4520,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2482,Z6436,Z2482,Z2482⟩,⟨Z3297,Z7525,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R (R Z7696 u28 28) u64 64),(R u65 Z129 65)⟩,⟨Z1190,(R Z5092 u14 14),Z1190,Z1190⟩,⟨(R u109 Z1917 109),Z5599,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3963,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1400,(R Z5186 u14 14),Z1400,Z1400⟩,⟨(R u106 Z2188 106),(R (R Z5727 u39 39) u103 103),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2976,(R (R (R Z6971 u24 24) u28 28) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z745 u16 16),Z4350,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5289 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z6002,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3095,(R (R Z7336 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z982,(R (R Z4560 u39 39) u103 103),Z982,Z982⟩,⟨Z1761,Z5454,Z1761,Z1761⟩,⟨(R u113 Z2517 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3326,(R (R Z7572 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),(R u65 Z31 65)⟩,⟨Z1030,(R (R Z4632 u39 39) u103 103),Z1030,Z1030⟩,⟨Z1822,Z5502,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6538,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R Z7728 u28 28),(R u65 Z239 65)⟩,⟨Z1307,(R (R (R Z5119 u14 14) u39 39) u103 103),Z1307,Z1307⟩,⟨Z1968,(R (R Z5629 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2780,(R (R Z6822 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z506 u76 76),(R Z4186 u14 14),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1457,Z5221,Z1457,Z1457⟩,⟨Z2237,Z5782,Z2237,Z2237⟩,⟨Z3023,(R (R (R Z7107 u24 24) u28 28) u88 88),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4432,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1582 93),Z5341,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),(R (R Z6124 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,Z7370,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R (R Z7661 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4726,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z5537,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6586,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3830,Z7770,(R u72 Z286 72)⟩,⟨Z1348,(R (R (R Z5140 u14 14) u39 39) u103 103),Z1348,Z1348⟩,⟨(R u72 Z2071 72),Z5662,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2839 u103 103),(R Z6847 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z558,(R (R Z4224 u39 39) u103 103),Z558,Z558⟩,⟨(R u29 Z1483 29),Z5249,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2270 106),(R (R Z5823 u39 39) u103 103),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3047,(R (R Z7231 u24 24) u88 88),Z3047,Z3047⟩⟩,⟨⟨Z920,Z4474,Z920,Z920⟩,⟨(R u80 Z1638 80),Z5381,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6356 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3243,(R (R Z7505 u24 24) u88 88),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R (R Z7680 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),(R Z5072 u14 14),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,Z5575,Z1860,Z1860⟩,⟨Z2664,Z6644,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z329 72),Z3874,(R Z7811 u64 64),(R u72 Z329 72)⟩,⟨(R Z1383 u28 28),(R Z5163 u14 14),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2175 106),(R (R Z5709 u39 39) u103 103),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2934 113),(R Z6883 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4290,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z5272,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),Z5960,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3083,(R Z7286 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z959,(R (R Z4524 u39 39) u103 103),Z959,Z959⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R (R Z6454 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3309,Z7533,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3649,(R Z7701 u28 28),(R u12 Z161 12)⟩,⟨(R Z1195 u88 88),(R Z5097 u14 14),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1937,Z5605,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R (R Z6767 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,(R Z4130 u14 14),Z406,Z406⟩,⟨Z1406,Z5197,Z1406,Z1406⟩,⟨Z2199,Z5738,Z2199,Z2199⟩,⟨Z2983,(R (R Z6979 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z750,Z4364,Z750,Z750⟩,⟨(R u93 Z1535 93),Z5300,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z6012,Z2329,Z2329⟩,⟨Z3099,(R (R Z7340 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z986,Z4588,Z986,Z986⟩,⟨(R Z1788 u39 39),Z5459,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2522,(R (R Z6486 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3335,(R Z7582 u28 28),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7620,(R u65 Z19 65)⟩,⟨Z999,Z4604,Z999,Z999⟩,⟨Z1801,Z5475,Z1801,Z1801⟩,⟨(R u49 Z2528 49),(R Z6504 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3716,(R Z7710 u28 28),(R u72 Z179 72)⟩,⟨Z1200,(R Z5104 u14 14),Z1200,Z1200⟩,⟨Z1950,Z5612,Z1950,Z1950⟩,⟨(R u56 Z2748 56),Z6799,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4150 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,Z5203,Z1411,Z1411⟩,⟨Z2220,Z5750,Z2220,Z2220⟩,⟨(R u106 Z2988 106),Z7054,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u80 Z760 80),Z4382,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1555 29),Z5306,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R Z6028 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7346 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R (R Z7648 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R (R Z4644 u39 39) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1827,Z5516,Z1827,Z1827⟩,⟨(R u49 Z2577 49),Z6552,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3764,Z7734,(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1329 u28 28),(R Z5126 u14 14),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z1974,Z5641,Z1974,Z1974⟩,⟨Z2785,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z518 12),Z4204,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1465 u76 76),Z5229,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2242,(R (R Z5794 u39 39) u103 103),Z2242,Z2242⟩,⟨Z3031,(R (R Z7127 u28 28) u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4440 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5364,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),(R Z6192 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3206,(R Z7391 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z69 65)⟩,⟨Z1102,(R Z5059 u14 14),Z1102,Z1102⟩,⟨Z1849,(R (R Z5551 u39 39) u103 103),Z1849,Z1849⟩,⟨(R u113 Z2615 113),Z6604,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z291,Z3852,(R Z7781 u64 64),Z291⟩,⟨Z1354,(R Z5147 u14 14),Z1354,Z1354⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5677,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6855 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4247,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1488 93),Z5256,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2279 106),(R (R Z5830 u39 39) u103 103),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3052,Z7248,Z3052,Z3052⟩⟩,⟨⟨Z926,Z4502,Z926,Z926⟩,⟨(R u80 Z1648 80),(R (R Z5395 u39 39) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2474 80),(R Z6406 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3260,(R (R Z7510 u24 24) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z7685 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1148,(R Z5082 u14 14),Z1148,Z1148⟩,⟨Z1866,Z5584,Z1866,Z1866⟩,⟨(R Z2675 u120 120),(R Z6672 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z343,Z3880,(R Z7826 u64 64),Z343⟩,⟨Z1390,(R (R (R Z5170 u14 14) u39 39) u103 103),Z1390,Z1390⟩,⟨(R u106 Z2180 106),(R (R Z5717 u39 39) u103 103),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2967 u42 42),Z6946,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u80 Z708 80),Z4318,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),Z5279,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),(R Z5988 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3088,Z7314,Z3088,Z3088⟩⟩,⟨⟨Z969,Z4535,Z969,Z969⟩,⟨(R u106 Z1749 106),Z5440,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2510 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3315 u120 120),(R Z7551 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R (R (R Z7635 u24 24) u28 28) u88 88),(R u65 Z23 65)⟩,⟨Z1017,Z4618,Z1017,Z1017⟩,⟨(R Z1814 u103 103),Z5480,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6524 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3726,(R Z7716 u28 28),(R Z191 u76 76)⟩,⟨(R u93 Z1281 93),(R Z5110 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5619,Z1957,Z1957⟩,⟨Z2754,Z6811,Z2754,Z2754⟩⟩,⟨⟨Z491,(R (R (R Z4160 u14 14) u39 39) u103 103),Z491,Z491⟩,⟨Z1443,Z5211,Z1443,Z1443⟩,⟨Z2229,(R (R Z5762 u39 39) u103 103),Z2229,Z2229⟩,⟨(R u106 Z2992 106),(R Z7084 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 Z806 80),Z4402,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1565 29),Z5316,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6048,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7351 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R (R Z7654 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1042,Z4688,Z1042,Z1042⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨(R u49 Z2587 49),(R Z6568 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3794,Z7741,(R u72 Z275 72)⟩,⟨Z1336,(R (R (R Z5130 u14 14) u39 39) u103 103),Z1336,Z1336⟩,⟨Z2041,Z5646,Z2041,Z2041⟩,⟨Z2828,(R Z6833 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z531,Z4215,Z531,Z531⟩,⟨(R u29 Z1471 29),Z5236,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2251 12),Z5805,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3035,Z7180,Z3035,Z3035⟩⟩,⟨⟨Z883,Z4462,Z883,Z883⟩,⟨Z1606,Z5370,Z1606,Z1606⟩,⟨(R u109 Z2424 109),(R Z6250 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3211,Z7491,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R Z7671 u24 24) u88 88),Z88⟩,⟨(R Z1119 u24 24),(R Z5063 u14 14),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1853,(R (R Z5560 u39 39) u103 103),Z1853,Z1853⟩,⟨Z2628,Z6620,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3860,(R Z7793 u64 64),Z300⟩,⟨Z1358,(R Z5152 u14 14),Z1358,Z1358⟩,⟨(R u106 Z2164 106),(R (R Z5682 u39 39) u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6863,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4254,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1492 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z5854,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3066,Z7259,Z3066,Z3066⟩⟩,⟨⟨Z930,Z4514,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5410,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2479 80),Z6420,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3293,(R Z7516 u28 28),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7689 u28 28),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),(R Z5088 u14 14),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1870,Z5593,Z1870,Z1870⟩,⟨(R Z2679 u120 120),(R Z6700 u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3884,(R Z7839 u64 64),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1394,(R Z5181 u14 14),Z1394,Z1394⟩,⟨(R u106 Z2185 106),Z5723,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2972 u42 42),Z6952,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u80 Z713 80),Z4336,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1528 93),Z5284,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z5996,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3092,(R (R Z7333 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z979,Z4556,Z979,Z979⟩,⟨(R u106 Z1755 106),Z5445,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2514 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,(R (R (R Z7567 u24 24) u28 28) u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3385,(R (R (R Z7639 u24 24) u28 28) u88 88),(R u65 Z27 65)⟩,⟨Z1024,(R (R Z4628 u39 39) u103 103),Z1024,Z1024⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u113 Z2552 113),(R (R Z6532 u28 28) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R (R Z7722 u28 28) u64 64),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R Z5115 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1963,Z5624,Z1963,Z1963⟩,⟨Z2777,(R (R Z6819 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u106 Z503 106),(R Z4171 u14 14),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1450,Z5217,Z1450,Z1450⟩,⟨Z2234,Z5774,Z2234,Z2234⟩,⟨Z3006,Z7092,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4422,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1569 29),Z5325,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2365 109),Z6066,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3180 u64 64),Z7356,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R (R Z7658 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4704,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z5533,Z1835,Z1835⟩,⟨(R u49 Z2591 49),Z6576,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,Z3826,(R Z7753 u64 64),Z283⟩,⟨Z1345,(R Z5136 u14 14),Z1345,Z1345⟩,⟨(R (R Z2052 u8 8) u39 39),Z5657,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6841,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z555,Z4220,Z555,Z555⟩,⟨(R u29 Z1475 29),Z5245,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2262 12),Z5814,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3043,(R (R (R Z7227 u24 24) u28 28) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z906,Z4468,Z906,Z906⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5377,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6290 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z7502 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z7675 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1131,(R Z5068 u14 14),Z1131,Z1131⟩,⟨Z1857,(R (R Z5565 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2652,Z6630,Z2652,Z2652⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3866,(R Z7802 u64 64),(R (R Z324 u8 8) u39 39)⟩,⟨Z1380,(R Z5159 u14 14),Z1380,Z1380⟩,⟨(R u106 Z2171 106),Z5699,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2927 113),(R Z6873 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4274,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1496 93),Z5266,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),Z5867,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3079,(R Z7271 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z934,(R (R Z4521 u39 39) u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),(R (R (R Z6450 u24 24) u28 28) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3302,Z7529,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7697 u28 28),(R u65 Z130 65)⟩,⟨Z1191,(R Z5093 u14 14),Z1191,Z1191⟩,⟨(R Z1920 u103 103),(R (R Z5600 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4122 u14 14),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1402,(R Z5190 u14 14),Z1402,Z1402⟩,⟨Z2189,(R (R Z5729 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u106 Z2978 106),(R (R Z6973 u24 24) u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z746 u16 16),Z4358,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),Z6004,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,(R (R Z7337 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z983,Z4567,Z983,Z983⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R u113 Z2518 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,(R (R Z7575 u24 24) u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3436,(R (R Z7643 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1031,(R (R Z4638 u39 39) u103 103),Z1031,Z1031⟩,⟨Z1823,Z5508,Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z6540,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3760,(R (R Z7729 u28 28) u64 64),Z244⟩,⟨Z1315,(R Z5121 u14 14),Z1315,Z1315⟩,⟨Z1969,(R (R Z5630 u39 39) u103 103),Z1969,Z1969⟩,⟨(R Z2781 u120 120),(R (R Z6823 u24 24) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z512,Z4190,Z512,Z512⟩,⟨(R Z1460 u76 76),Z5222,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2238,Z5787,Z2238,Z2238⟩,⟨Z3026,(R (R Z7110 u24 24) u88 88),Z3026,Z3026⟩⟩,⟨⟨Z830,Z4434,Z830,Z830⟩,⟨(R u93 Z1583 93),Z5353,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z6134,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3195,Z7371,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R (R Z7662 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u93 Z1088 93),Z4730,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1845,Z5539,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6592,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3842,Z7772,(R u72 Z287 72)⟩,⟨Z1349,(R Z5142 u14 14),Z1349,Z1349⟩,⟨(R u72 Z2074 72),(R (R Z5664 u39 39) u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u56 Z2841 56),Z6848,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z559 u76 76),Z4234,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2271 106),(R (R Z5825 u39 39) u103 103),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3048,(R (R Z7232 u24 24) u88 88),Z3048,Z3048⟩⟩,⟨⟨Z921,(R (R Z4484 u39 39) u103 103),Z921,Z921⟩,⟨Z1639,Z5384,Z1639,Z1639⟩,⟨(R u80 Z2468 80),(R Z6358 u28 28),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3245,(R (R Z7506 u24 24) u88 88),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),(R Z5076 u14 14),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1861,Z5576,Z1861,Z1861⟩,⟨Z2668,Z6648,Z2668,Z2668⟩⟩,⟨⟨(R u72 Z331 72),Z3875,(R Z7814 u64 64),(R u72 Z331 72)⟩,⟨(R Z1384 u28 28),(R Z5164 u14 14),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2176 106),Z5711,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2939 113),Z6887,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4294,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5274,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z5968,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3084,(R (R Z7308 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨Z960,Z4529,Z960,Z960⟩,⟨(R Z1734 u42 42),Z5434,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2506 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3311 u120 120),(R Z7538 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3651,(R Z7703 u28 28),(R Z164 u8 8)⟩,⟨(R Z1196 u88 88),(R Z5099 u14 14),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1940,Z5606,Z1940,Z1940⟩,⟨(R u113 Z2726 113),(R Z6768 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4134 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,Z5198,Z1407,Z1407⟩,⟨Z2209,Z5740,Z2209,Z2209⟩,⟨(R u106 Z2984 106),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u80 Z755 80),Z4366,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1536 93),Z5301,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),Z6016,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3100,(R (R Z7341 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z988,(R (R Z4591 u39 39) u103 103),Z988,Z988⟩,⟨Z1789,Z5461,Z1789,Z1789⟩,⟨(R u49 Z2523 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3339,(R (R Z7587 u28 28) u64 64),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36046 ok36046)
