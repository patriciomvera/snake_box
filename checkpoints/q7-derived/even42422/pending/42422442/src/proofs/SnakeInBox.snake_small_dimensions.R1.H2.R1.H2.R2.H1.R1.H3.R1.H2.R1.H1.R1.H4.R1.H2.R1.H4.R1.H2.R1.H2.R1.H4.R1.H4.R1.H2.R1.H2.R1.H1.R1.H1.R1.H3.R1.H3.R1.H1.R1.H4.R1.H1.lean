import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s37865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975227967) (lf 1130537662458789992) (lf 57349)) (node (lf 1368103) (lf 963857187447791646) (lf 130856380121176) (lf 1368103)) (node (lf 4228309023) (lf 783712105525526556) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 918834387998048310) (lf 1826971) (lf 1826971))) (node (node (lf 13356032135) (lf 3375405) (lf 9076626821371245559816) (lf 13356032135)) (node (lf 59927477723173) (lf 13087703092) (lf 8560181070686570725444) (lf 59927477723173)) (node (lf 48933166964805) (lf 98966650126366) (lf 48933166964805) (lf 48933166964805)) (node (lf 106994141370981130044981282) (lf 137997836312584) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5435940873) (lf 3473755) (lf 108861181181966) (lf 5435940873)) (node (lf 64324987297813) (lf 123156242088032) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062962225558880396) (lf 109962437656616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1621353597059530792) (lf 16845537300) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 48932092846089) (lf 98966985670680) (lf 7969822184643240591382) (lf 48932092846089)) (node (lf 31339638497305) (lf 954862082686615576) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106488855) (lf 8264952088618760306734) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 1130512369127571492) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335431) (lf 3350935) (lf 5534662808028219293704) (lf 1335431)) (node (lf 6715398561535624495238) (lf 900812289283219496) (lf 1153012775078117412) (lf 6715398561535624495238)) (node (lf 175926223028284) (lf 8265042150715703230492) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369885) (lf 8265060184905422045248) (lf 8389369885) (lf 8389369885))) (node (node (lf 900812293645844612) (lf 3178809) (lf 8560262102494514708488) (lf 900812293645844612)) (node (lf 103915460010125) (lf 954868679756505152) (lf 1153055658313941062) (lf 103915460010125)) (node (lf 48933703852041) (lf 8265060166213724373022) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876069) (lf 1130512367248523272) (lf 1876069) (lf 1876069))) (node (node (lf 29139004497941) (lf 3178857) (lf 8781478919489890746382) (lf 29139004497941)) (node (lf 134702859460757) (lf 918820090991050776) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223437) (lf 1008898683964227624) (lf 6510223437) (lf 6510223437)) (node (lf 9224444023324234301610) (lf 1130493676490096662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10478164980977407000588) (lf 286744) (lf 134151425392676) (lf 10478164980977407000588)) (node (lf 499739) (lf 13422362648) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 116559910174766) (lf 135804116164759) (lf 135804116164759)) (node (lf 13724904574675183108148) (lf 1130534359494672422) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483200005) (lf 3522835) (lf 7969669054559328321544) (lf 2483200005)) (node (lf 11342766245) (lf 810742501865848876) (lf 8560118003799113007142) (lf 11342766245)) (node (lf 46734412161093) (lf 1008892086894460956) (lf 46734412161093) (lf 46734412161093)) (node (lf 778327) (lf 1135012667670364224) (lf 778327) (lf 778327))) (node (node (lf 5167620109) (lf 3227973) (lf 107761535320076) (lf 5167620109)) (node (lf 16040583343) (lf 954873077803057219) (lf 16040583343) (lf 16040583343)) (node (lf 1044945627757707400) (lf 7822194198753371848744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676933) (lf 1130484879725854732) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957683957892) (lf 3228021) (lf 129752305074196) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 783718697226534936) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 8264961094718503436332) (lf 14430134419) (lf 14430134419)) (node (lf 130307900154029) (lf 12349038648) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 105014031999119) (lf 900827138327379996) (lf 127555697705016) (lf 105014031999119)) (node (lf 1466539) (lf 1032216) (lf 1466539) (lf 1466539)) (node (lf 53332287332425) (lf 7822284277342989189172) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975260727) (lf 1130522266879852612) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 6789140484234552836104) (lf 2617319431)) (node (lf 128105521160329) (lf 918829992434565166) (lf 9076689898154307928120) (lf 128105521160329)) (node (lf 8412634141899923931268) (lf 7084324430306089467934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490649) (lf 123158993305676) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 122891) (lf 3539279) (lf 1044912086343876620) (lf 122891)) (node (lf 1466419) (lf 1135019269370642508) (lf 1466419) (lf 1466419)) (node (lf 59929625468997) (lf 98967321215016) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577798375) (lf 1130538755796418572) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782210711) (lf 3506557) (lf 108861718052886) (lf 118209782210711)) (node (lf 135801968320663) (lf 1008900880973791256) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 112161729380396) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523735087) (lf 15838961772) (lf 8523735087) (lf 8523735087))) (node (node (lf 29140078370853) (lf 756694358199435294) (lf 118760544075846) (lf 29140078370853)) (node (lf 8389107741) (lf 7822176177757792567324) (lf 8389107741) (lf 8389107741)) (node (lf 761939) (lf 9298167918430513791028) (lf 761939) (lf 761939)) (node (lf 2072827) (lf 127553751547984) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 155655) (lf 115457101795695841518534718) (lf 1130537662727225452) (lf 155655)) (node (lf 88859811120685952419553314) (lf 10603749406) (lf 135255500439656) (lf 88859811120685952419553314)) (node (lf 8523341855) (lf 8264952078723155656732) (lf 8523341855) (lf 8523341855)) (node (lf 1663131) (lf 954863185017077814) (lf 1663131) (lf 1663131))) (node (node (lf 2751537159) (lf 3506477) (lf 7969876220142187741192) (lf 2751537159)) (node (lf 11068532857727317475340) (lf 878307492667850806) (lf 1062957271447371844) (lf 11068532857727317475340)) (node (lf 57729796874311) (lf 100066161770526) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 1130480481410842632) (lf 1876163) (lf 1876163))) (node (node (lf 149538950201356) (lf 3375457) (lf 129751902421006) (lf 149538950201356)) (node (lf 101716973740181) (lf 1335422) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436432399) (lf 8265060171711282511912) (lf 5436432399) (lf 5436432399)) (node (lf 15638241481) (lf 1130511268542185492) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560988168) (lf 105564055535640) (lf 972859988790345750) (lf 10330573028832560988168)) (node (lf 106115288719541) (lf 98964502642712) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 100067235512366) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1130533259848810532) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597579) (lf 3514795) (lf 6789041405042750504968) (lf 1597579)) (node (lf 8486322024707295297670) (lf 918841537642201128) (lf 8781478931584518651940) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 7896125283639350624284) (lf 12953559225) (lf 12953559225)) (node (lf 15101304989) (lf 8265096213702441074752) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 3391803) (lf 1153049057083326472) (lf 1138699)) (node (lf 25841409253391) (lf 1008911880586788928) (lf 1099005860212703312) (lf 25841409253391)) (node (lf 119310502125765) (lf 116558836432926) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 1130522262853320712) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 140747018469390) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1134992876326060056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794705) (lf 7822203208151649861676) (lf 794705) (lf 794705)) (node (lf 59930564993069) (lf 1130512368188047382) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 121506572181645) (lf 138546787147800) (lf 107763280150566) (lf 121506572181645)) (node (lf 516123) (lf 13690830872) (lf 516123) (lf 516123)) (node (lf 8191327264458147414166) (lf 963865986225324078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461525) (lf 1130511270958104632) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000343173) (lf 3326231) (lf 101164197019656) (lf 10000343173)) (node (lf 11342766217) (lf 878307491996762156) (lf 1044926379995037734) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 6346436652957855711262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 9298122893429356281928) (lf 778271) (lf 778271))) (node (node (lf 112710479093899) (lf 3211591) (lf 127552744914956) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 13422362691) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630859) (lf 7379481348182792060968) (lf 630859) (lf 630859)) (node (lf 15369543845) (lf 16845471756) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650343447) (lf 3211639) (lf 828743700665794580) (lf 30238650343447)) (node (lf 101717107957911) (lf 963862685005709336) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 7527136367765052981292) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980484269) (lf 16845930564) (lf 16980484269) (lf 16980484269))) (node (node (lf 999903581552459918) (lf 954848888547205148) (lf 135252279214136) (lf 999903581552459918)) (node (lf 2056347) (lf 6715326497336932417564) (lf 2056347) (lf 2056347)) (node (lf 12691792317210438565960) (lf 8265042163909842763828) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13798732086116386390070) (lf 1130538759554515012) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 1153011673687425032) (lf 2617434119)) (node (lf 7181017131) (lf 95668451393582) (lf 1071957873766563896) (lf 7181017131)) (node (lf 5839069255) (lf 9297933719155262193694) (lf 5839069255) (lf 5839069255)) (node (lf 1153045214564942040) (lf 963886876946251860) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 385039) (lf 3473749) (lf 1153052355886694412) (lf 385039)) (node (lf 12282405043) (lf 14227767363) (lf 12282405043) (lf 12282405043)) (node (lf 100344827885064449117683724) (lf 7896026211044618059816) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 1130504671069667342) (lf 16040911047) (lf 16040911047))) (node (node (lf 963870386419851410) (lf 3408255) (lf 130851950936086) (lf 963870386419851410)) (node (lf 9076626847213796245654) (lf 810743593928343576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771141) (lf 116559775957036) (lf 134704738771141) (lf 134704738771141)) (node (lf 131407344877742) (lf 16846323828) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 88255274414891845003001860) (lf 810737553727979550) (lf 134153707094086) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 6420241642551826022428) (lf 12685058221) (lf 12685058221)) (node (lf 778323) (lf 7379562420672666271798) (lf 778323) (lf 778323)) (node (lf 68727329366077) (lf 138005084799056) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 1130538762775740532) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 774711497837576227) (lf 17181818990) (lf 100617059377319)) (node (lf 12819292335) (lf 100066027552796) (lf 12819292335) (lf 12819292335)) (node (lf 6510321741) (lf 1008906380545622070) (lf 6510321741) (lf 6510321741))) (node (node (lf 4899151881) (lf 3506479) (lf 7969885227341442498568) (lf 4899151881)) (node (lf 11611234445) (lf 12214362166) (lf 972886377069412422) (lf 11611234445)) (node (lf 57729259986953) (lf 7822284265248361283614) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 10402988040) (lf 1892547) (lf 1892547))) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 17181032462) (lf 82814444134824463330082835)) (node (lf 103916265447589) (lf 138551552360572) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449747471) (lf 8265096200508301541416) (lf 7449747471) (lf 7449747471)) (node (lf 7315742763) (lf 1130531059751780372) (lf 7315742763) (lf 7315742763))) (node (node (lf 221203) (lf 109964249595928) (lf 101166076067876) (lf 221203)) (node (lf 864792845495992488) (lf 12214255640) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441748167) (lf 8265006131814288850990) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 1130504672680280102) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1089541) (lf 3293449) (lf 6789068426640514777096) (lf 1089541)) (node (lf 57727112241189) (lf 1008913530189774888) (lf 1153030367264423972) (lf 57727112241189)) (node (lf 581699) (lf 918820094346887196) (lf 581699) (lf 581699)) (node (lf 16980353229) (lf 8265105220901695832128) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624254603) (lf 3408193) (lf 6789041407241773760524) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 12885450816) (lf 140753998102608) (lf 11142328850567594852366)) (node (lf 119310502125705) (lf 963857190132301854) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 1130534357481406472) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 3309933) (lf 675621313334919188) (lf 99516339626117)) (node (lf 1499191) (lf 783713199668314136) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 9297942734051098345516) (lf 5839167571) (lf 5839167571)) (node (lf 13429788191944845590604) (lf 1130537656955863062) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 990895282651873420) (lf 756694358065217564) (lf 127554489745446) (lf 990895282651873420)) (node (lf 1564861) (lf 14227767320) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 11677974574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 1130531062167699512) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074117765) (lf 3490073) (lf 118756383326216) (lf 11074117765)) (node (lf 11342749833) (lf 1008900885470511148) (lf 7305793459875714990136) (lf 11342749833)) (node (lf 125907840344261) (lf 7527028273677414498334) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 13422805064) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552835717) (lf 3424585) (lf 135249326424076) (lf 112711552835717)) (node (lf 12953444521) (lf 1135017070347386952) (lf 12953444521) (lf 12953444521)) (node (lf 1679437) (lf 783718702595293224) (lf 1679437) (lf 1679437)) (node (lf 7047274567) (lf 1130512367516958732) (lf 7047274567) (lf 7047274567))) (node (node (lf 84023517546408279848181778) (lf 3449251) (lf 8560172037099036901396) (lf 84023517546408279848181778)) (node (lf 135802505339063) (lf 92367432777752) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 9298023798844391161900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127393965) (lf 655387) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 319523) (lf 1008895937198424092) (lf 118760409858116) (lf 319523)) (node (lf 4362575917) (lf 8264852999531353325596) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 112162266251316) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805928259766) (lf 1130531063107223622) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 7969741112153366380552) (lf 10134560903)) (node (lf 15772000427) (lf 900818892459933748) (lf 8560262128882793775160) (lf 15772000427)) (node (lf 127007083520135) (lf 7379481342685233922078) (lf 127007083520135) (lf 127007083520135)) (node (lf 843877) (lf 14228111444) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3424599) (lf 6789077437138304417806) (lf 783713206178758790)) (node (lf 16308953267) (lf 1135023667417153620) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 7822284270745919422504) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 1130522263255973902) (lf 15503777959) (lf 15503777959))) (node (node (lf 31337759301653) (lf 3539327) (lf 6125057705276382412822) (lf 31337759301653)) (node (lf 35737953558581) (lf 954858784151683096) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 963864886713696300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1958121) (lf 16846340214) (lf 1958121) (lf 1958121))) (node (node (lf 125906229469349) (lf 864780749256523806) (lf 15570108496) (lf 125906229469349)) (node (lf 16980091053) (lf 8264916049926136627228) (lf 16980091053) (lf 16980091053)) (node (lf 1827037) (lf 8265006136212335362102) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 1044953871208480856) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 630578719991365640) (lf 1335429)) (node (lf 127005875314855) (lf 810740302842593320) (lf 6789149506826970382372) (lf 127005875314855)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 8265042170506912530496) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261111943) (lf 3391797) (lf 1044909887320621064) (lf 110512261111943)) (node (lf 11611185293) (lf 900825483422752832) (lf 8560262136579375169606) (lf 11611185293)) (node (lf 57730333745221) (lf 109961766567966) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925283) (lf 747682759421771784) (lf 1925283) (lf 1925283))) (node (node (lf 12013723795) (lf 3195235) (lf 8560036925811680657422) (lf 12013723795)) (node (lf 134702591025317) (lf 783712100156669976) (lf 134702591025317) (lf 134702591025317)) (node (lf 12322920488879407054918) (lf 8265105207707556298792) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15906726059) (lf 1130538756333289492) (lf 15906726059) (lf 15906726059))) (node (node (lf 1269907) (lf 116559171977240) (lf 118758262374436) (lf 1269907)) (node (lf 105565532897448) (lf 1008911876090232856) (lf 105565532897448) (lf 105565532897448)) (node (lf 135804250415303) (lf 109962840309806) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329300565) (lf 1130522264866586662) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 4630585349) (lf 3440913) (lf 6124994647185017716744) (lf 4630585349)) (node (lf 31338833158153) (lf 1135014319756378152) (lf 9076870031144286797860) (lf 31338833158153)) (node (lf 1630403) (lf 954848891365916700) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 9298167925027583557696) (lf 6510338135) (lf 6510338135))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 82472767504396) (lf 7453250302387237781643)) (node (lf 12819226791) (lf 105561572532288) (lf 12819226791) (lf 12819226791)) (node (lf 128106595131529) (lf 10604232734) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 140754333794312) (lf 16443580645) (lf 16443580645))) (node (node (lf 810733704834072708) (lf 3424627) (lf 107762072190996) (lf 810733704834072708)) (node (lf 65424767508519) (lf 10603446296) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 9297969755648862617644) (lf 14430150867) (lf 14430150867)) (node (lf 13429788191944442740780) (lf 11141341222) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10551960965571011592206) (lf 819744752848519196) (lf 107764488110136) (lf 10551960965571011592206)) (node (lf 2056381) (lf 117656200593432) (lf 2056381) (lf 2056381)) (node (lf 48934106603545) (lf 8264961099116549947444) (lf 48934106603545) (lf 48934106603545)) (node (lf 9298262528114529304756) (lf 1130538758749208632) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 134149546344456) (lf 13221798021)) (node (lf 128104447385737) (lf 94568939765804) (lf 891813886658396216) (lf 128104447385737)) (node (lf 125908377247941) (lf 756691607272882206) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 9298113888429124780108) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918828891447050372) (lf 3490125) (lf 1153012773467504652) (lf 918828891447050372)) (node (lf 1417385) (lf 963882483530252364) (lf 1417385) (lf 1417385)) (node (lf 59928820162629) (lf 7527082322370501181480) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798663) (lf 1130531059214909452) (lf 7986798663) (lf 7986798663))) (node (node (lf 118208171532435) (lf 3391869) (lf 140747421122580) (lf 118208171532435)) (node (lf 100617327796375) (lf 864785690750451736) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 900814491930394668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826438324271) (lf 14496784472) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1368227) (lf 13087506460) (lf 134153572876356) (lf 1368227)) (node (lf 4094074909) (lf 6346436651858344083484) (lf 4094074909) (lf 4094074909)) (node (lf 119311374647496) (lf 954862085505450036) (lf 119311374647496) (lf 119311374647496)) (node (lf 2056315) (lf 1130538759688732742) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 7305739390291907379208) (lf 11208351879)) (node (lf 1417261) (lf 954862087988478004) (lf 1153055657374416952) (lf 1417261)) (node (lf 8486466154191170060422) (lf 9297942726354516951070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942183) (lf 14362329174) (lf 942183) (lf 942183))) (node (node (lf 95668115988614) (lf 3277145) (lf 90169483231246) (lf 95668115988614)) (node (lf 64324987412517) (lf 14362894422) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 7527172394363048755240) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621353597059760200) (lf 1130538755930636302) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 48932092846103) (lf 107212852920344) (lf 7305658333195195957270) (lf 48932092846103)) (node (lf 35737953558553) (lf 95665967710232) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 11543756844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105581) (lf 1130494776941264932) (lf 2105581) (lf 2105581))) (node (node (lf 8412526040113757855906) (lf 918823944785068062) (lf 16509747280) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 7822203199355556839452) (lf 4362592303) (lf 4362592303)) (node (lf 1810587) (lf 900819989488533558) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345000124) (lf 1130537661385048152) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902529118) (lf 1130538761970434152) (lf 155653)) (node (lf 30239724216359) (lf 1008895937332641822) (lf 134154915053656) (lf 30239724216359)) (node (lf 8523341879) (lf 7084360458003596869660) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 8265096208204882935862) (lf 1728715) (lf 1728715))) (node (node (lf 7305658333200028598407) (lf 3391789) (lf 1153022668803866632) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 98964502765620) (lf 1153030369411907652) (lf 59926403915789)) (node (lf 57729259987013) (lf 810734802801426462) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 137999849668635) (lf 1892581) (lf 1892581))) (node (node (lf 5435924489) (lf 3490139) (lf 9530114062) (lf 5435924489)) (node (lf 93089501971846011145191444) (lf 16912769148) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1062970472097464460) (lf 9298059825442386935848) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1621353596925313064) (lf 1130493676355878932) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10330428896601853558792) (lf 98960543219736) (lf 8560117995003019984918) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 1008905279020367896) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426915254295) (lf 98967723868206) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986896947) (lf 1130522264732368932) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1597575) (lf 3416479) (lf 78074452492296) (lf 1597575)) (node (lf 8486322024707362447522) (lf 900827139132686376) (lf 7305739405685070168100) (lf 8486322024707362447522)) (node (lf 175926223028280) (lf 109961632350236) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 112163071557696) (lf 15101305045) (lf 15101305045))) (node (node (lf 900812293645844612) (lf 3211577) (lf 1153040260990173192) (lf 900812293645844612)) (node (lf 130303739076749) (lf 963875879145463872) (lf 1044953867785797712) (lf 130303739076749)) (node (lf 57729796874249) (lf 112160789856286) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 85221278613512) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190542357) (lf 3211625) (lf 9076626824669780443150) (lf 46731190542357)) (node (lf 134702322458773) (lf 963856087935844376) (lf 134702322458773) (lf 134702322458773)) (node (lf 663629) (lf 138549740404776) (lf 663629) (lf 663629)) (node (lf 1941613) (lf 1130494776001740822) (lf 1941613) (lf 1941613))) (node (node (lf 10478164998020038606868) (lf 1335320) (lf 135250937036836) (lf 10478164998020038606868)) (node (lf 1007677) (lf 954875276826345496) (lf 1007677) (lf 1007677)) (node (lf 135804653068439) (lf 9298113871936450363438) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576213) (lf 1130537658029604902) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 1153003977105915912) (lf 4630683653)) (node (lf 101716168335525) (lf 819749701120606252) (lf 1153022670817132582) (lf 101716168335525)) (node (lf 46734412128261) (lf 138548935098396) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604055) (lf 112163608428616) (lf 8523604055) (lf 8523604055))) (node (node (lf 5167751181) (lf 3293509) (lf 108861046964236) (lf 5167751181)) (node (lf 16040452239) (lf 963880277192015939) (lf 16040452239) (lf 16040452239)) (node (lf 8560262138234951729288) (lf 8264916056523206393896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 1130485979237498892) (lf 15906676901) (lf 15906676901))) (node (node (lf 954862087519248516) (lf 3277173) (lf 134150351650836) (lf 954862087519248516)) (node (lf 93694038668630720082395158) (lf 810740295393411096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309182611) (lf 100067101294636) (lf 16309182611) (lf 16309182611)) (node (lf 16980484325) (lf 16845832248) (lf 16980484325) (lf 16980484325))) (node (node (lf 855771350710796430) (lf 918823944650850332) (lf 129754720993336) (lf 855771350710796430)) (node (lf 2056371) (lf 138546921832472) (lf 2056371) (lf 2056371)) (node (lf 53332287332377) (lf 8265006135112823734324) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826975162455) (lf 1130531062973005892) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 7305649318299359805448) (lf 4764803079)) (node (lf 8560118005452542083208) (lf 1008901984982138926) (lf 1153030368606601272) (lf 8560118005452542083208)) (node (lf 8412670170696942895236) (lf 7527046288075924013086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345474265) (lf 138552156323916) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 122887) (lf 3375445) (lf 1062926485121794060) (lf 122887)) (node (lf 3691421747) (lf 112163273293900) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 7084369471799921393704) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 10403037198) (lf 15638257863) (lf 15638257863))) (node (node (lf 118209782145159) (lf 3539325) (lf 10066984982) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 11543085080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237829) (lf 9298077842039919706156) (lf 121510599237829) (lf 121510599237829)) (node (lf 13503584176538450182190) (lf 16846258284) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 24741763391493) (lf 756691603313459230) (lf 127556637229126) (lf 24741763391493)) (node (lf 12953559221) (lf 8264898035527627112476) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 1008905281033994292) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 138004279394384) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 286727) (lf 17249050849) (lf 1130537662861443182) (lf 286727)) (node (lf 88859811084653856798556166) (lf 13087522846) (lf 17181769832) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 98966515908636) (lf 12953575607) (lf 12953575607)) (node (lf 9224371956932425629850) (lf 117659958689846) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 4899020807) (lf 3359023) (lf 8560172030501967134728) (lf 4899020807)) (node (lf 11068532865973856059404) (lf 1008906383028650038) (lf 140750642348100) (lf 11068532865973856059404)) (node (lf 44535120453641) (lf 9297978755151535980574) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 1130481580922486792) (lf 1876131) (lf 1876131))) (node (node (lf 149538950201352) (lf 3408225) (lf 130851414065166) (lf 149538950201352)) (node (lf 99517816152213) (lf 1032259) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449747527) (lf 112161460944936) (lf 7449747527) (lf 7449747527)) (node (lf 15638012073) (lf 1130512368053829652) (lf 15638012073) (lf 15638012073))) (node (node (lf 10330573028832560971784) (lf 105557613084696) (lf 140747555340310) (lf 10330573028832560971784)) (node (lf 101717107974313) (lf 864791188308672536) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151174) (lf 819750798149206062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 1130534359360454692) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335443) (lf 3547567) (lf 8559928836122088685576) (lf 1335443)) (node (lf 1384489) (lf 954870334661230632) (lf 1153022670682914852) (lf 1384489)) (node (lf 17248559289) (lf 8265060165114212745244) (lf 17248559289) (lf 17248559289)) (node (lf 14832804045) (lf 116561118134336) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3506491) (lf 1153055654153191432) (lf 1006739467)) (node (lf 61026049810471) (lf 1008911876090257472) (lf 140753058463824) (lf 61026049810471)) (node (lf 128106595147973) (lf 9298113863140357341214) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 1044920334828765192) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339626131) (lf 3342697) (lf 1153040261392826382) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 85770362912792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 7895990184446622285868) (lf 5436448841) (lf 5436448841)) (node (lf 68726792429613) (lf 137998776270870) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 846763051944411276) (lf 138551552344088) (lf 108862791794726) (lf 846763051944411276)) (node (lf 1007679) (lf 1135019264605519896) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571222) (lf 123156980039726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 1130512370469748792) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074084997) (lf 3408153) (lf 107761266884616) (lf 11074084997)) (node (lf 15637749927) (lf 900827139401121836) (lf 140748629082150) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 6420223629252828135454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523603999) (lf 963880279876485192) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552835723) (lf 3293511) (lf 129751768203276) (lf 112711552835723)) (node (lf 11745468585) (lf 13423370312) (lf 11745468585) (lf 11745468585)) (node (lf 15772262603) (lf 8264925063722461151272) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1130494775330652172) (lf 1892455) (lf 1892455))) (node (node (lf 47830836387863) (lf 3252619) (lf 7969822183543728963604) (lf 47830836387863)) (node (lf 135802102669491) (lf 1008898681950502936) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 7896071249239915102252) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906480301) (lf 13288128539) (lf 15906480301) (lf 15906480301))) (node (node (lf 8191210140077751713934) (lf 954870333855924252) (lf 17181376568) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 7084261378811794538524) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12691760790363645214744) (lf 109963242962996) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13798700558169410289718) (lf 140754334285892) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764917767) (lf 3178789) (lf 6789149491433807593480) (lf 4764917767)) (node (lf 7181033515) (lf 819754099167117364) (lf 1098979471933440056) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 774706005782396958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140752589668572) (lf 123159530176596) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 3154370575) (lf 3490133) (lf 81373390077966) (lf 3154370575)) (node (lf 12148170899) (lf 14228676692) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 8264961092519480180776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 1130511268139532302) (lf 16040911015) (lf 16040911015))) (node (node (lf 963870385950048390) (lf 3441023) (lf 134150485868566) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 819750793317302296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307415701) (lf 9298113870836938735660) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040960233) (lf 16509747227) (lf 16040960233) (lf 16040960233))) (node (node (lf 88255274414894044026257412) (lf 810734798842003486) (lf 135253218738246) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 6715389547731715719196) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 7527136373262611120182) (lf 778315) (lf 778315)) (node (lf 14020088513050675347516) (lf 138005219033168) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1106053) (lf 141304157438144) (lf 140754334695542) (lf 1106053)) (node (lf 96218610196615) (lf 774711505823563816) (lf 135256305746036) (lf 96218610196615)) (node (lf 12819292319) (lf 819740902544556060) (lf 12819292319) (lf 12819292319)) (node (lf 8389402717) (lf 138550679928886) (lf 8389402717) (lf 8389402717))) (node (node (lf 4899282953) (lf 3522863) (lf 8560181037701221892104) (lf 4899282953)) (node (lf 15906218155) (lf 13087719478) (lf 1044943972181082182) (lf 15906218155)) (node (lf 48933703852101) (lf 7896071241543333707806) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892515) (lf 16845438984) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3514795) (lf 6125057700878335901710) (lf 10134659219)) (node (lf 103916265447573) (lf 711654505045000216) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449698375) (lf 116559507521576) (lf 7449698375) (lf 7449698375)) (node (lf 7449960491) (lf 1130533258775068692) (lf 7449960491) (lf 7449960491))) (node (node (lf 221195) (lf 112161125400600) (lf 107763145932836) (lf 221195)) (node (lf 864792845495992488) (lf 1135007169977434136) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415315) (lf 105564793733166) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 1130511269750145062) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 3326217) (lf 666607517010395144) (lf 872488965)) (node (lf 31338833174537) (lf 11275624488) (lf 8560262117887677497380) (lf 31338833174537)) (node (lf 614467) (lf 8265096193911231774748) (lf 614467) (lf 614467)) (node (lf 14832738461) (lf 117660629778496) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476787339) (lf 3440961) (lf 1152999579327774732) (lf 11476787339)) (node (lf 11745452199) (lf 13087801408) (lf 1153049062452035672) (lf 11745452199)) (node (lf 128106595147913) (lf 123155906297886) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 1130537656016338952) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670533) (lf 3162479) (lf 7969669061156398088212) (lf 117108525670533)) (node (lf 31339772796967) (lf 918821190502694936) (lf 31339772796967) (lf 31339772796967)) (node (lf 7718215763) (lf 7379508371979579588652) (lf 7718215763) (lf 7718215763)) (node (lf 13429788191944845590572) (lf 1130538756467507222) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 8117414155484147122316) (lf 774708756574732316) (lf 130853024677926) (lf 8117414155484147122316)) (node (lf 1548467) (lf 1135023662652096536) (lf 1548467) (lf 1548467)) (node (lf 1777753) (lf 1135002772065714222) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 1130533261190987832) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 127552476479496) (lf 13221601413)) (node (lf 15637749925) (lf 11544059948) (lf 882806687403638840) (lf 15637749925)) (node (lf 112713432342661) (lf 8264898036627138740254) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 1135017065716875336) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3457353) (lf 17181016076) (lf 112711552966797)) (node (lf 1433769) (lf 109959619084355) (lf 1433769) (lf 1433769)) (node (lf 44535388921925) (lf 6715425583125804515368) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274535) (lf 137998105182220) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 8560181044298291658772) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 783720896249823256) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 864785694911365164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298226494919463764140) (lf 1269840) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 352291) (lf 10469269532) (lf 127556503011396) (lf 352291)) (node (lf 4362575901) (lf 86871887822876) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 918833288486420532) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805928128694) (lf 1130533262130511942) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 8560036922513145774088) (lf 11208302727)) (node (lf 11745452171) (lf 900818886352986164) (lf 9076770962947600744504) (lf 11745452171)) (node (lf 1035945575462789314) (lf 7895990176750040891422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876645) (lf 1135023662786642004) (lf 876645) (lf 876645))) (node (node (lf 86871016292486) (lf 3490135) (lf 675618014800035854) (lf 86871016292486)) (node (lf 16308920467) (lf 116556688949315) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871693) (lf 8265006128515753967656) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870068535266164902) (lf 1130531059349127182) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 48929945346069) (lf 1335363) (lf 6789140491931134230550) (lf 48929945346069)) (node (lf 31339772813353) (lf 1008901980485435416) (lf 31339772813353) (lf 31339772813353)) (node (lf 8117540287063797563540) (lf 123156845821996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105583) (lf 2097307) (lf 2105583) (lf 2105583))) (node (node (lf 99517413499013) (lf 864777994370547742) (lf 15838576720) (lf 99517413499013)) (node (lf 16980091037) (lf 94568469331996) (lf 16980091037) (lf 16980091037)) (node (lf 1810643) (lf 105565330604086) (lf 1810643) (lf 1810643)) (node (lf 141304224719085) (lf 1130531064315183192) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 7969624018563054534664) (lf 1597573)) (node (lf 100617059360903) (lf 819747502097350696) (lf 7305658340891777351716) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 105563585773596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820701) (lf 109964048269376) (lf 6241820701) (lf 6241820701))) (node (node (lf 110512261111941) (lf 3424565) (lf 1062924286098538504) (lf 110512261111941)) (node (lf 15906218149) (lf 918839888039215168) (lf 1153040265150922822) (lf 15906218149)) (node (lf 48933166948361) (lf 900806795349000222) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 1130494775062216712) (lf 1990851) (lf 1990851))) (node (node (lf 14161207443) (lf 3228003) (lf 7305739393590442262542) (lf 14161207443)) (node (lf 134702591025301) (lf 810733698323546136) (lf 134702591025301) (lf 134702591025301)) (node (lf 12322848423588385046542) (lf 117659019165736) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16040943819) (lf 10066550806) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269899) (lf 116553870237720) (lf 127554355527716) (lf 1269899)) (node (lf 105565532881064) (lf 12885426200) (lf 105565532881064) (lf 105565532881064)) (node (lf 119311441649815) (lf 7822338317239982850094) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329300533) (lf 1044926383417786406) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 6789077433839769534472) (lf 1409392645)) (node (lf 57728185999397) (lf 92369916510248) (lf 7305739406784581795878) (lf 57728185999397)) (node (lf 1663171) (lf 117658213859356) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 1008911878103760960) (lf 794719) (lf 794719))) (node (node (lf 1155085) (lf 3547567) (lf 90169349013516) (lf 1155085)) (node (lf 11745419407) (lf 918844280247222339) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906121) (lf 1134993975972691998) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 1130481581190922252) (lf 15638241477) (lf 15638241477))) (node (node (lf 954848892909928580) (lf 3539315) (lf 108861583835156) (lf 954848892909928580)) (node (lf 65424767508503) (lf 1134993975837704216) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 810742499382820908) (lf 16309199059) (lf 16309199059)) (node (lf 16980484331) (lf 16845684774) (lf 16980484331) (lf 16980484331))) (node (node (lf 10551960982613777399830) (lf 864780749122306076) (lf 108863999754296) (lf 10551960982613777399830)) (node (lf 1564851) (lf 15033171992) (lf 1564851) (lf 1564851)) (node (lf 53332287348809) (lf 100067638165556) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041811574325428) (lf 1130512371275055172) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1105927) (lf 3490077) (lf 135249057988616) (lf 1105927)) (node (lf 12416524425) (lf 810743601377476654) (lf 7969885253729721565240) (lf 12416524425)) (node (lf 117111747289221) (lf 6420241643651337650206) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 954875279644983372) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 918828892453707914) (lf 3359055) (lf 828739302619283468) (lf 918828892453707914)) (node (lf 1581229) (lf 1008918479804039244) (lf 1581229) (lf 1581229)) (node (lf 44535388872717) (lf 7822230227550390878248) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 1130533258238197772) (lf 7986798631) (lf 7986798631))) (node (node (lf 118209782145171) (lf 3416479) (lf 90170020102166) (lf 118209782145171)) (node (lf 135801968418983) (lf 918828887084204056) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530437) (lf 7822338316140471222316) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449960495) (lf 16846094424) (lf 7449960495) (lf 7449960495))) (node (node (lf 1400995) (lf 1135014318951071772) (lf 135253084520516) (lf 1400995)) (node (lf 8389107765) (lf 6641584557038233780252) (lf 8389107765) (lf 8389107765)) (node (lf 123159866687688) (lf 117659824472116) (lf 123159866687688) (lf 123159866687688)) (node (lf 1024123) (lf 140754334302278) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 828737103596027912) (lf 13355835527)) (node (lf 24741897609229) (lf 1008905283517022260) (lf 1153056756886061112) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 783713205037154334) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942187) (lf 138553498501216) (lf 942187) (lf 942187))) (node (node (lf 783713206178758790) (lf 3359067) (lf 91268994875406) (lf 783713206178758790)) (node (lf 31339638464533) (lf 15033720928) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629901) (lf 7822320299542938452008) (lf 130306960629901) (lf 130306960629901)) (node (lf 1621353597059760168) (lf 1130485979774369812) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 31337759285257) (lf 86865915133976) (lf 8560036930209727168534) (lf 31337759285257)) (node (lf 31339772715033) (lf 819754091852234776) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834291348) (lf 1135001672554086444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105577) (lf 1130504672546062372) (lf 2105577) (lf 2105577))) (node (node (lf 8412490009117514285188) (lf 918821190502998046) (lf 2097232) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 8264925057125391384604) (lf 4362592287) (lf 4362592287)) (node (lf 1827027) (lf 7896125297933001785398) (lf 1827027) (lf 1827027)) (node (lf 9445872513899808129212) (lf 1130538760896692312) (lf 9445872513899808129212) (lf 9445872513899808129212)))))) (node (node (node (node (node (lf 286725) (lf 14093884496544902398014) (lf 140754334580840) (lf 286725)) (node (lf 30239724199943) (lf 10603487262) (lf 135254426697816) (lf 30239724199943)) (node (lf 4228243487) (lf 7379508363183486566428) (lf 4228243487) (lf 4228243487)) (node (lf 2056403) (lf 116560447045686) (lf 2056403) (lf 2056403))) (node (node (lf 1122313) (lf 3440941) (lf 7305793433487435923464) (lf 1122313)) (node (lf 11068316684945203691532) (lf 864791188308672547) (lf 972885277557784644) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 7527091324072197799966) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 16844980251) (lf 1925349) (lf 1925349))) (node (node (lf 149534520999944) (lf 3539291) (lf 118756785979406) (lf 149534520999944)) (node (lf 93091568025198314593337364) (lf 16912449603) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 900812292907139112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257865) (lf 1130494775867523092) (lf 15638257865) (lf 15638257865))) (node (node (lf 10330573011789929414664) (lf 100066497314840) (lf 9076626829067826954262) (lf 10330573011789929414664)) (node (lf 11511025036863824265240) (lf 12080021528) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65426781003847) (lf 7896026214343152943150) (lf 65426781003847) (lf 65426781003847)) (node (lf 111830139851395719213236274) (lf 1044925283906158628) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1204363) (lf 3449251) (lf 6051171642093026263048) (lf 1204363)) (node (lf 8486285992611741450374) (lf 918826688060915747) (lf 7969822192339821985828) (lf 8486285992611741450374)) (node (lf 175926223011896) (lf 900805695837372444) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101305037) (lf 918839885556187200) (lf 15101305037) (lf 15101305037))) (node (node (lf 109962438189190) (lf 3277113) (lf 8781695088973470040072) (lf 109962438189190)) (node (lf 8707709974640019669132) (lf 963877535526600768) (lf 140751984590928) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 918821193858514974) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852597349) (lf 137997836746760) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801155093) (lf 3228009) (lf 891790796914212878) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 1008892084880637976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 11275321384) (lf 6510223433) (lf 6510223433)) (node (lf 68726792478797) (lf 1130504671606538262) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10478164998020038606860) (lf 548888) (lf 17181212708) (lf 10478164998020038606860)) (node (lf 516147) (lf 963882476215304216) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 954858786970566702) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 1130538757541249062) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630814725) (lf 3162391) (lf 90169080578056) (lf 4630814725)) (node (lf 92919941079177) (lf 864785697394393132) (lf 8560181054193896308774) (lf 92919941079177)) (node (lf 97926681115943860034904130) (lf 10470015004) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6376054815) (lf 116561655005256) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217805837) (lf 3342661) (lf 9395896332) (lf 42334217805837)) (node (lf 96218744414351) (lf 963880284506996808) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258696) (lf 94569274638376) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16443547845) (lf 10403020812) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 3309941) (lf 135249863294996) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 819747494782369816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 9297978762848117375020) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906676941) (lf 13153894427) (lf 15906676941) (lf 15906676941))) (node (node (lf 999886538786652302) (lf 918841536836894748) (lf 130854232637496) (lf 999886538786652302)) (node (lf 1400987) (lf 6198817663272125448220) (lf 1400987) (lf 1400987)) (node (lf 48933972287513) (lf 105565196386356) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975162423) (lf 1130533261996294212) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1543626759) (lf 3473695) (lf 7969732104954111623176) (lf 1543626759)) (node (lf 1400875) (lf 11678277678) (lf 972878680488017976) (lf 1400875)) (node (lf 8412670172895966150788) (lf 8264916051025648255006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564942040) (lf 13691240524) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 3154370575) (lf 3391829) (lf 140746884251660) (lf 3154370575)) (node (lf 7717953587) (lf 1008922877850550356) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939109294114947140) (lf 7379517376979811090472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 16845488142) (lf 15638257831) (lf 15638257831))) (node (node (lf 819742003734659206) (lf 3359103) (lf 118757322850326) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 1135001672419213336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007239381) (lf 918828890439909420) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040943791) (lf 16846274670) (lf 16040943791) (lf 16040943791))) (node (node (lf 55528894341157) (lf 774708756708950046) (lf 129755660517446) (lf 55528894341157)) (node (lf 12953559197) (lf 92369446043676) (lf 12953559197) (lf 12953559197)) (node (lf 1007709) (lf 138550545711156) (lf 1007709) (lf 1007709)) (node (lf 2056427) (lf 138004547862608) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 548871) (lf 17249050817) (lf 1130538762373087342) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1134993975838007326) (lf 135255768875116) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 7084369465202851627036) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 963870384271835190) (lf 1810525) (lf 1810525))) (node (node (lf 1677795333) (lf 3408175) (lf 1153029265873731592) (lf 1677795333)) (node (lf 11068532865973856010252) (lf 12214255651) (lf 8560262135479863541828) (lf 11068532865973856010252)) (node (lf 57730333745223) (lf 819742002056183838) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 1130484879457419272) (lf 1925351) (lf 1925351))) (node (node (lf 149538950184968) (lf 3440993) (lf 134149948997646) (lf 149538950184968)) (node (lf 134702322573477) (lf 1597566) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436399631) (lf 9298077839840896450600) (lf 5436399631) (lf 5436399631)) (node (lf 1049465172316979368) (lf 137998642053140) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 237595) (lf 107215269134360) (lf 1153040261929697302) (lf 237595)) (node (lf 106115288719529) (lf 918834384642424856) (lf 106115288719529) (lf 106115288719529)) (node (lf 103366625961301253300994070) (lf 7527136368864564609070) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 1130537657895387172) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597587) (lf 3178761) (lf 5534689829625983565832) (lf 1597587)) (node (lf 31338833174565) (lf 963862690173468712) (lf 8781532974780047196196) (lf 31338833174565)) (node (lf 1153027620231151800) (lf 112160655638556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980353237) (lf 9298113881832055013440) (lf 16980353237) (lf 16980353237))) (node (node (lf 9597722763) (lf 3350935) (lf 1153056753664835592) (lf 9597722763)) (node (lf 61026049777679) (lf 1008913531800387648) (lf 140753326932048) (lf 61026049777679)) (node (lf 110514274869385) (lf 954849990877544478) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 1130531058946473992) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108525670547) (lf 3195245) (lf 82473304375316) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 756691601501437976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 8264925065921484406828) (lf 6510223437) (lf 6510223437)) (node (lf 59930162339885) (lf 1130522263792844822) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 990878240020267148) (lf 734173611149213724) (lf 11140726822) (lf 990878240020267148)) (node (lf 417835) (lf 112158642372632) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 1008901982499110958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664330421) (lf 138001057972280) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221568645) (lf 3424537) (lf 108860778528776) (lf 13221568645)) (node (lf 101716168335497) (lf 918828892922937388) (lf 8560262118987189125158) (lf 101716168335497)) (node (lf 97926681115943859833552900) (lf 7084306415907579953182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321431) (lf 123158724870216) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293049477) (lf 3375433) (lf 130851279847436) (lf 95118293049477)) (node (lf 12953444525) (lf 1135017068199903304) (lf 12953444525) (lf 12953444525)) (node (lf 13758980235) (lf 95668786282536) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 1130504670935449612) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 3277175) (lf 9002839851673342902292) (lf 47832447000599)) (node (lf 105015777091751) (lf 11274616856) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 8265006130714777223212) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127590605) (lf 13288824902) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1335331) (lf 963856087936163868) (lf 108864805060676) (lf 1335331)) (node (lf 1548349) (lf 7526983236581629083676) (lf 1548349) (lf 1548349)) (node (lf 123709622509781) (lf 9298059832039456702516) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805189939383) (lf 138001997496390) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 7305658325498614562824) (lf 4765048839)) (node (lf 11745468587) (lf 864790095440904244) (lf 1107986671322398776) (lf 11745468587)) (node (lf 127008023060679) (lf 6715398556030482104350) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589668568) (lf 1008922873220038740) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 96217938911371) (lf 3359063) (lf 8559955861018387841038) (lf 96217938911371)) (node (lf 16308936883) (lf 1135023665269669972) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114897932) (lf 100066832859176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 1130512367651176462) (lf 16577781959) (lf 16577781959))) (node (node (lf 963870386419851398) (lf 3473791) (lf 135249997512726) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 864786790262095896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704738771093) (lf 954857687458938924) (lf 134704738771093) (lf 134704738771093)) (node (lf 1958125) (lf 16510050422) (lf 1958125) (lf 1958125))) (node (node (lf 99517413531813) (lf 819744752982736926) (lf 17181491270) (lf 99517413531813)) (node (lf 16980091061) (lf 7084324429206577840156) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 7822284278442500816950) (lf 680011) (lf 680011)) (node (lf 14020088513050675216444) (lf 17181139024) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 76974940848136) (lf 1138821)) (node (lf 127005338443943) (lf 878296496611885096) (lf 17181868148) (lf 127005338443943)) (node (lf 12819226783) (lf 7527136358968959959068) (lf 12819226783) (lf 12819226783)) (node (lf 6510321693) (lf 12214845494) (lf 6510321693) (lf 6510321693))) (node (node (lf 40134926082057) (lf 3277107) (lf 1153030365385375752) (lf 40134926082057)) (node (lf 95119232770189) (lf 100066497904694) (lf 1062958370958999622) (lf 95119232770189)) (node (lf 57729796874309) (lf 8265006123018195828766) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 738675560167014408) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3539297) (lf 6789140487533087719438) (lf 12013707411)) (node (lf 134702859493557) (lf 756690501989793816) (lf 134702859493557) (lf 134702859493557)) (node (lf 7449698319) (lf 9298113868637915480104) (lf 7449698319) (lf 7449698319)) (node (lf 16040960235) (lf 1130534358286712852) (lf 16040960235) (lf 16040960235))) (node (node (lf 1286299) (lf 112155286855704) (lf 108862657576996) (lf 1286299)) (node (lf 105565532897460) (lf 100064014286872) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441748119) (lf 864786794422992942) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329415253) (lf 1130512369261789222) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409359877) (lf 3375377) (lf 7969660047360073564168) (lf 1409359877)) (node (lf 57728185999399) (lf 13087604776) (lf 8781695104366632828964) (lf 57728185999399)) (node (lf 680003) (lf 116558702215196) (lf 680003) (lf 680003)) (node (lf 16980353181) (lf 963875881829974080) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624270987) (lf 3473729) (lf 81373255860236) (lf 13624270987)) (node (lf 11745452175) (lf 1135014321366990912) (lf 1153055659521900632) (lf 11745452175)) (node (lf 128107668906181) (lf 1008893186406088734) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 1130538755527983112) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 3285391) (lf 90169885884436) (lf 117110136348821)) (node (lf 34638441930791) (lf 963857187447488536) (lf 34638441930791) (lf 34638441930791)) (node (lf 7718232147) (lf 8264952087519248678956) (lf 7718232147) (lf 7718232147)) (node (lf 13429720636300764741676) (lf 11007123492) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1302559) (lf 783715955829489692) (lf 135251071254566) (lf 1302559)) (node (lf 1548459) (lf 116556688949272) (lf 1548459) (lf 1548459)) (node (lf 53332287348821) (lf 7084369478396991160372) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513849524) (lf 1130534360702631992) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 129751499767816) (lf 11074183301)) (node (lf 101716168319113) (lf 11543273516) (lf 8560172056890246201400) (lf 101716168319113)) (node (lf 125908377215173) (lf 92369580261406) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 8265096220299510841420) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 774704907278172292) (lf 3391821) (lf 1153011673955860492) (lf 774704907278172292)) (node (lf 1581231) (lf 954875276826345539) (lf 1581231) (lf 1581231)) (node (lf 59928551710789) (lf 7084360464600666636328) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986864231) (lf 972862741059141644) (lf 7986864231) (lf 7986864231))) (node (node (lf 84023517546408279848181766) (lf 3219847) (lf 1153030366190682132) (lf 84023517546408279848181766)) (node (lf 135802102669479) (lf 810742494416699416) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 8265042159511796252716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1957999) (lf 2056272) (lf 1957999) (lf 1957999))) (node (node (lf 417827) (lf 10940022812) (lf 129755526299716) (lf 417827)) (node (lf 8389140541) (lf 9297870667660967264284) (lf 8389140541) (lf 8389140541)) (node (lf 1008925627905638600) (lf 8265096207105371308084) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805122822326) (lf 1130534361642156102) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 1153012773199069192) (lf 13355786375)) (node (lf 15772016811) (lf 918833290969448500) (lf 1153040264211398712) (lf 15772016811)) (node (lf 963880284776317062) (lf 8264925058224903012382) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 942181) (lf 123159664394326) (lf 942181) (lf 942181))) (node (node (lf 95667109314694) (lf 3539287) (lf 7969669057857863204878) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 14362632278) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 105564391079976) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 1130534357884059662) (lf 1908841) (lf 1908841))) (node (node (lf 31337759301641) (lf 89620666875928) (lf 8560027923010472411158) (lf 31337759301641)) (node (lf 31339772813337) (lf 11677319192) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 1008900882987483180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248919785) (lf 2097403) (lf 17248919785) (lf 17248919785))) (node (node (lf 125905692565637) (lf 878307491057238046) (lf 15972810832) (lf 125905692565637)) (node (lf 1564735) (lf 9297933718055750565916) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 8265042165009354391606) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 1130533263338471512) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8559919828922833928200) (lf 1138823)) (node (lf 127005875364007) (lf 864783498371137576) (lf 7969741127546529169444) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 9298023790048298139676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 900825487046672448) (lf 8389369933) (lf 8389369933))) (node (node (lf 92368171745412) (lf 3359031) (lf 1071931485487497224) (lf 92368171745412)) (node (lf 12684992653) (lf 918839882200670272) (lf 9003056051943247773766) (lf 12684992653)) (node (lf 57729259970569) (lf 7822338308443889827870) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 1130504670667014152) (lf 1990819) (lf 1990819))) (node (node (lf 7748434236364146507923) (lf 3260771) (lf 828740402130911246) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 819740897712504856) (lf 103915996881045) (lf 103915996881045)) (node (lf 12322920488879407054862) (lf 963862687690440744) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040943787) (lf 10403102742) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286173) (lf 123156241842200) (lf 129753378816036) (lf 1286173)) (node (lf 516157) (lf 1135012667535654936) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 112161863598126) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329169461) (lf 1130531060959739942) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2483134469) (lf 3490065) (lf 7305586267904576503816) (lf 2483134469)) (node (lf 57727112224777) (lf 107213659029544) (lf 828753596270444582) (lf 57727112224777)) (node (lf 1728707) (lf 963856090620674076) (lf 1728707) (lf 1728707)) (node (lf 8523620447) (lf 138551351017536) (lf 8523620447) (lf 8523620447))) (node (node (lf 3020005381) (lf 3178821) (lf 91268860657676) (lf 3020005381)) (node (lf 16040452263) (lf 918844288233209928) (lf 16040452263) (lf 16040452263)) (node (lf 1044953874296258756) (lf 7379472340983537303592) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241445) (lf 666609712476880908) (lf 15638241445) (lf 15638241445))) (node (node (lf 954862087519248530) (lf 3178869) (lf 9932767252) (lf 954862087519248530)) (node (lf 65424633258023) (lf 86869874556952) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916691) (lf 7084369473998944649260) (lf 14295916691) (lf 14295916691)) (node (lf 15906726093) (lf 12348489755) (lf 15906726093) (lf 15906726093))) (node (node (lf 10551960982613777399822) (lf 864776894858919964) (lf 12348686392) (lf 10551960982613777399822)) (node (lf 1564843) (lf 123153758814232) (lf 1564843) (lf 1564843)) (node (lf 53332287348761) (lf 819754096684089396) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 107757508788251) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 17180983304) (lf 1006706695)) (node (lf 15637881001) (lf 819750800632234030) (lf 8560181064089500958776) (lf 15637881001)) (node (lf 8412670172896167502018) (lf 6641602572536254922782) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457315920) (lf 117661435084876) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918828892453707908) (lf 3408207) (lf 1153022669072302092) (lf 918828892453707908)) (node (lf 1581225) (lf 13690830915) (lf 1581225) (lf 1581225)) (node (lf 59929625501773) (lf 7896017203845363302440) (lf 59929625501773) (lf 59929625501773)) (node (lf 6912794663) (lf 1130534357749841932) (lf 6912794663) (lf 6912794663))) (node (node (lf 100615985488007) (lf 3441021) (lf 91269531746326) (lf 100615985488007)) (node (lf 105015642742935) (lf 954857684640038936) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771155) (lf 7896125292435443646508) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523735143) (lf 15570526312) (lf 8523735143) (lf 8523735143))) (node (node (lf 1466531) (lf 89620667678748) (lf 17181474884) (lf 1466531)) (node (lf 4094009373) (lf 7084306414808068325404) (lf 4094009373) (lf 4094009373)) (node (lf 123159866671304) (lf 963869284760207412) (lf 123159866671304) (lf 123159866671304)) (node (lf 1040507) (lf 118757658394704) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 7969822176946659196936) (lf 11208417415)) (node (lf 59926403964965) (lf 12080930868) (lf 891820483728162884) (lf 59926403964965)) (node (lf 1646665) (lf 6715425577628246376478) (lf 1646665) (lf 1646665)) (node (lf 876611) (lf 15033417824) (lf 876611) (lf 876611))) (node (node (lf 1006739465) (lf 3391835) (lf 101164599672846) (lf 1006739465)) (node (lf 64325255864357) (lf 15033172035) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062970472097464516) (lf 7896107275837910876200) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13282128667113555558440) (lf 9932333076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48929945329673) (lf 92369915805720) (lf 7305739397988488773654) (lf 48929945329673)) (node (lf 35737953542185) (lf 864790088797028376) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 7379508373079091216430) (lf 1761367) (lf 1761367)) (node (lf 140753462198504) (lf 1130511269615927332) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 8412526037914533249156) (lf 918841536971112478) (lf 127557845188696) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 95667980976156) (lf 8523358271) (lf 8523358271)) (node (lf 1827019) (lf 8265060179407863906358) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 1130533264412213352) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 548869) (lf 14093884496544365527102) (lf 1130534364192292972) (lf 548869)) (node (lf 88858040197222780681601030) (lf 10940039198) (lf 17181638744) (lf 88858040197222780681601030)) (node (lf 8523341871) (lf 7527082315773431414812) (lf 8523341871) (lf 8523341871)) (node (lf 2056395) (lf 9298113876334496874550) (lf 2056395) (lf 2056395))) (node (node (lf 1677795335) (lf 3457325) (lf 882780299124572168) (lf 1677795335)) (node (lf 11068532865973856059428) (lf 864791194952532022) (lf 1044942872669454404) (lf 11068532865973856059428)) (node (lf 48933703852103) (lf 8264961087021922041886) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 138004682096667) (lf 1990885) (lf 1990885))) (node (node (lf 1225023080049508360) (lf 3318163) (lf 127552879132686) (lf 1225023080049508360)) (node (lf 101716973740197) (lf 16913031292) (lf 101716973740197) (lf 101716973740197)) (node (lf 1062970472097415308) (lf 7822338313941447966760) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15638257833) (lf 1130504671472320532) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573028832560988180) (lf 100060054863896) (lf 1153022669743390742) (lf 10330573028832560988180)) (node (lf 11511056563710483300376) (lf 1135006070465789976) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 65426781003799) (lf 8264961095818015064110) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896691) (lf 1130531060825522212) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335435) (lf 3482023) (lf 6124958618387998687240) (lf 1335435)) (node (lf 8486322021408760414342) (lf 918826693899681832) (lf 8560118002699601379364) (lf 8486322021408760414342)) (node (lf 12953575609) (lf 7822338307344378200092) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 7896161332227578953792) (lf 16980386013) (lf 16980386013))) (node (node (lf 109962438189188) (lf 3359035) (lf 9003056017858387312648) (lf 109962438189188)) (node (lf 1433647) (lf 1008911876090232867) (lf 1062977062656868432) (lf 1433647)) (node (lf 99135164195684672269221896) (lf 8265096195010743402526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 972862740790706184) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801187861) (lf 3260777) (lf 1107963581578215438) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 10469212184) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 663625) (lf 1134999473530830888) (lf 663625) (lf 663625)) (node (lf 68726792478765) (lf 1130511268676403222) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 103914386137229) (lf 1597464) (lf 101166210285606) (lf 103914386137229)) (node (lf 516139) (lf 1008918473160097816) (lf 516139) (lf 516139)) (node (lf 9076798002144061571270) (lf 117659421818926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134706483601589) (lf 140754334040102) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9463472261) (lf 3277079) (lf 91268592222216) (lf 9463472261)) (node (lf 12416524455) (lf 864785690951942188) (lf 1153030367398641702) (lf 12416524455)) (node (lf 97926090784102505085681668) (lf 1134992876461064220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1040479) (lf 117661166649416) (lf 1040479) (lf 1040479))) (node (node (lf 95118293049483) (lf 3162439) (lf 118756651761676) (lf 95118293049483)) (node (lf 131403384938639) (lf 13423108168) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296242312) (lf 7084333443002902364200) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443547813) (lf 9396248588) (lf 16443547813) (lf 16443547813))) (node (node (lf 17044108140563) (lf 3162487) (lf 17181081620) (lf 17044108140563)) (node (lf 101717107957927) (lf 864783491727163416) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 819749698637578284) (lf 1744981) (lf 1744981)) (node (lf 16980484301) (lf 13154607172) (lf 16980484301) (lf 16980484301))) (node (node (lf 999903581552459926) (lf 954852741669879836) (lf 134152767569976) (lf 999903581552459926)) (node (lf 2056363) (lf 6346391615862070296604) (lf 2056363) (lf 2056363)) (node (lf 53332287234073) (lf 7896107282434980642868) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975031351) (lf 1130534361507938372) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 8560027915313891016712) (lf 2617368583)) (node (lf 3154485291) (lf 13087653934) (lf 1044936275599687736) (lf 3154485291)) (node (lf 1630279) (lf 94568603549726) (lf 1630279) (lf 1630279)) (node (lf 123709958095064) (lf 117661971955796) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 253967) (lf 3424597) (lf 1153049057351761932) (lf 253967)) (node (lf 92487031301390908245950482) (lf 14228414548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344237589254090412032012) (lf 7527091329569755938856) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 1130494775464869902) (lf 16577847527) (lf 16577847527))) (node (node (lf 963857191810515078) (lf 3383707) (lf 127553416003606) (lf 963857191810515078)) (node (lf 9076653869361651925142) (lf 94566456066072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510599237781) (lf 8265096202707324796972) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040911023) (lf 16375832692) (lf 16040911023) (lf 16040911023))) (node (node (lf 88255274378863047984037892) (lf 783715955963707422) (lf 130855172161606) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 756690507761254428) (lf 16980123837) (lf 16980123837)) (node (lf 761883) (lf 12080627764) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 138004682096720) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286739) (lf 141304224555201) (lf 140754334629998) (lf 286739)) (node (lf 88859811120685952352403462) (lf 89620801896478) (lf 135255903092846) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 8264961085922410414108) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 123157516910646) (lf 6510321749) (lf 6510321749))) (node (node (lf 2751668233) (lf 3457327) (lf 891787498379329544) (lf 2751668233)) (node (lf 11611234469) (lf 12215148598) (lf 1153040265016705092) (lf 11611234469)) (node (lf 48933166964745) (lf 7527136360068471586846) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 1130485978969063432) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3473761) (lf 135249460641806) (lf 1543675923)) (node (lf 134702322573461) (lf 138549404876924) (lf 134702322573461) (lf 134702322573461)) (node (lf 6376005647) (lf 918826691416653864) (lf 6376005647) (lf 6376005647)) (node (lf 7449976939) (lf 1130522263658627092) (lf 7449976939) (lf 7449976939))) (node (node (lf 253979) (lf 109962102112280) (lf 91270471270436) (lf 253979)) (node (lf 106115288703145) (lf 1008906378532012056) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038939215151126) (lf 7822284274044454305838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 1130538757407031332) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 81372987424776) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1008898686447255592) (lf 8560181053094384680996) (lf 22542605918217)) (node (lf 565315) (lf 9298077833243826683932) (lf 565315) (lf 565315)) (node (lf 14832803997) (lf 954868682575216704) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476770955) (lf 3375425) (lf 78074720927756) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 12886237248) (lf 140753863868496) (lf 11142112669538808283150)) (node (lf 128107668906183) (lf 117658348077086) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 1130533257969762312) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136283283) (lf 3244397) (lf 6789077440436839301140) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 774706000279355416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 95669054717996) (lf 6510223433) (lf 6510223433)) (node (lf 68726792233005) (lf 1130531059885998102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 990895282651873428) (lf 878288799225069596) (lf 118758396592166) (lf 990895282651873428)) (node (lf 94905178124558540946620442) (lf 1008922871206674456) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061472918) (lf 138550143057966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134705544077493) (lf 1130522266074546232) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000375941) (lf 3473689) (lf 9127460872) (lf 10000375941)) (node (lf 12416524453) (lf 954857689941966892) (lf 1153049059096592422) (lf 12416524453)) (node (lf 117111747322053) (lf 7379454321087469649950) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321375) (lf 138551887888456) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093893) (lf 3408201) (lf 134149814779916) (lf 112710479093893)) (node (lf 1433773) (lf 1135017065582231619) (lf 1433773) (lf 1433773)) (node (lf 1053954476615417994) (lf 9297942731852075089960) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986815079) (lf 1130511268005314572) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447049751) (lf 3342711) (lf 7305793440084505690132) (lf 47832447049751)) (node (lf 105015777091735) (lf 1134999473395925016) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 105564659515436) (lf 64327135043605) (lf 64327135043605)) (node (lf 130307497500845) (lf 16845946950) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 303139) (lf 963877533110681628) (lf 13153992772) (lf 303139)) (node (lf 4362575925) (lf 7822131141761518780444) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764553) (lf 900818889976905780) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805928259798) (lf 1130522267014070342) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 747672310303211528) (lf 9597689991)) (node (lf 11611234443) (lf 878307492533633076) (lf 140749837041720) (lf 11611234443)) (node (lf 118210990497927) (lf 7084333437505344225310) (lf 118210990497927) (lf 118210990497927)) (node (lf 140752589652184) (lf 138552693194836) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 96217938911367) (lf 3408215) (lf 82472901722126) (lf 96217938911367)) (node (lf 12282388627) (lf 1135023662652096579) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 7527136365566029725736) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 137998239399950) (lf 16577781927) (lf 16577781927))) (node (node (lf 13745439023113) (lf 3506559) (lf 17181098006) (lf 13745439023113)) (node (lf 1515577) (lf 918829986595848216) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 117659287601196) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248936169) (lf 16509788278) (lf 17248936169) (lf 17248936169))) (node (node (lf 99517145063557) (lf 819741998096760862) (lf 14496235600) (lf 99517145063557)) (node (lf 12684992669) (lf 7895981168451274506268) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608356753915930) (lf 7896071254737473241142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 17181925456) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 6789032397843495747592) (lf 1204357)) (node (lf 100616656707719) (lf 783718705078321192) (lf 17181884534) (lf 100616656707719)) (node (lf 864796144030826654) (lf 7822284264148849655836) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 1135007170112225334) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605869319544422404) (lf 3375413) (lf 972852292208951304) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 100064014393398) (lf 140750776565830) (lf 12684992677)) (node (lf 44535120437257) (lf 105563719991326) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 1130493675550572552) (lf 1925315) (lf 1925315))) (node (node (lf 14161191059) (lf 3162467) (lf 8560027918612425900046) (lf 14161191059)) (node (lf 101716973625493) (lf 774704900767711256) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449665551) (lf 954855488435683368) (lf 7449665551) (lf 7449665551)) (node (lf 15906726091) (lf 1130537656821645332) (lf 15906726091) (lf 15906726091))) (node (node (lf 1302683) (lf 112163272884248) (lf 11006509092) (lf 1302683)) (node (lf 101717040857256) (lf 954868679756480536) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610110881991) (lf 7896107279136445759534) (lf 122610110881991) (lf 122610110881991)) (node (lf 64329148440629) (lf 137999850012710) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2483101701) (lf 3408145) (lf 82472499068936) (lf 2483101701)) (node (lf 57727112241161) (lf 1134999476013858856) (lf 1153049058962374692) (lf 57727112241161)) (node (lf 1614019) (lf 9298113862040845713436) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 123158187999296) (lf 1826911) (lf 1826911))) (node (node (lf 13624500363) (lf 3506497) (lf 7231790286609372577804) (lf 13624500363)) (node (lf 16040452267) (lf 105564056043584) (lf 16040452267) (lf 16040452267)) (node (lf 119310502109321) (lf 138549069316126) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 140747891343368) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283269) (lf 3482023) (lf 101165002326036) (lf 117110136283269)) (node (lf 31339772698647) (lf 1008893184392282136) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151123) (lf 98967589650476) (lf 5839151123) (lf 5839151123)) (node (lf 13429788191944845393964) (lf 16845668388) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10551816850382935736334) (lf 810737553593761820) (lf 17181229094) (lf 10551816850382935736334)) (node (lf 1548443) (lf 14362001432) (lf 1548443) (lf 1548443)) (node (lf 48934106603593) (lf 7379517383576880857140) (lf 48934106603593) (lf 48934106603593)) (node (lf 1103514964915290292) (lf 1130537659237564472) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 130851011411976) (lf 13221666949)) (node (lf 128105521160357) (lf 13087637548) (lf 1153029269094957112) (lf 128105521160357)) (node (lf 117111478853765) (lf 9297915704756752678942) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 116561923440716) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918820095354028164) (lf 3457357) (lf 747674509326467084) (lf 918820095354028164)) (node (lf 12953428137) (lf 954875284275494988) (lf 12953428137) (lf 12953428137)) (node (lf 42336231399437) (lf 7379508369780556333096) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 1130522263121756172) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615985488019) (lf 3375485) (lf 1044916484390387732) (lf 100615985488019)) (node (lf 135802102669463) (lf 819749693805658136) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974708232082422267924) (lf 109962706092076) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523735147) (lf 14496235547) (lf 8523735147) (lf 8523735147))) (node (node (lf 1351843) (lf 10469531676) (lf 130855037943876) (lf 1351843)) (node (lf 4094074925) (lf 711654511487467548) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687700) (lf 116560312827956) (lf 123159866687700) (lf 123159866687700)) (node (lf 1112522164304265398) (lf 1130537660177088582) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 7231952413996934955016) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 918833285130903604) (lf 1153049060304551992) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 95668115193886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 827427) (lf 138552827412566) (lf 827427) (lf 827427))) (node (node (lf 95668115988618) (lf 3178841) (lf 8559964868217642598414) (lf 95668115988618)) (node (lf 1482805) (lf 14362001475) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 864783495888109608) (lf 121509793800333) (lf 121509793800333)) (node (lf 57731139051561) (lf 1130537656418992142) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 48929945346057) (lf 85766403489816) (lf 6789149499130388987926) (lf 48929945346057)) (node (lf 35737953558569) (lf 1135002771930857496) (lf 35737953558569) (lf 35737953558569)) (node (lf 9002984002601856041108) (lf 138550008840236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941737) (lf 747687708499165220) (lf 1941737) (lf 1941737))) (node (node (lf 6641602578041397330052) (lf 900827138461597726) (lf 16375513168) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 774704906270769180) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 109963377180726) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 1130534362850115672) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1152998479547695112) (lf 1204359)) (node (lf 127005875298439) (lf 900812295390167080) (lf 8560036937906308562980) (lf 127005875298439)) (node (lf 1441187619047702584) (lf 864776898818342940) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241755165) (lf 7896125303430559924288) (lf 6241755165) (lf 6241755165))) (node (node (lf 109960357789828) (lf 3424567) (lf 140746615816200) (lf 109960357789828)) (node (lf 15906218125) (lf 918841539252813888) (lf 1153049061244076102) (lf 15906218125)) (node (lf 57730333810761) (lf 7896125284738862252062) (lf 57730333810761) (lf 57730333810761)) (node (lf 8929278100447367282850) (lf 1130511267736879112) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1220629) (lf 3342691) (lf 8560117990604973473806) (lf 1220629)) (node (lf 134702859460773) (lf 864776894657298456) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448841) (lf 123156577386536) (lf 5436448841) (lf 5436448841)) (node (lf 15772246187) (lf 16845553686) (lf 15772246187) (lf 15772246187))) (node (node (lf 10478020865789331144716) (lf 123158389325848) (lf 130852890460196) (lf 10478020865789331144716)) (node (lf 499755) (lf 105561572507672) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 8265096203806836424750) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936101522781798452) (lf 1130533259983028262) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 675614716265152520) (lf 4630618117)) (node (lf 57728185999369) (lf 783720904101576748) (lf 7969822193439333613606) (lf 57728185999369)) (node (lf 1613893) (lf 123155772080156) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 12885934144) (lf 6510338079) (lf 6510338079))) (node (node (lf 3020136461) (lf 3195205) (lf 101164465455116) (lf 3020136461)) (node (lf 12819226767) (lf 954873083104755784) (lf 12819226767) (lf 12819226767)) (node (lf 972888033719779464) (lf 7527046293573482151976) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443613413) (lf 666609718919331852) (lf 16443613413) (lf 16443613413))) (node (node (lf 954862087049461892) (lf 3195253) (lf 118757188632596) (lf 954862087049461892)) (node (lf 65425170161703) (lf 774711497837576216) (lf 65425170161703) (lf 65425170161703)) (node (lf 16309215443) (lf 7822239236948668891180) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639757) (lf 12349300792) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86441664369572064459407374) (lf 878307490923020316) (lf 118759604551736) (lf 86441664369572064459407374)) (node (lf 2056383) (lf 16912449560) (lf 2056383) (lf 2056383)) (node (lf 48934106505241) (lf 7379562419573154644020) (lf 48934106505241) (lf 48934106505241)) (node (lf 69826975260759) (lf 138001863278660) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 6125057697579801018376) (lf 1543577607)) (node (lf 15637749897) (lf 864786796906020910) (lf 8781541992974418231352) (lf 15637749897)) (node (lf 7822338331541218279556) (lf 6715389548831227346974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401323098192) (lf 963882478899740748) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1171471) (lf 3457359) (lf 972854491232206860) (lf 1171471)) (node (lf 105564794618024) (lf 13691805772) (lf 105564794618024) (lf 105564794618024)) (node (lf 59928820162573) (lf 8264952085320225423400) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1130537656284774412) (lf 16040927463) (lf 16040927463))) (node (node (lf 118208171532423) (lf 3473789) (lf 101165136543766) (lf 118208171532423)) (node (lf 135802505322663) (lf 963864884028997656) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530389) (lf 8265060173910305767468) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438291503) (lf 16846225512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1351717) (lf 107212853723164) (lf 13288210502) (lf 1351717)) (node (lf 8389107757) (lf 7527028272577902870556) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 123157382692916) (lf 778333) (lf 778333)) (node (lf 1007731) (lf 138003205521488) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 8560117987306438590472) (lf 13355901063)) (node (lf 59926403964941) (lf 12080144436) (lf 7969885260326791331908) (lf 59926403964941)) (node (lf 44535120453701) (lf 8264952079822667284510) (lf 44535120453701) (lf 44535120453701)) (node (lf 942147) (lf 16912466044) (lf 942147) (lf 942147))) (node (node (lf 5435940877) (lf 3440987) (lf 107761669537806) (lf 5435940877)) (node (lf 64325255864341) (lf 15033983072) (lf 64325255864341) (lf 64325255864341)) (node (lf 990904631520952460) (lf 8265042157312772997160) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13282128667113555558440) (lf 10403086356) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 48932092846101) (lf 94568939094040) (lf 828744800177422358) (lf 48932092846101)) (node (lf 35737953542169) (lf 900818886352863256) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 7896017207143898185774) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 891802896575283236) (lf 1990771) (lf 1990771))) (node (node (lf 8412526040113556504708) (lf 954849988058832926) (lf 129756868477016) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 9297942725255005323292) (lf 4228309039) (lf 4228309039)) (node (lf 2056415) (lf 112162400469046) (lf 2056415) (lf 2056415)) (node (lf 69826975227999) (lf 1130534363923857512) (lf 69826975227999) (lf 69826975227999)))))))
set_option maxRecDepth 524288 in
private def p37865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b408992f2a7f71b4437f53f984ce0ac29fbc6c903fd4fd605680d4a7e71e1c3d943b78f0e1b143d941c9876e0ec432781c8a7e30d441a583caa1c7030c87153ef886e1b240ff812b026a00bc0648464a7db10441b153eb8226059a971c2b10fba4b8a9f4c8ad1255079e0e7803d0506079a9f3c113027d4f9609a8328a7c702b407a53e1815a03c29efc0ad01b11f563f088128fa71f4c34787d4a60f065c983860aa7af065c2f893d6a7b704b49ed466f886e188c31284648cdb19bc2f8866c868b0d144b5889f92a2227a9eec4370d8a1194317856f035d4f6e31781aea7b31f443e783610b514f5e07a81c8836306540d853d58c9e199a49fc955127d4f4e05680f2a7a30c2409c53cf83b609bc01753cd867208329e5c0210d3d4f26218806d08d5250e49a8942a78f0ba41e553c5865a0e6a9e1c05702754f060ec86eb0d3d165608d85950a894efe9748920a77b231c4a9882ca777007c01280f2a773128c2448ea0a76f3edc17d8f16a76b15444ae88e792a2239a9d9c437096e4ec60268462a75f1a7c3f1878d0c154eb60e7803d0d5207aa4acc3f90839208e4ac88232757242c32c53a987a6107a9d3c42f089142de01e8045216d4e964a988c6a747073c0f347eb8fb61faa9d0c071013d1e263f18788a73f10bc353849508911e263c4860aa73b0bec354804103d14e6e35384990dfd4e661c2887712a622829cbc7ad0ff10376089813a81b7036c00a80dca72b14b40845321a64219629c9c62b089e13fa9c8c18f080205240dd538f831e101407581bca6fb0fe49be538d8f521e8c34f538b87be1cbc3f7538987aa184c31c936f8cb64c8621084ed9222244c45b41c7832e071a274c4e90bc613b23fdc58f04ab209443141438c621fea09ec13d002e050a053c1d700961b1c18c825503f9029605380130149457603880a490eb015c22f486d804a007c32880f281f301fc07c484d8cb6201c40bc965121111ee4a8884c81f310e42d286ed08f5022e35d845c8017018c081800b23bd022635481e68017017c030805d00b610e40058f1d21de457415d86f101f211ec11486510826071a005c4390206018402e805b0016440c8d680890de24e241144089811243ec16191b281130af415d910a801710e40818089011602ec030805d00b6002c0009103235a3d4c15d81d90de2092c114822523e20d4c12086cd237a465c35488750dfe473c491881710da07a40f382f705f60bf4141913d23ee47cc08980570ade0504362936f26421eea9c4c0f902c211ea9c3c56d0bad092e0ec86e5049608929aec00d00024d729c2c2f107954e0e3158502a7030ba41b2537f80ae04fa9bec3d508414dee9b388a2a6f3254c4905377a57a30b40618bf2a6eb044c0b548a5926a22929b9c43703ae016401753718a72182a9b7c6c109ea11924a2d36d0dfd24ce4a98932903b20744a2536da6ce248a9b5c6c900b211829b4c90711854d9e4aa886ca6cb0bdc1ca536386e22d0a9b0c6e326a94d7e08a83caa6530154191813e90eb1b34353800b00024ca437f80c31256079c410c82110e902e60cd80b885730ae415983caa6bb1a9c37f9325089523e649a88f8a6b702d40795359887211d29aac43908ed4d4621c9354905721a432d882b1229217e9a8885ea6af146c973c82710c9237e97388dea6ab1bc423b535382260592964c6292591236e46d935192ce24229a7c133025a00ba9a6c62b0ae54d2e3769349887211ea9a3c4390de211ea999c195266508a60ec86f104514ca63669328a6630654998494b92ce236a421c935108524be4a5892ea68b1e1c3d853438c4a13fa9a0c62707da4cfe3f087fa917f255445f533d8de2089a99dc92f12962302476c96711d94ce642a890a904f209c46f488392b6220a99bd2db12154cd638584c691e7244c4794825904a23c2995c19526554cce319933187ca06c2997c8c3120e21ca965c63325954cb644d895110ad4b3e34092cf11794cae31a9320a653003400086a708924c9e37f9325917e25544915323832e066c079532187e606c298fc89b12a2257298ed2c312c14c6e1b6931987820b2298bc0cf03614c560ed81dd07954c4e266860aa6231f841f887510ff94bbe3ed92eea5e30fdc978530f904e20ec084530d916221564ad8854a6174bd420e483d916e0424414c82910794c2607781c8a60f046c0e35305860a4c0e458889992b62262980c43b087a182a97fc5310b1d4bf608f87930ae94bee17492f984da0fa41e552f7831a18840d152f5a5b622c2979c1b1035a0fac09f52f185c60d12977c6210fd94bb63628462a5d721ac974c95310ed03de07b801d01f125c64b88917883a22e641588b8912720ac4494815902a245c34052e3a5c6201a973c93712d94b9615892e392da223e49b888e9117259c44552e1822600ba96fc19703914b7629c8574a5b7256c4ac52d9831e0fec21081bd25af22bc96ac96710bd4b4e4b788679226219a4b2c96712c94b463408921259f254c48b52cd92ca259c45752cb832a034c964c3ef03614b1e1fc92c587a6063421080bf116e0694961c82910b54b060c680bf034a042495fc85512b620da95ec0bf01823582212c63b0cb506be0ca81ae884710941ce8422a577063430a83d303454ae60c7863f07f606ea32fc4cb09f9197632f85df0cb94ade1bc83f70845) (ReplayFast.packedGroup 6 0x207e40f8010a9230654a4854f38dd211caa78c62927a9508e2e69422a8d301b4a34435f891e0d7a197c439065d4fde0eb93f683cf1abc0f34595887a165285bc041216d050e3f08142a9df19249c7539d84764e7243ac43710e9022e21b808aa5930654964411d833204723c8c7e30f2109de0ed8276844b0764112422383b2088a267c43b099d06ae0ca81aa835b06540d641b3832a06ca0ffc1d703fd07f60eb81fc83f3075c0fc41fb83ae07ea110c1d90441117e21b845e88cb10dc23247218fca1c823fcc7e10ff11fde3f087f68feb1f843fa4479887211e217ac1dd05e9151621e854483ef075c0fb41c5832e07120e5c1970395070e0cb81c28ffb1f843fe52ef87c24bba230c43708c1117621b845c92ab1bb44aa429383b60a4aa42c079290908a60408228a6d710dc9b553118c624c42a76c6d3273553ae0178691044953a600a82bb01e9539e29c85a6a9cb0924050539b89324e6aa71c25b22b95386317813e841b1b4c0e894c10419537e03981d904920aec11254dd89624d52a6dc4ad26a9240e03a9348915717bc1d788ab120511d621c857d08e951060219440a9b304e4a6bc02501a94de6374935486d712c421c859906d521de368887726f24feaa3fc6c128fd4bee20892fa90b7216c1d788ab922622aaa6ac2f7027d523e4858656918f08d4a47487783a210c443b88c7041a11ac198857d02d5534e2668502868f0d1c1e554d184920272224c03f01861122a67c0f105be4f8405987790549533612d809ca9971b9c3e754c9809a12dca1b54c780e205ac00b809ca98b02d407a539b80864e6c9929440909b18f4426542b846a50aa478c5ef11e2163aa61c235279a53069df86fea97f027400a80f4844f07641138225068e0ae2a02c6332809507e376941ea97b242c472c95b11c9510621786a7288152ee1318d00a67b091c99e53e980c21bfc9f494aca9734c3420d54ab886252aaa5bc2bb27c54d1e0409346889710bc22554b58d4a1bfaa59c1d10419523e0e886d3291d0a4e38c8292a9630fb41e554af854e4f8a99ec1d9267952b601a817d012d52ae2c0846a91e323c44a888fea67b0d4c99e54a98162182aa53c07b2691529635293faa8f74c949fd53e9a7d220ca2afc55f0c1550a603d93d292ab10e403f85a508f1253e0349428923318ac2ba48498dc611de21c807508ed170611980610db651ea0a9c5c11761003e36a870f0f9625244a78955115a24644248681001e054aa51c17b05fe4e62496c95512595286358854f0f414e66119833927324f32a13c06302de043c1a08589284e51a2a4fc0490145519635d856b28c9229e4b388a7075d527616c80d4a937034c09d5499854e0b7aa4bc7870f9d254e19b946891ef012404f45cb918e254c47b85caa92b076499e547ba79a1e0443fc7cb28f621faa49c56d0bb915ee024809c8aef15dc2f9857aa91701b4a454463886e118aa48c62f035921164a988448cef19dc338948f866e0832a3fc43700a651faa46c31306120f2aa45c6d928a64f360e893cca59f1c3c39a43518e1e4b3a1a5c34b06a2515aa44c57d0fa5521e0878152a90b0aec125548386920f2aa40c2a701e9514ea2988caa8ff13e4230547d89ee13c43054293856a0a4c059827686bf018c36c435b86b60d7c1e5547b915a253aa3cc95512321a02461c1d9044d207640e88c2928f254c4a354778dc612ac35d870ca8eb074403093cd8db64f32a39c42f0072112aa32c43728c951c642a8860a8df09d41e5546d80724ec2a35c1d10db60d04106546580ae5192a34c1d10dba0832a33c4370d76519625a84628db310c436c857f08d5518e12d80a4a8c31e043e5545f92521bfa495c92b10fd50ae19b82ff273250aaa2ec01300461b142b48462a8b71b4c19b942b277e5132a2cc56b0275515e14e8291079551562b6831b027d514e483887ca88f232ca2386f8a8a317f427e544f853e13e406c544d8d461bfaa25c6e70fae512634a8768a88f241c49453b1885e1ac42a4844a8b5f10e425693b08b5b16b42fd85aea6a302049a854458a7216aaa21c7870d8a1a7aa20c54b089550fe362856927654bb621b92ec8007017c0a98003012d50f61a0942a925722b449586faa8771b642c4846aa8734fec0318929012e20c64838830a86f01c4051436b8dda01d423c436986d20eec1b55435808e4f7aa19c6b90e194e760e7939ca8570744a15543183a20ce411a820d277e1c02a17c01700260592a16c01302cd50ae3698069041911ce21c8472a85307440878171066e0834a13c15310f6211e49a884684c30984a12c4bb01490cbe03d847686570cbc1d9832aa847188ca10c64d0ccd4cf6040933ca83f16642394d3987aa0f3c1e88d38a83b011c04e801d01b105b60b6913702fa46fa0b6c17b030244fa0b4c16d003e05a2a0dc37d2819505ea0b9419233608e48e05419847a08fc8c85417a0a6412411d90448f931b3c35287810df224844a989470f915056817905906024112a09c1d700a207daa08c3fb0c7e4c82a07c38106e60df45c5540d970a0e0c6e2540ba81644fc8df817122c9502ea05913702f244b2a05c17f02e6457aa04c1130271501e3ce8c348f77188c2e986668f6b1eec34387b4a80b009406492f2a807189ca00c80b0cd54ffe3ed861d01864e2c397828b12be221e49b8886a7fb)) (q (ReplayFast.packedGroup 6 0x1ac81c503da2f241b4034903ca2f3017c030806322f14ef6030848f0dba025c9de846aab8b1af4adfc04b03f54ec6ac482fd26f54cbe0229589265e4ec219ac3352b7d4b8603b92e0ab871b7410554b18f6e1ec417494b0915714c4455400b8016025aae0c6d300c2550ca5982e307fe56fe1d7888d056156f603d9378aa47153ca9142c780f20b1aaddc831125256e636986feab6f15f423955b5914e220414544f780a613dc2305563806a126cab155b380a207eaad8c8af0841565e364959684af015412b54d58d6a5352ad7c65125bd56b63c582f4ab57013c21b856f005e11940648140ab5322941c2555f8d920164aaf55a780aa1b1c19181fcab4b014c22f552189525482ad1c6a5006a05ec9cc55a18d920164232559f84ee0f2aacec039012d566e34a86850f6d5666127831903f9565e02c8462ab2b165c2c8860a9087210c0f4545f9062517aac9c2ad2a854e2e9c580d4ab2305bc04b558f8ad621d2a7dc05729f5225627588d71129095e12b86bd2b1b0c5c0fe558985fa5622ac5c6b5274d562635981e8ab0f132c390558585d20d9a9bdd37b0709210e4218128ab071aec25a870cab031b8c257870caaff55f4113868303fa07ec183828f05720f2c1a68220aafb0a5c18881f6aaf71bc41125579851e0f2aab0c3112ac155de03980a2aaeb0fac0d55327a64e4e9aab9c06f015a5202ab8c04305f607a2ab7c069066e52caab3c0450906559c0f4556daa9e248aab5c2e908220d9aab4c6bd03f5559e9b3892327f555962fd86669043011435a956305f6231441081e8aac7152c2255561854207daaafc8c3044a07f497d81faaabb1b240fe555b8d9207eaaacc29903f5555e0b985cba95616042e5555580e20272aa9c04b03ed55463698945a73a1aa44a254d180e65342aa7d36703d112ce03a84b30141210e4218870aa9b013425c80a0aa970facaa4c633035d50d602286a90dfa248c45f9367274e4e8c26882792869551e35486feaa8b0b0c9f154d5808a112c0f4854729a9550e36982370415141e03082372959140628085f50a0d54a6974948128d20094a9454818dba01b49749481041551ee353947b28b50b1e16393feaa8300bc0ab80f0a99b5334a2d553f88260d9a2b3c923117e148c9cf455f8ace157a381c70321f154f6353951728b552ae03594aaa2e716048b947198e32467aa9dc6591032242aa9cc2e9064954de3778224aa6b09d434f553392461be2a98c56f08c91c7638e919f815e09da381c70300e6465c124941b0a22467aa8bd3250df145c62c09170aa1313649cf4703a1f2545ca84870309664652381c70321f153d642a92baa8871a9437c52398d461be2381d443231e1c0c87c5235869205aa463c069118d1c0e3818075232e254ca7a522d808e0272914c6e926911c0e8cb950908fa12b403a80670a2248d49a486ed0dd248e49168703245154be198820caa5b189427e52358a224d243749234aa571a9c1065529866205aaa93c17f23315496097811ca8b700fca2d55238d62112aa90c56b08c5547e1d8836caa3b1aec230551b8bfa19aaa8cc6e10e19539603994e4aa2f14348cb551587ca06baa89c40f03855426a8490f8aa23104c0e1550f8162035aa86c2eb0239542e3709496aa1353e4a21d443232d541e31981acaa0b18aca81c5730c0613faa80c5fd0ccd53fe124807328351c0e35393168e03118422f86c50ae919c638186710e0153f632781c4a9f715bc97654f980ea4d62a7bc4cd01713dfe7bf8f810c154c6e208931aa9eb43e407f90baa99b4c94a5154c3a9461a9c0218923117e112aa51c6a70df9514ea299468a8b7136c9cf54438a1a4652a20c4132877193c96f543987d606c2a18c6290359506e15e93ff8dd60892008c84300214ff63788478a7df1b8c23c53d98dde4f62113c247044d4f463699430a7331244a1c5397832a4ff29c5c1d727dd4bce0ca92f2a5830f749604449885e112298bc6d329854c260309398a5e308d4a2d496787be4ffa4adc07929c9254e02394cc92a301bca66494d891a52922e0c3390b8124ee03094a28cef01a433b4939886e510a49bc431287524d60368952923f1064a0d491d822a4f42044c1cf0111246e3ed938a92271f849cb41a3831a068a0dbc18f036d06f60c781bc922318cc98b47f18fb61fc20f5c1cf03d507a60e781e8834b06340d2419f831a067a0d0c18d034111162178444888f10bc223444d885e1132483c37125e106fe0c781be8377063c0dd41b9831e06e2107c1d1041d081e0e8820688d710c4235420b83a2082a104c1d10411241620a930890131f7440448058fba2012401c7dd10051fb63ed87ec8fdf1f6c3f748078fba201a45dc4992881044645d811090d322ec434485d9176217241fc8bb107d23ae489891091b3244c47548ad92262362428c91310a1207e456881e906722b4419481b920e206a465c9071195235e49b88d691a724dc469483b926e20ea47fc95111fd23464a888d09137254444d481992b620621d7c95b075d23564ad88d49083259c420489d92ce2272173c93505cd240649a894c8f0b24ec3c248ff92721e12340c91f0d0123f648e868091f7246c34045ef920a17ba454c8ff0bdd225648085ee908323ec2f7481991fa17ba1d7c8a9075d0b9e44a82e68223210408840119032004240dc81b0021) (q (ReplayFast.packedGroup 6 0x5c5630f841f261a5a4ab89c1b12d160362b88c1af036202b49a7570f826606cab86c409100957ee1f0862110aa4b6c0d195fb25dd5c2e30c812307c2068ab84c21127d9578632195e0ae0f1894332570587a2106ab81c61b2cb95c0632592d512ca06ec19d8804add7187cb7556ff8c7a196276bc6390c2a196276aced71daa182a3fdc7fb037502ae0de903d02150046055803b00215bf6322814b03755bee2de865cadf3193cb7bc8110cd55bd632c881710095bce26486170bdd5bc631081a4addf18cc0d856ed8ea2050ab75c0c1034916162c28818add3012c128963a89eb13bc27a860aadcf00e435393990da21a9c9fd80391246248445f93a5089616e49e056e5806e1aa49cc56e3822a56b2aa1c0612a85535645f936729a954c602b9530909312e442456e1808a1ad4225552b846a54aab6fc07126e95b760a5814d19115b2e0cc819b2d955b6e2cc87d2adb30c040f456d785a603eab6ac01326a95b4ea2e9354ada3093c19456cfa982082ab66c33704193d667a38f5909023d329d1c0450d6a4e8a9e5c023279555c635a9570ad97075c028802ea94304940f44f9b8d4e4e9a7c2d3370fdd0a8e02882a29e733cd41178f389eef0154b1d4f5d80b258ea74ccf612d963d743bb8e989ebb08acb1d805126453a667ae8e908253015c0944e959d323a54755481d903a52827aecf35047a3d7274cce991f3608bc7c24e99846e08f47bb4e959d3208c474a42a38d860a8c0fd56cbad96011c99156cb8456027403996cb0eee3cd479c82311eb95b2e115963b853658eaaccc6c72b3105062b7814090871acc1808842ad9326d405f8a3ead8f013c06a56c58ad21edab61c2c301ed5b0630481950bf2066c06d80d500a613f2b5fc6d7092a08c4a6656bd86a60882b5dd59903fa0c5c2ba56b98c9606f2b5bc6a3046e1bf2abdc2bb00f203ea991d57b2d6e3a440379322ad6f3d4c0818ec4ad6b18841f087eead674b5c20f557b9ea63b8c07f8ec4a8b30204abd412983320654a2c4011802204a2b58d32529694ef60bb858127795abe36e894ead435a847a3568380aa5a0ab56c6950ea54f06031846a82830c8c0a047158e2a4f02b55c6cf0dfd5aa62c48af8ad4b018c11c96a4ad4f08ccb52c181012d5a8e3468752ad375a6c0f356a19e9a120c7ae569f88fa19c2b4ec4e3093a4e9ab4dc8731062002ab4cc63f2cbd521e2be833100be05bca43569787f6107a0dcc14b0371244e31683ed12255a5637880812abd5a4e06281a4ad231cf43a2869ead1f18bc05a80ad0c160ee40d8568d8c2a57b2b45d32b009e59320afc15902be00bab44c7470c6214e42e7844f2cc615c432f938cad0f18f43ee818d0c2a2062b42c5390b9e15cab41c3230bd95a0621b843b09f959fe30884ea8e771d0c39d869ea5a31e943d5869e8e5b023c08647298e5a1ca496852e384ce03a4971567d882619440b081c6acf718e431e8e34acf31a3c34187b6acef131c25f86e3269159d630a965ca5c7101c3b092e2ace7104c0ae81c2ace31854b2e93390cb159be294863b2cdb1854b2e966ba672196ab34c0e70a5206f442f865caccf19740849665907e2452b31c70508da12f2b30c0cf0365597e0de828d90be1962144c28d073e0a22b2ec3dd017e0692b2dd28721321214949565988fe125c83c4217842e0da2968d2d10df9595e1f987f8acab14c42dc8554ac5318d4b14564d8c6a5932b29c3d12c5557ce03d85b08bdb1b1c0ff44d38bda134c2a9491b8c2257cc48d56518e8e13f2b27c531108159361f981ae85631d84158564ba59a2012b1cc6272c714b963b092e51011592644582aeac8f1bbc111564584ce259ab21c541023959061f3933eac7f01e4110562392aa4ff41b2495dac462572b1ec4090c96201ab1dc6c303f5224e15888930a3957ee08f95faac73203c99f42138426086c1cb45458f1a1512b1bc3e30859224644882b0ac6b01f411056338d8607e2448c867112158c610182aeabbb188caee562f87ca10b2b16c6c70d861ff2b15c267051558a61f9933eac4f187448d488585160c1444d888489d7132427556258c9a19aab11c8e70aa9588610d93eca56b1ed495a561f87fa2012b0ec37d12b1586e1ed879d0fd923ce479858eac070fc4b01561983da0c92b0bc2e9065158562fe8502ac271b042315611a6161fb2b07c21706c5583697a87eeac17180c281531f87b64c7c3f6489f913e218ab01c6272c0558263628460ac0f18a40d7560592ca201ab01c80b2be958069958635053e4cfaaffc1ed064d57f629c85a8abf71e4c19455f9aa02140aafbc11f065557d63a4933eabe725844758654a5cf0c6c3da4c71a5ce1472470c407081231c246ec6ed08e506fe07586490fba1d8428e88dd11c2209c40c886912da06fc2c38808abe3191c26495eaabdf1d8440355ed8242068a98fd31f060957ae40388df0a3957a629c8570abcf04d40d7455d8aba182aaf2c11f2bc718a4a8a55e18f8e2012aefc2e3114d577632695dcabaf575c27355dd8b9a19a2aedc6e50445224e44988e0abb357440c155d791ae2162479c8f312dd57564568960aba71b1c0fc495f92be235c27555d190aa212aae7c56d0f69573602a81f6ab9705143de8366ab9318a499855c78c5206c29cac07f26b145e606180e5037a4e5481ec83b10c940e68bc903d00da) (ReplayFast.packedGroup 6 0x4afc08257d58c8a1024af0814f2fa96106c2082390466463ac20d047045a4112c1fd83f046a08cc829583fa36208fc823582385b6608aaecc3e12bb24bda185c30b079560f61bd8bbaa97f070c87bc06f297d408681090f1047e43dac07c3e900e2603c04e583b8476463a961d2c32de1603e0f9980eb0730fa40f9813106495efe5cc97bf1be160de03c807d21dd608ec118e36a31b49d48c68175214560d6038816ab067005c0b548c380e6230ac18c01d01ad60be23e86feb05b0124195560f82ba583ab96d72d12c5608e1679822b057267c1c18a30a5ff16e497f5829828a072ac11d8231cf5609e0c48145038d608ec118e7cb04b39342e28e6ab04736acc10c3d507fa607e21088af12ca57baba0c62f2e8160763259390b037187426f87eeb033004c1105817a0d208c485458158a4e042ac09c3f706f2107a67fd80d19fe02940489048aeff047cbbf58118d4648e437d847d01260294824580f80920c92bd8d8072f616036c06838306f233aac06cb8f06ee2d2ac05cb2517c6602c0479048b0172c941bc8c0eb0130f543f653ad85ee03dcbac93acb00f2eec1c18d1eb00b1f547ba5803915e108ac00c3d307a22fc239cd4b9033d1cde61f8e6b0c36068a339c7390ce61cdabffd6ed2ffb30fc73097ed87a65fb2bf1d7e31cd55feeba397f981ce4c3abfbd7a12dd55fd6a3896eaafe75c0c68857f183de0c92bf7c1df064d5fb6a5c96eaafd70fa415287f306554b6607292d8afd3039c85757e788365c141e98bf082871d1c0a157e587a65baabf1c61b034957be32395eeafc303fc8fd57dfa5aa5f761fd9746ae670f54b9957db915e4b54ba357d984e60f2abebd70d2fab4b4c0dd55cbae1a572c0dd57d38be6180c28257d183ba5e32be7c37715155f3698e96f0ac2b17c4b0a575f8c965d7abe5c82902155e1e0699786af931e4ca27530fa61e2192be3cc652e422f42be2c49124cd1fae39187eaaf8702ec9c157c183320bac97c57918c420f84bdb81a2ae7f03bcbc855d5ac4e5754b9f57bf86f65ee2bdec0e5080a5cdabddd0fd2c7e469abdcc203234d5ede98e92eeaf6b221c42c57b38e961df2bd8c0f72eb243f2bd7d3e100264f7abd6c44f2d095eae96f80ad2ea959261fc937d04ce592445757a99cea16e4735533ba6761cd2bd3c12b026200babd2c8e50c325952bd1ce0f06f22eeabd0d30d08415d2e315974aaf3f4b5c210579d889e1402bcdc79327cb0fac9f25799a5ae06f2b9fc61d0e5e5cfabcbc54f29855e560af81c6af271334baa549b809e526a1e2c3c1076a0f14a9a579181da00ba983c1c7260e05aa40ec81d2a455e3e193832900aa07ea428c851116d5e36175802eaf1718ac22797250ae12246a77840511215e261ef86212e424c743f757878c6606cabc2cc3f2f0722c442a9720af030a8c196577f8f260cb2af3c63307d6579c48881af120a5014bbec12b005d5dee4818013009a4d2426252bda57a30fa414c829116d5de626584cd04ed5dde13982c8ad8317e430496c10a055dd68f89197046246b2bb9d0fb21f208c4883577180a6131abb6c1af2eda06c2a9ad3152a6a0f2abb7c3fb07ee321aab4c0512ad15d8e1fc9762aedb013c06c576b836206bc02793deaed34c342114d099986259c6845767847a465abb2c20321f55d8e1fb8d8685db0bb41e55761886e10e425e575f81ca06f2baec14f036d395661996eb1ca94eb613c910b220e440c8848ee30e1e1a8cabc90f9047a041426f93ad0e6a5d6e497886eaeb303a40738c74aeaf5acc9c85755838e4b7c03b80f4aaf30fa41839578aea7014c2325751804a05aaba7d2eb03d11e363c6869e9207131c48184bcae9b01cc110574b889e13f2ba4c0b304ed5d1e073864903795d1618383caae871e844a188fcae8304d40d957118c5e5c42b98c6452e615cfe06184eb8a4613aab8dc72f2e355cf6061810884e309c4ac3573b87ee4c2ab9cc1e925d652cab9bc64503795cd642a96eaae671924b98c0e725b15cbe0728149036d259e1ea962712ce258c1d3972d91721082b95c413079555660289558ae530facaf35727829e19140dd57258c0613f2b91c3e9026a034c0d957218c425972b8fc38308455c763ca9478ae37030c145553f85d254fab8cc3eb035d5c5e29195ab81861cb23b2c7650ece1a7a8bcc40522f155fe36295aa8487090cabf538b80b24e2a426c7dd10995b9e24196e6ad6f1b4cb5b568f832a5a3a269c5e309a559a631d9668ad4f0184b5356a5891e5a92b4dc03d2d35559e35a9566a8f71224a3d54cd892a5332a95c4992a55501600a9404adb31b3491c567f8d4a5aaab00c6b32db157fe290967ea5c7191c97141b98c8a06e2af6c3f12c01564e1ec95ec801700cc005544f87d257fa283c4a50a0d48d603095928233046491a48ff80a6513a088c19102211f7e3ef88fe8f0b1f7c3c242e783aa0b9aa15c17128555a4e1ee9692ae1b192cb8655e188065782b78c3e12de152de03c94b6ab170114ac555c380da570ab0dc6192c3551b624d946caa47010ca9155e78c5e579aa90c0572a4155860289560aafb093cabe541f8872507a49bc06b126d5b8e207943a922306544884905832e2412b2bc30f2dc554c63629530aab70164aad563987ce58e2ae2c6352cad096612c95c4a7fb02049fe53f780b24fdab49c61f2d25)))) (q (q (ReplayFast.packedGroup 6 0x1ef41b682b90626451c0b7905d314e5f848694ca7ae66353259bd89105a6633cc4898e308220ba401e8e7d2f8e06541f58d7518ca325459b8c5307be61ec1c1896711623d0c44192db079609946534d75b1220ba42088e7d007a35d41ef83eb032a624420882e930ca572c10d88af309e61ecc548e9305715f1ec748c65192a5f1c1ef98dcb1d335d4ae598e787be214c457972130f630626bacd4d1aea0f541fd84212b9622bac72c09120a15d3eaa186a9006e5d3ac71d8cf31aa6244c70c2d307316096c128bbab1bf4c34b8258dda61a61eac6dc3df17322c945de9783af0661eabd1d7a31c6d60f6c1e8d1eb1b3036c95e90beb1ab624416998d4b1af107c96b981cb1ab633c0f598d39026472ac68c0ff020242fcc539048b19f0b54c4857778d221b9cbbb802e933b0064554899d262a28bc04e8383011e3a72c66c10d0a220412c65c46d09896326684808f174d53de13980c929ed631e1fb841ab18b03640d955f78f2657dac39c0df30e5630e23d8862b183173c29c934d889e4d32c5fc15d2c4162f64b88806913f0facba081352fdd0d0e44f8342b1771b14282588f864a623c0fd48098f8e2022a37c7e528dd62e629c85cf0c56113c2b858b782ba055c01758b588025d1a176c7e305d94dc63159370a08f414c8238231208962ce00980f4b163005404e47fb8ff65712c57c42b21a562b66b998ab817e30fac54cb99011e33cac53d22d008e007406a58a596c2023c66158a380e248b2c14c0df305162862a0860aafe30fac09897f0b13f0cec0c2589d87a21082c4dd2d5111606dc157814504020d8ac4cc7ad27c9625e431989588f6061abbed72907d606543198911280a5df4b8c56558f26047cb2a58938c861f1caf085b90a62053447957efb11e56cc1924ca7ae520fac6538ca10c3218cc3f681b10f2602ecbf75891807a36ac6b992e31cf9572e325840925aa2594ae5588f864a1b1c194483f907e0432c46c41306c9622e08091bcb11301fc0b54893880e03a43b086470a461324449560f8826583ab95c2e92e55621e043809104195cf6291973c83bf077c1328286b10b0dec8785883864e1b0cbc752e58c8e4b92c40c86308f6060abbcd77907951c6638c83caa07b40f4082587f809204eac3ec6310e8e1ff2145d7b5051561ee1fe842082cb01dc0b2587984ce0a12bf7d7ef050961de037809cb0eb014c9fa58738ca2072a3afc0bf2f461d7ac34d2f525dd0ac620380e90561610e1f1880d0859562e26c958ab063103c96f58238c5613f2c08c65102c2072ac06c6ed0fa15edebdb9720b00f5ed41425073807a35ca4b1c85d12c541ae05f9842a0bf41ac82f823b20e55ffe63280bf17a15f8e30285f70ae540a60819028af7f60fc82491a7046e4702bacc5232bd703a408447fb863659323afc3d3083e22c442a97e2807b0b6401e41f38c8a1fea01ed823007a07cc3a4875e83e70fa4b26831b03e51d7e167875eaba32e64af58c189a234afc086475f807a0dbc16d982307d2344498887fd0c5a1d7c71b4e55aba2062a688d82305b600f41b787ad1c6e108c45888551caa2d2c5f198711a214eb630d97be9cab0b6c01e98231c6e0dbc1f48e552dda108c45a883b0ef61dcc18c839905d21f84bac97ff28ae065c9d657ffb0460fa4b76877b0ee618c401e87e1054a140c13793ad0bfa5d52bacc3bd08260a9405d8bbb011e5d640824e5585b600f4c1187ad1c6e0dbc3afc4231162215461f83d30ebe186c72a57fda45a011cc1857b18c6a593418d87fcabd7048c7145021aaaa48b4039836c99ff191caf5403d859e00f23afc3d31caa068cb758123174d07ce31a932b053e1ff201ec2db30461f843f383e904f20bdc3a490212f62065c0f982e90796515cc34828f064e603c8e1803d217d07cec1182db0e921f9c13c81eb238607cc6798ccb169633fcbb1847d2ffa1dcc3bd91c523823484387875f0d461ccc492c6fd10df24bc49241f385b6608c0f597b1204221bcbb197fd0ef607cc8de9049282e040c14c90beaffb608c3a483e92dda58a4bfe486f9b2261146f8974d2f7107aec06983d19e500f68c8803d0d5e07ac437892f0ce6134427195312371408668f982305b65ec4810980708261d241f497ff0c6a5934af687fd06461deca0b919123825d34c3757ffb0460b6c3a497b12042601c8e187e704f25ffc3b9877b238a470438786a30d9a1ccc4968923302161c630d83d32f7f048c0d15021882633cc6c890212f7d61be11891a6afff0fd4c1183e92ffd5ec616d97b11c6d61b6968802f043e0574c2b584599e62e64c228df0b01f601c71b57eb803600b409d54bf881e10b20f9d4bf301e01c41e0922d013a07cc02497eab0d739ac0918c3eb0d30fa41e5828f064960f6c1e8e0eb0cf007411058658c961024174836530ae5f5e3de81452fad618e06081a0b0c30f84b75585f81ee43bab23c7612215408667982011b22104c6f882232c8e58fc110974d0dca01f40749020b0bb0f8497b576581ca5d92c2dc5f72e316166241908eb0af0ba41b152c381764b0a4b1c9630fe16156074910eb0a7071c03b92deb0a30fa409880cd0355613e04e922d009206aac26d3e30385612e0388164b093011c04f5817b02e41d2b91c62f2e45611e8129029047640aac22c08f06f64122810d0212f760cec8875843ade2) (ReplayFast.packedGroup 6 0x334b87586584624262bafc4072ebd30ce0908c32a88b1944a2240e3aba658cca0993f72b9a038ac22d2d52df960fec4081bab07b42fca099190b0670f3c182582b879e0f4469a5811879e1082c07c3d50fdd602e29f860aa75f1bb49d757938bfa5e4ac00c40108123842bffc26707ae0ebabfbc7610a391fc61ed87f0a8931a3ca2457f5823e0c12bf9c37506095fbe00a8025027d595eb26968b027d1c66b1495c507e61f840ca840f297e4cacb26838d2cae0b4416b8718ad73037cb5c57d788220844204864b2e125f5c1b2428791060ebc17c8286afcf179c3f756ed87e25bb2bf0d7f52e8d5f6695f9758af8f1b143db57b7a8e25ef2bc4c027004203c2bc2c025003e03d2aefc3ff2bbd216e171885aaf071024c6b574f85e20d922a1c3fd31790d162a1879082ab100c0aa87c7029a0d123f9c7f31c1d5c9e012801701ad4c7e3ce8619024a4c7a404c37506050556321880882a30f4cbfb400982aa00240a84c33824a30cab82c37f2972564a28ec4c90a46147293dc14d24f55c063a387f4ada30fdc1fe8e10907b20f42115419a5aa5062b63c0e703715ae60a287bd0eaa4c6aaecc7232c814cb6996819eaba31b8c34f555d88266042a72c2671125536642d819ea83322bcb8252f7b12a215a718c04f29b114ee1f08e3085eb14f429d82f4a57b0fdcb82527b88061f1c1a295e0a1b7023c09095d8a0e7113c39185009ee708e488b4f3f880a626a718c85525b64bdc17f92ee9c430f6430d812703452fc60248138954f1004b934a3190aa068a4b1c23d24ed1d7e02c955c8e6f1cdc6dc837d1be11cde1b983771b850a1600b801f0139078e31083e112c65bc2070c0270032035a01ec03d312203843f083ed03c60ba42088285032a18d4b2683cb04e65c4c39b831b30f91cdec4882d3007a03841f682850c6a62440f1841105d21f840ca83cb04e65c4c995964d154e5a0c39b980f232241cc3bd82b90ebe1feec3791c08e6f59341748635154e5a0c1f684110fc206541e582732e2604aca3793152d164cac0f582b930ae1cdc3af9191234e08bcc5190488e6f615c174836515fe4b44017986d0dc201c4c1f8c5330ca3482186c43d086e15c2142d89103c6104417480e107da1f8401e8285061a62b476283cb0ee60ad486690c50a2242ba186c0e107da00f406d987d0f5a624416a81e3061a0e2cc53831b0ff660041b784231162215439b47fbaba262a4817430db1220b4c070989105aa078c20882e907da1f8401e980f1e7e0f2c15a91bd31a243f2142d89101c2078c17483ed0fc200f40a180db257a3b14186838b057242f448983ed050a347c85a831b062e1fdc85d877704624322186c03d312203841f6814305aa6364169980e83d70fb43fd842c83c70c34070964d02565a2cc4881eb082a0fb43f08197262a0b54bd182d315fe0e640f1973f1ee50c36518830d31220a9c01e82f72f4662b486d4a31861a00f4718989124f60c3401e8e20861b633cc488e3731c200f4c0080e101b60fb4c3e87ad319e5e8c0a18423116221545f8989103d610540cb87e105a61decc538a3123824124c05830d28325fca93dc2d13079359e7078e7d0fe71f1c73a41eb807a03840f5932b05ee624415398cf2f46436cbff87f307f65f6cbf34bf196c22fc49d68d66a1b742fc1cc824f048e097412d822b217642f4864974f20291fce6a680bf18311d7e26883ed0fc21f9c153830f2d061fcc15c83cb2322470c8d382b5056e1abc87e91c500ce1c3c36b820b10f224b439841eb83d60b4cc484737850a1cda0f5d8cf01c20fb43f09891007a07ac3af81950c6a59341cc90730ef6470468f87790ffa0c3cb4182b930de4642839d68b028650749ef8f73a37a412408090fc8ebf633c0f5803d01c20fb406d98a707326114824987d2ede602cc5287ad0ebd38c6c5698ae9c4335ccc5590be94635f645184d09a1b641ec07e911c994f5b441964b37933e60cc06c4aada7a601ec03784c09557004c09d4aa787da620c3fe4a31ad8e5fba4cfc01d002603624cec7d324f5207e325840903751a061f687ad0c5a1ff229bc4092e01142602394e4874f1024b5c4285b0d62eea070ce7b3122633c59b80e131c6601401e838b05d241cc1b78415032e204c14283eb03c60f2c82e82b5222204048fd4285850a5e142114285b152306482e80bf314e434a0f1c415194d038e31585050c0615e2070ce7b312263541748b37317e633c20a8197007a41cc07083eb01c60b4cc27899d12ce267c0f190493192023c518977c83c700f4c1583832efa3422071d89131aa0ba459b80e120e662fcc6795d515590386839989131aa0ba459b98bf319e00f407098db05a6038c1c1808f1c41038e1ef8e7d2f062f8a070d07307be2cdcc6a967d319e1f6cc488aa7155638ec7188c190c8e063405f97210c42214c42c89651076221cbdb97890d561c9c1698f73315233cc07180e1319a043440188070a121f0c3df83a710821a04142853703c6207a710d04931b2472c916809d009a2e9e3bc8500933f267cbbe8ba6955b2ab4554977d1c413dcec54906b1831329ec2780ef00e2070a59bce7b319e638c59b88131cfa32cc7b99805312210441748ca707d60f2c15a8d7581ce4442653cf73300a00f41c5989108220ba43258409194e639cc6d92d512ca5ae40dd970d028a)) (q (ReplayFast.packedGroup 6 0x3f3c2428fc0b383670474f848f1f756706240849b1d4166fe78c942b202166f67ad849f1ea954863649520b377166c9ca59b9b372122424a8fbab3733f342418fbeb36f1b1c3d859b58fa23e92cd9c6ed0b4a1f5acd8c6670fa966be34187ceb35b1f943f181d7086e1b2434f59ab8d56152426c8444b3531b443698f94b34f3f447e184851d5965fe1f3997eb34b01cc12680a0b3471b1496e59a18d4e120c9fd599f87ca06aaccec70f05061cd2b67c6d32d9d666e823823d046e463accccdcb03c2355a97bc12325ee4eb2c6ec3fb0c7e4dbabe7c0e70a526372ab7c64f081e071a451c14927220dd4c4b48a180e2527a33bc337070a228445192e90ced228e45188a1127e4ba4ab749318cf21e82226c44d12612aa651797cf1551665e50d8a1d06e22862ccac06f013d55a61299568b3270a64aad5569853255a29e4c6dd2791230e19888c2aadf1e8433c956eb32346448d3822f2091592e1fe86432c9661eac75d8eb2c3d663e3118570b31b0f94c52598b8c0617d42b859898bf61992226d3690899661e31585709557007c555598587c66544216598387ce1fdabcac40f2f2966060a48401051965fe40787f8a5bb188c2e692dcb2fb188432a933725dd65eec2e9471037565e6ac994712df949ee171927ab2ef0f9c4068142b2831b8c239473f8e7e561a3d4c74d0f521ff24aed61b0f3a257288ac3d903453dce7b99114929325243e558638c3e618ab72c23d2dc95a9601b96a4a80b0654a02575d87a66502b46c4012eb952fe1f294beabdf101caf75601808258021a2c3d92d190bce1798344ab8308dcae0487780da21daa94c0772a5106fe20481beaa8301dcaa0562380fe588ac2dc195062e616c82f56058c7a581432c595f8b36657a6c5c3fd07f20fdc6c5592d88720764c965089a1121254850597596c616f46b741538b8e054acb9c32729f60c92cb8c3df0fd965be012813ab2db0f740d2594187ba6502cb5c6ed0fad53ae0ec94eab26b1aecc9a59698c7a18fc31c8cb0b2cf15a419458d581ca6352cb2d31d2c4d658e1fd96fcb2c301f49f553a987f64ea2cafc07f08f1657600e801301a9656e378869eb2b3267c0d85957978265562e38e50ae8b13e4ba25249847a08bc924595387aa4dbac98d27f211264c4850590fb21e15e2c75d8eb12dd5816b028908b2a30eec1d88326b29f18f41fe936eb29b13b4211594b804a005c06c594989c64312ca3c6350ff96516260843708a21a7aca1c3fd109965061f08d50ae830facba042eb8a7a0baac9fc09103114a1624e9284ae57065cb95593d8e921a02c9dd59732730a642805937af4e06bac9ac05308c564cebad8732a4ff49fc9468485253164c62419090a4ff124424e927eb0f70f54c3d592f8d861d4ac96c6f12d2164ae31a932b015a5c4ac94c6bb08c55ec61f697b0b24f184c3078e2cb24b1f1c719592387a60f445f9592187fa5cb246cc8d9116d647e30a86110c1e309ab8ac3dd2e29647673c85b51ce1646e1f692d10ff95bd631e96f4b2330ce467659178c6213f2c8ac13b311d5ab634396acafa30facbe88329064e075cbd359138c6613f2c88c1d703b2098ac87d36b06552f1e0608bc6aa4b3184b498bca85d70baca9256a38d065a8a2ddc5bb0b7a171c72347fb8ff64642c86c1370139642eaad8573064615c22b2c015002603c22aec5650ab96426195832907d207ea61bc6130c2a183c61b59079c46353cb498c1ab20b0f4c1ea8c42b2074a449518491212d5d4e8c8828323851b06360845cae8b1b04ba9524187760ec41965227a1fa46f407f90bea433486491390c501fa413a913c0ff0202405290fc0750096028290cd103215e040c811428d8c7e0a340dd5071818602fc5e6506787f65e6282fc3112e8908ce119907120ce08c411e905ea0e308cc11f823520bd419e8308237243108ce1199067045a08e482f5067a48208bc83f4233a44e487c1199066a0cb640c8328231047a41c2832d065046e4872c81d233214208bc9265901969a171c68058ff8d8a1ec2c7dd8fb218d63f6c648bb70b6a2ec2c7dd1ef02064142c7cc3c1076a0cb2c7bc5a5038d63d62e185c71c8963ce03b807930ad63c60608becb1df039452f58ed87d60654bc6d3152f1a0f2ac75c8eb0cb563a634786830f615cb61ea972d3011639e59c85c31951638e96d9626b1bb18fc1fd98db8cb6217c0de58d99736170c71558d7ad6606f2c6ac4052d31634636b894eb19f0fe49be989d18d1396630986110c1e3962b2fc63f07f6597a2ddcbb70b762e82c64c5bd0b86399ac62c5c7012214bc25357cbaf96108a2c5c6390b15630e2de8e32aea30074ba858b38d361a243db4cb587fa0fec65a58b187ca0dbc2165633aab658cca098500abb317e4aec8e98b15f052cc4b96fcafeb1e4cbfa58ad85c65ffac55d4132b9a06aac54c6c70f65437693790dd0206420ac52c62f0361447ebc4911f0d3d628e03b8166b137009400b98c482cb611c0b247378e6e33ac66f837119e562563178572b12301bcc5880f2b1070054c595881802a004c079586f80960272c23c025003e03c23c6d3010f1a182a88fd3cb005203c27b9d847047e3dca88ad115223e08f4c2357f78c8e03a4bfb586d83c233cab1bc62d0ae10e3e1c79636af2b1944bca578787de5e1ac35c183318606dab87c62f07de) (q (ReplayFast.packedGroup 6 0x3c527d3c0971e6720c449486709e5f1b24796c7e30fc21ec2791c18102f63c3a788cf991f3e060435193989277170475c84910d923d0c001822b0fc61f8449d99c91e2224d47d14f11b35a1b9c7d286cb0d92016430385f70d4a52d43c08923127e3c442328f970a1a3b9c161807727c61db42814f118a8e15ac3d082ff1e0924ee75c85c1335a1b2400187e30fc23c44373859d126a08ac1dc83c31e4624ea792d00b2b463c52791c491335a1b2c3648059022615ac2328f231fce3fa428b86a51dde01dc43b4f2389223c8c49094b502065adc76f84f920113c8e97494690a1a0cc4285816b00ee3bd2788c5c11d72124403199ad0d963d0c001822b1e223c8c80894b512424e94235857d1fd61434a948ef89e471b243f187e112693c46248806327a13ae62e086c904a23d0c3f187e11d363ae449a99ad04a20ee41e18eb30d4a3c44acb856b12753c46036847d262e3a9475a850b0dce3ac275cc06d04a266b4365822b1d521234a458eb50ce2248497493a528d211ac1989488828301640a045c1b35a1b2c364843704a23d0c3f28607079217fc1df85f70786075c2e08e9b1d4207449d786e906ca3ad475883391d723c447548f23335a1b2c128822b05b21de49fb96831d5e0bdc74699c702fe56a44934f239d6a08ac75986a50f022a4470a86fb05a6248c6c4875928f13c461dc83c32a4212a4acb85691277329c16c93f68b8366b43f085c112763f4c14d96a309f23f340818ed0927717047a199ad0d9210dc3f28607079217fc2fb87e103ae4ebc49d8f1105364fdcb51877905ee13e47928f2320253c967cb81031d953c8e030930901224f42788cf9f241a3fd403084a527a124ee2ff86c903ae10dc2fb87e50c0e0f249d783b90786548425495970ad2329c9fb829b1f3e24ec90645c184563d0c0018f1100fe1704cd686e90bfe1b240eb84370bee1f9430383c9275e01fc35186cb1e463bec79d4f238d4666b43658fa5201a3fec03084a503025134b678929055a20c477c850700163c647928ee09e231a8c1158f43335a1b2c0018f9500c23bec7ec86e71faa3c44490892925d220c4a59923506623bb403b8f231f9e12940c0850700163c2c7688f25853202b49c54f238b3a1f4a788d9ad0d96671a77dc92b28e924ee789893b2011253e25296a68b83166c254935888eb169437687ce8007094411587e3077e0f0c1b1825300063a747c88fb11e4a018436984751f7217044a78fa9294624a477d88311f563ca437681770fae16647d74efb8da60184490892925d24e94418946908d60534794494f8fca181c1e485ff0bee075c21b86c9335a4ebc3738fab1f6a142c7d645c1893a12447d48fab0dda66b223ac25100063a747c880611e4a094c7d8822b07720f0ca1e887d25d220c449082d908ea11f4252849d09223ebc7d48fab2a424fdccb3959688eb59fc7db96831e0e00d4ac8438580661a8cb4e433789c64e9a001c25304a208ac0018337070a3e7479780610db651d40ba887d10623bec7e18039012e11f4cd3930905ee11d416c85ed03fe400434195b70b8111d600980551e2211d44a74efb84a63e740ba82d927ee0bdc98449358ad21ec21c2c003066e08ac16c83850ce211f4251849d1f2e3efcacb93f705ee4c240ba8efa870b2484493892925d2229441894751e46017c19d8175070a3ca417b93f71f2524067d087731f4d19d614c8eda866f094c1288ead1d363a3c115943d25d2248443d890100d20ce4369825127a21bec23e86750d4e1a943e58e9f1d66160cacb85691d51000e12983c3077e0d8c128822b0fc6000c19b980d1d690cde21c87e50c0e1f8c1e485ff0bee075c19b8f9d1e463e9402f81750dda4ebccd687d70d8e3e4c2cc8fa31e523e6449a882e866f018419b86cb0dda400c79988c702ea21f4974883112423ca47e48f2d08fa1294acb8ffb0ad615a4cdf4f29893a567219bc06108721f943f181d7335a1a7c35086c7066e3ca4cda87d70b3240e2cdad6cd1e6540e63f185ff0c0a1f442d54f29866e1f8c79790031f8640040ba87d70072025c2cc882f1fe624d645f946c866f1f8c19b90031f861f5c24d85991fe50cde3f184a5093a3f247e085990fad000e12983c3077e0d8c128822b0fc63ca4cd68003338a670ccd399c10fae66a42be8337092212747dd433784a2672c7504003a0721f8c00187d11d69000e19b800333690cde3f187d11e65000e19b8175000624d44638fd080071f8c43d887d108e20c400180970afa00e43eb8fc8b36b1f8ccda4f299e523e54ce6cfa50dce67267d0850b1f2d3ca636582512072094c1158f290dce400c75a8f331fb21244463817510fa4ba441889211e5b002c04b94b51dc200d480882992d063c62794c2512072094c1e183bf06c608ac37999c9066e3a3c7978f290fa53bee0c0817b1e5a15ac77d4f299e52124434186cb0fc617fc3f086050afa16a423588c9119622fc49494b51e621ec42b485471e4e1a9ca3959c98d96094c128822b0bfe1814a59887b10fa211c41888cb0fa615f42d499cd1fa23ca4750894f02ea3c2c001847d093a67247dd59cd84a208ac235847d3396124479799a7129e565c2b58f10b39711f4128822b1d5a3a3c241894f1d3e3a34ce4c56b2b2d671e35186fab38b3ad47ec84851f91670e74d8f95090a3e4ace0d9c11d52) (ReplayFast.packedGroup 6 0x110e801901109b2136c7618442a0731af400195591db53b0e02a856780061af4aac8566946b28d434f4567800658ec76d444389b613640018193207233ec2218ec31db2159ccd04ec380063b0a035c003032622840358ec385463d8a035cecd1db201ac76150399e0a119c9c584c080d701acb66850b20723b2c1638edca717136c0018055013a01bc81c93098532507281cc50d1d75404e285900aa0073c3480190119e0a000c68550038006136426d8f1305463b027fdc0031e5d3ec679d82351e8523c64918921125222fc9d2883111e13e9e2718d0a91e31b4401c94731de24f049d385310c82132430b88f09f4b018c01a8fa382f6025a797c04b062e3c8e142813e9e2b248cb6c467f8d8e19fa788c7c128f1250602a958c8cff000c3f187e12b4e5f8c3d84193928211f433f936b03263c4424584851f7d3c46752847f1d3d064e4a0847d0cfe4dac0c98ea11f76125c7e6467f800619fc782c0030c0e17dc27f82a309f93be69dc8ea509223f324a0c47d0006029249ecfd11f8611fc7f1467d9f9e3fcc2448fde832711f40018193243e19f20c9cef9006611f40c98fc30def4dac350c0030cff181c2fb8f5d3326140a0c9cef908fa128c25281930cfe08dc35093511f251a860eb86c9129e3e5a33fcfbf335a1ba47f399ad0d961bec9b584d10006556c13c8923125a4b3c0018f5d1fc9064e77c843908fa1f9430383c90bfe17dc0eb86a10dee253c9d78f971f7e000c1df83c30ebe565c0c983190ad20d947d799191ff519f677c803308fa000c7568e9f2ab64dac33e86a30e963aba33ecef91d3e11f4acb854726d61344001875f05ee556c13c80331d5a24f433e867f1d4a127c75485691d661e844a0892f0e6a3c1249ec1d71df23a7c364894f1d3666b43748eb10bfe10e42fb87e50c0e0f249d78eb500663ab475281d108fa565c2a399ad0d96000c3af82f7093e3aa42b48eb30f021e8449e88150e1e3c167ae8eae9df33be424e847d092a3a94001921e9df3000c0198ef91d5a11f490f403383ae1af40194ef9892e3f8a778c05f02ea3ca275cd3252a453a0e01c9508929f1f943f1843932b524ee496971d0e61000e1208002915315accb3481b8b3a17023efd9a10eb74c940f843618fc61bbc1b087d68b831f8c2c7c6ef0f9d000e127800286bf1f8c1af4535924619c223ac7e330190e16752849f1d510d7e37682538b321f3a0f8c6a7093a51ca0c9c6a51fd104463f187e1063262a2054c7e30f9e1f442be833100b9000e00182531ebd0176a2993c880671f943f184392ba1000e7a1800304a208ac1df83c30066017474d8e9f0da61a9c0548ea1022200040338e8b01f20d9475a83390df6094475a86a70da608ac3f187e11246248445f92e9128e082415381930afa166c3e58ea90f0212649cd8eb308963a343638eb8832701fcba880f48323014414c93de822309440548ea10da608ac3f1811112424ba49e694b31d6a0cc4cd941118d4e1b4c11586fa8153094411599a10d4e120c03693171d6a10bc36981d11d0205143ec8923124224a445f92e9274a082ca59846b054e0cc4199857d0c82512c75885170a261d6c745947900ee4f8ca4085351d1202a401f881b08964e9c30b96f311520444a9187de80bb00cc7a18003028a08ac3ec805d08621b4403184911e9200e435396e73342248c4908929117e4ba49d29473274e11ac30b8531099219040c888a9104a163ca3a8f3a832306440c98e8303a2206a02ec0331e86000c11581d700ba3e4c03081f127a2128c7df41f19f761f8c7e4835f0b4a1bb44aa86a10fae11f4a97405d9e86000c11586a7093a01741c281f1117e248c37f95b9335203e47d241f18456000c7a1805d070a127435381f1106224a4adc847483e308ac0018f4300ba0e1424e81f10b8224ec7d195231e0924ee24e86a70fc601841068f29066205ec7918f0b0b3a65aa0f8c6a700721274a3985470456000c7a1805d070a075c02a811308ea01844a7820d066204fc0f88f4f0fca181c1e485ff0bee10e4c4493af0b363fea23ac7e31f2a11d47d24385893a1a9c1df83c30f7a1b3c1b286ff1246248445f92e928ea3e547d1807f28da548c7cc8f050b364dd202ec49d0d4e00e411587e50fc61f84363893b0d9e1bfc4918921125222fc974883128e64e9ca3a854709a21ee40f781ed06461d4c7828f9f02f60e1404b8ecb00ba4f7c773493b8d8e127435387e50c0e1f8c1e485ff0bee1f840eb893b08721a7c9d786cb0dfe248c49488bf106251cc2e08eb98a8e0c8c3dc493b893a1a9c3f187e11f2a56e449188bf28e6151c3d845c19f4a3c64030817b1e510d7e3f28607079217fc2fb8fc91f7610e49d740339e86170475c893b1e22000c78a8113092208ac1af8ef900663bc43528ff91e665a9a778c03309224e640c0887701fa01dc7784f119e2a15bc7974ef99df266b43f086a30d4a3b7c804829909f25a8a77cc22b1e861bd42e08eb912763c541af849100c6119ccd686cb00064c5c10695b90662248497493a5041611ac074857d0fa61bcc7708ef900ee55121afd9ad1f323c440198ecb05325a0c7d1894d12424e941af99cc9e233e640c08f1127320a6c35296831f453c56248806304563c547cc8f051e6652b278acf230922018ccd6822b1f4e124401a8f0f1e1a522c78c86e70a16))))) (q (q (q (ReplayFast.packedGroup 6 0x64c00184450a8e13542a48f171e5e094a26acfaf1ff63c3a23bc0030962487a002c111087201ac782819300061f943f181d71d5a3ac474f86a30dd210bc26c869f0d8e3acc26a8e8908ee48e44918921117e24fc4a395093356548c22280051d523a3449d867b0cea3a6c14c941305ee0c5c3cf8e9d046a1c9233ac6e9292a020419893490afa16643e58eb488ef11dc75644d58d46516c45f89230df211de3698e9b0102506a088c06b032604447568e9f0d9a11dc74487c928b511de0358f050322144474541118cf21a0c23b8f49032619e436384d50d9a12c433a819300d61ccc0888f05000622fca2d93091dbd044608899aa8e6701ac26c86cd0d46064c7fc8733088a1f2645f86748e67136421786cd0d461c3c0c996d9124622fc49d80052a1119e626a804b000607ec14c804b000607ec13c86a300d6064c33c8ecf09be5b6443792ce8cf3012c00181fb04f21b34351806b03261364967892d0ceb248c91c44d5809601ac387819300063f0c35684d909aa07ecaac82790cea3b6226ac0750d061b1ca6e900100d63f0c26c8f050bee18147f985710793152472b4351846e0184b67425380063ea47d78fb71176569c78341f580c63d3a088c8bf1e2901ae782806b066e3f92035c2531f7e018c7e680331fc61a9c0c9867904a6018c7e680331fc604447d689371f7e1a9c0c9806b0ce104460318fcd00663f8c0888fe904a609e47df8e850326000c3ec81f51f2e5254040833106aa3fac1a8941b1fcd0d4636787810d4e10bc38796d90f92248c49088010ffe24b445f9479128e4b3c39981d3000a07543e584d509c21fa4455844a83eb018c7e681111fd2094c7df835103ea0f2233ccfe700d65b621e4c0331fc61a9c0c98003079201ae49188bf007e01aa1e4d5b9046e3a9403a809c86a300cc7f186d303a21a9c21784390326000c3f286070fc60f242ff85f703ae4ebc4a0869f1fd63c3437487812a460d447f3411180c63f340198fe308723efc0c980030fca181c3f183c90bfe17dc0eb86c72b4e253c9d7869f1e1a1b2c0888feb1f2e1a9c1df83c31f5a0d9411a83391df633949cd8ea509623f7a129c0631f9a00cc7f18f050326094c769881d0cf23f9249bc23f046a3a94a7f8f96903b1f943f0992e8cf33efc353803f117e248cb6c8fe70ee63fba129c0631f9a00cc7f18fbf0326000c028941303f60bdc3638fe904a60c5c33c8f0c84a7018c7e680331fc6000c02881fb0d8e3fa434182a31fca3efc353842f1e0a064c3f08937103a348c3f18a1104a63faa508d67f0f021b3c4908725944a32fc508872510292896393872f144a205240ecfe91f7e17dc3f086051fbe15c42a48d0719821cbc68a46798d4e548c40e88bf0cf254ca49bc0031f5a08fc9848ea48ceb4cec01f406b85323b4a031cf550cfe1dc433f877300d619fc0318f050fca2314802850d126e06447658237046a3a2433a8ecc926f000c1e383bf1dce3aec11a82991dd2504cc2d80da80d719fc3b9900500d6064c3ef48c5857a20ce37587688fbf1b44a9e475b82063b7233fc50b1ec901ae7df806b0cfe1dc47e143378fca1f8419b467f9f7e018c001850b0a1a3f1c77582c71f2608d411b8fa91d3e19d602589508acf1da47e3406380c63efc7e5877300d50cde361829b0ea501ae2858fc680c73c14001833719f2159c35e83370d5a01ac021811f0326000c0eb86751e5a151cbf1844b022222f44628fad274a20cc0318ea5009612eca1b95191e5624dc7f5406380c63e8a33ac11f0fca1f8c2fb86050af23fa4680854f145632f22b3c33700d6010c08f8f050326000c2fb86050ace1b1c2bc86750da2110cbcb8fe88887542499284428ceb3f8c80084d90a9e341a2b3c33700d6010c7828193000655642b38cf91fc5159e35686d10dfa248c45f9509007e3b4a19bc06b0326000c3f187e103ae0cdc7f286c30ace3f8c36894c30a8e153c3d88fe88acf1f943f18a351a010cde19b867f00d6047c19b97e308ce064c00185670dea12f467d854b0a9e3fe22b3c06b023e0cdcbf18f0508ce064c001875b1d86153c67d8a2b097a1f7c81c433780d63c140c98003066e159c33a875b1d86153c67d8a2b0fbe40e47fe47df80061f943f181d705461b0c65e8ed88eb7000c26d8d070a9e4024809876b200119d603583370ace064ca3d99a11d723b0a2b3c7e30fc266da19bcf050006342c00181930a4234042e98d1e80d73c14001875b00d6136c685406b8eb6000c80195a70c0a17dc19b85711e0a33e403544438da2528a035c00300d6250418b86c30cea5732035c0032b4e3b0c2b38d030a8e110c03585d31a16148468f444388863abc3ef8ffc8887064c00182a31d12110c76c4ec3800640241518ede9a071a9c35890008acf01542b3800319f31364685475b8006400c02a8f050326075c3ad8fe30d7a3ddc7f28cf909c655647694cf98fca1f8c67c8a29197b1c1434f475b8006400cad38fe91e0a064c3688ec31fca1d6c769930919791d6e35896b1007d110e3ad94a4866f400c7828443066e340c769800300aa3ddc7d38fe49eef000cb1d4d0380060a8c65e8fe4946b1c1451a4cbd9e0a119c0c980030fc2556414c86bd0982340c67c872f19790cde2218f0500060cdc9848ed2866f110c8018ec31fca138c808403f807e0cda761c0031eed) (ReplayFast.packedGroup 6 0x2762282c439086e15720f1c439086e078c282855d8aba21bc3e48f591e9a11fc3ff486f88723d3c241847f19823d7a3e4c7c90aba10ec21e886f0cc2198c305486f887232f466082588f93157421c91ed145612043ff92068abb1f2421c84371e9247748e68f47090e1fa48e84505886e141421c91cd03c62f8466091d30922412c23e855c8a0b078c282848317c2330423e848520a61576011801b013d14160f1843917c233048f1849923c23d3c21b96a10fce1a2421d869b0a0a1e4c3d8855d0c6e65f457f450583c610e45f08cc123c6126457f865d121621544378a352de22bac56f80bb0a0933063bd91fa997b124c23f91e097c3078c5ed877b14552f6e21c843717b6473424491d297b711fc24a91e2945710e421b91dd08fe47b2512c49d30b1141621d8437087a18ac2bc8505023e1c8c455c8ab30b924de17483e92c31152ecb29692875f074c0ea83ae83c7289457f81e30a961ffe7a98f550fd247ea2a5c54b0ffd240607383a68fff006c0ce8029126e035c3ff81e315ae0304862454b80360674014893701ae24040f1854b21be030456f47ff959628ac2e987fe968710540e34ae587c62b6e17483892bf528ae57f8a2583c618842128a2b120228944858a3590aa4b6cb7884e32d6928960f186210849284606095d69203078c3e4c437239d078e56587c903c51fa633186612601078e0f187e91202280e57f85d315d524060f187e9120216cc1f0862115f214c44d393ad024624fe42b88e70aa524062e88afe8fd31484480893e8f932b2c0f187c9140628443f48621144a28ae4858901a5b65ad421b885512025bc2512c5b3129d28460f185d3126e2b5a3f4cae515b618ac3f44a038f9221bc49fc90b127e078c2d9862115fe253e31d8658927f24dc56f41e3927e078a4a3c3fd083d24fe00d819d005224dc06b8adf086e03043e490c083c7078c57f49378c4a1fa2462c4df23a9078e21b863b03c6242c42a92db118a5bc4b5a890181761c8c2808ade83c7188432c81e311e32bac2e189a6918b0f8442a92db30365bc20f1c1e31183148456f47c989b613643e448aba63a5ad2437c85525b661742a792ee8fff10dc21e86230ffe15cc40ec793023e5e423ffc437087a663a3f4c43b086e5a0427f87230f9702ec3e4d7cd2d69152e2a4854b2f21078e21d8437087a18ac2b8982309fe1e4c39180bb03c51e7e9e580f48e67011cbb84725893a1a9c478434da8b61254a8b4347869a0d1a33dc923125a24fc39a867b0f411bde092812117c11ba666d8bdb02462d0a363c073293d1a8602f803702ea08e404b46798d5a00fa12cc25923fa47bc24491e08ceb19d48b0858323d519d62c0857f22d9135626a91390a92450a26ac54d0a964762222c5732c1215d212cc25923e212348ef4259893e121c8f141938c46199a031ca0301d6298a019c04508950016313997e80073d540028445000612dc37b4003800a66b403186e70dda00cc0018f5d09a9018e00299ad0006064c2ff860504b2018c68d8d0108da169a031c003000a111401980630dee3d7425684d59fa6142c80341f587c24c2cb5a406383ea018c0198005335a000c3758f5d1f3e08d47d9425984b215f433a84d484b3000c00280331eba3fd20fac1f5088a001436480030bee181405382588ceb11140028567895a53e226ac033000a000c7ae8fd30afe48320fac1f50009018e2228033000a000c03184b91eba3ff2222c033000a000ccc98f5d1d5e040c76d43378f8e3492088c50d0a163bd2019c111000a66b437b8337097200cc36f8ea10a163ac219bc0050dee044419b84b71d250cde00180052ab60b6c39187e50bfe17dc19b88c509a90cde00280032ab60b6c39199ad066e1b9c3be85ff0bee66c219bc0050d42568419b8003088a664ccd681930c0e17fc2fb86050de61dcc332856709be3b4476c8ecb1dc23b5476682352915159e2948e60888b001435095a10006664c37b81110d92075c4a784a9095a3a6c19b8e891d5a3a7426f844482231c8c00299ad0006556c2ff85f7010a044437b82db0e0a131437484d5b3621df21e4c94112310cde00286c900b2000c2fb86052d7509664a085748223001403181110ba607d635095a082230014001955b05b66012035d00f0a163f6a031c6f7000b064c00181d700d6001404281f50066044403194590de25254040894f06621b1ca0d82bb26a24d24263857d0b32096419b81011dd50cde74188bd117e251c49183372016144477b4337866e144480686cf28c10cdeb6c8ef484b33ffc2888ef280c7018c0fa8033000a01ac782810102063bcc0c88ed880c70444002806b1e0a064c00187e50d46018c7c982372d6e0d4449082a725d2404426f8ecf2ab206443418eeb246a159a031c06b022200140c98e83117e248cb5b92390d9a2402002c00500c600cc750825904f23eec35e806b1e0a064c00183372ab23f4c76886ad09b200fc460892f259e1dc47ea400580c600147a742538a223bb2002c00502233c1419b8f62800b04440028f5f1e9201ac03a804b1e0a000c2fb860503ae1364129894f0d8e13542b8941b20160f247fb44d580ea12c405144778f9266aa129cf6500d613643518f3b1e0a000c3698253088b08d4685425383ae1f8c3f284390dd21a7c363806b0326094ca8b939e84a7064c02184772a2e)) (q (ReplayFast.packedGroup 6 0x8c21b84bd097e1c2c916455d89a610e42ae91ec8d23145c881451d8d222b2c125801b086e00a406a850101f62bfc011801b0a5e270428e469184962b2c21d843732260f9431980fb15fe008c0d788f70a5e147621c84371fee1dd4401424b81f62bfc1258aa504961a44344851d0e1a147412f84370fae1a5c9448439252a092c84d848511811a5e3bb851d84961a5c344802d0046006c01489ab0ea60b7416a8f2f2c76036405094eb232e3fdc5118af10a3926ae3eb824b087210dc94a9289254e120c460cabd1496006c01480d921c51f5e269872311821f5c406877c8faf2304125802300361f5c16e80a11fed230612586910d120b74386424b8872008c00d843704962714260424b8eee230438589ab101a092cb2082d513b616cc07d8aff004600a44ef840f27ad277e7d3863b1fb6195a4edc0230872006c21b809d097d273e93492591397145c88e49ab9456092e07d8aff11821a2421c8023003610dc79789cb097e13042d9870b03f6465c4d582d50ef6092c84f822f2495272e00d8023138b0b7404e49ab942a18f451e48c181f6230457f49919e9e3b9428b8f6492f3101c3b080e919fd1f5e55e8a4b0e5e2b42282c8230fdd03ee07d880f1d0903ee07d86290c46008c01482d501ea27645758979135503ee75c866b0c9a1804742800507ce336c3f086910d1200b4011801b01f614141c4838d02ce07f4c5982270ba650cc0518bdb144626444fb8ac53336052c8b345058d221a6c3e78505242d03ee335864d1d0a0f9c66d86910d3610b4206840b0fae1414011802901f6134c21c91eb241e145c88749c185ba02824dfc51123cd26ae21c8547134e048cbf5913a92f3134c4bc850d132f142c8854979a206134c28b91f48a33145c777450595262c343e38af889a7146457f850509a5239e30c8531024a2572269c4d3160d1f7e20981c689a7146457f84d310161db4b1444d38a322bfc269876d10dd134e588851915fe3ae421c802d0046134c47389c50c42186c5708ad719b617342e9816713fa265c56c8abd02961f7a473c4d30a322bfc75c8439005a008c30e861f0c2e276c4e58cdb0b9a174c0b38979139e27043efc46922c1134e2698ab28b0b11fc3ef451da1ae08c487044d3803600a406b84d30a3a431457180c113bd14762918ade89a714744d385190b0a2b7c1e9852b2dd6214c42b88e7159606343ee8aff1d7216cc2e88a0315f2048c321853109a621022c2c5231389147628c8aff0ffe3ae228cc75513562c3454485191f4e650c3aa89ab161a2a2458885191f4e2a7c4df863d109a196c1ce90088a3326ac28c90111f6d14664d58b110eaa2c34544863d3286213432d89f5153e161448485192aba252c06f851c93eb650c426840913e940467978a8913561d548084aa58a5a14bc55e4a8993562302401d28b252e121484f458587fa100c54445198fba1d54484890b12ca252c403880307520ff454f8aa50992161428c501195be2acc586861132853b6e76d834496231a5c34882d50ed126ae21d843713561db4c8949ab9d7614a43aa843b086e2c4431e89d90c2a213432d839d121621540d281a3017613fc31589aa9473136c26c90ca94530fecc4e4a15942a28a448d8a38a01f57142b6964ca01b0fe4210500ba39e65248f95009ae6a242a588cb1103c6277a803c405261e06f2186c62f061940160bd9132a0070f549905001b2c64b5cb4b4bdb97b610e421b91cf23be120c8f84fff87a64bda7fec61507a663727f5c6131fd53fee174988e9fef10e421b8ff72cb6120c24890869fef10e421b927d144a4a4a7f9d3ad024639527d9c5bd1f66658a7edc85f1fb53fae1ea98dc9fd313b420f4fe58186434a7edca0b29de299a7e5c08f20453f1e30a92c09f870b3cbaa4fbf8e8e58a27dbc6130c222b827d9c85f0cad3eb61c4842c9f4f185430889c49f47269c2de8af89e5f2034b14874932ee18d41f98f2e9f3f1eccb9487b09eef57143bc87fc9eb318d41f9962902863d1a3fbc3f10e921fda7a6c3f12be93aee3188eba9e8f1d24b894f2f80525c4a796c79d2285224613380eb11213cae26a913e9e2b18b4786c80d1e0b1d24b204efb901a244a21ec437087a625277bc3f303653b861f18ee086530fb41944ef5886e10f43d6862d0af13bce1ea96109dd710dc21e862d0ae53ba63f081950c6a4c02773d30d03453b86174838906513b7e1ea98129dbb0ba41c4840b06c53b6e99c865c95e3270455e80c5149526ae0f18af1024626aa4d7c4072c0925e64bc89cf029626ba76cc3fd26413b5628e894b10a53b4e90191bf05fa4662768c1450f7a16b2767d84133213b36296936e9d9714b432d4ec38c7a587a40bc8170ca93aee21d84372ca13ae6336880b1d0b14145834cdb8c4e1f8421d843d19b506fe2648523037d28ae5158b0699b7065c66d4d0381d242ba67dc67522c916a632685a899f3103cad74ce58c4e19343324cdb8c9e182a660d27f091e129424d9280997b1204246908a97c310dc21e9636946b12648494a2b83c627623e4c41525bd157628592108a0b078c282862913b11416282843923da1f240f1855d0d2200b4011843b0d3610f4305864d0c9e1f3c0b392172d5245ba282c1e30aba1f24282486f8c4a5a02282c7e90a0a1decbb08aca8f9310e47ba8f4f1eaa1dcc33f455d832a) (q (ReplayFast.packedGroup 6 0x81479d8331000609a4adc892312424d9c9d2842b067e09ac7c7433f800611d43e9857d27923e04135c03726ca07a2134c2f90222001c00682091e7623c419f826b05f2044479d86d303a24d9c1349478867f3dd4088800705f2003410482051e760cfc369836f0fc22b4c567842b0dfe2a6449083d5083a4ba44579543067b2594af7426b8222001c17c800d04120d7c10242699eea04443b9800705f2003410482051e760cf419f836f0fb21f841358e531a0a10ac70e83d5083a22bc45892db04d20b646ac426984d21c9cbf388a684d71b4c00187d90dfe248497495430eb209ac7f38f8b1d0e00dc0f4808902020f5cae0435f8f823942104c003046e08f47bc4205801a0be40038f7502221dcc00182091f163e8436980610409082600682f9000e3dd400186cd06be0184a59820925d22484b5b85198ef23e221afc1111e7508263668205a9664ba44909546801b006c1af82f9000e3dd4088877306de000c3ec8ea51d363ac474b8e810856074436986a90462551c285892312423a8445f936725d224cc26e8e8b00f6146405d80ad0faa0034000806903d2022474783d712aa3ad4102820905561c4c15393e102c21de423c8eaf0d26562caa080531d3d1c4e3ec8df91bd220043ac841d28f222bc3c188a6840b0f5c00681d1040a0cfc17187131e221d8a389c7130e1e56d23eac0031d2e08c4369954712464d9c28c807b0d5252bcb67451980063a5c74481e70ef23aba1afc2f9000e3dd4088877300060f1c2ff83bf06be0b2412d8f3b1e6e4b7c1188a0289bb0ab403396ce86bf000c1dc85ff077e01bca71842b04b63c7c0e38f3b1e6e01a4a6786a904620a9cb6742f993b63d7a003c9db1ebe04444ed8f750856001c7cb8a2b1446128c24a835f1d363e4c49a82f8800f3dd421580030da6001c8cb86a904621bec491892126ce4ba4a318ea500c200dca5981e906624d92003cf7513b610ac3ea84dd000e0d7ca318a48800f3dd421587d509ba12542518489000e3f2475a8fd9126a146226ec5ff0bee199a003cf7508561f843bc849509460dbc00186070bee001c3c9893509fa3f1474f8f7d04b608c467a8d251a46342c1fe84dd1de524d63f187e10d8a24d2003cf7513b6044421587790ee60dbc1c282f9000e3aca17cc3bf0786096c28c839913ea24f2003c7810da6074400187d90fc23ac474b8e811d5e08c438799c7124624849b3947925d2001c0068b0b15622c1404481e9041620041ea841d05f21d6ebff88b08a33000c1dc83c304b601d4a4f93c4870b000c35486a51f19094e1c284a3094a3f7a088cf750ee6276c7af89db26a2091c52b80030222465c7e68fe704a608f4752895b0a31094e68287610a2e332415d8eee8223276c9a8824714ae094c537875b296e0442540c0031f1608f4758475b8a161d6c7584a6f8006181c2ff85f70c0a3a847bf8fd5047a34143b0851119920aec776425392b604441298fd492b701cca74895a94cf638c4584a5794ae4d4449ed9b91279295e9a88a49009a6692524cef91fc63ab42458fd094573e747ca84891f2d1c062fb86050e01288e7cb849f1f31282e2a387b49407313c682830d199127d6a64836c93b71dec7ba49d98fc61b843e74339867236ea4d3c049274123c649195b890df14a421247ff87f60f4c30a97a103491fa61bf90008faf14e42e685708343048c0d046f7a6fa4b5cbaf43c187820ed419246e983c20a2234dd15f209205bc89b4689a0f241fc244907a8abb2d34670837f19e910f637b86e888775d14be387fc8873005ca1644378f0e5d3a186d5ef25a653ba016c8eb005314a432e40238b12478200dc02315fe006c0ca8eb908721fa42ae401b80462bfc75c87ff00462bfc00d843b086e00a42918adf268621bc3a580d4804700b44ec80230b6610f418688f0887b008c2d9868911e204d421e468993b6008c344869b1f461ecc4fa8ee90ca21f5c5408a0b25aa0f3c45796968d230fecb3441e3a3ea1a448ef402380462acc586802d13b2269c0ca898d160e1f840f18aeb0c1e5bfc484891512ca22e450183cf07a22a0452b92b715264becaf78a669407263458381e315d6183c51e498d87fa18f43a8c6132005078e01689d907fa280c4fa8a81079e107c45b88eb2dfe184475d8ade805b0674511802d03c62a22016c5b3145600b400d8eeb17c21eb409c41e39446008c0f1861512162154b2e8aa51492263455a834514de3bd4340811f0ea2618c54f4aa58c2a242c42a89151172288c0ce83d30346047c21189f51dea28aa544c615129d292e30a96ff09da134a51ec63d1db1288e4d38a2302462baa511c9db11e2185495d88551216253a50ad4f51215280e09a8ef493ef0f3c4fb49fda5aa259495c8ed12c3d27de1bf841e8cff0f54a0844d387a6251a21cceb909a610e43ff867f1e9d157675c855d0ffd27d601189a715660dfc54049df8bee17fc33549db80462aca4e2c08f0215200e205880293830e249c0402385b6008a4d5c63d1d9523061ee93ac90070e24ac247d7961a240450546978b86599a28ec4092df902ae04780aa8497605c117823d249d046608c83ca81f708fc11d90688047295c125843b086e008c27f86330c6228aa011c51d004616cc1259977087610dc00d802901aa644c39180fb15fe2c1c294861307be3e1432e40238872) (ReplayFast.packedGroup 6 0xf2600d938c86c3006c34f402f803600ba19cc6d300c21aa411c8037067252cc1af809706ea55b4adc435f8d52517a19cc6d30d5208e4a604319853e4f7a097d3550d1a133a051c361025e51dc051904d26d613c4861810323bd04be051936b099a13c4acb875f063204bc9b983c926d613c420e4319814617f4acb936b032613c430486030ebe000c48c831907925a54bdf98fb3202347a051d36b09de180cacb80590d920d7c051807300e20ce403a91ab22c2479412c92f123c50d7e9b584f100b221248ef90c3014201bc1af4361a6d6133427895970ebe110ca6482eb06c24dca221d59726d61334278875f079266ec1759373083b01ec90c43c9a3be430c081904c86c301d403791df21860d7e07f9100867301d48dd80a707910be6a3191bc84d701d4a6d42538d4a24c4a5a40a98b3612a42b585d8807f0904b4a40078152094c01f82f9000e000c1dc83bf07863cec79b8f4306be3d5425184951d263d24a1f836b064e10741b283391ee102a6129803f05f21bd4003800306c209ac1318fb100063d5479d8f371e863b943548067262e3dc41b58f4f0a1602a43738f6486c3001c17c82531f621bd4001836129750e16309863d0a090d86037808501be001c17c82531f62000c1dc85f70fc20f0c47b832506c23cec79b8f43035e3c04369939d05f64d9c6e68dcf180a36fc4918621296a64821b0c00307860ee419285f70fc23cdc7a181af1e020bec6e68cd7180a0b5c8358d3284d7001c17c870104a7094c00383bf078611d400385a70a12094c17c803f26a2110c00183c307720c941358d7d1b9e0e1440d807d06c208aca0d876115010e1600183c307720c9478f8b7f1d2605bc780436180060d847d58f811fae3f6478585192cfd0d861c2800327f6248c9b383611d2e3a749ce8e8c86c31d841b08f251f69110e00183c307720c949a886f50fc61f843d989350885169e284800705f200fc9a886f500061f8c1dc87e1078617242d3832729f615b43d884438d7e505c0018f4f1e6e3a4c7a48f551ec600dc22145c980e60924a4f45a7800e0be401f85090b4e1f84ae793510dea000ca0b8f4f1e6e3d2420e95668b4f15ac9bf81131e3e3d0c749817517411426129800705f24d4477c83bf078611d6039824922ba09a21b0c7e510650d7e7a784891ea9094e9a882bd05762642102c61912b90446026845e807f00fc00380030fc60ee43f083c3040a19f4728811104a60be400380030fc60ee42ff83bf078618141938dcb04d64d449ec85a71c8e0d841b3835e86c3394411586f50006181c2ff85f70c0a01f4450941b15021d846cc82cf057666647b985171efd0d7e6fb87c706e63ee2134d53706ce0882088c25326a2044210cc41d1e6d085601b805f012d04461298475042a181430380030bfe17dc7bf82190cfa09a43de811084d3094c10a8605000617fc3f193d91f1d0866001857d0afe16047c783611e41085600d800705f2094c01f867d03b2000c3f287e3077217fc1e186050d520d7c36294fb0d3e0c9436586ef0dfe169c4919367042a335c6e78dc703d208640208db70f8e3c6210ac01b05f21aa400382530cfa1f8c3f281d9007e0d7c362869f0d961bfc49388f912424e9449193670fc2000c1e183b929f60c943dc85470c0a17fc37785a70f2611d413485090db215fc0008cfd1c9639242e48089042a184ccb88d97067a255a284cfab05f63c2a134c2691f710d7e00382f90d52094c23a803f0cfa14241af826b0da24fec02b892112524e9441894ab1e860bf4b528f311d6601f404f450980060f0c1dc8007064e19f46e54475807e19f412982f9000e000c1dc83c31f063ebc354823b0f063f3c9fd892326ce4e7478794fb064e3fe423a958919ae00dc1248ea8807f19f412982f9000e00fc7e0935100063e0c0228faf04761aa43f187e11f9e559c9fd82f708ea248c45f80330a8e1ee435f8ff52a123f7a01fc67d04a60be40038783067e1aa401f8fa91f7608ec36893fb124624844949367274a20c49ce94ab2d4a3c247938e9f0492228201fcf430d521f8c2ff860504764cbc01f87d92dce3f5c28480450d521f8c3f088bf26ce00cc0f4854705ee1ee435f8fd32a123f323ecc6a90fc23a84759956727f60bdc49188bf141600ca01fc03f1e9d142649196ab27b23f6201fc23b10424cbc35486d12ace4fec17b8923124222fc9d280332956151c3ec8509007d1f663ec8f1e807f1f8c3f08f171d821ee401f86bf1e251f66089804929a91e0e9a882528cfb0be4129878326a21bd433e4783891a127c9a88fcc8a334db49ce425385f2146412982f90dea001c001851904c61c067d88d008a3317dc3038f750ef2029416c87d9000e0be4cde87831002140c47887010a3123c6026851890030ee42fb8047035e4fd23c1c9a70f051f667ba800705f266f43b98fb100063cdc79d8f651dca1f5635484dc8a33000c7ad8f371e763c047a4851929d91e0e78f8f3b1e864bc47b1476391721c4e1b898c68a3308ec1188f9088eb3ebc17e8ff8883b3d0c17e8f6886bf3f5c17e8faa867f000c79b42ff86f25e0a135c00304d63dec7c682ff1e0509ae9db82fd06023c1a134c0031f1e0bec78c4205a9f61b1419287b28223169c723400d85765af2003cf7500060be400386a90d461462003c00d1eea044400382f90412)))) (q (q (ReplayFast.packedGroup 6 0x3cec51d8a3730f63dd400388b50ef21dcc3bd847d10763d8c1648f5f0d5e037c1a88104945b06540ec801903b600840ee81d714591f5605e81d90032076c01081dd03ae009c15387d501aa0654a4c8a2d88160f941e5809d1e6e3cec749822f14651f567648ec51b9a0b7a05ecd05017a28ca0c1c021004e03d205ec1830faa06d4bc480bd0176489c0c187d5036a5e2405d825b243125f60728a648fab060c52980bf018602f405d8021004e1f5407a897d032e5d54a1d85f10bfe18dc98a83cd19b602ec9959331145a2adc9718a5e945b008401380f5145a2c3c5348b0107f214a4309936e945b07640ee83fd083622bc4b288050f7a0d94409911104b6289e07e905c92fb279c9718a0e8fab0ec420989ad2dde27e20c1c41114a634140ec81db0042075c013818301e60b243b682d31326039c4f041839a0a294c06180210d2659f49a48a9b0faa0b4c2088a53018602f468280bb03b2077467f8a27145a287451d8a372a0e61ec08f964b11661ef423d836d028a25f40c18187020615fc8ef4a9b81764cac1698cfe94eb052c8774993a1f20a0c88447d585a233fc1f28de88ea7419c211444982f2414205eca5306de02ec00c81db005607740eb80c3017e365c05e87d5132629d41418f37079611248cb85010206113c8228753027612dc67e9527226929d605d801903b600ac0ee8f63079611248f985010206113c82a8753027612dc67e914102fe47fa4c9c0190042027c4c9828320aa040c8f9499383ae411408191968fab3cd41418f608ea70064015863325e511264e1899307d60f9453a837f153502f668287d51bee0064010809d013e02fc06180bb0d321a4c345869d03ae009c38582d30eda1de46fc8449017a1e7c87c44498042009c07a9106817b11f405e86a91c8e248c45f9367089207a4ac4939d05ee1d4a723c6fd0d9a48426fcc7472656270a3a9c6990d160064015869d0ea637e409f87b9228537e60108027089e03d487f4df79a0a0dbc3bb991114651f5605d80190042075c06f80ff1bee1c8c90c809f013a1f548cb4df783ae47cc14191969b9f039c4d64d97818634141d88dcf01fe03f46f481d7232e0a0c6cb4de9817633fcb778a269b2f076400c802103ae1f5404f8d9704c51f560ec847d0e1647cc3b691ad23e21f548fa4dcf88261044bc4840b03b2006401081d721f243ec141910905be373c3b69911220e440c885809f2d7e142c87f84ad2201373e20897890eee44226cbc77720a935661d883629a0b35646824d3388160f9498a4d059a6634146bec22b03b2006401081d71b2d3416061822b0032008404e8d051b7e102c2148d7d011e3a4c74893149afb02ec67e9333132534ce1158019004235f4699809d12fe023c7498e911b9a34146df4dcd8816371e21493149b7f08ac1cd4db787f60f3cbed841a9b2f0274cc84d7dacfa08ac34981d9003200840eb809d12fe023c82387712692413c82b850b2099356611581d9003200840eb809d308134ce05d8021004e03cc9134d059a66336c115802107d6613c682905c9a6702ec0478cfd12fe0fac0d880c30c66264a682c1d903ae1dec8234cff942602fc4d84cfd92ea02fc4bf4cdb93aa02fc5294cd784224e02664c0c301822fda627cc4f207e45fc0bd9130989f313c81981752291313e0b8816f20f5301665e90848527007400980d68233103c32798532ade5b8c0cb87e107ce58e4407842d052604625f0d6b303752f6e174962096ff188c22793430ba6180c2b94b118fb6186440c4b0d882a50ea39fced52dd509d613a873e960f5d1c29497f88a5f14bc32e4aff8c2214b4c6e4af9829616f41464af18e5e2aca575c41514912b8e0a281b695c3027c8244adf8aa6047cb8c4ad99202217e42f886e95af59940854ad38b7a19620dfc18f037d2ad61f286292b8e2ad40d74ad1a5be614c35f4acf8c721e5a565c54102b216aa562c5bd1dad2af62768658905320a40824ab5aade2574b714ab387aa58342104aa587e618d40999660904718f430788232c352a7e2da85310cae1556a5e855495330f4c77384d29527047c42a985c90a3062c428841e9513193c4824a81a5aa4ae2537c3fd14af0f3c31097049493193ca1d801b038d28ae1fd8a23b12e06ea505c85525b6617497e87ec94070fb43fc49f587fa5bd24edc3532e990cd6a3483352b8509ae353826b2325169611a86a325e24c5c106915b23460cc403881132dbe21dc2d2919493231a9c03082372b763ca24aec0ad009e006a4add2df076206c249ec06f11ed24d6bb4965c9267189c32783f3035e571cb45943b038e02b400d4033808222fc9b394a1006524c602086fd2986248c092954e842b05bc10a491980f64d6247cd1f9221e040482d48f1820a4afc0d247978c1e1962008d85d00225bc22f6c453019e13fa18fc64d29cd0a8602882a1063e17b2358c6b1085e4e8c0f487970e51228637582bd068e088a38bc7170162133a00dc01b25c120ce00d97949043006cc9b481b80365f42400c01b32351f6600d978c8f07006cc76476580365e9a39dc01b316d1c5600d977c8e03006caf346d980365cfa365c01b2a690f1600d83c48d7f006cb88469f80365b2a33ec01b0e29181600d876482bf006c0af45a780361cea28cc01b2d11142600d96908a0b006c968447580364d3a221c01b279d) (q (ReplayFast.packedGroup 6 0xf64b82403380660dd41b88988806726041bc8a6c8003076400c802103ae009c19880bd096600cc02e87930352019c103881b01aa42ec85e809f08fa1acc115870b219219c410689230002553a103ca7d00cf01743c98033017a006401581d7004e0bdc135832101aa036431982070a6a3b4c10c83b100ce04fc22795e88433075c3c98219032a07640ee836506c64c542d085a30c6606543c983b9034e51f4b4284d515cd14d60ec8019005607742e7813f00ce0ec41b2859d06c5081e019802b0042081c29a81668b4b06543f083f3262914d60ee81d908260d94349869d0f9d081e019805d03ae07640ee836327da104c1034321a1760bf485f426b8fae06a212cc0e901ce279a103d789040e25f40eb803300ba07640ee93ed2f12081c07489e6840f43f417e90f8835312cc01981d703b2098c38582d3158e1a64349868b0d3a009c3cf8a650a4e060e074910280bb00cc25980bd0662060c12c841308220172033c019004e0354aa480d880bb5e241d8822b064201740d4856f0b5a11f42d2825f040e019c25e420783b2006401581d7231e46c48d494d50a69019e2b78547003200ac0eb878300ce09ac8cd91d329aa21e4074820684d71a4c0eb86d329664ba449086fd2a8e09aa3c1d0fd220a441c87f86d30f0516960ec81d70b4916b634580190d3a009c3eb85ad0f664864b9480d48faf0064010809e83535e241d8832100ba1a2c00c80210d3a1ec43db81a9013e16b60ec801903ae009c13187770ef64864b1480d4835307640eb81a90b4b1c2c13141a984be009c00c802b02764cac06c847d2f120ec411581d90e8e050c405803d035216b42d291af12fa639a2d6c5292205169623e85a50a5247c22d2c0670d5208320d4c1d903ae46448c7919b21f2467403385a480bb0ec4115868b03b20064010869d03ae009c2b687b10b5a035406c81a90fae4ecc47b847d097612c40a187731016175c2be8873231e01748ca487390fa0174439910090fb46ac8d6850b236521ce02e91cd23ce478c35a84dc8faf009c00c80d903b2075c13187470ef64cfa2d6c01900564cac09d4321af121a2c00c869d03ba075c01383250f66593406a90bb217e42bc85a82fb0b5909660c18033096608ac05e868b03b200640ed869d03ba075c013833106ca0d8c12c80d51d9242ec85e8ec5217e52c42a383210ada15a485a90c1216e1ad4ab8886b10e64ba49b494690896430c23e8954864302f400c80270306096406a8ec503b63b2401981dd03b20d8c1e590bf218e0c8485a817f13450c8619094088f370bec9ce817f26f509660ec803303ba09641b24783a6ba54aa12cc68b0d3a09643f08f9e84b30654345801903b600840ee80270f060f2c1f993f28307006401380bd219e035406c87d7004e006401980bd219e03547b48a9b04b2060c2089789221a1e6cc7789f08f372c0c5848a070dee29922d6c9e901ca296a0c1c0270032008440d8f6903ae46848e38f6703b607740c14259804e0064010881b1ed2075c8d091c71ece076c0ee841303070f2c0d3914305f629f2019c4b30d161a741c5879b00661ecc12d905903060964886418385a6060a12cc10123ed00ce00c8027066202f4259838b0066035406c819503b600ac3f083f32cae4c549f8834f10fa28dc2d680210d2611e412e8259158d16b6349802126aa16b251bd64d003200aca2a87d690fb006401380d52c9a0364015844f0fae515412e802112a6131a3cdc019004e0cc405e84b3071600cc06a80d90f261e6c3ebc3f330f91e6e3c98019004e0cc405e84b307160e3401980d501b218cc0ca80211346294c5818a7d155e0f7c3ce879b15ce21f451b809f158e02442e385bf1d262bec57a85390c9a51f43eb4a378b66113c2b885fb0a721eec57a85bd15f521f61b7822b03b228dc23e887d1eb646bc12e91fd089e15dc5168061041928de00c802103ae027c56380911d265054516c195023e069c0c5847b262a22cc1fa841a90fb174c2e78afb15ea18e43098abd0845079632592d8806700cc995868b0d3a1ecc86789a303ae42ec35981d9217a08ac12e825b2192621c80a403383b242f40eb90bb04561a2c00c802b0d3a04e485a804112fe07941808033219e25d43db812704ba096c86490150da60184a59887910fa22fc41881f10a0e43042b490c683cb076485e81d7217608ac12e825b2192405435486d300c25ce2019c1d9217a075c85d822b03ca0c040908125219e271c12e825b21924054369806102fa0244a5990c710f215a401990c092ff29044bf8121136512ce05e81d9003200840eb80270966284c51680d5217642f4117809d202928b605e84b3146e284c00c81db0042009c51682df082225fc04e808f1b7e3a4c3c14a3794261f546be8a1303b200840eb8a369537065469944b3946612cc05e87d503b200840eb8d7d146f48b4c2047d583b2075c85d90bd045a42fa259c0bd03b200640eb87d5217642f45198231045e432480a84b30ee2430c862850b21991f56519802103ae1f5451b8953208928de0eb81d9231e08dc8cd877b23491f5600c802701aa1f541f581e114f91f5600c802701aa28b40ca86930d160764010869d03ba075c3ea82df08221b2c79b8f3b045e254c74947d5945a06543ea80bd0d261a2c0ec81db0d3a07740eb8a1d142e104436587e11e6e) (ReplayFast.packedGroup 6 0xf4c9904a5d87a622bc45892d510aa4ae40b981a294b3452c0b7907c93ab01a44ea4a458a5229122f6c6330bd91fa61e787e8807f000c01f41a18c360682529c48f1979294611f8ef0949b1a8c9674a3f86ea49ea517c6cd338d287631f917893830124aaa431f8b9a0c7a499c651159516962d289328d8f102c4e0424d849a1b1a3d4c6310f510f161de83c48e2f13cc38b42718e8209c250dc0031d2d28660018f86850f0f5c1434a13808e40824fcd853260d2776377977693ab08d4b6649d1aea22cda410c3eb104126ee14d993a936b0f7cb8d49b1800655e24c9c40725c925cecd6955e8487000c12147918006417a1e2c3c707890bc6178879092db4b5448047598c26348a0edcfe90cb1035e30e980e8067035c557803303b5018e1b882e3306500ce03185a507ea4cac05d8b0712da14a403183f30c6a1f9c0ec801903ae009c019976d04f257b43a487fd27ba1dec3b982d9239e5dd48fa919723e61ab49d18a1714761d64c99403380c64cac05d85a507ea00cc965897314b2627445a883b14d125ce03185a525960fd4529989d115e2594af78a6492db018c2d28415140d21f642a8535921621ba152c3f7040f18ec9b741dd87a60fec31f8ffd084203fcbcc41db80662bea070c63d2cd5018e03182cf19b600640138063059e035401980d701c21f840ed81dd1d8a0b4c10383ed07960fd415f84151376277486290af0c7a2752103c1d70032009c06a90bb1d8e000410383930fa9081e50e89b11426286c50c999707a618541fb82e312e64af2070c019004e03540eb89d1007a29ec52880bf21760b4c0f08a2e80c7035c01987e103b200640ed81dd004e018c0cb820701760354070853507e20f2c3bd8413054a298c01e8a8b145e2aa41c997b8854b2c240ec81d712da285c2949774840f035c01982a50002081c43e863b01d2297c4da8a5d07ee290a43ec0e914c5081e1528021004e21f410380f5215d21f615286990d2600840eb80270e8e03d488490f9215e0a0c3b48a592c8e28fa031c7e703ae5e24031822b0a6a0a9443e820709a21d1c12c90f92212264c0f3975b0ce521f603185352f12096485745358032009ca4e406381ae00cc29a80bb01c21dec0318a1d13c20fec5264063af1207640eb97732eea14a4031453581ae0b7c152c1db03ae0fc43a482a481af00cc3f0801903b6077401383e710fa65dc16a978914da0b6c06b820705ba3b1485783cb13f2109c3ea8a2f142e14d44f04a6d901a65dc1f386351e0a5db24b6d5ef12da20ec53045358a5a14d2534cb0114d2298629495ea949b28bc58389e0948b03a47e34a438c2a0f4c294936e937726ecb378a4493bb2964b3789dc937326e405f8a4292ff0fcc31a8f768fb30f64b754033804e189c01983f32c06202c0a19712840f293410340f188220db2019c0f12c06298400c802b03ae000453687d9027200cc1ca90bf226e25fc05f9753018637e2536d6030002202c31380190042009c335864f01e6105c90c82d301391f6640586270fc200640ed8021004e0fb43ec86010cd503c653080190042009c16a887d01e20b7404e921894d7109c87e487d832e1f8443e4a618032009cb0180d4944b149c8e78a2523e127566e783d3084222bc96a89650b5a14444034535931e03949874315a0da08c4849426b87a6187c0d141cd839a27541358b03062a075c29a8a6b161114d629a87b393460de4547453583b2075c53e83b130ae14d45304315960607344ea868b003200ac34e87b302724b744be8a9a84d70dbc0e689d50d160064015869d04d627540e689a316120dbc1fe84d3136e22c442a83151605293e0b09444862b0dbc536972107d20c4c18a92dd149d14d61fb83fd0a6a058454a48738f2621ca135c7b302724b7455b826b15da2c3c30d8a9894c318841e98421150e5cb2526c0bf018229324fcca6101ca27e255bc895153709acbc84a938716335a543c79311622a4c1954a7d83ba075c53cc327103a0c92535c3fd07a618845354a6d87fa29b2538c3f731be5c82536c3d303ba075c31089c32efe2a62535c9c32bee2a624b9c18d115e22c4453885504f665b20e6c9d507a61a4c0e6869d0f9e29ac58483fd12e62c0c57a864314da268c4db8a6f09a607d44e188af0d562594403961f0e1e1f0c3df974294db07641b787b906d129ae5848b0315ea2a3c3e3964a94b72bd4af08a8e948318949ea4a3784623a6a515c5d10cd9283e19083a5263d27c6171931e93d318fc9c849c78c2660224e1d869083d26de1e994b930e126661fd83f713d921ce08f92dc8faf02fc0cf47978b861e5a135c26b10e62662135c26b0fae29e24c2c6351ded00ce0198a6b150e0dfc4c249b38c2665c24c7c63f271d26262ad947c9303196499c996c92fb2c0c44ac89514f925d624a9326912b1e74573487d881e0f9c98a48739302049c4ba47d78242271a3dcc1d9004200ac0ee8167311a05aa3cfc3b9035d1e0e00c802b027e1a2c34e87b9131e2b345388abf024a3cb2359c64f0042009ca7e81c7082a03d22d6d747141d168e31295f88b43666c82391b1045e466a29ac3fb07fa283a259c3fd0643586c97a89f684d7048c09289b6843319140a58a2a80cf063c3248066840f26cc06189c281c3006401380d52dda03820d4d4192e8d02f6902858922c9019e264889480bb))) (q (ReplayFast.packedGroup 6 0x16482d804d287e484c9d0916d285605c48da93b10de209244614059801a4724140920900b246d413c833880b300d42549350801b0a04904800d00771b441c391ea801b00d47b6803b236a091c053905b001a468c02c86c90486556403c820b21a1003601a803b236a091c053905b01fa506c90781c1001a12a42e541c18502482401a8247014e083482d400d807646d41238035014e416c07e941b241e0a04904823d001a4344a3f920d0e1e1aa48a28041039e2884aa3892326ce51e4b0081e90efe484c17b86c52d8903f603c86ae814f013425b9576801b00ec8da8247006a45140e09213287e416c13c80a7042a03f48b6910f306e00320e0c03b236a091c1409209228a5804435884506be15340e0905a8a9b11f4123849123d64cf4a4a93fd290e45b21afd1452c024d9c49182812a8e4822053c28106be482201dc03b2346029c82d82812412141e8fc827d11fd029e053803484f30a04904820d894647e2051c68308c100ee01a828124123db47b886c9049e5564868803b08fa565c2b181c120b612448f580a32b2a2464105c0fd221d070623e80a482cb01d48fc848923d500ee01a8281241200ec11b816480770164364824f03f63db40fe89b12ab24344acc9213006a0a0490491450076059682d80a7896e518a01dc6a500c200ec37f820d124224a419892e91062082c04b80fd054e05bc887916d0382059201ac281241245147b69205014e416c252803523d609e48e483870a0e468c02c9599007e484c8da86a5046e4fa2283c281241200d48f5827923920e1c90280a720b612948a286a9047a141c9f491b48a0f029c01a91eb04f247241239459057623e21c3c6d30d9a46d49078081066b091ca0d4279806a47ac1409209240a029c82d84a5228a08fc13c91a3067225143cd91b50d9a0cc490782bd045109e61409209240a029c82d823f006a47ac25291451eda00fc8da8f330a0d00d68a29205014e416c1409209094a00d48e4823f1e663e9201ac28124121b448a29205014e416c0be84a5006a3db413c91a300b2566490986a50a9a4e64aab823722da46d403e824284f305f4b7240a7a40a029c8d1833523d60a0490486d104f21aa48a28387288e0a0490484df8da20134a55955522d90e1e115825b128a472219ad205014e468c13c82812412451419a822b0492096c8da955123910cd690280a723460a049048279095a34041188333a6a246d213cc28104f24822163c923145d029e90282812412029c13cc49f23f1029e90280a723d612b450f40a7add2483436482512ab2434426f804d03fa0bdc0fd82790502482435191450da247e416391c9014e484c2a6867b28850b1e36886a31ed63dbc0bf86f912462484493892d25d2229439a8673259e1434388920f221e0b1c8da823528d20e1c19983d50669287eb7491f90d920944aac936b0b4614a472644df89be47e24edd35123d523fe080910e85030a04887882d20b621243b891eb1087145c907482d85021abe04288f885030a04037807920b646d4357882d23450bee3bd921685030bec8d1828120b620b6ab490d10ed7040c8fc42fb85f652148da42fb85f647e2357c28120b608bc01b86bb002601dc03d916d23d64ef490284b528ca517423191452426151c0b784f7821e210a17dc27d24120a0482d822f09ee09748e482fb08fa122c25091eb240a4fbcade94650b3615f4907914531a245b217dc27d24120a0482d84f704ba472447f822f006e018404b882f105a4d9cac4921305f64514a7d84ab23d65204056876a85f709f490484f704ba4724140905b006e018411788ff012e20bc9b382fb03d21abc3bb920c91ff06040bd920528ca4512436d3e321a113de13e920909ee12ac43691ea8ed7142c868920f2d361dac906486d84fa48242858771241d13de13e92090502416c11788ff006e018435d8f6d1ee2287c08190d100a602b427b846308c200bc278853d0c1621b49f791eb290220b4435809714fa4814a328569228a580490948ff8d76122c25091eb2b024812140c06f04be553213eca4d21a2014c13e905b00de0a0423e849f0142481412d943f274224f454791c8850301bc02982310da61aa437e89212ae6276c8f5427d949a434405688ff241a08c435480df1ed63dbc01b84a32d6e0d444918921054e4d9c974808903d20a0413e95c10a1647ac03d93e2949b2934081905a949b29348f58a958a16483c3b99216951f484c8b6942b22892936026806f13b712b404f48c9847e416a2a4d4ff241e47242a488bb8962172e8f5850b23f1152611d91a32dd2483423e94ff241e092423b99932ab65b648fc90d104f2248c26f892d149911de902822b08fa476c23b91eb0da215248da94ff241e172c8e4823b23465ba490696d91246248445f93a5117652ac8a289c122d9172ea7f920f0da253440249145117622f49d294ab0a2e45b488782bb13b51526368822b046208d48d191c900965ba40539555241a484c8b685492956172c4648173117e451433c831721a20a64aa9447788fa47e454791b50da608c411a91a323925ba4053920d08ee484a547d4ff0de2483ca6f8a8b8a22443a543c95d228929f60be8177228a25748b64a7b87e6651a536c017002605aa534c04b2aed079e26f86af03ce5d6ccce4a658c7a0ff41c198bc94c70d1499c8ac494bf) (q (ReplayFast.packedGroup 6 0x4834868808911f1012e17d800b0076476c00694a32411010e02f93490b3645b201ac00d0016476c17d92090d4e012c90691f909b200d437e8975299a24840188043008a4344974914523460a64128955313820c5c8b691c9118e53448da403585f6482436986cd006a46d2025c04b0eda483a025c00b23b65ba48d1800d05f6482436691f9299a4344a1a8a8a801b003490680790096416a03cc079236a08ac17d92091eda3dc411f823d239203f48d1404b801a483401b804b241e0bec904800b117611da03cc2fb00f24822025c2fb2412012c8da8079846e08c482d96e92345012e11582fb24123db47b880a901fa53fc8d1823d20b5003601b800b05f6482403c91b5046e08c411a905b2346472423b804b096225448f5800d23f101e601b800b23b60bec90486a7015201e401d91a3047a416c039895321a20d348fc4079806e02a4115800b23b60bec90486a71eda01e4a0d920f0d9a090c02890d12a2e19e2054c2fb241247242a488c880f308ac17d92091eda3dc400e801300f201cc040910f20b647ac11f91c92afa02a414788a1108502a6abe81f703f60c1c34186850572088c13b8346806f002c8ed82fb24121a9c7b68f71006e416c01c80a9045608fc11b823d239246d48d1803b01fa483437c8923117e3e6c33c84d121a2014414c899f048503f6361829b2c7607e400a801306220c1c11382b90d1a09dc1a38220815303f405491eb0282002c8ed803720b600e417d9209124624a445f88311f3613440b290d123f25424080920d221e56f490786cd0113002c8ed82fb24121a9c044819106323ca48d1804f126245120b2c2fb2412002c8ed8923117e516c8fc40a98016476c01b905b05f64824b7399a1240a248c45f81f10a8e02a20a0c03720b60bec904800b23b63dac7b791c902ca05048f596e70e4a66820b2c2fb1e6648220a0d1f92392002c8ed803720b600e417d92090d4e0404528910f22da56f490786cd0dfe0d3449190d1117e050490295632d4e45148da81d912b9050601b905b05f6482400591db0b36657c9fe8693236a25744c8817b228903f600591db05f6482435393fb0dfe47ac17d92090da60cca054c6d112424e949e0857d0bb1029ea2b80d88113018402f91b5267a45b201dc2fb0076482201bc037236a092405240598456029201fc2ef2c8500de17d9209006e08d4a3191c8806f00dc8d1803f2dd2483201fc037234600fc8f58251243d00fe00591db05f6482436986a70dfa248c45f867921a2248497495c32ae6615201bc2fb241208c401f8923006d00fe17d92090462002c8ed804526ce022435381e9117e5b847cd86d303a20214217803f241a542439484e30d6214cc172883f0f0900fe17d920904621b4c00591db0d4e1db490791f92d7e13748689435221d00de00591db0d4e56e201ad4ff241d0036286910e8017002c1409208801700d401f91eb001a468c00588cb12521aa423e86d10df1002e01b800b20b600d425b920508fa00fc26f91ea806f00348d1800b20b647e401f91eb0a1a443c13e8249236900360068037242615bca98968306464b2c09e4037806a11f401f91eb0da2002c82d84b7240a00dc8b694ab119624a44a6923904563d7490640378016416c006805700e200dc8da8245013900de005905b006a0034089803724261a94038847d007e47ac43b822b046a01648e4403f8016416c42484ad006a4822005c00b105a4822005c03f236a0214005807911f100fe042803f014e468a01fc03f0382003201fc03508fa00348e483392346075c3b590d105325a0c90986a513aa45b44ae86ae806f54c4b4192cb0281002e005920f057a47e4080910f020621b2005c5cb03b200d423e800d1eda12a490291f9006e483c366803f234608f4aa389291062040488782bb28b2091c8e481810d42002c8b6895d21a100de01b822b283500de01b8335239100de01a84a9240a076423e800d1eda060401f82bd234608a4354803706624ec4909876d241a5a6c33890d1124624a49b3883103d21a8417b916d022655fa01ac00d00ae53ec90986a5006a03f4054816520b6073c8d180372b124d9c491820b2c264834517920f041a4fec8f5808126f1082e0e791a301fa0034a7d9213006a059482d80372b124d9c491887112860bf42a3856b04a6129490241cf82ca416c00680fd2b2e15ac90284a50415059605485c9001902a600694fb242603f435291b5042a15acacb91a30152275419c916d039e416a054c00d042a15acacb91a3236a03f401a94fb2426059482d8491006e47acac480a910d645b497488c6839f015c231868b022601c40e7802e82cb003402b8165013d08560068057240a0854252848d20b647ac126c075013d085607e800d29f646d490986a500ae27548b682152742416a10ad205041706045d040fd801a472407e91a30383093c02c40fda39203f40e082472369073e02b8875280a03720e0d1c901fa096c05340fd814a416c07e91b5038212444ed41c1806a340207ec0a5014f141c82d4035801a08ac01a91c900b2468c11e823120b609348da40598d92250201ac22b047e08ec11a905b234629a48da400d801a47ac54a91f8801b00348e48035050248248a28f6d095201648d1803f2b2e46d42b49213285666ec8b64059806a12a400691c9050248248a280410476) (ReplayFast.packedGroup 6 0x269236cc0d31412034c36c857714822b74291867a8a0f113c28387932f16662c39187cb27251a4e310818d0fb610d421986430d251b6650494f113ad1b4628488ef0b191afe3c987ef0e465e2a357c621085e10d4091893f2e151a2e310842f086a154c09189a48aef1abc5588b050d7e1a2c34e85d1161618840ce818d15ee269432185768d171a2c32787bb15d11afe0698a090d670c8c4eb46b18c9e18a433546af95621a2c40786270c9e19a42e881188d17034c504467b885e10ccbf2861f142106f621884330c924d5c0de45ef8cbe07c2069c0d30cf6202c33640d381a619ec33645778fb610d4219884110a65c2c4eb41bb831e10d421985ef10d206ea069cb050c9220444d286b101a6275c0c78ab10aee10cc21a8b1107f61a2c579974725aa22bcc3d468b836a19ec558868b07f60f5409a86af02f25f6c35946af87f62f841bf8a7e8aef0fec33d8861116206ec359817902ea10bc21886ae81a7269435887db031e10d4219973315721024069881910c22402069c9bd0c5219ec30e8619153a2a8406997ad12ae611455140d3937a2a8435f8a9d089e4d3406985770c06291c3c9974b07be1faa35fcaa116fe2a72359c3d52d2d1ac63ed867b031e10d4219862107c2210440c8853115e255c430985d275a564c3f69391023e1e4c35886b3029605c4b4b8aa125ba2a8a359c81f03760fec55c46b1823e1ac440f8a831dc22a5a358c42f086205cc0b786afa3a2478425690508d4f18a433346a18c4a199a34ec8110cd91a663c998b88d2717bc45c987a8d1710bc21891e123a212b48f79051020604048639429220919ee4d285d10b662bdc58586798c8a19ce33888f510d21472338c4350862052c2c646058ca257f22f4c08f0702062a2acc3e3278d155e2ab85e10ab10a5614a87908bc718ec0ed45cb8486072a2e4c65d2cca1cb22d6c6810f5a5e022d3c2e92c2e0cb41c595b28aff247c2ae432985d20ca22b1c4770bc625e22a6c4750a934ce43ec453387fe58c228cc61d1355142621984351031141e315979125de047c4b092c32a0514162e1961b040a25842f488eb0f2d13de1ea973b301105960b2837506f237120b2cb8506e22e6a07ec0fd02c9138e6ef8e6b0f3a39ea26fc64f09bb09640e344d98f6a471a23bc4070a521d8442644758c2226aa1e4c3f332550e1e1e8994e86c3160c2bf917c86bf00f46e440b984e602e21aec02f027204fc06398a486b30fbc0d8434d87764c621a3d17d230a15fc8c0433fa242143493440018002257219cc00115d50cd60008a4886670004568432380022ad200dc00100350c66000883285f7000441042e580022002140c001328909f6000878c84f300043b2425980021cea129c00113b9092e0008714848b0004380424380021b6211fc0010d7d08a6000860482bf00040af42278002169a111c0010a3108860008508842b0004282420d800211d2105c001127107e600083c883e300041b0402f800200ba034c06928d50766ba586032699075e2f881c683a31d8444841cf8c625c02020c04109ed07361e7994e83831dec3bb962883230fb43db416b8a2244420b2ca3921810506a7081aa81fb402c51c88c48153482c11891b680bf08b49274043a4ee490c118922a8057092cc0b9221046e48da013c77b0b41008631185d30cc90066309886e8003008416d82d50d321a4c34581d900321a7401380a9223e03f4000804301aa00ac02f89b92eca5b2202fcec500be109c3ea402b800207644f289e7135a00ac4f64043804202a434e868b0d320b54349911f01fa0f9412c81d903ae43ec87c8043045a29aa07ec2dd146502a601082dd1466008416d840f032e0b7400c80270152035466d805e8153103c0cb81d900320f9498a85ff067e3cec0e3822f2aaa3a4a015c0bf040642f2010c02b0042022629491fa80f31084019c8b711d621ba010c02115f500ae0108033102500860198b0300662abc1ea81cd0c5200aca788021000226643d9841b115e4b544b286670b5a193452d402180660734a7886990d261a2c00c80210d3a0b64167809d223e01e412c911080f307640eb877b0b42278451d86f7142d00ae4d180790b6600cc55781cd0c5200ac2e685d12cfa1ecc35981450112025e23d88b3084502260c3993f023e5c643c1402b80f2193c010802b004e1acc0b5800108263f0a03cc9a300662abc0e6868b0032008434e802700f2027404f82d904b6174c00087b10f66206c44a91c680f316cc0198aaf039a18a41ea868b00320084015869d004e01e4749808915ea173497987b120b225f4b8c881b06de28b2044c021005615f40b390370296281a03cc08f0122281c0e6862907aa07640eb8a33158e1c2c131803506de400457a405f9d92371c3ea404b8c325cb2021cee31dca4c5201dd111144e434a01bd55b00aa15da01ac5d1284100361ae83590795002e00591db05f64824006849523f1003600591db05f6482401a905b23f2003441788bf1d0648343bc9216801b0bec0058035006e131c26091f920b60404887807b001a01848da86f10085003617d8037001600d426084c720b600ec8e491db241229448b6859b007200348fc8101221e025c081817b21a21ee4543403b85f600dc0058035098247e48ed905b00720034904803b0096248c49488bf10623e6c741945b09a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc2188f451eae3d2c2b584a9318a2b02273c98d156113960eb8af7161606ec4eb84e5160a146c504997715ba1f7430883cc89cb2c1458581bb13ae15e455884e50a5210bc218852509ce1974487891511a622e42c58983318a088c539458b87fa27dc4d245258cba047c48588e515d210bc21a860f0aa513961fe811f0c7a1f742178435086614942c586110caa2424485884111aa13943918a7b2a623ef22c5c99504d6197456a891509ce22e44fb8a768a4b0ff408f863d0a5a26541358ad509ce29dc1bf83cf13ee150c45788b325aa259423d8ec3030e1ef40a285110a4a0e9c55d89fb0b9e51122bcd64d13ad00b601688b684d710bc21a826a8a8315b434544e78a7218bc27387ad0d0204d4ba0947f0af10c66328842f086233e4207999f015a071c18c805323a2166c8e6451b8ca233e4207932b2c9a13a600081c689cf18d429c87ad026a173c2ba43cd886a10cc0c7863f2a750eae2a08159025654321d4c5970b36071a1d1c431086618ec28d43a1882a090c0e143218c3219a2135c60f0aa623949d541d7934a075c4eb4217886a10cc32c821712120e8c1d0884083af19e40a581bb0c7213a42be81d715620c845748a09029a05145828a9104d65442190c42f086a10cc3ed861307aa54ec10b83211e8a3d5c0b8856b1df909ae1f9964d047e01ec3494217886a10cc0ed83a9075654ea0ebc3e5029605140eb81af0c5e139c4ff41d7828a052c10b83e50266013c4ff81b1081e075a10bc11f028a052c1f28419029a18e4135951313fe27bc317972927b64cc44f580bb079a27ec064802f042e196430986731419085e21a843112122434476847b0b1617a43de89e3071a085a1e6c42f0866184429683cc84d710c421980df0a5209ac32e4693885e10c48e6856b23c11a2e2b791d08cf306ec31c8431086a1634412890d005119ce4fd997713e5185e30986588bab0834a48455187ca103c19944e983762c2c274860f0c861f7421a84332a7513a62a3857d0643034c21784311eae3d2c1908f4489cf103c0eb9514879b139c46a948e864312a42ea426b91b6146a0ddcafd01a72c2c1908af7037613a413583cd01a62b243948a090ce62692274c26b0d6606ea1e6c3210c86192c4e68323140109ae0dd818d0fba0c840698ac915ee269439686430cf22824ab78119028a2c14310826a86431a4c56e87110d3a06ec19085cd0b6610bc219855113360f3446788d50c2e2724ae480bb09ce13a430e87232c722bba30bc42f0866030430f84e68aa306ec19085b3085e10d430b86d111d2154c08f95e313ae1a2c2a846d18e221a740dd83210b6610bc21988d311ae0f3427380bb018257244bb469d81a61a4c29385231575154630d81bb064216cc21784350aa615440918793000a26a2349c6250376147e32696f68a1314441d343218d3a06ee0dd8ab084d710d421886d0812f025cc9f41bda5b62154c2e887325dd06ee0dd8add0a12193c31281bd28022c120dec32115ee034c5648509037a16cc585869313ae09ac4d243218a1206d40de85b30b9a1b6457486b12cfa202c5488b0507ee186419041bd8376034c564851f03791c562c1970c8a3f290456e450981a62b240dec527037a2822135c64f0122149c320826b0a1202ec1d895c68a1310d421884330b7e0f34466894b11da146cc14858c84ab11cc9ac8683002611820ddc5090e2a06eca1180d30a3e28244d28ac90b7e095228fcac30e5a147c8f741bd87f606f2396caf70e5316fc4d247258dda0cba38ac64f0a1206ec0c9450981a6142456446ff87de4b2406381af019a0ce2253c627094d19a621784352c361e749da45098a1206ec06989a5085e10c4048905123a219c48f0450995d2034c56485c5134906f607381bc894f202c33441bb83762c2a1e6c42f0862024425341bb8b6606ec1e685cd1412269432783fd0fba10d42188af70c861be45488413038e05142c688ef11ea22e44fb8a7f2e52275c0c6861f0a111be619886f88cf71f4c00543cd8cf606ec40583cc8cf72c1406985d903760ff42d9861d15d20c86217843514121bfc4d289d7064218a453f97192cfa047c548855311b23b7a1e6c0d314122b24295867b0d62275a135c42f0862043425388d1107106ee325818f07fa1f742d9842f086a10cc38a8725037618a43948841115e238c4cd8553023e06bc1e6842083771c540dd861f0c2e27220ddc7150c96063c1fe87dd0b6610d421988410a1206ec42988af11c625a4b86842f086a275c574826b2d26134c7108551023e29541b7833b14fe1e4c1f4961715211c9638a85b30db21c54325818f07fa1f7421a84330e4a1ca442088af13ee29fa394c4d101a610bc30b861d15de202cb1486c123b91c9638a87250c2e2ba2392c7150c961f745748433086a063c42088e30c5216cc2178ade8e2b16cc2e689a504aa2bda338c04d04990956322867104aa658a388c0d315911c0609288508db31bfc4eb40d381a61b622bbc25d04b6131a069c5770b66174c06986ff95d2269421784350d5f186c091893f30e1034e3578b0b0ba2034c5828a0915ee275c2d2841315221be63e987c700151abe36c85d30d5e2c2c574857707fa17442d987db085e10d421884330c322bdc4d289d70c860c843148a7f2e32047c2a988e310823d2c2548f448d5f174c2d98ae90d5e) (ReplayFast.packedGroup 6 0x1ce61bf81210e711dae22785d3097d15c671a85a50826210a29ec0e70ea50bd620a85a4812f025c73a420dafb25f9204bc097109a15c20ecd8fd0a11025e4268e331cf207641fe809710bd0766719876b109a20b473c886907fa18f43ee885f115e22d441d841500ce0fcc3a386310fc22edc6b7879707a214a44378e670cba14f42f386810b6616eca7b8ddb03b20bd4b39820c8ed7213473c8e330ed621a61fe89151172217ec4e8d6e909b39e416786bf1b4d1c4606d871721a50336066802e8ae31c4461d453d81be03bc07681090993083426444338a7a10ca17ac44f032a382c1fb82e3114e09941e582f50ae210ccad64849a70e481a276c08f07020622137c38b03da0ba4137972a878313b423a426f8782583cc1c826f025600ba423d409226d1d8e1e787628a33618499c8518908b1c8cbe948439bde1f4cc92800a906320c46ed433b867622da004c8470011210618c933290631e74733482f8c26196c99b96268f3703dc3cd9110905b369c35f8e788f73217c4c7479b81ce03a4639477f851e0a5c1e5476b88ea397238bc717018603045f747179aba02fc6144351896a1df2170c52301ce1e6a033ce77176e0b8403383d5105e025e45792d5195e0fecba38cae80cf1b643bf87b900ce0b846b78097106261ec73c4097882a193c0cb8625054e10641228905161a071c3b58145116611ec35886a1105a16cc04b8189030e047ca8381af019e0c641dc858b023627e4a3e83950e2e46e48e1877b05761ab48e08351234d20fe30c980e906702442938106906322c442a972118751dfe3dc82e10efe39723b5c42330f61daa417c7ff084120b61bf8dda9043191c2a1481b8d561e863d08943100120563f193848fff0fec65747b9859e019a37fc6290dfd019e17080671b4e4df445789650ffe139473c406780ce0b843dc86d88e6b1cd449788148f73369c965937d115e22c445a896510aa20ec40d987110421ee407495ef0ce6392a410d5ef1cd1206eaf78c3c8ce70244c0a40678db219cc170401180ce004240cc0671275003e033800e902b019c47d480f80ce51e2400c06711f91fc603388148ce719cc72e8da72c8a35ba3bfc9671add19ce3398e5d01a6369a339cda726fa22bc4b286732bde397a339d37d116a20ec339873b187919ce96480bb2eb1165e1f7859685c32edc3bf8e3305aa0b821c6d4d702cd0b863f886d909d230ec1f08621031a1f6c16d8caf1ade369cb9080bf080a03941338853114e4b541708673101e102c1c68f3e8fff57bc6b847f18db230ec16a8e5d30c2214c96a894b100220643ff82db0fe12066c308859110e1f546d3480f81ca5d7c68e808f11e12006c308853129603040cb864f081e5b8cab782db01b63b24baa801501665d442ac9409216a04846ee97f71afd19ce3398e0d1b521004b9747ff98e65fdc65847f19a565d7c6b840fd81fa402a3f5c6190f3a1fc23eac26713691ee62e985068eff1dfc71982d501ee1ee49658caf1cf2369c0e88d6e8f7332bc07387b9074e219472e8da70f97209cbfb47b981ce397c3d9c52322051e6e98783a68f1b10fc2ab47858e0a087c379478387d6165a3bfc6d9064638ca36cce75176e39dc36c85290efe006448a88b908460e0c1698d1a8eff0f543098da707f2081a3b5c37f1bb91b6636c8e328ecb0ff496246d98db239d239dd7f711be57ba36cc2d50db11cb6999891127b6032412c83a08e5335bc2a58e5c8e2359bc6b742ed85da1f3a36cce771cf2184c23b8da68da3141c2dd46bf8a52158a35cc3792ead1ace30997ce8d3b1afc3f646938c26196c345c96d121107760ee87fe8cf3023c83540ab81ca10140554673aebe60746c24669a9ee00ba32ac64f2805165e31495c7035e013c2c5c41309be02b4a1d45798ec21484af845358c6a3c32264c0bb130903ae26494ef01d61d84638452587d207b41748a788a13175c90344e98c4a5be2273c39b06d113961fe83d1303d07de2908761328500de0fb95d3006d10d6174838b2fad10ce096934c8377040482e406780ce2c2a0a8c5090cb5019e0dd80670c2a10d421996870a69034e1fc815080cf034c0338afc8863103c32884e919f106a61bf83fb035110be0489022834f069c099826b000208fc03d8604879b19440af81ca83af4c0c031406793ae075c03384e486330324067802e842f1ae435b8a7a80cf085c58281d7079a2c2c4d285c715920fcc3ee85b3085e10c4b26932b063202ec5048067239a11bc11f80e721fd019e21a856f089e29ec56e87230c22148403344e5934a170c57442179616075c10b83cd95ee16f44d243a392c20cee475801886430dc427b421783ae26942e18ae90fce034cb94821714121944b3e85511522204c558839506f2472a10bc63d0c261f6c21a8433031e10244208819121225a443082170cb50c663288539025a04cc135968f02be00bc237860484d7194429c862f032a071496f895b02be0efca5442178a12201a0ebc1d713ae2c2c3ee81bb09ca184c57b826b042e0f344bd42178c2618f4328967d130e085c4c5840f19f21544c2980df13360c844c1824b132a14b432a890912960e8a10bc4030c7a1f7421a8431086654ecb7a82171eae3d2c19d859b1e3509ae57b86130c7a1f7421a8433079a139ca9d86130cb2243c469826b06322822135c11f04d6)) (q (ReplayFast.packedGroup 6 0x37fa4f3c3d507a630ba0acc52902b1216e1ee885a93cb0f4c95d81712d2d257e95b8c888bd720bcb13872f0bd6257a156c2ad2359278e308860f174527862e18c3493bb0de46a1415982b236744e4c6bf1cc905664e489dd1b6218441c381591a5d27760ac89c90c2218ec0fb8ecb122a22e44edcd7913af0fe4c4e49d596a65a4c58c49cd81865d624e4c9c91b1a05646a492e31c4927266c981591c7e53946a749bd824637024acc3d112b1205e40b95ee937335e46b08475122a22e45b192b71a8507fe13c898480ab07fc02a8051130925f6b1f897c92db10ac4b649b588163eb24d8c04d08c925de4bb8979013925f6aae986712f926b684f918b02de45624d5c453098126a67328e7f30c231124d2c5c71b31268e07480e718ed266e07d90a893330b6c0ac49958b8638124c8cb4d0b86344a4c5c1752311261e2f894509307349435f8ccc8a7f14fc27a497b8ac62b644bd497daaba60641e6497b99721c5c6d84979809a01242b9497780e201d4afe49758c261854621403f82b600fa3fdc0e701d231ea00bc025002e5e141e6405f8ff6017c11a983a80bf466c11691b08087010c02f82350476488202fc05f246d25b68f891bd046a46b20b6c16d205e41240bf90508a9f3cac901854f23a125860cc935e92bb184c3088baa8acb611c2b2813e92a75ca4c6c494d9c4637143ec8c1a928b0f6c1ec8c1c92870b8c09097f2927f129424c908692770fecb59898e82b3056416788f58a5223d471f49398d7e38fa498c0f7220624be07380e918dd24b625e804d098924a62f997248f5f1bb437084c487831ebc1e0492797fa077463b4159859e056248bc3fd07ee32320acc91702b207741e9892702b218540194927a01a31da48bc2cf02b20f4c30a886f122a22e4b3e8d8b0841241672d8123175905660ac82cf188a1afc5fe46318c620b9240ed8b9103a630247fc3f700b9158e65c856318ed23f63078c3490bf217c65b48fb8c26185460e48f98c2a183c60b48f58ac6364a46fcde711be39c2477c81323f523a631e98ea91c718543088c2c91bf388462248db8332628246cc4c5097e1aec23248d38d061192468d37f0a01233e1f781ae918718fcc6d487590ea56940d54165918605946f948cd96ea170c6d048c382ca230a465c16302b600ba464c395239523160738c7891872e441bf8dba9177384c1bc8bbe914b371471e879d1c551e363c6850091470dc40ed453787fa242448a8537122d1d3e174836c8e831d3c3a081f090e70ff44fb487181d23652436cad70cb90c2e001830a8fff1a545ca83711711172e20a85ca8fa349d48c3817721051a561bc837f1b7914160928504825f04bc30543c188b2661a1aec3cf0e25033606380cc82b305641ae869507811a5e5e085c31ce11a5696597cf0c2239922f1c659122a22e41facbc113ee379a1e0ce3f06bb056456c860d06b202ec2048b06840f183c3088e5682b3056465c8159192e081cb9498e7259621c4b7f8915117206543298b39256e32241ae87e125f61afc63b435d902632dc7ba937d25f631da103cc9725960ff465183c1167227dc64041598ca20fd41ae81590bc66144103932b0176031c0af81c501be2f0434b8e708bc70d740ac83f5178259f41ae8de71ce238541e7837f0c1e170c23bc3f70bc50d76b3e865125960fbc0ca85390c5e5ca49ed970f0ffe0cccb4781af06ba006c1df807b0c1616c426786950d1a1f420acc3f50ca211dc0ac985110ee21cc451886d265602ec063815f038a037c43486978a521a5a451c8770d7e2dd2439c52910d70f54309994e82b359f4328886b02b23792435c3950ca61f9c40991cb170a0de46dd447787ea59f432982f7072a21ac439968b10ee11da44ac74914f521ce17b83951026472c1bf8371172521ae17b87e710261ed48e5921506fe210a1face3f0ca24b2c4398e3d26565a2c063887702be071c0e283f501be21aa439c6530fce0226409808882b35934995968b2cae15c4063887702b1081eb3e92cb10ee362c72c887311460f5444a85c3040e396a451ce1710de0de4ca648959b160f5431d932090e72f0c31d852932a511de17b8651259611dcb26932b2cae15c4063815982b221ca23bce5908ee225435f8d9a88ef0f3c1fe863d112a11dc450c37f0b86076a23bc47716dd22561e7852d329d110e1de9853088521de328841525be071c0ac824290e703d40e248718c1e184464e486d8d7e36ba435ce230af2364a103c52d040d21a635f8da090bf32a43ce8c8090871e745d8482b86ea27c23ffd70f04d51e6e16d80968e2f18fc415898e8d8b019c4068096885b10b4033809705aa20343cd4571803e004c09f443780923c8a08ac025022a567a216c0670c6a025c9989515081e06541f387e132ee20347868f590792267c21680af2a260f2c1a49374854363f48f7409780ce025c2b887170c4e1d1c4058fbf0fea050c1f683b10cda19ac2d985fd0c6e585427e82a100a650fc2b486c508c659e43db84b50d2a1df43b482d3057a0e6c21b8233195e33a45a48cdd087a228a38bc0670caa025a2b8c09700ce580c2b8871701b6202c869457180ce025cb0185710caa1ffc4218caf1ade20b472e484d85d203c610e80f09087397c6588d710186148cbfd482d81860b822b8c067012e580c70f8d4b018615c464982e11c69) (q (ReplayFast.packedGroup 6 0xb5e308879b0b7a14b431c8657121e20ec18582d71a490c2e0478c45018204320acc159002e10b418585198b7a194c40695c509af2124b2644c98f8e23ca185c017085a0b6c16a86110c7a16f432c890b25b624244b2830a82b3056429689eb05b6132406d880d1fca2fca264c6110c7a16f432c890912ca5784b368d430b7a184431e86592cda242c264885530c6047c2a683e71a6e35a41c489b88993239442a85bd0c2214c409181a12d0e135c2a941598a5a27ac16d8017099227ac16d82d50b7a05645f996451885056631e815912362ffa264c6110c7a16f432c890912ca578428c966d09923512194c7ad065127ae00b86c50f361c424dcc7ad2c2d205ec928df28a431844290881692935a2c9f3964c861757bc185483d88122be23d0c7c30f411ca64b286b39b2657bc71f44c98c221324562890b10aa5a4c50a990715ca35da264c7291ced0fd62028af886771d8463b4017802e0fd2199c8af313907fe294838681c31e0440c8948802f26e419d83f301c228040ff89eb0d66194400b8415133237fc6b08e65257a18f445b88eb0f2e0ccc72b433b81c228040ff89eb1332398c6ff8d6106764af20ffc6b3140226e407080171492557407780ed01be26640ff8d611cca14a46e8838706fe081c264883c9493266450080e11cc635847328a478a52184c1c346b3933228040708a2f002e194c51c8a01300a26644dc819501c21acc31a83f32eda09cc5208ca31ac206a46e846b399461acc7314a2f9ac20f446518dff0c7e28461fd86b8940f023c4364a019472038471149b981c230b40708999137220bc500967d0c2a27ac49a8d6094032664b378c62937328e44cc80e11a9259bc60a482f87a6185431f83fb140219640ed8a070519146e485885507550fd60708ba8875730b4ac98dd0854b2d6cb368b2081c314b450880e10c220eac1fa83d10c760e1c1528b9487eb26640708b628757038451c8b9a854b0fdc9b740e18a5a038430883ab14220fd41e882a51c290fd64cc8d790757284430880e1070e26644dc40e18a5a03841fa80170756146c71f80e107ea005c1d5851b0c2226646a7863d0cb6243c41d8579ab560b4c67a43ab93320eac41782d51c82030c2bc482f8c7a20bc16a8e3c87570b546a740e19332005c30882d501c107fe1f9955d01de03b40b08651082a065c1d582e905ca07fc13c874f0b9651bc02887cd042a0cb2508d67d07e9038671f80e1320d0fd61fa8a11167128b65b19693164d285e1e88afe94230fd451c89990a5a18fc308865b122a22e45b18a29173527961678b6292bf14b4417468b827a42d2212c3fd31390fd6308842513ca06544cc80171216243c48a92db107622e41fa8a39142218d41f9932b2eda02bc65c8653300a1a2c4af8c968d1714b4520868b2b560b4c5178c4c8d1728b463043f58ca628e4c02890925aa18fc9c889e5032a266400b8a170c6a0fcc995976d015e1a2c1fa8e15148310449e343f5922a22e41fa8e3e942f242c96d89990d16285a51dc90b25b6285a4f2c61113ca1096296842493cb266400b890b10aa279416a95252fca2f4a4f2c0171476242c42a89151172242496a92b913ca0b4c211838317c928ee51c890b10aa2664c834a3985aa005a519c3fd197128be211837f190128b64398c5c8e87627469b42e58fc206541f9841105d20f2c139946f0c6a087410d82e5042a07fc13c87430b4d0fd61fd83f494030f4c5168a012d2e214c0bc8a80945b4aec1e98a0102fe5a5a513c39b239628862ae83812819287e62a81e118cd285e73f96271af12856ac996931a6d2726ac996931a7526a646d802e93075bc4b498d7a85175a4c062828a81d703ac597485b84ce216cb49497d880e1f74c5645eb818603045f94017802e17ac6ce496d8c2a30b246ac797267223022f5c9c9002f14b400b45798c2217aa2b1c0e92ccd15465b185c31ad1005e46a8999002e34bcaea8dae861736bcb138d2e82b32fa428c8d308167030c5e3401782b226a400b91ef0ac61944c18855101be15e434b40178b6626a44cc88d5142a19440ac98313106103c00b83e5032a266419997ab2cfa5d54bb5999f016617dc09f83cb06160c3ca4699850ef60b744be896d1305285632e890b25b624244b292d529de57bc4ffccbb2c4e31aa4d4c56311aa056467c80df0c7627fc2bc890b10aa26a22b1c5630c221c5a508ccb72c4e319a506cc990b8e2ce238fc71f099d26964d28b7492f7304cb498d4691ab14b40ac861111aa146c4bd48d5942226640ac861101b6285c31e865b1216215446a8a0d13aa2854aff87232c8218b450f965d17f9287e5f481a11a512836308863d141a196a50bccc921a5285606080c317d128464068158941f2ff4b378d2e941b0cf44844a0996f253bc59e471f8e3e0f2a0a9d8f502a62e82503c171142909be1f7826e8af3101c2bc478588e21e120fbc61103ed16b61f685ac9403185452e49ff8c223b2a4f8c37f141d250e31c89f0863b0f644a1430b863a0c2a4fec5b5159d15fe20c857e8ab3102c2ac44df8826137a37cc57d0df1239e2dc88e6928b0f3c4a2491787f6245a3cdc9990f3519c6256867093f701bc91649f388222a4a40cc6ab1031270e1e989c293e3183c54f49ef87f62f824f6c63d13f91ff63228fb2848b065412243f187e21d243fe49eb86f2) (ReplayFast.packedGroup 6 0xc8c4b58b2f29ca2cc24b5c3230d2a192c07594e516e903ae5a9852301d523be807866c90b762d45b5469591de25ac42d8b6716f22cac34a8bc292d70c8c59e48ef91de036c08781b501ee5fa2477c1b52b921fec05d8b790a461924803485bac722d9c5bc8b2b0e46195e1ee865686fb2ca45c38b7716ca216c5c941e583ca0b3c477437786fa0ddc9b1437d968a0df45bd491f87c2282a106c377172107965dd820d03c9195631092c4841b2ea41068b9a84e70ed4139976c89af6204cca420d96c608344b38bbe841b2d8c405862707a22f0410684d70ca920b63d282268cab0ff41e887e105a62ce45938b4d032e5c5448f837707da2e4499f8a410e46099414544d787fa5f84593420d85ea2ce44168bc083cb2eec5d48b7503ca2d64a728b9e83cb079426b873b16cd07960f2820d29ca2f020f2c1e516c6099c32a896a83cb07945b38b2f0f975d7c3e5886483cb099c0f28893167907961e881e50186099c4b596290e46594c44092d52ebe28224b5c893178507964058bc303ca2cea106c10f041a2c5a4acc0c5300e5a4a26bc61d09ad1d6e1fc837105c61d6c4ac494d92e2587a48dc2e90659241608790d291e70dc458e48ef97522f0439d8b7491d34a1c951849b213122561cd8a41073121265e08bb7104b1be45c84801b2623304602457f963e2e5c0938b7c8a4315fc5cd410f8186030458b4011821e004226bc3f915e113260a6814b19090eaeca5899f02cd081e2de863d08061f1c26485e12de9077e02e8e650a42081c0ef83ab09ae017400b8e5d10025ca46e887fd90e61c6645b88eb0a525bea26bc1df0756148400b805d1cba16f43068653040e135c711871903b264f4517471999461fa46e844d787e6203426b87f8899357840a684c88a43017473281df07560fcc02e85210ffa1c642de847513ea242c48a87bd0f8e239445c8dff03b2395cb8f8d0b13e607b46ce89d71ac11ff6290805d002e397423a8915117221cc6e8452180ba005c72e85210ff9200602e85219c46203429a85208757017473283ab00ba005c72e85bd131a398a1d5c05d0756399228dc96b104a4bfa1d5c05d1c461afc194c2d51b39077e02e896d00ba30b400b805d0a3620043f083d3105e39742de84751216245442a888311724aecac99813023e0ca46528dd3120a38041f68681327a1eb4174972b0e4635940ef832c8653242c42a92bb023e0f4c48a88b9302661c4525836f075637fc1948e569003397473289e70b7a28f228dc05d12da017438c851b1092388c00b86530b7a2002424c51b1c4630b423a890b1212259473295e107c6398c56d8dfe8a37146c23a4801901a14223fec83d19451c6600b805d1cb91a561f0872f0caf099c14545e382ca0e548af45ad86ca0bbc0b3452187e618d40ca87e1081e52fc38c81eb07925db499583972a2602bca4144758c722b4a1cec3f913ed0bb61c4953885af0e74b7541d985d204d4ba09899071616b20d0c65303b1056691e823724cd017600b81590832068429680972df6245445c805d05ad09be34a842280bb09bc0ac80170832025c29696fb122a22e4b8f890b25b618443fe805d032a068423a84110bc60ba41f5865708460dbcc5f8d250a4227ccbf8802501da094e139825305d9195e1f5819513fe1f8431a976d0a3309cc520447584de056400b8419012e14b4b7d8915117206846bc89d71b6109be0ac8017034209bc20c80970a5a5bec48a88b905af1464211426f859e01741f78159002e106404b852d2df6245445c971f1216239430887fd0342178c16b972908ea4df4692826f03da1f84739447599a207b46d242d787de11d40f682d68bc705640d085e306fe379a2f1c159002e106404b852d0b936534b7d45798b7a076a0f6c2e9071607b41929655289d11d6b8f8c5880bb06840ac84190c22005c29680972df6242c48a885511725f94b8f8be708ea01742bc82cf180111d65fb89d705a6300202ec419012e14b4b7d890b10aa5f9448a88b92e3e2f9c30885bd0c720b2c600847500b915e631c85bd0af20f4c62245798cb2245445c83f9083e14661bc8e1488eb196448a88b907f25c7c62286591216215417483e907a64aec0ed811f06de0c940f68d2480bb18441fc805d0c7216f42f1405d9bba017461e41a1802e056428c84750832025c2de852d0ca65ca40d0447582b211d448a88b92e3e242c42a97e5002e106404b86110a5a23a43e387bd070e14642bc8beb17b227cc0fb8be88af3056423a890b10aa5f9448a88b92e3e0b645f242e785ce200228cc15908ea245445c88730c2214b41c385191a6e1d2423a8915117221cc48588552fca14b400b8419012e302c32b8a7a8a33056429684190b9105660ac85191c7d142648985088a430ba41c597f104b25c2228cc01702b2025c28c967b0a4211d4487883b0a5a15e46a745c98ca623ba290c5bd0a42364a28cc1590a32172444a80170a5a025c32bc5bd002e194cb26938723dd17260ac8653102614b48fd4519802e056404b86112cf616f432986591216215429691fb10262534c9e81a18bae47ba0acc1590342005c21682db0a3218442de86390a5a28ec32b430b8f7a27ca16bd7291959068600b82d7199214b442481a1187a16f42e482dd17cd068618596931306068477d8d6c9093311430889c9061721544858ac51cf1)))) (q (q (ReplayFast.packedGroup 6 0x4238bc52d0e2d07de01981eb0f2a276c65181f71971276e0198c9693ab2d944178bf4938f0c345e149578c26183c1868e728f2b255c3ca81eb0f360c34a7792d5115e276a4abc79503d6250e1868e3e8f2b07ac0198795195d24be309861517a91e563ca8c971332633c45b88eb003232da46ac6150c1e2f3a3cac7470d02325c3ca88cd8c1e32a23cad8e7133214dc45b88eb2dfe32e2395c6130c1e32aa30bcd51173a38b446a8c1c8a6f0fe4c4e8c6680cb0f5430985b52821003e1fd83d50c7e184c30b965f051a0e144fa9605121614dc032872b25b6003c3ca89c68023019400881a290db163cc2b46a38c2a183c5fc41eb83d6360a070c72701c107ae01981eb10da2dd435182db141d1a8e63b86a305b634ba351d9771b5e184c31f83df0d4636241748389119a24244ab879732e25e6c6d048cd8816572c6d846a38c2627a4cc088610b6626944ea88cc8a13184c3078da284d309a476e41eb806607ac284879b14a214a407b9103125e1a8c63b450983d61e6c5288653133264f42eb850912861dcc900851101ee44124a1c65303d61e6c5288999327a175c07b9105128624ba492c3ed02851e9e258905c83d707ac3298088878318ac22785393172598c1e087a70bdf08842f746a39b5e19fe309867e83d707ac4f588cd05be08ac1f681430ee61dec32989eb0e8e1f9c268852923de47c48f991f50bba1a8c38786cd08fa249439841eb83d6077c5988b53142e2dba05ec0bd23c129462de8b74949b639cbe798d88db32ff4b3a8d2e83d72db402e8d8c806707ac0198d830db221b60ef8b748db32dd43299977149a1b6443682db0b7a18e45fe96711a5d21b6125886d0fa6002c6d887c71b1129361f184311332283a019c1eb0066364a4cec5cf0d3907ae0f5899c94934f9c2b8984c948b242c4fe4a3b9a7a23046f64845ade25ad405d8844879b037c1e64a398f8e3042437c3df17e507ae437803303d5271629480e915ae253a49cc6f91c251fbe13389c483d728e449c87ef164e103c40681ea947324e43f78a2fb2ee077a3f7c6bf0fdd2856309860f2e5238b23f7c7ef1c7d158e29485628fdf1fbc5e08b27142a1cec5d44a15a5964b8c5b14a07886228e23f7c6bf0fdd21b6207838931e659ca3f7c1df0fde266496580670b7a14a40748a0705b22f9a3f7c1df07c61fbc2188c448fdf077c32980670b7a1fbc2eb85290b7a47ba3f7d729188e2fdc29480e90c2600641ef886d2cce242c04880bb25b6309483987ee886318cca8a84310361181e3039778941757845c5486f806621ba4e2c7c7132521be52286bf10de2d9c16d8b9e90df1854437890f10761afc0748529148a35e416d89c505b233da368c5b30da11cd63558734940336c46d386f91b1125b6b498b5e90d7055c17540338066360c019886b14021e6c294894396ea077cb7d931112161e4c3d688551b4261c44a1896d17f9280669783d116ea077c6d88529329e183c3a386811b4121ae0198daf0a5221ac6d840338066267635f8de680672674500803294132594af78bc094032664329993d13ff175cc7e852923dd26761fc8419133a00cc4f589ff13ae22dc475886f0c1e1afc73849ff8d7e35e24f5c3ed0f5a61f24cec017012e18e40ef8b6317520f443088ecc91fb185447e498390262672019c98300661e6c4cc83f913d614a49c449ebae5263f45df852901d221b404782d91a4500ce4f5861300664df24f5c3f92e5235dc73783d10a5218ec307936e93cf14b45d449d5a5b61a72103cbbf040e384a4c1c9830d7e31124e4c019188d26e632985bb0bb6481a4c1c3d30c2a01e61fc807892e3311cb3a8d7a92db047cbc3496b8c2a297a2bcc63907ee0f5430983790af114be2e3852e901f1d5c3ae880e92b308dc889493f829e0d0cb4648f18e465f0a445c11f03591d36441874c910f0ecca8f4883910624fc47448838926127c250908a90b709741cd47f3a27e44b40bb902e8fab4264c81848d211d1d3684490968e5f015c23046e980fe059a143cc65050e31fa181c3031ce91a5608993c28caf004c09c41d585c60752320c1f930f9161e1d98d588a6751c440f44079b5a38441018d20871f39f43e987f300150df600f8013322909ee1fb83d1083622c40c6827a860716fc726427b82420b8c13d428783c2314a13dc89910aa068c0cf8303060a1794141827b050d0abe3a6863083ab0dfc98289f680ab0fcc31a962d00a9074e0e981d5114d0a2e07480e716610a26589814f163909963e38b9083cb1904b2740eb83ca0b6c07541198b0e2eda075c1e517760b545d4869512d62d8c075810f102204641328b27031a5a4c42988591116221c5ba87dd080e099c3ea8b3b17260df420796e3071e037c2998b4e84cb189ca7296f91661046608c8b2716ea5a4c429888b07ba187c2038267051625643978b3b2dc6037c16e88f1055e08bc5a74119ac721c8c132865702322cc2132cb13023359f408c40eb836a192c075864b0dd20994b1c87230512275442992d510b50a26204864b021e0b7414442658c9606d407584090c960994374cb75271e218442a88832d261f545944265821e20443f0963905ba1c8c14489d516322d0442c83dd2bb2221c14586e904ca15645b4428984ce03949c7886110ca2154441883b111e5a4c1448105055e08bc58a496b8d2a) (q (ReplayFast.packedGroup 6 0x20bc17b807d028e3114b94954b04fe183c738427f905e31141f599812cbe037ca7b82790c7e196448a88b907f60a340a2827f05d258841b7831b03b661f41e88d76828f038421282f700fa051c1f597292a960b9c187c60f07f639bc6b4987d07a20c3c18d82ff1c0a1044ae5833285cf0bdc03e842501c2051caa583fb0c7e660432c89f52cbe0a3448a87bd01be051445c94f704f218c413fca291a85051e417814711fa27ac6214147905e18fc32c891511720fecc4e8bf281c303842ce8e3e81c3109431f82e70c26196448592db12124b54cc0818f0b3a134417b807d081220f4b0296f5103e0e9c3de86d5028a051c06f827f2e52552ca7b82790c6234f45428ded07be26cc070838484ff4b6c42a82f7183609fc6a742e78b3a38fc212859d05ce5ca44e38ad885cf1674173861518350b9e2129981107a185a13fc2e72de209fcb5a4617884a167417b807d0c2e06541f597292a962b6430799271bda389c3f0987d055e0b9420882e90f4a0c6c39886ca8c63104410d874e8c2f109431f859d0c2e27ac6a896711839185e21284090c7e167417b807d0c2e23e43a38659051a5814b7a890b028a1d543de885504ea1dfc4268630884b006c65c84250b3a006c4c68c96884b006c65c801b0f565ca4466863d0036167432c89151172325c2128c668f571eac00d8cb88f57167400d87ab13d632da3d5c63d11aa1964485885511822f4cc388ca8875f627c0c542e78daa4b6c977878125b61f6c1f096b525de0ebc45386ab0e1e0b9a3d3c1df002e255c3ca477f947630323a8c1df054e005ccb4865903be242448592d512ca21543a8875904ca255c553970d12f51d6600b879512da2c8a3a8cb3316265a4c59747318f9a4e0236bc4b7130d0abe3418685055d1b1ec5c831b318119a69dd98a2888f16f439842eb8576086c33442a78c2a184459042a5aab615ac19542a19462242a120d931100233045298a3480db5684036420f89164a620ddc5f32c1506860e181c727ea585209bd61500a6261a087c09d30de60b2036c057065901865058b9e8037090431c857d032e0bdc03e810f137206847ba97290036077c39892fb13ce036c48282a4803715f400d833110d60b4c22791dd059e1344b94854708fa1054153813701de0aec16182430d8e46dc90880310dae111c45e92e9041e01b403087a723d904de8fd92df222217f49c998a70375006e16797290afa10543e9800b04ca0b54169839923960a84076801b22de0bac0b88243026e451a00dca6d0036531c356d14702f64172150d2df038617f4536975101aa4e4a132c2651781043e12086390afa0bdc03e86ad03be0b3c4f382a12e52036c152810f21891cc64128bc08e5728b45d4471780e60272356c2f700fa194c35682d50da327ac40946c7889e59dcc53990d2a091ab6120857d0ca627fa2f0d18b24de05c48ac42a18ca6175c150459d85ee0b5403e424185ee01f416a82408ab31544b37853793c22c9a23ad12b253614349524241812e194c17b807d0ca2105496f8877038e022400b82f700fa194c1f6874713d661f43d587a5045209d410a824108ea054c2299662889b1ab4387844d0e6111d600b83ed30fa0bdc03e87ab0f4a08a413a82150ca627ac3a3852923de09062ce859b0bba114c3828501296e1bca0fbc279035507b62da8ba280fb01f40f681f703d600cc29b857d0bc22ce42ac890904821b1c23a83f48d8f257438b8ba88bc30e2420598428af3184c30a8b288ab34b54bde4537806607dc03e8b3917225f545e043f587ea18e42be8659177e1b4459343f58c262efa120c9fd0c7215f4c7e86590c262eca103d005208107ce1f189b480fb07dc0f681eb006616f41f1857d142e10140a583f50bc207cc3de820708160ba41c487b910061b1c21c807d02ce06641204475ae4611d2120c32500061dfc120988e840f285c1fa861303be65dc1038e7e88eb0e2417483e3032a5d0409a93e5113e0324a9c80030482156436382770d1a525a0f6c1ed03d600cc59c830d178107b60fb81eb00661eb447d83f903da0fd4b7e861325aa22bc4eb971f0eb211d4b9482d913a911d616c897083db1eb447d83f90b7a18e40f69729125e11d448a88b92e3e14dc3a882d918ad07b63d688fb07f216f40ef86390e5611d4485891510aa239445c971f0a6e4b2c0f68751195507b61f4987117aa2f142bc81ed179114de3d6853711f7325c1fa8a1511f51eb60ef83ed30fa1eb44f492cb135e23f41fa49af8b7a23544d78cb893d3077c1f6987d0f5a27a41fc8a1d07ea5bf430792d5115e275c6b44a1d83be0fb4c3e87ad13d214dc45b88eb13fa32a24f4cc9707ea271e3078e2a92e31014b7e92d5121222bc1fa89fd0c26649c4eb8d6a92af2e34bea8bac9183318464888c117951ee608f84050c7215f41fa814b0bc2288c0f9836f0f7a5614cb0938083ef07dc16d81eb006607dc3dc806732ee1e540ef89e9143a2d7a3dcca5103ee07ac4ab801732ee266431f938f10c24b5442a89090f72184c4e3852f061a394c4b881353181255e0f5801732ee255cc6a8ad90d2d296e31d967094ab005c2d998e7078228324d7c33b135d29460f58033142f1afc65c49e980ba2cd23cac1df174907de0fb81eb0f2a276e30887168f2b07dc0f58795061a3992008c3e10c7e5a6414686592672) (ReplayFast.packedGroup 6 0xfe430781a887bf220c71042e585ca005c5958bad0f5a0f7a172c6150c2230c20d4c3cf1141031606281a918ed0a3659e8c8303be0d142828a6310aa32b4658890b103a14bc64d41a98d7e06a20ecd2db133906a665c80c5818a06a414684091b5e184c0ec428d835236c20f6c6131b5d07ae96581de8353263c96a8909018a0c3400c8e7e818b06a40f581ed018a1e6c28489271b2503161468f1501890a365fe81dd1b2507b60f581a903da0a341728509901a65dc00b871085cb025c00b8223061a1014cab9668851b07b40f5828d018b65dc062428d83d607b431f898f10ce25bc14686b283db07ac0d4863f1e2a64f44c7886712de1acc96c81dd079e302a0f5c1a903da0b9420481eb085a005c11189a52cd107ae0f58a2f16e907ae0f58b750fd2364a172c1ed1b610a86022844c83db101499580bb160d06a60d481ed0542142456c42a183521afc0f6c1ed03d636cc6d2850516f107b6202898f25aa24240f680191ce507b630781d8835307b40d482a132ee1afc3518550854365dc15086070c7e1a5cc6a865903d60b946ca42a18c0e1e6c4cc991d31aa0a82303c6150c1e30e20d4c1ed0e8e65dc53d87930c0e1a4435f81eb0aa2183c5b88d8f035234a22a8c55103b11a460f69977001e154434b86910c1e2302348cbb51b4a38bc3908dd88c0f15443cd89992f0e047c2aa8869323a59a20f6c607118623144ed81ed0d2123160ef81eb16de153458c42a183d62ff41508da08c0f005c0ef842d16ea07b60ef860713b607b4c6a48c383be2eb44ed8b7891831fecb4c45b5801e3712150c5b50541170e485844f0b85155630789fd0a6216d42aa43859836298c3cd8384913f005c04b863911c6306c1ef8e229107215452243cd822e04fa084c0bb019e03241e6810883b7183c1e7879703b6242c1d28899306521ae5ac9671163d172629485c8909b06a45e94845acde35da41ec9a3225120be07488c4904b268c888481f8442140a400c319036110060ef840131851ee6c788d488f5b18e431e8bb88f5702442e389c4854b0a9461d47a784ce601a3d2ca612cca253a0d9d4132b9a06ca3cad95d30911dfeb2e8e211ad91d4689390f30b124492398c07102cd1cae1688be48e430f3c1bf893a8e2b577c4574713a82657340d646d98fba1f6c73f44018446171c70d42278f46089a101c20308011b562bf86cb13791a4e3498e3e8da34d649ca807b03851b2e0908125182d1b1e5318bfc8aeb306c622837f0ae914663f48ca8818b077c5d48bc1164e2d8c516851901891ae61e7961c8803100449f469d901623ba349c57d102d00dec8580368d23005c3ca468187ca281a33fd8c92f51185e2d9888282a7054cc12455187f61542303c9e301d510c61f28430833307ac6c0405d89a2017208ac1990229170e42a92db0b850e8e1d1869c8b87211448f42a187b2183c093863f05421962062c63f0c2203144c0459d8c7e1a4a2bac63d0ae9075e0eb87128af3240464b457587fa076a2a8c409080a36521efc52d07bd152610a8a288a33214c96a89650e2a207a28acbcb1c423242212d97700cd0f7e2a4865a878b1bb4a5343c19b264b8c6a74385acde353a172c3cf1216245442a88b9201a1b62157d66f1ad90a9eaf092cd06b90a9651c8c4483430f143904137838e04dc0d0428db2464b6213fc6090c0d08e618c81b2842b5f7c45740b3816641c463141d98a52039c46140fb81f6266c84140fb81f6258c91540fb847203ec91b4151a4b2162493640e18336146203ec5690549006e662967517c90046b51877c801f003c17b82cf00f9003e007801701c2077c008997500362ea45df854b02335ca4593401b81c2244c3bc86808023003c00b801b32d203840ef801112ba196448588552e52077c3954011823203840ec80108233003c00d80e12e521d42070c00f03be2f0400781df05ee01f400d801731fa04642ce8b9b0022278c1fe8b3901c20b940a3d6052dea5a64b5c828c81c3005c3d386112dea01961328bb68023003c00b801b32d2077c153865912162154395400f801e16cc070801113d65ca403285bb177e141c59340658022003c2d983c132ae003c2d9801101c21674b948b9b324627ac5df861300362ce4315853900ca4b6c48f87ed164e1e4c09a857480cb18fc4b4886112160544b1e4011801e038400d855100220e142ce8a4c8023054cc7e801b31ce16cc17b807d07da65dcc3e82af31b21a5c3d2822907f60f4413a821508da27b4ad8400f81c20bdc007854713d601942ce97290af22e6c5df89a1164e0fec008406581c2051a007c0e1003609fc0078b390b3a2e6c5d88bb700ca2efa08cc385167265a40c78bc10fba1024b0296f5051a5a6428a81192a75003e2be80e104fe006c59c8bc10b3a2e6c5d88bbf001e2d8a1c2c6130c1e2eca187c60f17610b9e204966884ff65dc0708b9b0d22051e00d8b3881c3006c13f954b2e520fac0a380e10b7a0bdc03e82e70aa218fc1fd83d10d72265434b843513220e0c53287530a22653c7f5830e84ff051c070859d3246194c00d85c70b8616f417b807d05ce18fc41783fb0d7230ec61a8c2304fe1b44363838323950b9e52a8cae828f03842ce89530b3a03842de85c30b8e306c7158e331c3627ac40e8e3c81c31094070867f028d09fe6088c45086a2f920a3c42501c2))) (q (ReplayFast.packedGroup 6 0x4f42be80290ca6175c61a81ff024a44fa0ffc029164d076e0148c1a80bb00a43038275079e07fc02e87ff0542076c42a88b106ba09bc5ca42a1805211dc609405d879e00a4303863900ba0fdc45141ff84ea0f3c20c80290c0e07fc3cd80972cfa0a840ed88551216196431f8387967a31ac1bf8934854350445eb41cd94c6073213ac15f03fe1e6ccbb82398052307c52d8d5283ff00a430386390cb2242c42a802911bd076e3cd80290c0e1dfa0e6c3df1769057e014991f011218f432c89151172057c1fe981082bf00cc01482d5113d04260ef80290f361d62044c02903be0b9202ec02918260f7c70440558c7a4c82014c029001e00cc16780550212017469b8a471bc901760af8029039a003c0ef80890b7a171c02e842c8113015408483fd00660b3c014800f0111057e084805500660b3c014800f1bae34dc30781fe821300cc16a80290b690226294865d122a22e43a1405d8446372a02ac029001e379a014c2750ca610640448033039a077c13a81db0c7a21cc45788b712ca23acb0f87bd02122a9411c842d00aa0f040af94450b6600a202ac1cd03be042411c842d044609d40ed863d06fe0f3c2a18755001e00cc167805507e661f43a387e7070e017450682a0847307340ef803304ea076c31e837f079e150c3aa8109001e0b3c02a83f330fa1d1c3f3805d0b7a0a82084c27503b618f40e68873115e2594b0f87bd116a20ec0ef87470066003c11c8415074a10cc2d989330a52042446889848867073413a81db086300b443943a5839a09d40ed8873116e23acc7e8028847307340ed863d04ea21cc45b88eb0f2e0e1c65441db839a003c01981df059e01541f9987d0e8e1f9c02e843103b61ea411187a332aa10ca0edc1cd03be0fccc3e8793070e09d434b81db005207340ef843107e661f43c9803304ea0f3c1bf86331216245444c88b9083e09bc1d2955d306603bc08f823883b70dfc656863b024a076a218c3f3039a077cc3e8793001e00cc16780550e8e1f9c02e842d0b7a10c43d487a3086708a415044318a1239c21e0c0ed29ed09be007826e873b0fcc320438784ea0fec0e6863f06fe0f3c07398d684eb07b413a430f811e418211cc03f04710abec6097f5317109d613a81cd0fce194c409800f00660b4c51342759c7a09d401981cd03be0b3c007805d07e61d1cc3e80550f521e8c1148401054359342b685470a8246648ff82a1240109d613a800f02ca0e5429491bc84eb38f42948e2b006607340ef874707e661f4157842d061e09d4487883b12162394c6c8793082204942ab843f02121402187d8d9005109d613a890925aa15e2157c7930a1238aa13ac1ed1c7d07360078b85178200cc13a81cd055e184c16785290c7a196c1c389150ec62d5a0e6c529055e184c0e68bc10c7a196c187806717361a041ce430f9212259413a8bc12bc22e4213acbc103d609d415786130a520e1c5b142758a520abc1ed861303d62f0431e80330cb6242c96d87ed061e2e6c4218275073b167459c430f978218f45b1895f17510abe0e68bbe84eb0f9439641cd978218f401982af073a0b3c0e681f9115e22dc96a896511d6587c3de8265085a09d45528223120214a432e85b3141a5114499824329ee057a13ac1f9116e23ac294863d061e196a0e6c033059e0abc5e081f90a5207320fcc3fd313a2d8a0e6c3f3073a61f40e680330f521e8c114827503f21d1c1578bc10c7a22bc45b92d512ca23acb0f865d0f7a16cc1e085bb1202293c50643c1af3a1e142198318839b00cc16782af1782003c0e68b551702183c1c341cd97820abc18781cc873b2f04157803317521844296838713c90abe5cd81ed85aa00ca0f5c2cf0065031637c8c8880f30b34019c1eb00f200cc3cd8a0e806703140198079055e1b1c0f5c529055e077c062803305ee07ac1ce83e527b618cc99883190d0201e4500967301be10b42de80bb2ccd07ae03c82af018a00cc21888f510e622c442a834517fa10c40f588f5018a00cc1578873116e23ac31e852900f207b432d41eb886218f40f582af03be01e406280330f36025c1e08873116e23ac3cb8da10446269401442c7901e0b1a0f5c1eb0a5e0abc06280330ffa0f02297c2af00f203140198d9506fe17220f5c1eb055d10c603c8db0855f2dd403cc6bf00f1076637c87d3001628e41ef8e0483532ca47108bb280f303140198bc103521f9c28283db00f215543cd806703b20abc1a288550033242c00c42af8c261f9c0ef89c91216243c07492db107619cc3f68699184907661578c3880f303140d486131782077c03c8431266610b405d85bd0f4901e6062803303520f6c3098bc10ac614bc21680790c26077c00c87ab1216076470e4563818a00cc0d483db1782141430980791c5d15565318c4483532f040ef80c5006606a42aa9977188e298c3cd85508aab077c218842d0b7a4ccc05d85628aa359bc6bd439d881e18cc1f293332a2a244452441a9835214bc73f8bc103be031404b80330446655c294865d121e245441d88b9073a21c43398e1c8a5f2f0406280331c7e1c641ce41a99782031401982f7035204f42978529227914be0928121187106a65e080c5006606a45e081df018a00cc1f9874730fa1a5c3c98e71024a183c0ef863b0f2e1e9448580bb11ca1e32284c1250aa906a631d8e411ce6) (q (ReplayFast.packedGroup 6 0x51a396c4b9009a118a395c70f0f021aac3d0400f801e30ca181c00f0605101e007840681d7003c075438f801e0e3a271c00f09c50d7e007835e8e43003c39b4719801e32d2388c00f30011b1e00796d08d7f003cbd146b9801e5dba356c00f2ec51a8e0078b608d33003c6964697801e31d2348c00f16e51a060078e608ceb003c6c3465d801e303a32dc00f1b7119660078dfc8ca7003c6fa4641801e37c231fc00f1c2118f60078bae8c77003c7014639801e38a230bc00f1b3d18560078e6c8c27003c5e84611801e3282307c00f190d181e0078c7e8bd3003c64a45c9801e2e622e3c00f1c71170e0078e188b7b003c69a45bb801e2e0a2dac00f1ba916760078dc28af3003c6f04575801e378a2b1c00f171d15760078bbc8ab3003c5924557801e2eea2aac00f1a8115460078c648a9b003c6af4541801e353229ec00f169514de0078d188a5f003c66f452d801e332a294c00f198514560078c528a13003c6794505801e3062269c00f188113460078c2088ef003c615444d801e3022223c00f17c510ce0078bfa8863003c6c8440d801e36b21efc00f1aa90f061ee87d6874b0e941e083df0462460c2c0925c88030e6c2ae843d226d0506009801f02820d621fac07f00e213021efd23b0b0245da1e0d271046248fa1d2d22522e6488a12cc0ed04b10e8e35691ca870f29bc65c43858ba656821a2d05d02de451a173c5d10c9a1a82172c64f28765a3c19a42d188be5694026901885431f8c3f281f0851b0a345ec80c317bd0a3605f80c1197d0a1e0078c3e84eb18a4b8c426f801e33acaf792cd0d71008e33a8023001508e605880d883ff003c27187b5242907e63a6861703f223a424b928c83f3128c94241ed801e3534c368dc283d7003c14341df8c9214f20eec00f3055076e0078e4c83af0f3c0eb41d9801e383a0e6c00f1a3d06a60078d7282bf003c6594147821200f6007803c8213003c6ef4089a9fa071c1d8976a80f3003c6d54061801e359a02ec64525b101560078e6a8067202c7df403184ce264a014c00f1c6d006e0078e3a8033003c73d40179cfa003e00780192cde07ac00b8d368033005c0148c0a802f00c400d85b3002e185402a805d00c21e6c03380330c560062030c6150b6600a42be85bd31fa16ec5df862b0b860fd202ac01700aa1a5a00bc5b3005214dc030879b002e2fcc1eb8975164e310c2e383a31845006629c8845123e006202ec1df0a9a2ea202ad95700ba02243cd8067103a1542018c1ed006100ce0148558802f077c00b8b22806300a400d805500f2057c1e7863d0fce00cc0b28395128e150c4588855088e1e6c04b81090e8e470c2ac8223006221dc0d481468063151c268803108b611348dc415f82be006a03cc07900aa18f400d815f07fa290a0d4c1dd1419057ec6c8401173501e603c879b012e59f40a3c02917e6051c4268b26828f00a41c28b1e80f3006c01480618b7a2c9a02ec5bd1781015602e861500aa21f41a2405580aa017430a8b9f0ffe07ac49a8b6680ab01745e08a63012e59f465c81dd1c7d00b62eb913e803700b400d80790c7a015430a8659121621541a281470c7a185432c890b10aa0d1448489650052057c29d8a4b10d601843cd415f973a2e4c1b88a4a80ab01e402a802d0036076431e81a90c261964485885502120f6c96d87ed0f26019cc5c890d08f6243c41d803302be10340148c11164e07346118375327e0514c39867283b300b400d80790352184c31e86591212259401480e2835300a4621415f8c7a00a44a2815f0c26196448a88b9183600a40ec894682bf00a45948431183901e603c805c81c75784608401b82be006c30a803300f218f432c890b10aa0d14166967116c501e65e085291db5006e0af803305a206a4309805502be017431e8659121600a4593807917e6077c294885501c6006c0f09196839b00a41738bd2835300a40168c4282bf06a431e81cd02be185431e8659121621541a28b9a839b06a4016802903b6263462141a9805a01740d4879b00ce08e4b3e81dd051a32ea0a3d67100f22d8a016c1ed028e18f401481eb005a185432c890b122a215445c834503f221aa016c14703b60ff40148b27005a27da0afc3fd12d5051e0af81468353298c5e0414780ba051c30a81eb04721ffc49a8b6711fe351a0a3c05d028e057e517802932ee0b920a3c61503d608e40a380972cfa07741c341478c72298cb388b6680bb00a462240558052015461b803300ba18f432c890b122a215445c8147068a445471081a90a765c842698b5d059a15fa0a3c029186a0154014805d1046310a02ec05500ba073431d82a080bb00a461c8c470a0a2caa02ac02900ba18f402a81470542057c1e781d9005a251a0ecc37f11e5057e0af802904ea057c02e8055028e18f4150879b03fe65dc0148bed07ae15d20a3c57d0052076202ac05d0c7a00a413782a1028e10641fe8055012e59f4b3488d485431e6c30a8659121621541a28e212ce22d720a3c15f0052051c13ad97711f1051e137805d0c7a1964486847b028e07fc0148c35005200cc09285e90e55051e31e8659121a11ec4858855005200cc04b8b1f2cfa1b2c28a85e90812051c1088bdc84df017413783cf04e901561fe83cf00a909d601488fd147909be02e863d04de298c1ef8b972ce201e45ae426f8052) (ReplayFast.packedGroup 6 0x39c0af40c385b2036a031c0190186063c0ea80630c6a05bc1f88793049200f40d3416f8052051c1bf803d03ba0e540ec816f079243f20cfc1a92e7a1a020b7c2e30d8e27dc45a883b11622264457889d06fe0fccc3e879303ae047c092898501760414048816f120e018402a82af03b5018e0ea8019018600f40318109033e09ac32e8555017e1b1c39c426b850e067c1bf827b0351067e01e86410a8214142ce82e307ae02fc090869103da0b4c21883ff033e1f7400d4063807a018c32085050b3a0dd409082d9072223542844063807a042401e837f05b20b3c1c897bb0d5a3d04296820113ee22c442a889900c61dcc20382ab04dd018e3fb8f4d2dda1e4c3168371001e018a0d3c63507e25934995838f04d60b3cbc296570ada069a124c5e90c1e1ae4b26803d023e181c031930313ed075600c80c3031e075412482a9063a00f430342a98e92092453d80df05ee1e4cb26826b023e17a40eb860e849300f41ca82d9059e03a429641d58032030c0c781d5007a1afc1ca824907ce04f489b800f0685092635f803d072a3cf47a0835f0122412405282d30492469c1ef85410b7a155434c86ad03ba106c154871487bf1afc01e83951e820f7c32085050b3a10c41ff82e307ba04840cf43df8d7e00f41ca8f3d1e82042435683df0cba02fc39c43df8eb609ec219435f89a2170c1af865304f60f7a1f3c3e7311641221f3c0df07ce629c91343e788fa151c06f822b0e16094412491c12322469c35486d30dfa248c45f96e1244e46e422780da8687167422685b50d8e26da0eac97f0f260c740ea40b7816e0f2a18ec0df007a09ae1c7968b0ca209ac4a481c483ab15442f4860f0d720f44b26803d023e075430343058bd61ee42a641b78ca21f22061c8e3018600620cfc18d017e099ca6c40c3807a0b6c0c7819f036e030c30783230cb906de2a8832317e5030e0c7819f060a65dc06181b6860b181c191844c81871ee406183230c2106de0cf818f32ee06dc19180db060a099c1d6430586460f5c1ba82e306861c8ccc196410f2618b409e800f1d7a0c1475f831d112d0d0e1eb83432c560eb21a1d977064611dc1eb82e31102222445684eb0bca179c18ec8a70806134a0dbd97705aa06da0cfd977033e196432d85550fb2216441d89cd0759067e0ce9977033e16f42a687d90bd6187c42c885711ae226c18e879333061c8c275419f82120f74cbb819d0f72036c1f382e306ea04840cf885711360c143c987f90c5a1a2a0dbc5510c26181c30786110d2e099c06183d72c525714b2682e306ea1c8c3c9811f1109063e2bc8019036e0b5401e864b32ee063c1a1939110c2215403c8681021225f43ec81a90a6a0a1a1a1c6590f9619d20dbc2d5036e05240ec41b785ba00f4388863f081a15d420381b705c60dd41a145798b8e07642bc8149036a00f439b85e3072a50bc0848847050e3d64b26801d26a5211e0ce8121108d1036072840c8b8f06d447185c70c821ae401e865b042b08544fb45c7805200f447781088af3171c01e857911df0f3c3248a1091c7203400c40b5816a157a46ac08f0f09110e209972b038e055c221487dabde01e2438c8e301d51f56b6e8264841f1f54438820f10fa42423fec8d51a4513263fe84c91bf523aea038c4291d31a1ccd748e3827a05b246fc1090aae0e040e648d59a261e7467047b9818602fc23b41e98d6a07a236ac5eb0f7202fc60a46cb8daa1b2c60148cda4a64964242907a8c7316742e3863910561902462c0af005d230e40984e32569230609185b491730f44533841e86e322e432e435d87a62302155c371079e0d7479e91a7238a22bc15595de91833b9c80648b9afca196245bc38b126d228e64b89431b2522868bf907b02ee499244fc89f205644641179116913f227c81382312049227e11e89589107220c922822f245d220e11e823724351c6e38d850290fb21c424490a090e7465c924986520dd21c63ea820f093e121c849420f89461284107486ba4de49dc25190828fab1f54c8184a5091e4a4a434c4b129f12136900905702ee45a2422c5f32ac9210e6268cc7061a33da3f6c7ed19e9139e3a784e690470fa448d481d865a0ba41cc4817a84600d4231415982b241ea407c48b2f8920261bb940f16f90d861b09260880304f420047ff87060dec6f94385870a4daa3fec4c90292327a3f9c7f307060dec6f547f399de0de467347ed87060de467647e5a61a61c23f1c18122c905f63f987e302de05f48b247e3a0a205cc81b47d79a4a346c37c8cec8beb17d4a8d47ad8bea5402006c00d2c691eae090997a8e730f4c39c47a987fa25323d2c62714051e8e029951c8d27205c3498e348e570fecbcf97368c870f541fe8643070626dc0fa854313861cacb2547978b721e5a3d0c40932f1146e321851b2c3d1e6e245849724c651dc92b479786fe049410c478d8c9a2044312866a8e87057c19182868d23048499687428a5b10cc2968691011e00f40cc812107021e1689b9049050a2fc23bfd74b0bfa1eea3b1c2a10c1505ee34d903702f644b2103c763040e06040bf902c8ec740ec8c0817d225d1d6677f8e9102de3c72192c3c300060c921d6c2d500f105563e3876113260eb40aa474d8cfe155a191c2d505b60c8c00b81a925c601e23a1c2e3024220220ffc81303fd1cde2ab802906fe))))) (q (q (q (ReplayFast.packedGroup 6 0xea41e4813700c2193c312943b0efe500c3e981c701da090c4fd800102360b3c06a411b882a071c08d81b703b6065c12281af0f6a0ee417989f928fa132c16287050e1207c209bc415026d018603187e700c10f261c982d3082a0e6409bc323059e0c0c09b40618e6e01821d4c393082a033c0688a6d026d0e4e16981b703b60e4c43b8453019e013c25f98c10ba2018c3f383a9007a0e5a1d4c03d0f6a138c46f800f22990e760db81db072626ac43b4393808e21da1b3c2a130150c0eba88a6d01a90bbe29f8220842f564c0908e54842700f41ca41b7842611f40db821701de4d8416982d507320834052886b05de204c3f3806285df194420a86250752199a109c2d305aa0e64106847d014a084a10bc2d505a611f405281b701de4d6410683990427084c3bd90830f3649ba109c689101e0f2c92c41b7882a06dca1d80630fce0b5416986bf00c200f41c9406180c2260a106c2130ffe08345cd42138fda2d32107c10101fe405a105c8cd2cb241dc24592508287202c0a14095812a076a0e5c4c5041e076a0aec07f245102f601f932b00a60fcc9ee897e807f1f9c031841307e618d40cb803d30fa00fcb3c959b017a15c40ae89852f0e072c10b843b04161e2c40a836706da084c8cf42178e8e645a0e5c15d0026007cacd841307e6065c2fe84f10b96072cba4807b00de20543db8217058b130451281da817b00f41f9987d007e59e43f380630826155c3f080bd0bfa13341ce949707922614181896102260bbc0e5836d058a03d21e4c413019e13721cec7e72cfa018a181c9850e8e234205ec74707e661f431a8197007a1f8405e865111b61e2418c98bb0f6d02f601e83f330fa59e421685d70cfe525c4a49349017900fe1f987e700c618d401f815d02ae200201fc03f07e61d1c2ab839d047e03bc03783c92e96076c18185db31c90f263f3806308265e4a120c24103b50e763f3951100c500fe1f9987d0fce018c0cb87e12aba0584328853926e2088c1e484cb29260e744c2803f0f9a57cc18c43d78882076a1e5c4a3091649720d2c62b0c420f8442a92db123e0694b5a860311e10f260b0955d0c0a1c94a2242f58a1a479a070c0e12fdd07d61c5852483cb0de41fe83d514ae26dc0fa89c30f5207942a141db85ea308c72883c91c360ff40ed83cb1aae4b1405f86210c36393c722880b12262e8439c8dca87970f2470d8e5103b6580c72782cf3042366217ace510792386c0ed83cb19320f5c721873b1b320bd437f8e4f12ce355a1ebc1db079632643278e5107922e8470d83fd25961a846ab85b3313a13944598d9908f6105412281c71b96051427682d31a010f2e72883c91c360c342a48d99059e355a1e4ce510792308c19182d51932366447089a312021d84432888f104e4fe4bfb8d572596390a1e4c3c905b6355a1e4c3c91c9e0f8431081db017e0f2c2748e432c8a0b546cc43cb9ca232640d2947112010f260ed86271e1a355ccbb8e431ca20b54a728d9886e317cccc4435f8bd6309c05f8d5a868705f4075431d86f636d213bc34f0692059c1e5802504ed0bb610e82de855f0abc1c183810b390abe284837f0a5d003e00785590b76049c31e400f801e230422642aba172431c0b990b4855316048f442a7ab2e65ca13dc3fd117109be23099a308bd09ae4638235125509a6174840b04d1092639b803d119108561f182ec83cb1e0438787c5103507764058ce483b318a4a1881af309201bc0e4419d837e217c0eb84e30646092409e81d9033a30d20ecc323024a07920dfc1d709c6085412481bf0f3a077462183d9275a214c96a81d883bb06d431495e32b920b5407b89a30176013c73f890127ce2194877883b029620cc73b80351c9d06fe10a81b509c639bc0df819d186a07744184249976209240eb421583ae08545d882498f3a2efa10ac1d7114a0fec10a41dd8c522ec4af195c905aa03dc4d180350ae261242178e44833b39bc5d881d709c6067431081212b2604f442992d503ba229473881e51202217a0f2c2db09d2036c9bb90b483bb29bc73841bf83ae39bc73881dd186a06fc4528a6f176106fe73781dd186a188473881bf03ae138c2748bb10f42217a0eece71037e0774452832305aa4b2c42f8da103a235a20eec1d7176239c4271862507fa0dfc3f482a713ee217c70288b30c9e4f54209847b280a16cc0e384df028a033c4458186837f395c73781d709c639c407581dd280e06fc45287e9054e259c42f8e050b2e35a20dfce6f0c3a0c8c16a885f037e36820eec0eb03ae067453780c1024204f445282db01b642d20ecc9011cfd075e13581dd1ba2075c6c1873b1bcd075e6f288a503b207746e889671a6e138c37f81d7181507760ec88a5170a138c32782491bca375c30c87db0c4a077460594f1259616cc69b8de7313a139432388af116a360c4b288ed107610545868807038e037c0a286731b9600d441885310b1a142c2898f5103c907660ec885e84d70b6c69b826b05aa360a135d2e31bcd077645282491bca07746eb424987fa379a0eec3d5084222c442a93ad170907666f297331149075e0eb82cf1b05075e45283f91bae2e144db82d91441075632589ee80c7018c2ab41a7834e16741e9844c834f0f3c1ec8504831f1b1c390818f0352106c458885500aa5c0c143418f83ba14141ec859c82df) (ReplayFast.packedGroup 6 0x2ac00784e9073a04ca0d9c0ab0f1a003a0a9c2dd01560b6c00782f72c6613a416a878d01ee287c099d1970e0604b6822810121f10456055800f09d265dc65b82d5015665dc00784e9105e03dc16e82db05ee58cc87c8d7703c2333c0e88d2680b71884bdb965c808b01141c0837316ad011632280e5080a01145ab814b0f56023cc1f95e517e501161718202801f02ac00786332a2a155c0a380ab32ee011402d82f702a6138c3da85dd2405016e0078323028e0bdc16a80450aca15c416e843705b60f94055863303660eb4096805b0856109c999891110824f9c0af80e520463b94877811512c205dc39e871d220a0d4432f412d828e0bdc16e88de80b7016c07290fc80b714540f5830e808b003c08f8133025a0b8416e814705ee003c05588df089e151c16d83e50c6606cc19183ad05aa6634420815f00b610140728305010a27eca68807530d643fc87c90fb2202052c35a804508961b7445e93a508d50c160db830485c30b7417080a5001e0c8c1d682d502be0394182c0f72045060e05282e12091003e16e81cd001e051c0f082db0351003e0c1814707b60bdc1d680ab05b60b5416e9633232e0c148228285014a2fc489a800f318243dc381430582060ca422383050a510ca604786a30ab20c16c3c97b52e410b8604980910a79060e0559977003102ae16d80ab030617ac06d81c18a4643120c1c183075a0c8c05582d50a4603a407b91028307070416d82d506465724bd780ab0a46060a0e0c0eb05ba0b6cae4941d32960b5419197af01560b846258c5b03825c5c63c98e3106d0b8605d82e101ce13b466841c1abc6001434e81c12cae4ca418d941681570b54055832301ee0ca407480eb05b60b74182808f08ee0f04308447789d657221e0c0eb05ba0b6c19480ab06460c1404780e929de219441d8105017657243404305997e0c1462840ab85ba02ac685430583a2343a055c2dd05b60ca407480eb011e0c1440883c105aa03dc23b80b30c9202ac1d480eb204628ac14284f30e6229d223bc3c105aa03dc16d80db1a060ca21e0c2db065203ac18282dd05aa5b8c87b808f01b64ddc80a43058a9a0c1423b83dd028e04840f087a7078113ce72f81d11ab913b604784eba83a408a26ec2d505ba2044018814b2bc6047c32584091402102cb17836f307e023c66644d585aa13a44d1839d19720cec88544d3998a33340e88d2489a30b7416d995d05aa4ffc3b88755073a268cc53889f198a33344488c54898f0ea488141dd8ba20772262d76930e112961f0886e894714dc800851489433b3caed9416893f0f2c715447d89aa153a154d203055245aa16bc2cf1a9d041e06080e70a46041c41a883725aa215416b9746888b188c222444b88fa112a24dc47d274d11ae23e846a83b7126c0ed449d893a076a24cc49903b5024e04981da892f14ac0ed4495892e076a249c49503b5124625081da891f16fc0ed448d8b6e076a245c49103b5122624781da890f12340ed44858916076a241c48903b5120624381da88ff12140ed44698906076a226c48103b5110e23f81da888312940ed443d8946076a172c49f03b509ae369826a84d30e24134427382660b920a0c3ef028109b6136827288771b2c2bf41f787d607da192c3b9064910ce35d872c885f1e9401e427d854209f2210c3831a1510361c1837f06f2334a1bbc37710122d1a203c6292862012497943ffa9f265040fc43f18d761cba1f3c01f0cad0f7e24981da87b318e42e44243848622821e5c5c503b50f2682991f10202441a0c8d33f03221fd21cfc6c5012e59040334023804633ea145c71f0c15099607380e91895024604881da80630e7c5e08265066203ac96583230c520b5428f80f7051610b40b490f30f8e053c597803116610e7e1cf83a98a4e076a1cfc265066218a401a884884cb03ac96583230c520b5428f828b085a0e7c5ca8b5716d6099c1328992873f03ac96582dd07ca20440f998ab06460b5414580f7073e2d9c5a88b8903c243e21cfc323167203ac96582d516ea07445b1439d85aa03da1c9c66f102d020637880810c9a4d22107cd09041e40a485842458faa40ea0bdc071306a51040b3416d82da03aa0b9c173048a05ea1b3c39b08860e62103c1231c5505ce1038a5902e605dc8184243848606044c5420b8416076a0fcc1f9098e076a18cc1371c650926c2b820c848b05c40bc81752069090e84b8179207d084e23481da836f023c0e6418f8c8e03a43b08893073e1cfa09bc5b91c55046e3da843d0ffa4532030c2d5026e046c327821300c1046e09b811b09e613ec3a5841525be071c4fc830300021e7a09bc11b09e613ec0db81db032e194409b870508da0e7209bc74506ce088208dc2d5026e063c327811b082a071c16783028237063c327813702364d1c0db81db0efe500c54494f1048a1ed49a484b1095e0e540b2868305a6556411981b58ffa471a0c7c13731c2018209bc2d3036e076c08d846f245a04dc0c7824305aa06d2121c46d0ca2065c31285d112661ccc26385cb08a213c42cf8762836b018c3f388130491063e09b81b703b6046c2378651095e12ac4998929063216ac0a281b5031e13a4031803d11be1d0c2ab81cd21b604220c7c651036e076c43b86a1009e034401e98c1031e00a209bc11b0ca21054c7b411b87260b4c0db81db082a)) (q (ReplayFast.packedGroup 6 0xd4216821f0cf50226075802700e201dc04780910c9e0c8c20985a50f760e6c51087b5036901de22c864f064602ec03b84132876071ca7880df028a16cc082883908f611ac0c440778722412420682dc80e30c8c01380eb055e01dc1c881cd011e41244fd922d00e20714328838e80ef03ac19182af004e01dc04481b7209102264fd9673245901de191839a804f03bca1895c707624b24044811304e6193c314895b01be01dc0a2811f0e26116499580eb0646050480a904520960b7ca7880ed05860aec2d985d520ae0614425884f25b620ec08584db0d62009c0f38d0719b21fac686414185c60e6c5108103217d03be07783ef03560d6431797ef0282613c90c82cf01e903be19180eb055e4cac16f8415035a03b407785d509c60e6c26c41ada5be070c2f881ad1382486219ac629077e0ee419a81ae88d70c8c51040898c52193c04440b5ab8e0ee41d8864f0c52256ca188197066a02d49794273a6fe1584139446987360d9222cc45900e22704916943088b3193ca7e81c700de0ec4c274147828e0a1a149c2932e4e059a225c62529a5111e22391ce864f0c9c94542b18562076c24491cc83671b6c3c081b2888f413c23f91de8863412c24291cc83d705340f5442f8a2210a6285910086e71a0c1b9801d26a9109e40e839a88173f7421e8ff0880b0f6c841926f090a10f4931947724ed0f96825849320a50f8e1f283e3092a124c83f43e5a4a641ec24e926687c741dc21e925487b7420c92b849524dd0f0624a91d2875b658c96a88af084662741c18cc4874303e49a38364873b2374a79939526350e5e3948852871b1dec33643898712110c242908c8713425424a9282816f02dc30543818ef6072a1bec1f90d2a05b21bdc38b06550dde3e9800b0b42087c68d43758916413a1b9c68508b2133a137c4a92b1e09bc23c42898512413a1b8d2b3087a4a921b5c36b251e4a9424a90a286d70dac945849121190dae1ef81db213d0b5682982d520a1081e1038c1a86c347748fd844323d90d1e8ee920b092647ea194c329068e474c22191e2868f124c24191cc83db419c9d441478242051a0f5c48f012206220ccd629033201e44068737265602ec01e9629101a0b4c1cd983d03da077c0f54337afde5db20ccc635007a3c3439b82cf03321a5c6db84308653477c8e7846923e10c9e84f847f252d0c7697796b52e421cd2187c50b0a1a4482061c30f0d02030429180c321890c3e01880eb007a0abc1cd91bd0a461a020f0c1e129650c1616783a110ee27420dfc1bf10bd046e09e811a85c70e6c51091bc80c302b403080f485c30f5c825406180c203ca16ec37705ba338c1ba8cd485bb503c18e42dba0360b9480e42d58932412a158d04d089a412a144d1f1093a473a13fc82d085d09deb018d4e84d30ea410991de84cf1e3c3e741b986d606e210fc33719d9085649c8e7e8407014c16241f3abba0dc432684f50d8107869748921305d07461b885a883734ff41b441b380d20d0443f419d8026118a0b9c34f291905561e7870082a71f54005414fa38a415c0ba91688267429c9548485253902ae1a380ab24b6162493940ab8b020d8202dd049237e05dc8af404582e654c40fc40318266039c055800f0f1a02accbb8067006204cc022800f09d20b6c16a82dd02a6053c205805b05d20f8c1c4827f033a055408a813506fa0854193856f2685067601882db05aa0b74134995d05aa0b741348edd043e200c1c483e30816003c05582db05d2189413f850305d21d14a4b978e80b72e1c5b48b1b00b62d520a7c153026602accbb80670062003c27482db05aa05a4c2f814f05122e4c5b5805b16ad054e055997700ce04cc0a5800f09d20b54c2f80ab0062003c274881105b60b5416e81350cda17d407b93432992486209ac43932ba0e32018c1330156003c274881132ee00c4af1811f073a1e3433680670b66052c09a81b921de218c0b4847b081662c40c34135815665dc007878d00ce04cc27482d501ca13743fd4133826602ac00784e905aa268a099c0450156003c274881132ee0b6c16a82dd026600c4af1839d0f1a17d40338115033a58bc20581690366078409a8c5903a2323209ac13502a631220f0cc6d189607460a69884826b047c13387ef18fa04d4cc282b119521e4cbd2888c836732ec63c8c690fde322a0cec00f008a02ac2748811033a07cc640419d884e02ac00781331022277cae495e3032a0b6c16a82dd072e523438e84d4826702ac00784e932ee0b6c16e813282ab05a421c93eb1ff5054e62f837b02a904ce65b8b3918ce2f4c33c8c54822b556ca9682a3268501160a980ab001e2044cbb804506de1e34336806701ce16cc08a80312bc6052c0dc811f312d045616a80ab001e13a40a9881105ee039c07b866d32ee04542e987b5033a443208ac0ab001e189440880450cd6180416e82d505b613a40a982f72c661e3407b997700ce17d433689df0852045427e850332ba04cc268877c8267039c17b83970d766504ac195190d1a09dc1d48750822b0b7405282d505b602ac00784e902a60bdcb1980e701ee1ddc08a82c509f2486208ac0a528b2227c269404582a602accbb81b300ce19140998115001e204416d82d505ba134c0f08d2f16c61014022840b029658bc3d58bf2826702ac007878d01560b7416d82f72c66) (q (ReplayFast.packedGroup 6 0x7cc00741d183a2003a08ac115001d09de13b800e83bb07740074389888a003a1c2c597001d0206040800e85cf0b9c007437f880e003a0bdc17b001d0d9ea96800e83b307640074359870a003a19cd625001d0cd63c1800e864f1a9c00743238726003a190ca2b001d0c7e2fa800e863b211400743058f5a003a13ac275001d00ce019800e85c7162c00742e189be003a0dec1bd001d0b76350800e806b00d400740218042003a158c5a3001d0abeaee800e855b0c7c007428b9512003a143cb0d001d09ce4ef800e8327064c007424fa5ba003a002c005001d0906b83800e8447571c0074205a876003a0ffd4fd001d079ea18800e83c3508c00741d5a7aa003a0e7c7bb001d07369a1800e8393193400741c58cc2003a0dbc5cd001d06d62e9800e835b174400741a98c46003a0d3c80b001d067e327800e83332044007418b8cda003a0c1c66b001d05ce333800e82df1994007415f8cc6003a0abc629001d051e313800e8287189400741418282477c22691ce828312041ef91cc8273477c17291e2826b120424391f0825b003c37586250cfa1c6c0f84113822605cc02788c48003003c0278001022605eca1180350c520372093c8eb03ad0496305855f0799042e5108520821346343e8818102f2410a082d607001d040e03a92288157025c0b487d3015503beb01800e818f130c12040b5816a031a061c3a5047608b48bd40bd943628dc75640878ed6003a03cd1870b02498a02dc2b120a2478423f91d080370f540ea401780265472007c00f00b6006c12d8016807b005400980470ba9005e00d80170e6e03bc04390fc8037005c00d87370aae02f4317805b007a0e6c0c1815f050a01e4082809680f314e42e7897930ee039c87e405b802e00f42ab8737003601e41cd81832092023c8de852f0a12145408083cf07f65a5c25188af0b9e4b54571805a80f301e400b808785a603da03cc0c3007a155c39b808701221c2c1e482d300f2040c0848101237a47d412382ac821308ac87e910322160e54123824f025a1b3419890fb0d520782081c773222203be00b816e8187005c0b79022817b00f42ab8147017a0e6c0618103021203bc90c82d91c6103be01e80c30aae005c0a380bd073603bc0814109817a00f412d839a820744f40848101020643ac85a82d927e9030e01e80bd0736155c0a38017002a004c061810b013644f481781012dae43aa085c557002e00f405e839b0186051c048810984b640ba061c049009e004c00a96d7243102f62ab81470e6e44dc05e804f009242fc8248103237902f601e80170e6e155c0a3913707ce50248af98d30212030c05e809681870a1c00d8223018504260488ae0820b1cc40a5915e81df4eec09c40cd8752413a063d0370892016a05ec14b02bd02de03d935a816b021402d81750fc5022681e83a680c73444b78405580aa018c7f084411d45018e24882e51d5501562058ea6807f0e2419340299346443200cc029004e0b4c00c4029977e00a46f28d77188602fc39c83fd1cfd00a60188e3c8033005c3278413038e055ca1d97ab310602d4a7840178062005c2ab803d021200a400c828707fa27dc39c88af017e259402a81a8803300a42ab803d02120ff4031807913ee22bc4a5802930425fdc00c803f0d01018e16985570e6e009c0a3803d073606dc3c24055859e21f2025c781063900b607585d10062174c04b802d1092018ca0280550096193c209802705a65d52025cbc117622ce40df8409177e012c5cd405590921e0c02a40638ba2174c0188097005a2f045d88b270c362efc5cd83fd258a2d8c167982116e900b607580331016249401640558062025c59c8bbf17360f54b98402d81d615f42e985b3005a050cb01880b0e8e500c1d983b1039e17d4a9696150c9e59e4acd9497096a1df43b482bd026a0db4424402d97622c9c5df8b85024e14c41028b84803700f408480290aae0154031803d00360494044813d2cfa025c2dc802c81130dfc21188b308f6006c0138055024a022403180b72aba037c00c82d906fe108c45a883b007e067a05bc01b004e00f43a685d70316230c0428091017a4cd2044c01b0112185431e8a6f050e009cc1082d30c2d022604489f10ab90226259855680c7018c04480b700c6022402a86190f3a0c8205bc63f0c7612cc2b1408980c61f9c01e83d8803700f400d81a7050e1cdc0148719083622bc45892d510aa5f746548e210c0d006e05b85e9003607fcb2697ef01120c340cc40b783fe593439b97ef011206640848719079e107c45792d502be5d7c00b408987e618d43a38f4680ef01ec162406d80da1192038c6230ba615ac2ad8569321d018605b828a804f018401e80270646018439b839b007e634a030c02725960c8c3198061035e2444ae380c906720b7a030c0270c9e0ec40e4985300e2033c2c5806080e30fac01395070762193c0e3811304e62e9c3584027804e00f40138275026204ac3c183eb2b8e193c191830505be031c19a83670c9e009c1f595c704ea04ac19181310f060c1416f80cd30a60a6414f960308b25ca403880eb09426544077879327ba0244170904b20aa33c468b8d1509c26482038c02707d603ac19186812b8e09d43c1812b02621fcc1cc8459060a0b7c14c9049094203bc048402781d6009c03880770122023c04480ef8c52) (ReplayFast.packedGroup 6 0x404047806522450916122908088d7015411584a9053709c408a85fd0546098a058c0b10a0109c614d99388163014405840558062015207fc1f104e207ea02ac5170a2603fc9a8822b243e11ac02a941f33760da428ac20d07c5015607f85130a2e08ac90f805488d708ac07f846b08f20ffa235c22b0a2e487c28980ff08d666ec02a446b8a2e08ac90f851301fe07e41158399243e11ac9a8941f0a2a08ac4dd82de8a2f144c11580a526a2168228ac41107dd144eca08509839214160a1846081ff08aca3b822b01fe07cc36495972ab201c415841f3a6a208ac05085a081ff4d440a184ef01fe001c28240ff845602849a88f5d10e61c8c74c947f20ca07cc48c80fe83e7124405082e51d5a1de40f945058456028403885d92b2e3a54aca44fba0f65d9c93344f58b3605a2279c08f20b913b60d4807102dd13ae347934889d366ec1ba40c5995e031465c44e59bfe1f1c732449f823e21420ecc3f1035501260ec8049134e66540ff43b7876e17ac05f8c2e876f17ac6b142ad879639bc6b4849f12ce395a127c24f076e0ab2271c94b1972328cbfb8c76802f07e400b81ca89c3143487844df80e648b2161c2c3050d137625884b70976042c8dc91c1217e46f42c291ba89b703ac01682dc89b35a8cb5687ce89ab144488d44d38a16272a268d0f1223a132629184c8899f27746a744c3982202fc6a1436d81024d2403f836c897f0f14c3b81ca80231d9c00841a184420682253d041020243d2251c523194512861fd8a3281c7038c349970d1c7d038e9d480e3188910360188096862b220c18a40ff90e603fc44f4263828614043bc81828273098c1198369043d00a60df8028826b04e409a840c827304e48f04499930e05ca24ac38d0395016e02d87a30395122e4d1875285b732dc62197e11cc503fe07f810105b5012e1ea83fd1042191c3ab841f0eba1ea45e98a051162270cbf6885525b6012a223c8d326910dd61968374886310c422344898fa61b9c3e7878f06c509fe13f838e87cb055c01a43c18d9e1bec9df8068865b0cb4242843d23c50c5618a906285130a241e083e486eb477c1ba91f0890f233c06c81e68723067c3ef42e185c20b8c1c8448180a6015c0f3440f881e05a2235c1b703f110160e481ad02dd096612c840524b210f492e4405891612149334093812611aca6484790b361012079c0f33102117a079d88127a603ccb098390826704cc8f4848b20b111fe1cc820d041d11e603885d888ef0aec143446ba2ba66ec162442d85d24ff4b11985680e306d4049807087830a2421e83c080e306d40db80a500e210b2232c39b02164122216c42d209511863bd818288b7412c0db81b5085b413c21884933282414a038c1b500e210b40e28007012602940cd845a885b06d407580910ab615ac03881c5036a001c11c80a5085a1164241845b8ef6414a11cc1a9032a5244467860b00a608e222cc1b7036a3a4482689192432014c22c442d836a029482740938122024c5a6419b8ab615ac0cd845b085a06dc0da8e91209e116424192191232413222cc55b0352182c4c4950e880b413c196d05309064132038c031036a01c41cd845880e306d4052807100fb0e64106840480e301c403e856b0ad20ba4232832d2ab61d2c2304465836a02941d8846b083711dc20d8465090a42a223bd2ab252e122c84f446b836e06d49fe941f272a1d3a038c07d036e15ac2b481b5014a03ac9b5807107360e64213882307d6036c048901f051a00ac854909f27fa1196241841a80e301c40da8459814a116212cd07b20f2120c83f407d836e15ac2b481b5014a1aec38695190dca01f49b5951d04b201c422c425983520e6421388870872067c0c1407d836a1aec38686df2a321b940db856b0ad2116c3bb807d10b60e642308427248263e4411888705be0b2412c866888c306a4cc98297ac2a060a03ec1b50ad215ac052807d08c2101414b875f2c2e0832230c0a50656116203ec1b5014a01f422cc10b080910c62188443092a4132226c3bf13b20fba225c143030511169759600833b4d6423986830339028e03a804d0145097e23380a504be455c222804d332a14348764449890644f2222c4450906124c8a74445a2a6110c8a8442d83520654467949128fa036220dd29f087a4252206d1fd090647ba205ce3f0a3a325a203c3d30a850fbe1cd874f07310f9e00b951d03950dce1b983e7212a120484f43e78922122494b4373a54a428c242929a85ab36246a184e51c2909be5e9801b188509568eb91cd0a2e43fa02ac2d500aa127422091d08147028c13741db814a097c194412f832e07fc0e3807b12321054a62959480ab0b548fe81db23a5005e02a801726c101560888255000e14e40e481a900aa182c1b984610e5e004c097411181161174088845f0d065b540e543df891e084c94843a78286140427f87750bfa05ba0a0c141074d06860f8822903410f66aad95a101960e42050c04d00ea12b405043cf8166152436a43cd846a5aba058c0d501b602c41b341079952395c0838c3487670ecc64b4389897e016a191c6bb064504be0d4838900aa0054097419b8286066c98943b39c46041c60d43a7a3a2478422191ee87270cec65c400f894e003a1c8c44b001d09be137800e871f4d04007438d871a003a038c071001d00b6016800e83e7)))) (q (q (ReplayFast.packedGroup 6 0x794003916f07523fb4955800928ca45644d680eb00ee4a5c01c92b1001a1a3c37281fb284e492a006c077023a072415782ef001a16c201cc0071fda03ac03b92970d765464370811d03920abc177859328fa565c95690e505b2465c1418b62801307948b7803f0dc64d44ca0941f065e492c2be92b122520d0401c80eb02ea01a443d80e7001105d611580030d0e1c3201cc1e5007e507c9589941055e4d449259361251600e48b7809502ea26b403483db0ae221e412b82f726ce07a48cb41e586e60dac0f281e703e24aac24890a883e31104172909e83cf0dcc1b581e506e2428a0f2d94103920abc0b78143011501de9b0994100260abcc94404f809e65bc06a406f80de01da023d3a1134e011c0f3412f8b3604ba0e6c149192d06ee03f93ea8323104c436953e825b52440ca947d04710476109840c820306a4033839f044e001604b800500cd03fe22294688143119c194876f04aa110c0f14065894232e4502838703ca320464481f518ce0ccc4b288072c3e0c2c19d405180a212840328e65188a5c546bc40658c8e09bc0f68ca32e2a319a028d9071c7e14cc64b40438456023c232400db26a06ea001c0430006014424a40038086014408082c50062040402180030b42003400181fb03fa0144050877900ca03dc4d1910b0852078a032c1ad0b1e025c080804300a208ac15d82b32b0e0a0410e820d073205a4122806509f5028600681010399003600181fb08a2040411580710086050c114867d025a4ffc00f877305be064414e949b0f62109ca0b400383fa07ec228822b00e2556c3af874b07d20f64050957b000655640964003835a02842c7874b0006025c11580510286556414782cf0a0618244d1800d023a1d42050c0030086040402889ab035a08ac0f880ff051e028437987d327e25efa0f8c22b0e96050c3b99559052d0736021822b039a1df415d84f903e211fa0fec143033e060c0fd84510086040402889ab035a08ac3b9877905c21f4c1cc81fd04661bcc07f41fd88ee58fcb1a81fe83f70404021805106e907c6018874b05da08820eac31510e612142858483214905ee106839904b10566073885e820308ac080850908f1040625a81008143010c0a186091d321c8c748850305323ce2021c143045602840528285008643dc01a817b03fd030e1c188a2814308ac05080a5008601440a182850e62056401882df0e96030ca65877300461b5c0c140c38456010c05280c321ee00c416f874b00a20754138850109be044a0eac22b0086029406190f700620b7c3a58051009a12dc38b82b13326044a0e6c0312f660b7a0acc425012d030e0618100823b265c88041018e0a1c2408e40a1814208ac0d680a48143072416e40438456050c052803500860a1c021822b014a050c05084bb03a90286115806f30de0aec080805e808708acc4880310456029402184bb050a1cc40808051012e0284023922d29a205643b9834d2c4208343e981a109a60cfa0acc09702b21df4160848906d208340d0815109c245fa0a8c58902a2143489141a1a2fa1f54930415984421db4379834d2c421f4a050c22b014a010c25b81cd063e08ac05284b7174d010e11580430186050c3bb8498808708ac14287310202029402884bd125a53440ac82cd2ab60284362804282b30144080822b050a1cc405284bd125a5344228809701425ba4aac82b0820308ac052805102020564167877b0ee612f4496955b29a22544089415983160406018822b07320404167821d0d0608ac05284b709760144adf876703421de418f81590399068611580a5096e12ec028850102b327ec089d7752ee614344df410187360e641748411014a06b425b82210f9e284c28040d19cde3fcc62140cb80061d7cbe0955a818712e405240a1874a028411d8235243a45c490d40a18142030c116924d0b024912050d233245e16048ba405588464bd441f40518196015402884ab095e0e9a028c0cb00aa034422880a10de20142050c14303e2132c40f40518456034405080510b41034602a80cb00a21404c9685a1039a12c418240cb845607ec02a81590202032c028822b05be03440fc844f08a213c427c822903425b043be86ed0de211c40d38233017a1ec41cc839b08220fbc089842731f20facc3a82c881a30154080805101a10566115815903f701d4916415980aa040402880d1020201440c582dd010210ac119411d828617ba080c05509561b8c0a185ef095e12ac35b811c8197015406581010dc61d04257811c8203032c02a810109620a7c08ec98705b90406065805100aa07e4068c1ad023902f605e8209143208bc7ce40cb8456028402880550956050c06880cb095211442788101023b4d1c2d041018392632c23782a11351014611580513326014402a84a9056208ac7ae405184560154151810102b208ac341846d08e20a6c4a0850106ce24a4028869f099a07f40fd802f060e0a5408e834f081e0e620acc0550456050c151810102b207c43618501130e05cc0d693492ac209c4b198317020a65720acc14302b10a8e0a186e309561af40f881598996197c15181cc820308ac080807530dd04060808055045607e422884532ab258ec15841018062015411584b1095206b49a38271012e0454235850101625564013868311d202dc9a483f506d208340ac824500cb) (q (ReplayFast.packedGroup 6 0x2f41a6877b064e024c0678071004e042420882c9076a041409c8479022e15ec00084372c4201bc18b8125822600fa08bc3270182002404980cf017a1dcc002834d021204e420882c9076a04141e3877b00e20b3c0138157032a0b14aad84f128fa049408b854527020dbc01f889f10e6143418a4139800a53dc0d688cb014a020c9f6813384960e6a05ec0c10ef6024c0678717017a4d441ba40bd81821dcc3bc80050566561c04980cf0e2e1dec1938071001200cc0ab8195035a4d1c26084f108a202f408482eb043a0a0413e82f282130e6410680408183055c0c140bd82ae0654c7f84f10f11024e193800902ae50e41cd810b0182083a037c00506de5884106403f99ea077c62a4009804e055cc488009007e062c3bd81cb016e01ec9e98502807f00fc00282bb004e5b0c0ab80bd08c211e4038802731224eecc408033000a0b3c0ab81950126001c97993d300de01eca2e955b28fa05ec09981d50b2618c43fe40bd80e216cc01f800505760afc013989127765b0cc4082cf02ae06540d6815f012e19a408482c52ab600b497984f102721f4c2a2860b07860ee405e93ed020a33d462a836f023e086209cc3ef06d204e40a7820d0342142c936410982ae118401fc009004e5b0c0e48987007e07141a88478807f009c004961527a601ecc4884948013001415d82bf004e6244b6198810ef21ddc00481c90cd2058425f81cb00f600fc1f78109169905860e48027277662040ab807108f24bcc27c8aac8013009cc48824102c206b4049800882c30904276802731224eec0ab84790cd2057c162974509de13b40ab819500d6182c2a283ef06d2083486e406b80d63fba0afc0b700f612a49e984fe825f025c074c1010fad034e15d80048187025c62a8cf5320a1caa060c4dd014902d625880a4815705a405a40638732083405540058062018c00280eb0186067c16e406380c6030c0cf8005001e34946668cf53042348a031c15f0186067c002800f004e018c0608d931c7e034c0c78e2281a7057c061819f000a003c0138063018238f41f08507025e38aa060c6d9031a5c7c1c19905115e22c4262896510aa5f9406083f903a603a4af78e71034a39fa060cd9d1b5e141c6d04063811e057c061819f000a003c052806301825c7c1c188b1098a034c6ce8daf034a3682069c383011e034a074ce571cca398c53781bd0c86025a069c3a901d25f2a060cd931c7e388c001944907521d8484e40638182125c0318daf01a638f20afc0c3033e0014007802718362ff46219821188900160618027000a306c00280711c5604bc1f083dd04ee38f2097cb9b0246186c1cb81a2800b01c400283d3025e2d346668d130fca4032097c00507a604bc5ba900d141222ba097c3d300e216cc047971f07063fcc4578da1067a39c2002c0c302c2025c0d68007014a009c0cf8be5164e023c002815f0ef6413c097832c82c301c42d980c3004e067c6228be5164e30d4047971f0706624c4598c1108f6104cc13407d835214e44bb4005814a0794002847902c201f20b8cb39061a2dd2061c031018503fe4d19102818703dc41280c300e203dc3bd80ff035a029414483752b2e07cc62a811b81ce131a07fc7730186071408d80f708f2019c26d80ff1346440c885842f09623f2a08dc0ef05bd030e0c5877b0316046c0cc80c302e205d421184e3115d05d66478523126105c645186490915030e075819901ee030c421842104ca1eca08dc18b0ef2062c16e81a70392019c30085ff0332261cb0a82df33260a74148811b0fa60d6c1a5805f01fd046e03380f70236002c00189a30d1e4414bb98583306e089208dc0ff00cd010e021840082030e6410687d302d2023c12240ff99ea31546668d2307aa0172068c1ab2aea0e6c2c3409f8136026401740798a6216e42a940779a4a0e0c71f40739442046a034cbbf1176034202cc10b0083273c18784d524bd00fe27580028073518c0044005800a00240c5803901d6050c19c886903b500e6004800522de062c1b0834700ea098447b91cb02e2451a002c009014a096c004804d013e01cc338805922de00e4002857d055e10cc976803f0082097c92796af24ed01068b78483089249bc1e6924a807f45549319247254250ac94f400580720024026809f00e66654338803f00b245bc381818b287e17640028547008217840a6806922aa120c12f406982e2498c93c80ff248501061d4915900824aba01cc009009a665433894fb013e01cc052803f00b201a4a3284330e0e074423a8101023a123c01c92a080d30024cca809f00e6007c052916f05a601a408e82af30fe01241d4883c80d348c49319247253e1aa4135403f801209440524039a2de12342c08079248e48c417e8676801b0d148b7400983ca45bc00486f50836003401f909f0926423437a841b00721764acb857d0b3242b49a89355005641d4a2e81b3215500fe8b7849d087a4a2ca0f92b1007e5b4c957403f887a127494580392b2e465c11e85d90afa4d440d9924a80730abc239400d80121bd420d81e5000e45bc37886ed0072127421e928b1fda492c958800d046e4abc35283c080731bd420d86ed0de21a3c003909f1d6e41d48568493211a003485586a5078207ec9b5802a801b1a0c34785692cf21ec42ec845d028e0e3c2779594801300241d4909e8013) (ReplayFast.packedGroup 6 0x2cc0ef86d480a301c40d490c92176405411889790e2e42f2017c01f005e03ac002839908220e6c013800d00b6023c02898911d220ad415d80598f221682028c00101b603ac01392190ef21dcc142987f00a602d433880fd1ac20f3c155402f80260e6c1cc82e9000a10441b78001004e00340a2835300b206b401a815b02c60c142fb85f925f2036c02d805101724864017877930de0134bba977301fa144428780e7179a32942038c8e80a3000401381a701be014202cc001004e19a414984392aaa4862013c005059e067c00984db00b2016c0478005050e037c1458415032e069c0068001056a0aec02f839b0f225dd4291802680bf017cc3797be80b7000406d828d0382342a02cc779034e007c00982e7033e0b742d98005050e03b45a18145039e136c145841500020aec02d830300b24d2407c868f00062f94bae806306de4bdc6894063a70201ca02dc005050e0aec00f801305ce067c16e800d04c6556c22984b705c20dda02cc00d0026000406a98a71355009e6b08c2d20d6398a006c013001a12bc1c6400d801a1dc4029400d8026009c1c69425000200b40d6807131024eec334813b0ef60032029c1e3085e0bd488540278ef6062c0cf81830286004c016942523f6148c2798d0a802f0dbc124810a8027009c0528001000a062c1828053039607e400b82dd03924d640ce801d00260b3c3bc80d52705014e1c68027814a01c423c81c9004e10c41ba85050115009e23c81c9000a166c5a18071014a009c9aa93610d060a2423180f300a64862013c001003e0294cae841c803f0b3c002401586ea0c8c2184001800a0004167801e8003000400a83a9014a03ac1f983eb004e016400b936102820f7c08883f1049e025a02cc3eb07e6000400a83a9014a03ac038839b02161ed483d926b012a1ff2013c001002a0ea405280eb02ae004c013807108f20e6c085857108be082c2cd8c4e803f00040ab9959003d009e009801707ce0e241ff81c90ef605ba00fc015014a000400f801726c2050402d81d8803f00540528001004e0014038847910ea088c9e9801f26a24de49b0941f0b360d3498d80e907320f8a00fc015000201c443a80a50861005600a801f07360fac00282cf0002055ccac4015803e0e641cd82e907d6001416780150002009c0ab83e526924d2c078806f0dd101062918d6118a21524677401f802a009c0ab801f006a00fe0028411268e00fc334815d069a0e8201fd347000a104427393ed0dda099a00fc015000203ac013820d003e02d40d696db09ea025c080821f24da13248c2401f802a525401f801f004e055c002989100ea613c1da82c90ee61014081403f802a0ec400f8075309d007e00080eb004e0f94055401587ca018c02c801f007e00040138005059e01b400a839b0216010415e806b091210e40b3809d3296083a035c5ad09cd005600282cf00c60164000802702ae0facc27801500d6059c037d3eb313501ae17483eb032a001427382bd00d60ae200ac3eb032a23a400a827903ee169c06c950b0405005600a802504a501b61f2806300b2007c0008027032a0014c4093bb31220ad415d866927a6139c06888e900de0e6c184948d06265d0418d806d089a0b12037c00527da615c133813f00e21eba031c097000203ac0138399041a05a43e981a100c66244080821f1a16148c936406382a21344286917e80b3065400283b1077a0efc2088895041a0afc1608040803f004c1f28001004e0014167899f00b2007c038974100c60e6c085821b09ce5884244804104ce1c1425f401f80020014167899f02ae007c00992f280b3000400282cf133e004c00f83e5004e19a439880590002267c0ab801f002601c497940598002072c46c87712e820e6c02c403f807e0e0401f83e50002009c0ab800500e202f40378439272e0b3c1d540bd800200140ab826d032a0e6c1f58275026222540d882cf1e9e3d549ef850d1dc901be002806f082200040ab826d032a02f408583eb2ad6615c2e08a40817b00040758027012e457c824814b011e3152037c097000203ac0138399041a05a4b6e915e807f00040028285007e01c41bf82cf283900fe3bd83e5125a12f438b8773004e0a14398989100020014084931b069a0b3c20888e906c650744d89741073500ae2408322801300ac62a800919e900ae5968b470a922cfa004c3fb07590006015818b000201bc04080bd0392002400282cf004e1dcc1a680cf007e01fc0b480f904961044234403f807e03a6002836f27da0832067c779130e19c404085fd022a1682037c0bd005600040e48005059e17f408a800929ee009c0e580a5050a1cc42f6802f0e2e062c3b9834d00de049205ec02b0719024e0e484790b4212dc05a89870eda044a015c00100e217f40e484790bda024c0e28005059e04540048027017a00ac38b80c181521c0a015c027001200040e48071038a02f42fe84790bda024c0168005059e0454015812e817b35d462a402b800a00ac07d821b0265024e3bb9467130d00060048195000a0c9c04980c10ef61dcc05e8001016a033c0d6859b0b321644003931b28fa0e6428a40cf864e000405a8027012e11e401680e9064e000405a800901821dcc00280bd069a1dec013841105920ed408280cf07420d8a067c36f07360c5c2d0803e800300240608773000a))) (q (ReplayFast.packedGroup 6 0xe2c16987b5033e00a2006d7b1129100162fe85f1000a13f42818451019200340e2819f0002069c00d80211781006e00080030392025c0cf85f1003616bc04c82fb0f6a06fc154401b80020dbc0e48097003e052c8b285b9026e39c400d8e6e803f05f4973819f195216e48b292032dba0e2c42f400d800a17c42fe8503019213f400181c9012e067c0c59629095212d425b800105a61df4016824701ee512404198ff05f645bc0a5885f2429001600080050716000c0e485f104ba091c16982d9001a07143be94492996221c19b81ae801b096c12e81c9068615dc0e5857100ae111a002c19f0c0217fc2f8839504ea0fac18481310446001417d80af291a0b4c20b4005833e00744cf82cb082e0012001c0030013096c00040038012000c0e281b50071000e00f800d001207240cf81cb03f20204011844f08ae11541a1800b0ade000c443802501ee01eca5380f1047e2472012c00b0392025c0cf8025134644142c190ee80070dbc0e4819f072a000c3499729122e5fb41524025810217ec98d82f10451008e0e580810392025c0cf89190046123c005910513460e743ea84a72311008e0cf8bc1000200861698170803f003400481c9039607e446e83c5089e03ac0c58773109a007c28890ef220a05dc811401fa3de458c0bb904e8023067c07b800f85a60002006c25d000100260e4819f087205a41a7834906ae0024007800d00220e24a8e80178e160002009c19f1345004612e8070801b067c0e48169069e0d241ab8009001e021c006825d08f1003e0e486e306d900361c68009839200340078009089e4e540e5400d801a003e0da84e8801b067c0e48669087217c40e5807f0dd24fac012848705264862004c1c9033e17c42fd85730376031a002c6010bfe029a001c4e51cb900060188003000201c40c54001800600442258003001a004c3be8723000a003c167801706de000400483b706be015436a4009800600340098005001e0e6c1cc841105d2005c0088009032e0b3c011800101b643a487390e521aa144429190b31a160aec11890d88027001400882c30013005c009800f07360e6417480050822000c0068321030617e40a182cf0042002400f802386221e44a3782b7325e1df2004c01300060c840048096803f004c0018321001a1684c4880c08023003c1cd839905d200142088003001a17f42ff8601033e072497c818b0022045400f80230392001401080928047072404b800f073600141cc84110c020ba42ff92f9033e0022010c2bd005d007e0008017001a001406f989101860aec2d040118002067c0e4800f073600141cc84110c02005c006801101be624415a80d300b2030a008c00500260034001800f073210441cd82e9002e18042ff92f90002004400f80db031607243b682b7057a1e440108703096e03f40548d0a8043000c01d401f83921df402984d906d9005e002800f0736000c00087e101de09fc49283ed0ece036c9918895056a062c02980b52431003e0018013000a005c0cb819f082a008400f8023041a0ba401387e1028e0774007827f124a0fb434780610b2a0642013c023000a004c0018017059e067c0108001004e2d3403b8be51a26331467a861b0ec9009e00280010026005c20a8003033e00841678023041a136c1c1808f1c7a306c6a78e2b094a41ac9d6812301be215c0e1955d08f6051418c81848047000c8e5401f8006004c00b819f144e136a00bc0030026062c0168a270002004c001818b005a01c41908017087203741d182850e61005e001818b00260c8400b9891016a008c10691bd2376143487e4017803e004c001818b005a0c840068005025e1a6c208803f2ad62f6c00b82c50dde525c02f401f8002004c001818b005a01c41398321001a0014555857b025e00fc162812927864bec9dd804f2431000e0068013000200140138003003e00dc0e481ad006a0b9c0f084db03f217dc0b695a110e20df402293c3282e090cca897c1008100de00f8003004e069c0068013000a025c01b8043007e072c1628071005a013410d821d00b655ac47485c1268a017c09492fb12e6014202fc75912e60caa02dc043000a013410d801f001a009c001803f039601c41628411006e025c000843901ba059c19297c101960146a0b8008809b007c00680270006010c01f81cb00e200dc17480050822069c00093ed06ca10e406e88e9268a6422021c01f004e04bc4244037803e000c013800d006e072c0fc803f292a1d7c1bb4037803e00040098071008600b200fc003004e624400f8037007e1dcc0294037804e0a1400f8731012e000c10687d302a6457a011c005082255ac5ed98570b1e1e1c087401f804e62441428085000600040d38013000a07240d6807d006a0b9c26d830530fe1834bfe80b92816612c465804d020e0ecc250847d320a1e4cb9682da8007001416780130002009c00f82e7012e003400280090006071401187790ee600bc2d0955b016100be15d934700a5008e0008013314e12dc1314003803e009c00982e7012e0024001868f07360e6417480050822003418282dd2ef60454017836d004655540e5402f8026007c17380030d1e0034481977b073212fc1aa97752ee61684288850d095a1dcc8f3401f86de0004013800d01d6007c06d802f035201c40f0831d012e00dc004808f00a2) (q (ReplayFast.packedGroup 6 0x1cac1c9402180120064250800d00ce10640008e7f1cde32dc28e879725aa37944578435313a0b6400e401980160024006802118860e1419a80188043000c0068009001600841c881450826081406f985300ce00040118c35070a35a44b38e57001e501407a402388261864259851b0f7a008c605838b05d227cc9c08bfd04025924c9097c917e5008e19a81d7324100866228e7f1ce20cd44f88de6802b046c26b98810029007e0a1967d03c216442cc859b0006001c006800126a20ea41b48f530716182c3da80b723ee05648814017801a019c2ec826910d2116a009c003000e028c22c400b80020b64006800b00260ff400b80bf258a62742ef8621115e22d45df896510760244c668806802f00240068d7716c629bc69b8017304234ba00bc2e900020e2c00689f3086a5c2463389552cfa09a40334013978235e473f80910c4241ac96292c701be12841438db08017000c26d81cf001639c4091861b06ba003c6d8400b8006073c00683fd001639bc32a8d688017000c1fe84db0002048c30d835d258a0b4c697400980060014006800b0026073c6088009002e186c70a87651a85005e7038e091a7e18843b2401380020b640028b910016004c1d4800b000a130c862401381221e54066400b80061064002800d02ae05cc7098e1517220ff40098e05096636ec1f582230176002c0d68091002e4b2c6a1989d116a20ec1d4810c802f381400d8dfe8017007c0028b910832002c00484ce8017000c010800d00ce00140ab8e1517221f4c00587c302e6106400985d9002e384c70284b31b7609d4095861907fa2a34000822b12ce37fcb968ab3280a1c9c40c809f12465a7c829402180060034033800502ae38545c887d300161efc3e181730832004c2ec8e131c0a12cc6dd8275023e18641fe8a8d011a00246a18967313a5cb455988b10f321c9c47287f100f222f424d401f800600140068e1302ae38545c88419002638142598dbb04ea047c1fe83d502e616cc000841f10a222cc048847b035a061c03381452dba2d0c16c82d48027000c0ab8173039e06dcb94811d012205941ca91bb209200f4126400580620012008c375005610c2002c00d000a38f45cd8e3f0022306c37c83e1012e07847158207275a214c42b896508f6004c0a18e230a960b5c359401b81220f5c24b80228027000c2018173006a16cc04883af0c8e2012008c0051c7e2e6c0068e3d02ae00446e297291c56624c04b803501220ea45cd904f008e01240e69162802328fc415809703c238aa002c00d000a2efc5e09821001e2dd2002c00306f200140f083f706620034009815702e600d42d98091002239c473783d510a20bfc08f8ca904ea01241ca90488023000c048815702e616cc1bc83f7001a055400892cb003637946bb827507a2127a00dc37907ee05541ea861910a213dc08f827503ad0046001809102ae05cc2d9800d0022398c6e883d5093e09d2009c379000a07841fb800d000208acc82801b002e00d4173860d318e004c00f88af116226dc323882112ca4b6c4e98c43185a587c06b84f70a461f0435582c723e1006e00281e10036050c010402385a2473a010c091001a64141bc83f706620004009801f079626dc0348c2d04f60b645f9401f986a5fb472b401b80060244006990506f200140f08331000205cc2d98069003630d453882d91ad1006e00181730b6602441bc800d320a631c459847b031205240a288b125b60fdc428811f000a07841988069000218644db882b30122f4c6058793038e0eec1d88ca6802739c44db8c44800b0cc4006800100ce1f4c37c82151092002c1bc8013054a29c40024013800600340338331109205341bc82150df2055c0b985b31dbe22cc23d81eb030e073c08f8e7104ea239c6f34011892e0be4827400d8006051c0d38182800700c400780130022003c00181a72221000e0018009001a006c00ecd4f1aee1bdc697401b8006067c2a488a2801b38fc00180090a9235e2004c2d90001001616c8d788007067c65c819f192e000c004819f039217fc062818b000a403cb2683f326563d6401980ad01c2128c07f4005833e00140004009833e325c0cf8001034e001665b982105a631da001c19f192e2ce43ee80030392025c31b8bd3000200140d38065196d00160cf81c9018a062c00281b501220ea4134904f272a06e2002c18b0b6606340cf86370bfa17c4654853130e21abc42e843f2de6328c00684fc8007067c1b78003000a0024654801b003a2f4c64b83fd136d006e0cf8cb9001300242d9800500060dbc0e4809700362f040a58e3f188a3ffc738401b801216cc00d800500060dbc0e48097005a1024b7e98af25aa600c1034009833e00140c581a706de002465b8c97009632e2004c01d033e00140c581a700060024c74800106de072404b814b2d8e039c96a8867115e25bc071838b037e4434334916a803b067c002836f0c6e2ce45cd8b2701ce07b2004c01b002e001400080090392240cbbd9349294e159c00e949d2431002600d8009002e072a00dc1c9000617640c5801b028204d4c9a808b0eea0ac200dc1c9003d00160e48003000a1764000801b003f06741ff401b8392176412d838903961204c944005800a1de4002800d8002067c8fd876d05a6484407b816a800b000c002800d0392067c0b486690002) (ReplayFast.packedGroup 5 0x600240058001039e024400a4001800e00c40028df3000e00c4000967d001e325a000c007006238ac71f800d1c7a002c004800100ce239c6e2833507160ba464b97d71145003e0048157006a59f4005809101ce0ea482784d72205002e00380311735002600380311736001c0188c1b001200c4003800d1c790026001800d000a001c0188df3000200240c982dd001607d41c580db0daa42fc863817902fe0ab40c090b9001e405404d80dc8013001c0188009040e001400380311be60024007985d10a6259400680070062002c1748001071622ac0fa8723009e353c2a58e230a021acc34a9708801f6174429800d000a001c0188df300160ba4000838b116e5e443c9961706f60ec40f78e3f1a9e572c05f8c9705c642d2005c13d08761ed445291428013000c2d98621001a001400380311be6073c0db809100ce002c6e28217024214ec4258861030a0024205400b800606dc0e7800a801305141c84007800600240078193039e06dc0088091000e002e00b800305d200041c581cf032606dc006806711520ec42168268800f000c00781cf0022024400a8193036e04740068067000e002c00c801304d2159cca0891903360f22009c003032615a42b581cf06b2004c8ca91df23d244ec1808497180d0066001800f039e00440488193036e005a00ac003039e064c0db8007002e000c2ad856b02590046001800f039e064c0db800d00ce002c004800101d609a40088b27259634e400a8b3900ba0b4c5ba401588261b42008c00f00160462007c00300160024000800f01d6136c0a182dd03061764b3e801f0752477c00c838b05d2004400a8b12802317641f5827500220a9c49e80a08033000c00784db001203ac16e85d9075259f400687b5037e47da007c00f0036002400680190f6a59f40df8035075247da00dc00b001a00643da81570286049c616852323ed0066004800f2cfa002c006800107160ba400c801b006a02446218e7f196e0facbeb82231b5e02ec07280888037055c62140198012003cb3e82e900020e2c005801917a632e40ab83eb04ea5fc401a8007003a608463b401980120ba4000838b001e002c00c815707d609d4bf880350446001c04880bb003600746d8937d01ca20a200ec2e900020e2c10880e111964fb200dc0010012002c00c83eb044602ec0078157006a0ba41c58419001a5f5c37b801b2596152400e401b9b42006c6ce401985d20e2c62297d70dee2ff2007c00b001200340008067003200840078c4517a6008c37b8c0b086a2ff2007c02107aa0064007402393e21462007c00d00ce000c0ab8183001e1dcc07b89a32216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37865 : (runProg 6 (evenMask 217) (s37865,get4 s37865 0) p37865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h64 h72 h76 h80 h88 h103 h104 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3229,Z6664,(R u1 Z3 1)⟩,⟨Z936,Z4231,(R (R Z7470 u16 16) u80 80),Z936⟩,⟨(R u29 Z1565 29),(R Z5114 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),(R Z5679 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3527,Z6837,(R u65 Z130 65)⟩,⟨Z1113,(R (R Z4460 u60 60) u124 124),Z7735,Z1113⟩,⟨Z1820,(R (R Z5244 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2505 49),Z5874,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3738,(R (R Z7073 u16 16) u80 80),(R u8 Z360 8)⟩,⟨Z1327,(R Z4706 u127 127),Z1327,Z1327⟩,⟨(R Z1973 u104 104),(R (R Z5379 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6176 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z585,(R Z4070 u76 76),Z7346,Z585⟩,⟨Z1427,(R Z4984 u76 76),Z1427,Z1427⟩,⟨Z2198,Z5516,Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z6368,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3328,Z6732,(R u65 Z26 65)⟩,⟨Z983,Z4275,(R Z7500 u64 64),Z983⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5152,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2339 45),Z5720,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3581,Z6863,(R Z190 u72 72)⟩,⟨Z1138,Z4527,(R Z7795 u64 64),Z1138⟩,⟨Z1836,Z5280,Z1836,Z1836⟩,⟨Z2522,Z5996,Z2522,Z2522⟩⟩,⟨⟨Z471,Z3793,Z7124,Z471⟩,⟨Z1352,(R Z4912 u76 76),Z1352,Z1352⟩,⟨(R u39 Z2032 39),(R Z5411 u127 127),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2731,Z6240,Z2731,Z2731⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4109 u60 60) u76 76) u124 124),(R (R Z7408 u16 16) u80 80),(R Z693 u16 16)⟩,⟨(R u29 Z1471 29),(R (R (R Z5018 u60 60) u76 76) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,(R (R Z5569 u60 60) u124 124),Z2231,Z2231⟩,⟨(R Z2970 u60 60),Z6436,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3410,Z6772,(R u1 Z43 1)⟩,⟨(R u88 Z1016 88),Z4318,Z7582,(R u88 Z1016 88)⟩,⟨Z1723,(R Z5186 u127 127),Z1723,Z1723⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5752 u127 127),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3635,(R (R Z6936 u16 16) u80 80),(R u8 Z262 8)⟩,⟨(R u88 Z1183 88),Z4563,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1867 u104 104),Z5320,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2554 113),Z6036,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z510,Z3845,(R (R Z7197 u16 16) u80 80),Z510⟩,⟨Z1380,(R Z4938 u76 76),Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z5449,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2770,(R (R Z6307 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z767,Z4152,(R (R Z7438 u16 16) u80 80),Z767⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5055 u60 60) u76 76) u124 124) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2253,Z5601,Z2253,Z2253⟩,⟨Z3012,Z6544,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,Z6795,(R u1 Z91 1)⟩,⟨Z1035,Z4386,Z7703,Z1035⟩,⟨Z1761,Z5211,Z1761,Z1761⟩,⟨Z2467,(R (R Z5808 u60 60) u124 124),Z2467,Z2467⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z3688,(R Z7010 u104 104),(R u39 (R u8 Z304 8) 39)⟩,⟨Z1254,Z4616,Z1254,Z1254⟩,⟨Z1941,(R (R Z5349 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u113 Z2603 113),Z6096,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z557,Z3878,(R (R Z7298 u16 16) u80 80),Z557⟩,⟨Z1406,(R Z4961 u76 76),Z1406,Z1406⟩,⟨Z2171,(R (R Z5478 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u39 Z2807 39),(R (R Z6330 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z894,Z4190,(R (R Z7454 u16 16) u80 80),Z894⟩,⟨(R u29 Z1510 29),Z5081,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2298 45),Z5645,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6606 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3237,Z6680,(R u1 Z9 1)⟩,⟨Z958,(R (R Z4243 u60 60) u124 124),(R (R Z7477 u16 16) u80 80),Z958⟩,⟨(R u29 Z1569 29),Z5122,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2326 109),(R Z5692 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z147 8),Z3533,Z6841,(R u8 Z147 8)⟩,⟨(R Z1118 u24 24),Z4472,(R Z7743 u104 104),(R Z1118 u24 24)⟩,⟨Z1824,(R (R Z5255 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2509 113),Z5956,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3758,(R (R Z7077 u16 16) u80 80),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1336,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1336,Z1336⟩,⟨(R u39 Z1981 39),Z5385,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2666 120),Z6196,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4078 u76 76),(R Z7370 u104 104),(R Z590 u16 16)⟩,⟨Z1440,(R (R Z4990 u76 76) u127 127),Z1440,Z1440⟩,⟨Z2209,(R (R Z5529 u60 60) u124 124),Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z6384,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3337,Z6737,(R u65 Z30 65)⟩,⟨Z988,Z4280,Z7518,Z988⟩,⟨(R u88 Z1643 88),Z5159,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2359 109),Z5733,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z194,Z3591,(R Z6873 u64 64),Z194⟩,⟨Z1160,Z4534,(R Z7805 u104 104),Z1160⟩,⟨Z1846,(R (R Z5295 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u49 Z2526 49),Z6004,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z483,Z3799,(R (R Z7151 u64 64) u104 104),Z483⟩,⟨Z1356,(R Z4919 u76 76),Z1356,Z1356⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5424,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2744,Z6260,Z2744,Z2744⟩⟩,⟨⟨Z715,(R Z4115 u76 76),(R (R Z7413 u16 16) u80 80),Z715⟩,⟨(R u29 Z1475 29),(R (R (R Z5026 u60 60) u76 76) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2237,(R Z5576 u127 127),Z2237,Z2237⟩,⟨Z2989,Z6496,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3430,(R (R Z6782 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u88 Z1021 88),Z4328,(R Z7606 u104 104),(R u88 Z1021 88)⟩,⟨Z1735,Z5193,Z1735,Z1735⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5777,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z282,Z3644,(R (R Z6940 u16 16) u80 80),Z282⟩,⟨Z1200,(R (R Z4579 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5330,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2558 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z518,Z3852,(R Z7240 u104 104),Z518⟩,⟨Z1389,(R Z4946 u76 76),Z1389,Z1389⟩,⟨Z2150,Z5455,Z2150,Z2150⟩,⟨(R u120 Z2775 120),(R (R Z6312 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4163,(R (R Z7442 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),Z5061,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2263 u60 60),Z5612,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3021 u60 60),Z6564,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,(R Z6805 u64 64),(R u1 Z102 1)⟩,⟨(R u29 Z1051 29),(R Z4418 u127 127),(R Z7708 u104 104),(R u29 Z1051 29)⟩,⟨(R u39 Z1770 39),Z5220,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2484 u80 80),(R Z5842 u127 127),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3712,(R Z7033 u64 64),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1281 93),(R (R Z4663 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1947,Z5357,Z1947,Z1947⟩,⟨(R u113 Z2613 113),Z6128,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3882,(R (R Z7303 u16 16) u80 80),(R Z561 u76 76)⟩,⟨Z1410,(R Z4966 u76 76),Z1410,Z1410⟩,⟨Z2176,(R (R Z5491 u60 60) u124 124),Z2176,Z2176⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6340 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z907,Z4202,(R (R Z7458 u16 16) u80 80),Z907⟩,⟨(R u93 Z1531 93),Z5088,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2302 45),Z5653,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3176,(R Z6620 u104 104),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z3310 120),Z6704,(R u1 Z18 1)⟩,⟨Z967,Z4253,(R (R (R Z7485 u16 16) u64 64) u80 80),Z967⟩,⟨(R u93 Z1590 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2331 45),(R Z5701 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z159 8),Z3542,Z6849,(R u8 Z159 8)⟩,⟨(R u88 Z1124 88),(R (R Z4503 u60 60) u124 124),(R Z7769 u104 104),(R u88 Z1124 88)⟩,⟨Z1828,Z5261,Z1828,Z1828⟩,⟨(R u113 Z2513 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z429,Z3762,(R (R (R Z7081 u16 16) u64 64) u80 80),Z429⟩,⟨Z1344,(R Z4732 u127 127),Z1344,Z1344⟩,⟨(R u39 Z1987 39),Z5398,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2688 49),Z6212,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4084 u76 76),(R (R Z7400 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1460 u76 76),(R (R (R Z4999 u60 60) u76 76) u124 124),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2217,Z5537,Z2217,Z2217⟩,⟨Z2942,Z6408,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z6753,Z35⟩,⟨Z993,Z4296,(R Z7538 u64 64),Z993⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5164 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2363 109),Z5738,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3615,Z6890,(R u65 Z227 65)⟩,⟨(R Z1172 u24 24),(R (R Z4543 u60 60) u124 124),(R (R Z7817 u64 64) u104 104),(R Z1172 u24 24)⟩,⟨Z1853,(R Z5302 u127 127),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6016,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,Z3816,(R Z7180 u104 104),Z502⟩,⟨Z1360,(R Z4923 u76 76),Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z5429,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2755 u56 56),Z6284,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z721 u80 80),Z4126,(R (R Z7417 u16 16) u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1484 93),(R (R (R Z5039 u60 60) u76 76) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,(R (R (R Z5585 u60 60) u124 124) u127 127),Z2241,Z2241⟩,⟨(R Z2993 u124 124),Z6512,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3437,(R (R Z6786 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u88 Z1027 88),Z4350,Z7688,(R u88 Z1027 88)⟩,⟨Z1750,Z5199,Z1750,Z1750⟩,⟨(R u109 Z2421 109),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z292,Z3654,(R (R Z6944 u16 16) u80 80),Z292⟩,⟨(R u88 Z1232 88),Z4584,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1924,(R Z5339 u127 127),Z1924,Z1924⟩,⟨(R u49 Z2578 49),Z6068,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z535,Z3861,Z7251,Z535⟩,⟨Z1393,(R (R Z4951 u76 76) u127 127),Z1393,Z1393⟩,⟨Z2157,Z5462,Z2157,Z2157⟩,⟨Z2780,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4170,(R (R Z7446 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5068,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,(R (R Z5622 u60 60) u124 124),Z2273,Z2273⟩,⟨(R (R Z3047 u124 124) u127 127),Z6580,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,Z6811,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4430,Z7712,(R u93 Z1077 93)⟩,⟨Z1801,Z5225,Z1801,Z1801⟩,⟨(R u49 Z2490 49),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3719,Z7057,(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),Z4668,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,Z5366,Z1957,Z1957⟩,⟨(R u113 Z2617 113),Z6144,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z568,Z3886,Z7307,Z568⟩,⟨Z1414,(R Z4972 u76 76),Z1414,Z1414⟩,⟨Z2183,(R Z5498 u127 127),Z2183,Z2183⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z6344 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z924,Z4210,(R (R (R Z7462 u16 16) u80 80) u104 104),Z924⟩,⟨(R u93 Z1535 93),Z5097,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2313 109),Z5658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z6630,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R Z6723 u104 104),(R u65 Z22 65)⟩,⟨Z971,Z4262,Z7490,Z971⟩,⟨Z1606,Z5143,Z1606,Z1606⟩,⟨(R u45 Z2335 45),Z5712,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z177,Z3564,(R Z6857 u104 104),Z177⟩,⟨(R u88 Z1133 88),Z4515,Z7776,(R u88 Z1133 88)⟩,⟨Z1832,(R (R Z5274 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2517 113),Z5978,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,Z7101,(R u65 Z446 65)⟩,⟨Z1348,(R Z4907 u76 76),Z1348,Z1348⟩,⟨(R u39 Z1998 39),Z5403,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2714 113),Z6228,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4094 u76 76),(R (R Z7404 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5007 u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2223,(R (R Z5548 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2963,Z6424,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3394,Z6766,(R u1 Z39 1)⟩,⟨Z1003,Z4308,Z7562,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5177 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),Z5745,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z244,Z3619,(R (R Z6917 u16 16) u80 80),Z244⟩,⟨(R u88 Z1179 88),(R Z4551 u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1860,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1860,Z1860⟩,⟨(R u113 Z2550 113),(R Z6028 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3837,(R (R Z7192 u16 16) u80 80),(R Z506 u76 76)⟩,⟨Z1369,(R (R (R Z4934 u60 60) u76 76) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2110 109),Z5441,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2760 u56 56),(R (R Z6298 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z746 u16 16),Z4142,(R (R Z7434 u16 16) u80 80),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5046 u76 76) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2246,Z5593,Z2246,Z2246⟩,⟨Z2997,Z6528,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R (R Z6790 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1031,(R Z4366 u127 127),(R Z7697 u104 104),Z1031⟩,⟨Z1755,(R Z5207 u127 127),Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),Z5800,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z3677,(R Z6970 u64 64),(R Z296 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4600,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1936,Z5343,Z1936,Z1936⟩,⟨(R u49 Z2589 49),Z6080,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z551,Z3874,(R (R Z7271 u64 64) u104 104),Z551⟩,⟨Z1400,(R Z4955 u76 76),Z1400,Z1400⟩,⟨Z2162,(R Z5472 u127 127),Z2162,Z2162⟩,⟨Z2802,(R (R Z6322 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4180 u60 60) u124 124),(R (R Z7450 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z5073,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z5637 u127 127),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3105,Z6596,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z6830,(R u65 Z126 65)⟩,⟨Z1095,Z4442,(R Z7731 u64 64),Z1095⟩,⟨Z1815,Z5233,Z1815,Z1815⟩,⟨(R u49 Z2496 49),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3729,(R (R Z7068 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1316,(R (R Z4684 u60 60) u124 124),Z1316,Z1316⟩,⟨Z1969,Z5373,Z1969,Z1969⟩,⟨(R (R Z2649 u56 56) u60 60),Z6164,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z575,(R Z4052 u76 76),Z7323,Z575⟩,⟨Z1419,(R (R Z4978 u76 76) u127 127),Z1419,Z1419⟩,⟨Z2187,(R (R (R Z5507 u60 60) u124 124) u127 127),Z2187,Z2187⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6352,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z931,Z4218,(R (R (R Z7466 u16 16) u80 80) u104 104),Z931⟩,⟨(R u29 Z1555 29),Z5108,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2317 109),(R Z5671 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3207,Z6644,Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3232 u64 64),Z6668,(R u1 Z5 1)⟩,⟨Z941,Z4234,(R (R Z7471 u16 16) u80 80),Z941⟩,⟨(R u29 Z1566 29),Z5116,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2322 109),Z5688,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z139,Z3528,(R Z6838 u64 64),Z139⟩,⟨Z1114,(R Z4467 u127 127),(R Z7740 u64 64),Z1114⟩,⟨Z1821,(R Z5246 u127 127),Z1821,Z1821⟩,⟨(R u113 Z2506 113),Z5902,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3739,(R (R (R Z7074 u16 16) u80 80) u104 104),(R u8 Z366 8)⟩,⟨Z1328,(R (R Z4722 u60 60) u124 124),Z1328,Z1328⟩,⟨(R Z1974 u104 104),Z5380,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6180,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4071 u76 76),Z7347,(R Z586 u16 16)⟩,⟨Z1430,(R Z4986 u76 76),Z1430,Z1430⟩,⟨Z2199,(R (R Z5518 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u49 Z2908 49),Z6376,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3331,(R (R Z6733 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z984,Z4276,Z7513,Z984⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5154 u60 60) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2356 109),(R (R Z5722 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3582,(R Z6868 u64 64),(R Z191 u76 76)⟩,⟨Z1140,Z4531,(R Z7797 u104 104),Z1140⟩,⟨Z1837,(R (R Z5282 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2523 49),(R Z5998 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z472,Z3794,Z7126,Z472⟩,⟨Z1353,(R Z4915 u76 76),Z1353,Z1353⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z5415 u60 60) u124 124),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2734,Z6244,Z2734,Z2734⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4110 u60 60) u76 76) u124 124),(R (R Z7409 u16 16) u80 80),(R Z694 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5022 u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2234,Z5570,Z2234,Z2234⟩,⟨Z2978,Z6440,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,(R Z6778 u64 64),(R u1 Z44 1)⟩,⟨Z1017,Z4322,(R Z7587 u64 64),Z1017⟩,⟨Z1730,(R (R Z5190 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u45 Z2394 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3639,(R (R Z6937 u16 16) u80 80),(R u8 Z263 8)⟩,⟨(R u88 Z1184 88),Z4567,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1868,Z5322,Z1868,Z1868⟩,⟨(R u113 Z2555 113),Z6040,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3847,(R (R Z7199 u16 16) u80 80),(R Z511 u76 76)⟩,⟨Z1381,(R Z4939 u76 76),Z1381,Z1381⟩,⟨(R u109 Z2128 109),(R (R Z5451 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2771 120),(R (R Z6308 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4154,(R (R Z7439 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5056 u76 76) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2255,Z5603,Z2255,Z2255⟩,⟨Z3016,Z6548,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,Z6797,(R u1 Z92 1)⟩,⟨Z1039,Z4402,(R Z7704 u64 64),Z1039⟩,⟨Z1762,Z5213,Z1762,Z1762⟩,⟨Z2473,(R (R Z5814 u60 60) u124 124),Z2473,Z2473⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z3707,(R Z7011 u104 104),(R u39 (R u8 Z307 8) 39)⟩,⟨(R u29 Z1255 29),(R Z4620 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,Z5352,Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z558,Z3879,(R (R (R Z7299 u16 16) u80 80) u104 104),Z558⟩,⟨Z1407,(R (R (R Z4963 u60 60) u76 76) u124 124),Z1407,Z1407⟩,⟨Z2173,Z5479,Z2173,Z2173⟩,⟨(R Z2809 u56 56),(R (R Z6332 u16 16) u80 80),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z895,Z4191,(R (R Z7455 u16 16) u80 80),Z895⟩,⟨(R u93 Z1527 93),Z5083,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),(R Z5646 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6608 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z3304 120),Z6692,(R u1 Z10 1)⟩,⟨Z959,(R (R Z4244 u60 60) u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),Z959⟩,⟨(R u93 Z1580 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2328 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u8 Z148 8),Z3536,Z6842,(R u8 Z148 8)⟩,⟨(R Z1119 u24 24),Z4494,(R (R Z7747 u64 64) u104 104),(R Z1119 u24 24)⟩,⟨Z1825,Z5256,Z1825,Z1825⟩,⟨(R u113 Z2510 113),Z5960,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3759,(R (R Z7078 u16 16) u80 80),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1341,(R (R (R Z4727 u60 60) u124 124) u127 127),Z1341,Z1341⟩,⟨(R u39 Z1983 39),(R (R Z5387 u60 60) u124 124),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2673 120),Z6200,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4079 u76 76),(R (R Z7376 u64 64) u104 104),(R Z591 u16 16)⟩,⟨Z1441,(R Z4991 u76 76),Z1441,Z1441⟩,⟨Z2210,(R Z5531 u127 127),Z2210,Z2210⟩,⟨(R u113 Z2928 113),Z6388,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3339,Z6742,(R u65 Z31 65)⟩,⟨Z989,Z4288,(R Z7521 u64 64),Z989⟩,⟨(R u88 Z1650 88),Z5160,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2360 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3595,(R Z6882 u64 64),(R u1 Z195 1)⟩,⟨Z1161,Z4535,(R (R Z7807 u64 64) u104 104),Z1161⟩,⟨Z1847,Z5296,Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6006,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z491,Z3800,(R Z7157 u64 64),Z491⟩,⟨Z1357,(R (R Z4920 u76 76) u127 127),Z1357,Z1357⟩,⟨(R u8 Z2043 8),Z5425,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2752,(R Z6264 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R Z718 u80 80),(R Z4116 u76 76),(R (R Z7414 u16 16) u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1476 29),(R Z5027 u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2238,(R (R Z5578 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2990,Z6500,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3433,(R (R Z6783 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u88 Z1022 88),Z4332,(R (R Z7611 u64 64) u104 104),(R u88 Z1022 88)⟩,⟨Z1736,Z5194,Z1736,Z1736⟩,⟨(R u45 Z2398 45),(R Z5778 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z283,Z3649,(R (R Z6941 u16 16) u80 80),Z283⟩,⟨(R u88 Z1228 88),(R (R Z4580 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u109 Z1905 109),Z5335,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,Z6052,Z2575,Z2575⟩⟩,⟨⟨Z519,Z3854,Z7241,Z519⟩,⟨Z1390,(R Z4947 u76 76),Z1390,Z1390⟩,⟨Z2151,Z5458,Z2151,Z2151⟩,⟨(R u120 Z2776 120),(R (R Z6313 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z776,Z4164,(R (R (R Z7443 u16 16) u64 64) u80 80),Z776⟩,⟨(R u93 Z1499 93),Z5062,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2266 u60 60),(R (R Z5614 u60 60) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3023 u60 60),(R Z6568 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3488,Z6807,(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z4422,(R Z7709 u104 104),(R u29 Z1057 29)⟩,⟨Z1789,(R Z5221 u127 127),Z1789,Z1789⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5844 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u39 Z320 39),Z3713,(R (R Z7038 u16 16) u80 80),(R u39 Z320 39)⟩,⟨(R u93 Z1286 93),(R (R Z4664 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,Z5358,Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z6132,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3883,(R (R Z7304 u16 16) u80 80),(R Z562 u76 76)⟩,⟨Z1411,(R Z4967 u76 76),Z1411,Z1411⟩,⟨Z2177,Z5492,Z2177,Z2177⟩,⟨(R u120 Z2867 120),(R (R Z6341 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z908,Z4203,(R (R Z7459 u16 16) u80 80),Z908⟩,⟨(R u93 Z1532 93),Z5090,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),Z5654,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3180 u64 64),(R Z6624 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3313 u124 124) u127 127),(R Z6712 u64 64),(R u65 Z19 65)⟩,⟨Z968,Z4254,(R (R Z7486 u16 16) u80 80),Z968⟩,⟨(R u93 Z1591 93),(R Z5137 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2332 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3543,Z6850,(R u8 Z160 8)⟩,⟨(R u88 Z1125 88),(R (R Z4504 u60 60) u124 124),(R Z7770 u104 104),(R u88 Z1125 88)⟩,⟨Z1829,Z5262,Z1829,Z1829⟩,⟨(R u113 Z2514 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,Z7082,(R u65 Z434 65)⟩,⟨Z1345,(R Z4904 u76 76),Z1345,Z1345⟩,⟨(R u39 Z1989 39),(R (R Z5400 u60 60) u124 124),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2694 49),Z6216,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4086 u76 76),(R (R Z7401 u16 16) u80 80),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1461 u124 124),(R Z5000 u76 76),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2218,(R (R Z5539 u60 60) u124 124),Z2218,Z2218⟩,⟨Z2946,Z6412,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R Z6756 u104 104),(R u1 Z36 1)⟩,⟨Z997,(R (R Z4302 u60 60) u124 124),Z7546,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5173,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2364 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R Z6900 u64 64),(R u65 Z232 65)⟩,⟨(R u88 Z1175 88),(R (R Z4544 u60 60) u124 124),(R Z7822 u64 64),(R u88 Z1175 88)⟩,⟨Z1854,(R (R Z5304 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2531 49),Z6020,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z503,Z3818,Z7181,Z503⟩,⟨Z1362,(R Z4928 u76 76),Z1362,Z1362⟩,⟨(R u45 Z2089 45),Z5433,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2756 u56 56),Z6288,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z722,Z4130,(R (R Z7419 u16 16) u80 80),Z722⟩,⟨(R u93 Z1485 93),(R Z5040 u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2242,(R Z5586 u127 127),Z2242,Z2242⟩,⟨(R Z2994 u124 124),Z6516,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R (R Z6787 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u88 Z1028 88),(R (R Z4358 u60 60) u124 124),(R Z7689 u104 104),(R u88 Z1028 88)⟩,⟨Z1751,Z5203,Z1751,Z1751⟩,⟨Z2435,(R Z5788 u127 127),Z2435,Z2435⟩⟩,⟨⟨Z293,Z3656,(R (R (R Z6945 u16 16) u64 64) u80 80),Z293⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4587 u127 127),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1925,Z5340,Z1925,Z1925⟩,⟨(R u49 Z2579 49),(R Z6072 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z536,Z3866,Z7259,Z536⟩,⟨Z1394,(R Z4952 u76 76),Z1394,Z1394⟩,⟨Z2158,(R Z5463 u127 127),Z2158,Z2158⟩,⟨Z2785,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4177 u60 60) u124 124),(R (R Z7447 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2279,(R Z5624 u127 127),Z2279,Z2279⟩,⟨(R (R Z3048 u124 124) u127 127),Z6584,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,Z6812,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4431,Z7716,(R u93 Z1082 93)⟩,⟨(R Z1812 u103 103),Z5229,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2491 49),(R Z5852 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3722,(R Z7060 u104 104),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R Z4671 u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1960,Z5368,Z1960,Z1960⟩,⟨Z2626,Z6148,Z2626,Z2626⟩⟩,⟨⟨Z569,(R (R Z3963 u60 60) u124 124),Z7309,Z569⟩,⟨Z1415,(R Z4974 u76 76),Z1415,Z1415⟩,⟨Z2184,(R (R Z5500 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z926,Z4211,(R (R (R Z7463 u16 16) u80 80) u104 104),Z926⟩,⟨(R u93 Z1536 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2314 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3195,Z6632,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z6724,(R u65 Z23 65)⟩,⟨Z979,Z4266,Z7492,Z979⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5145 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2336 45),(R (R Z5714 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z183,Z3566,(R Z6858 u104 104),Z183⟩,⟨(R u88 Z1134 88),Z4518,(R Z7781 u64 64),(R u88 Z1134 88)⟩,⟨Z1833,(R Z5276 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z5980,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3769,Z7119,(R u65 Z447 65)⟩,⟨Z1349,(R Z4908 u76 76),Z1349,Z1349⟩,⟨(R u39 Z1999 39),(R (R Z5405 u60 60) u124 124),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2719 113),(R (R Z6233 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4095 u76 76),(R (R Z7405 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R (R Z5009 u60 60) u76 76) u124 124),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2224,Z5552,Z2224,Z2224⟩,⟨Z2964,Z6426,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,Z6768,(R u1 Z40 1)⟩,⟨Z1004,(R Z4310 u127 127),Z7579,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5180 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5746 u127 127),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z247,Z3620,(R (R Z6932 u16 16) u80 80),Z247⟩,⟨(R u88 Z1180 88),Z4555,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1864,(R Z5312 u127 127),Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z6032,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3841,(R (R Z7193 u16 16) u80 80),(R Z507 u76 76)⟩,⟨Z1370,(R Z4935 u76 76),Z1370,Z1370⟩,⟨(R u109 Z2115 109),(R Z5442 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2762 120),(R (R Z6300 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4146,(R (R Z7435 u16 16) u80 80),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R Z5048 u60 60) u76 76) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2247,(R (R Z5595 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z2998 u124 124),Z6536,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3456,(R (R Z6791 u16 16) u80 80),Z88⟩,⟨(R u88 Z1032 88),Z4370,Z7698,(R u88 Z1032 88)⟩,⟨Z1756,Z5208,Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5801 u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z297 u72 72),Z3680,(R Z6984 u104 104),(R Z297 u72 72)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4604,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1937,Z5345,Z1937,Z1937⟩,⟨(R u49 Z2590 49),Z6084,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z554,Z3875,(R (R Z7293 u16 16) u80 80),Z554⟩,⟨Z1401,(R Z4957 u76 76),Z1401,Z1401⟩,⟨Z2164,Z5474,Z2164,Z2164⟩,⟨(R u39 Z2803 39),(R (R Z6324 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4184,(R (R Z7451 u16 16) u80 80),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),Z5075,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5640 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6600 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R Z6831 u104 104),(R u65 Z127 65)⟩,⟨Z1101,Z4450,(R Z7732 u64 64),Z1101⟩,⟨(R Z1817 u103 103),(R Z5234 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2499 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3733,(R (R Z7069 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1321,(R (R Z4698 u60 60) u124 124),Z1321,Z1321⟩,⟨Z1970,Z5375,Z1970,Z1970⟩,⟨(R (R Z2650 u56 56) u60 60),Z6172,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z579,(R Z4055 u76 76),Z7326,Z579⟩,⟨Z1421,(R Z4979 u76 76),Z1421,Z1421⟩,⟨Z2188,(R Z5508 u127 127),Z2188,Z2188⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6360,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z932,Z4219,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z932⟩,⟨(R u29 Z1556 29),Z5110,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2318 109),Z5674,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3208,Z6648,Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3234 u64 64),(R Z6672 u64 64),(R u1 Z6 1)⟩,⟨Z953,(R (R Z4241 u60 60) u124 124),(R (R Z7472 u16 16) u80 80),Z953⟩,⟨(R u29 Z1567 29),Z5117,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2323 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z141,Z3530,Z6839,Z141⟩,⟨(R Z1116 u24 24),Z4469,(R Z7741 u104 104),(R Z1116 u24 24)⟩,⟨Z1822,Z5249,Z1822,Z1822⟩,⟨(R u113 Z2507 113),(R Z5922 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3741,(R (R Z7075 u16 16) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1330,(R (R Z4723 u60 60) u124 124),Z1330,Z1330⟩,⟨Z1975,(R Z5381 u127 127),Z1975,Z1975⟩,⟨(R u120 Z2660 120),Z6184,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4074 u76 76),Z7351,(R Z587 u16 16)⟩,⟨(R Z1437 u60 60),(R (R (R Z4988 u60 60) u76 76) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2203,Z5526,Z2203,Z2203⟩,⟨Z2916,Z6378,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3333,Z6734,(R u65 Z28 65)⟩,⟨Z985,Z4277,Z7515,Z985⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5156 u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2357 109),(R Z5724 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3585,Z6870,(R (R Z192 u72 72) u76 76)⟩,⟨Z1146,Z4532,(R (R Z7802 u64 64) u104 104),Z1146⟩,⟨Z1838,(R Z5284 u127 127),Z1838,Z1838⟩,⟨(R u49 Z2524 49),(R Z6000 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z475,Z3795,(R Z7137 u104 104),Z475⟩,⟨Z1354,(R Z4916 u76 76),Z1354,Z1354⟩,⟨(R u39 Z2035 39),(R (R (R Z5416 u60 60) u124 124) u127 127),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2742,Z6252,Z2742,Z2742⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4111 u60 60) u76 76) u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5023 u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,(R Z5571 u127 127),Z2235,Z2235⟩,⟨Z2979,Z6444,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3422,(R (R Z6779 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1018,Z4326,Z7599,Z1018⟩,⟨Z1733,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1733,Z1733⟩,⟨(R u45 Z2395 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z267,Z3641,(R (R (R Z6938 u16 16) u80 80) u104 104),Z267⟩,⟨Z1186,Z4568,Z1186,Z1186⟩,⟨(R Z1869 u104 104),(R (R Z5324 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2556 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,Z3848,(R (R Z7200 u16 16) u80 80),Z512⟩,⟨Z1383,(R Z4940 u76 76),Z1383,Z1383⟩,⟨Z2133,Z5452,Z2133,Z2133⟩,⟨(R u120 Z2772 120),(R (R Z6309 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4156,(R (R Z7440 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z5057,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2257,(R (R Z5605 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3017,Z6552,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3464,Z6799,(R u1 Z99 1)⟩,⟨Z1042,(R (R Z4410 u60 60) u124 124),(R Z7705 u104 104),Z1042⟩,⟨Z1763,Z5217,Z1763,Z1763⟩,⟨(R Z2482 u104 104),(R (R (R Z5815 u60 60) u124 124) u127 127),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u8 Z308 8),Z3708,(R (R Z7015 u64 64) u104 104),(R u8 Z308 8)⟩,⟨(R u29 Z1261 29),Z4656,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1945,Z5353,Z1945,Z1945⟩,⟨(R u113 Z2605 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3880,(R (R Z7300 u16 16) u80 80),(R Z559 u76 76)⟩,⟨Z1408,(R Z4964 u76 76),Z1408,Z1408⟩,⟨Z2174,(R Z5480 u127 127),Z2174,Z2174⟩,⟨(R u120 Z2817 120),(R (R Z6336 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z901,Z4194,(R (R Z7456 u16 16) u80 80),Z901⟩,⟨(R u93 Z1529 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2300 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6612 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z3305 120),Z6696,(R u1 Z11 1)⟩,⟨Z960,Z4247,(R (R Z7481 u16 16) u80 80),Z960⟩,⟨(R u93 Z1581 93),Z5127,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2329,(R Z5697 u127 127),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z152 8),Z3538,(R Z6847 u64 64),(R u8 Z152 8)⟩,⟨(R Z1121 u24 24),(R (R Z4501 u60 60) u124 124),Z7748,(R Z1121 u24 24)⟩,⟨Z1826,(R Z5257 u127 127),Z1826,Z1826⟩,⟨(R u113 Z2511 113),Z5964,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3760,(R (R Z7079 u16 16) u80 80),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1342,(R (R (R Z4728 u60 60) u124 124) u127 127),Z1342,Z1342⟩,⟨(R u39 Z1984 39),Z5388,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2678 u124 124),(R Z6204 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4080 u76 76),(R Z7382 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1444,(R Z4993 u76 76),Z1444,Z1444⟩,⟨Z2211,Z5533,Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z6392,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z6748,(R u65 Z32 65)⟩,⟨Z991,Z4290,Z7527,Z991⟩,⟨(R Z1655 u80 80),(R (R Z5162 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2361 109),Z5736,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R Z6883 u64 64),(R u65 Z221 65)⟩,⟨Z1167,Z4536,(R (R Z7811 u64 64) u104 104),Z1167⟩,⟨Z1848,(R Z5297 u127 127),Z1848,Z1848⟩,⟨(R u49 Z2528 49),Z6008,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z492,Z3811,(R (R Z7173 u16 16) u80 80),Z492⟩,⟨Z1358,(R Z4921 u76 76),Z1358,Z1358⟩,⟨(R u8 Z2045 8),Z5426,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2753,Z6268,Z2753,Z2753⟩⟩,⟨⟨(R Z719 u80 80),Z4122,(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z719 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5028 u76 76) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,(R Z5580 u127 127),Z2239,Z2239⟩,⟨Z2991,(R Z6504 u104 104),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3434,(R (R Z6784 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1023,Z4334,Z7612,Z1023⟩,⟨Z1737,Z5197,Z1737,Z1737⟩,⟨(R u109 Z2409 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z290,Z3652,(R (R Z6942 u16 16) u80 80),Z290⟩,⟨(R u88 Z1229 88),Z4582,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u109 Z1906 109),(R (R Z5337 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),Z6060,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z3855,Z7245,Z522⟩,⟨Z1391,(R (R (R Z4949 u60 60) u76 76) u124 124),Z1391,Z1391⟩,⟨Z2152,Z5459,Z2152,Z2152⟩,⟨Z2777,(R (R Z6314 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z830,Z4167,(R (R Z7444 u16 16) u80 80),Z830⟩,⟨Z1500,Z5064,Z1500,Z1500⟩,⟨Z2269,Z5615,Z2269,Z2269⟩,⟨Z3045,(R Z6572 u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,Z6809,(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4426,(R Z7710 u104 104),(R u93 Z1070 93)⟩,⟨Z1799,Z5223,Z1799,Z1799⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z5846 u127 127),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z340,Z3716,Z7047,Z340⟩,⟨(R u93 Z1287 93),Z4666,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1950,(R (R Z5360 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2615 113),Z6136,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3884,(R (R Z7305 u16 16) u80 80),(R Z563 u76 76)⟩,⟨Z1412,(R Z4968 u76 76),Z1412,Z1412⟩,⟨Z2178,(R Z5493 u127 127),Z2178,Z2178⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z6342 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z920,Z4206,(R (R (R Z7460 u16 16) u64 64) u80 80),Z920⟩,⟨(R u93 Z1533 93),Z5091,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),Z5656,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3181 u64 64),(R (R Z6626 u64 64) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R (R Z6716 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z969,Z4256,(R (R (R Z7487 u16 16) u64 64) u80 80),Z969⟩,⟨(R u93 Z1593 93),Z5139,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z161,Z3559,(R Z6855 u64 64),Z161⟩,⟨Z1127,(R Z4510 u127 127),(R Z7771 u104 104),Z1127⟩,⟨Z1830,Z5263,Z1830,Z1830⟩,⟨(R u113 Z2515 113),Z5974,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,Z7084,(R u65 Z440 65)⟩,⟨Z1346,(R Z4905 u76 76),Z1346,Z1346⟩,⟨(R u39 Z1993 39),Z5401,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2708 113),Z6220,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4087 u76 76),(R (R Z7402 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5001 u76 76) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2219,(R Z5541 u127 127),Z2219,Z2219⟩,⟨Z2952,Z6416,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3392,Z6757,(R u1 Z37 1)⟩,⟨Z998,(R (R Z4304 u60 60) u124 124),Z7553,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5175 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2365 109),(R Z5742 u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R (R Z6902 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u88 Z1177 88),Z4548,(R Z7831 u64 64),(R u88 Z1177 88)⟩,⟨Z1858,(R Z5306 u127 127),Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z6024,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z504,Z3823,(R (R Z7188 u16 16) u80 80),Z504⟩,⟨Z1365,(R Z4931 u76 76),Z1365,Z1365⟩,⟨(R u45 Z2095 45),Z5438,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2757 u56 56),(R (R Z6294 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z724,Z4134,(R (R Z7421 u16 16) u80 80),Z724⟩,⟨(R u93 Z1486 93),(R (R Z5041 u76 76) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2243,Z5587,Z2243,Z2243⟩,⟨(R Z2995 u124 124),Z6520,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R (R Z6788 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1029,(R (R Z4359 u60 60) u124 124),Z7691,Z1029⟩,⟨Z1752,(R (R Z5205 u60 60) u124 124),Z1752,Z1752⟩,⟨(R Z2456 u64 64),Z5797,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z3672,(R Z6958 u64 64),(R Z294 u72 72)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4595,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1930,Z5341,Z1930,Z1930⟩,⟨(R u49 Z2586 49),Z6074,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z537,Z3868,(R Z7264 u64 64),Z537⟩,⟨Z1395,(R Z4953 u76 76),Z1395,Z1395⟩,⟨Z2159,Z5468,Z2159,Z2159⟩,⟨Z2787,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4178 u60 60) u124 124),(R (R Z7448 u16 16) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),Z5071,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2290 u76 76),Z5633,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6588,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R Z6817 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4434,(R Z7717 u64 64),(R u93 Z1083 93)⟩,⟨(R Z1813 u103 103),Z5230,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2492 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3724,Z7061,(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R (R Z4682 u60 60) u124 124),Z1304,Z1304⟩,⟨Z1967,(R (R Z5370 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2628,Z6156,Z2628,Z2628⟩⟩,⟨⟨Z573,(R Z4050 u76 76),Z7314,Z573⟩,⟨Z1416,(R (R (R Z4976 u60 60) u76 76) u124 124),Z1416,Z1416⟩,⟨Z2185,(R Z5502 u127 127),Z2185,Z2185⟩,⟨(R u120 Z2877 120),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z928,Z4212,(R (R (R Z7464 u16 16) u80 80) u104 104),Z928⟩,⟨Z1553,Z5100,Z1553,Z1553⟩,⟨(R u109 Z2315 109),Z5667,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,Z6636,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z6725,(R u65 Z24 65)⟩,⟨Z980,Z4270,Z7494,Z980⟩,⟨(R (R Z1628 u24 24) u64 64),Z5146,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2337 45),(R Z5716 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3572,(R Z6859 u104 104),(R (R Z188 u72 72) u76 76)⟩,⟨(R u88 Z1135 88),Z4519,Z7784,(R u88 Z1135 88)⟩,⟨Z1834,Z5278,Z1834,Z1834⟩,⟨(R u113 Z2519 113),Z5988,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z455,Z3771,(R Z7120 u104 104),Z455⟩,⟨Z1350,(R Z4909 u76 76),Z1350,Z1350⟩,⟨(R u39 Z2001 39),(R Z5407 u127 127),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2720 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z671,(R Z4102 u76 76),(R (R Z7406 u16 16) u80 80),Z671⟩,⟨(R u29 Z1468 29),(R Z5010 u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,(R (R Z5556 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2965,Z6428,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3397,Z6770,(R u1 Z41 1)⟩,⟨Z1005,(R Z4312 u127 127),(R Z7580 u104 104),Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5182 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2385 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u8 Z259 8),Z3632,(R (R Z6933 u16 16) u80 80),(R u8 Z259 8)⟩,⟨(R u88 Z1181 88),Z4556,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1865 u104 104),Z5317,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2552 113),Z6033,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3842,(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z508 u76 76)⟩,⟨Z1375,(R (R Z4936 u76 76) u127 127),Z1375,Z1375⟩,⟨(R u109 Z2116 109),Z5443,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2763 120),(R (R Z6305 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4147,(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5050 u76 76) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2249,(R Z5597 u127 127),Z2249,Z2249⟩,⟨Z2999,(R Z6537 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R (R (R Z6792 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R u88 Z1033 88),Z4374,Z7699,(R u88 Z1033 88)⟩,⟨Z1759,Z5209,Z1759,Z1759⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5804 u60 60) u124 124),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z299 u72 72),Z3682,(R Z6991 u64 64),(R Z299 u72 72)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z4611 u60 60) u124 124),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1938,Z5346,Z1938,Z1938⟩,⟨(R u49 Z2591 49),Z6088,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z555,Z3876,(R (R Z7294 u16 16) u80 80),Z555⟩,⟨Z1403,(R Z4959 u76 76),Z1403,Z1403⟩,⟨Z2165,Z5475,Z2165,Z2165⟩,⟨(R u39 Z2804 39),(R (R Z6326 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4186 u127 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5077,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5642 u127 127),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6602 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,Z6832,(R u65 Z128 65)⟩,⟨Z1102,(R (R Z4458 u60 60) u124 124),(R Z7733 u104 104),Z1102⟩,⟨Z1818,Z5235,Z1818,Z1818⟩,⟨(R u49 Z2500 49),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3735,(R (R Z7071 u16 16) u80 80),(R u8 Z354 8)⟩,⟨Z1322,(R (R Z4699 u60 60) u124 124),Z1322,Z1322⟩,⟨(R Z1971 u104 104),Z5376,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2651 u56 56),(R (R Z6173 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z580,(R Z4058 u76 76),Z7344,Z580⟩,⟨Z1424,(R Z4980 u76 76),Z1424,Z1424⟩,⟨Z2189,Z5511,Z2189,Z2189⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6364,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z933,Z4220,(R (R Z7468 u16 16) u80 80),Z933⟩,⟨(R u29 Z1557 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2319 109),Z5675,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z6656,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3235 u64 64),Z6676,(R u1 Z7 1)⟩,⟨Z957,(R (R Z4242 u60 60) u124 124),(R (R (R Z7473 u16 16) u64 64) u80 80),Z957⟩,⟨(R u29 Z1568 29),Z5118,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2325 109),Z5691,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u8 Z146 8),Z3531,(R Z6840 u104 104),(R u8 Z146 8)⟩,⟨(R Z1117 u24 24),Z4470,(R Z7742 u104 104),(R Z1117 u24 24)⟩,⟨Z1823,Z5253,Z1823,Z1823⟩,⟨(R u113 Z2508 113),Z5938,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3756,(R (R Z7076 u16 16) u80 80),(R (R u8 Z375 8) u16 16)⟩,⟨Z1335,(R (R Z4724 u60 60) u124 124),Z1335,Z1335⟩,⟨(R Z1976 u104 104),Z5383,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2661 120),Z6192,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4075 u76 76),(R Z7352 u64 64),(R Z588 u16 16)⟩,⟨(R Z1439 u60 60),(R Z4989 u76 76),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2205,Z5527,Z2205,Z2205⟩,⟨(R u113 Z2921 113),Z6380,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3335,Z6735,(R u65 Z29 65)⟩,⟨Z986,Z4278,Z7516,Z986⟩,⟨(R u88 Z1637 88),Z5158,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2358 109),Z5732,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3589,Z6871,(R (R Z193 u72 72) u76 76)⟩,⟨Z1148,Z4533,(R Z7803 u104 104),Z1148⟩,⟨Z1840,Z5293,Z1840,Z1840⟩,⟨(R u49 Z2525 49),Z6002,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z478,Z3797,(R Z7150 u104 104),Z478⟩,⟨Z1355,(R (R (R Z4918 u60 60) u76 76) u124 124),Z1355,Z1355⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z5417 u127 127),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2743,Z6256,Z2743,Z2743⟩⟩,⟨⟨Z714,(R (R (R Z4112 u60 60) u76 76) u124 124),(R (R Z7412 u16 16) u80 80),Z714⟩,⟨(R u29 Z1474 29),(R Z5024 u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2236,(R (R Z5574 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2982,(R Z6448 u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3427,(R (R Z6780 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u88 Z1020 88),Z4327,(R Z7604 u64 64),(R u88 Z1020 88)⟩,⟨Z1734,(R Z5192 u127 127),Z1734,Z1734⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5776 u60 60) u124 124),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z281,Z3642,(R (R Z6939 u16 16) u80 80),Z281⟩,⟨Z1193,(R (R Z4578 u60 60) u124 124),Z1193,Z1193⟩,⟨(R Z1870 u104 104),Z5329,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2557 113),(R (R Z6043 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z513,Z3850,(R (R (R Z7201 u16 16) u64 64) u80 80),Z513⟩,⟨Z1388,(R Z4941 u76 76),Z1388,Z1388⟩,⟨Z2136,(R Z5453 u127 127),Z2136,Z2136⟩,⟨(R u120 Z2774 120),(R (R Z6310 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4162,(R (R Z7441 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),Z5058,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2260,Z5611,Z2260,Z2260⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,Z6800,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R (R Z4412 u60 60) u124 124),(R Z7706 u104 104),(R u29 Z1044 29)⟩,⟨Z1765,(R (R Z5219 u60 60) u124 124),Z1765,Z1765⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5840 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3710,(R Z7026 u64 64),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1278,(R (R Z4662 u60 60) u124 124),Z1278,Z1278⟩,⟨Z1946,Z5354,Z1946,Z1946⟩,⟨(R u113 Z2612 113),Z6120,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3881,(R (R Z7301 u16 16) u80 80),(R Z560 u76 76)⟩,⟨Z1409,(R (R Z4965 u76 76) u127 127),Z1409,Z1409⟩,⟨Z2175,Z5489,Z2175,Z2175⟩,⟨(R u120 Z2820 120),(R (R Z6338 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z906,Z4198,(R (R Z7457 u16 16) u80 80),Z906⟩,⟨(R u93 Z1530 93),(R Z5087 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R Z6616 u104 104),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3306,(R Z6700 u64 64),(R u1 Z15 1)⟩,⟨Z962,(R Z4250 u127 127),(R (R Z7484 u16 16) u80 80),Z962⟩,⟨(R u93 Z1582 93),Z5133,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2330 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z158 8),Z3540,(R Z6848 u104 104),(R u8 Z158 8)⟩,⟨(R u88 Z1122 88),(R (R Z4502 u60 60) u124 124),(R Z7753 u64 64),(R u88 Z1122 88)⟩,⟨Z1827,Z5259,Z1827,Z1827⟩,⟨(R u113 Z2512 113),Z5968,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3761,(R (R Z7080 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1343,(R Z4730 u127 127),Z1343,Z1343⟩,⟨(R u39 Z1986 39),(R Z5389 u127 127),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u49 Z2682 49),Z6208,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4082 u76 76),(R (R Z7398 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,(R Z4997 u76 76),Z1450,Z1450⟩,⟨Z2212,Z5535,Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z6396,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R (R Z6749 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z992,Z4294,Z7533,Z992⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5163,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2362 109),(R Z5737 u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3614,(R (R Z6886 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R Z1169 u24 24),(R (R Z4542 u60 60) u124 124),(R (R Z7816 u64 64) u104 104),(R Z1169 u24 24)⟩,⟨Z1852,(R (R Z5300 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2529 49),Z6012,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z495,Z3813,Z7177,Z495⟩,⟨Z1359,(R Z4922 u76 76),Z1359,Z1359⟩,⟨(R u8 Z2048 8),(R (R Z5428 u60 60) u124 124),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2754,Z6272,Z2754,Z2754⟩⟩,⟨⟨(R Z720 u80 80),Z4124,(R (R Z7416 u16 16) u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5037 u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2240,(R (R Z5584 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2992,Z6508,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3436,(R (R (R Z6785 u16 16) u80 80) u104 104),(R u65 Z66 65)⟩,⟨(R u88 Z1026 88),Z4342,(R Z7622 u64 64),(R u88 Z1026 88)⟩,⟨Z1749,Z5198,Z1749,Z1749⟩,⟨(R u109 Z2412 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z291,Z3653,(R (R Z6943 u16 16) u80 80),Z291⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4583,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z1920 u103 103),Z5338,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2577 49),Z6064,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z531,Z3857,Z7248,Z531⟩,⟨Z1392,(R Z4950 u76 76),Z1392,Z1392⟩,⟨Z2156,(R (R Z5461 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2779,(R (R Z6316 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4168,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5066,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2270,(R Z5616 u127 127),Z2270,Z2270⟩,⟨(R (R Z3046 u124 124) u127 127),Z6576,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R Z6810 u104 104),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z4428,(R (R Z7711 u64 64) u104 104),(R u93 Z1076 93)⟩,⟨Z1800,Z5224,Z1800,Z1800⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5850 u60 60) u124 124),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z343,Z3718,(R (R Z7053 u16 16) u80 80),Z343⟩,⟨(R u93 Z1292 93),Z4667,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,Z5364,Z1956,Z1956⟩,⟨(R u113 Z2616 113),(R Z6140 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z567,Z3885,(R (R (R Z7306 u16 16) u64 64) u80 80),Z567⟩,⟨Z1413,(R Z4970 u76 76),Z1413,Z1413⟩,⟨Z2182,(R (R Z5496 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u120 Z2871 120),(R (R Z6343 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z923,Z4207,(R (R (R Z7461 u16 16) u80 80) u104 104),Z923⟩,⟨(R u93 Z1534 93),Z5096,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2312 45),Z5657,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),(R (R Z6628 u64 64) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,Z6720,(R u65 Z21 65)⟩,⟨Z970,Z4258,(R (R (R Z7488 u16 16) u64 64) u80 80),Z970⟩,⟨(R Z1604 u127 127),Z5141,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2334 45),(R Z5707 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z165,Z3563,(R Z6856 u104 104),Z165⟩,⟨(R u88 Z1132 88),(R Z4511 u127 127),(R (R Z7775 u64 64) u104 104),(R u88 Z1132 88)⟩,⟨Z1831,(R (R Z5265 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2516 113),Z5976,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,Z7089,(R u65 Z441 65)⟩,⟨Z1347,(R Z4906 u76 76),Z1347,Z1347⟩,⟨(R u39 Z1996 39),(R Z5402 u127 127),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2713 113),Z6224,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4088 u76 76),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5005 u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2220,Z5545,Z2220,Z2220⟩,⟨Z2956,(R Z6420 u104 104),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3393,(R (R Z6764 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z999,Z4306,(R Z7556 u64 64),Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5176,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,(R (R Z5744 u60 60) u124 124),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z239 65),Z3618,Z6907,(R u65 Z239 65)⟩,⟨(R u88 Z1178 88),(R Z4550 u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1859,(R (R Z5310 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R Z6026 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z505,Z3830,(R (R Z7191 u16 16) u80 80),Z505⟩,⟨Z1368,(R Z4932 u76 76),Z1368,Z1368⟩,⟨(R u45 Z2096 45),(R (R Z5440 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2758 u56 56),(R (R Z6296 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z745 u16 16),Z4138,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5044 u60 60) u76 76) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2244,Z5588,Z2244,Z2244⟩,⟨(R Z2996 u124 124),Z6524,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R (R Z6789 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1030,(R (R Z4360 u60 60) u124 124),(R Z7696 u64 64),Z1030⟩,⟨Z1753,Z5206,Z1753,Z1753⟩,⟨(R Z2457 u16 16),(R (R Z5799 u60 60) u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z295 u72 72),Z3675,(R Z6963 u104 104),(R Z295 u72 72)⟩,⟨(R u88 Z1238 88),Z4596,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1931,Z5342,Z1931,Z1931⟩,⟨(R u49 Z2588 49),Z6076,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z550,Z3873,(R Z7266 u104 104),Z550⟩,⟨Z1396,(R Z4954 u76 76),Z1396,Z1396⟩,⟨Z2160,(R (R Z5470 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u39 Z2801 39),(R (R Z6321 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4179 u60 60) u124 124),(R (R Z7449 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5072 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5635 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3051 u127 127),Z6592,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,Z6829,(R u65 Z125 65)⟩,⟨Z1091,Z4435,(R Z7722 u64 64),Z1091⟩,⟨(R Z1814 u103 103),(R (R Z5232 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2494 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3725,Z7062,(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,(R (R Z4683 u60 60) u124 124),Z1307,Z1307⟩,⟨Z1968,(R Z5372 u127 127),Z1968,Z1968⟩,⟨Z2644,Z6160,Z2644,Z2644⟩⟩,⟨⟨Z574,(R Z4051 u76 76),Z7321,Z574⟩,⟨Z1418,(R Z4977 u76 76),Z1418,Z1418⟩,⟨Z2186,(R (R Z5506 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6350,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z930,Z4216,(R (R (R Z7465 u16 16) u80 80) u104 104),Z930⟩,⟨(R u29 Z1554 29),(R Z5101 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2316 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,Z6640,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R Z6730 u64 64),(R u65 Z25 65)⟩,⟨Z982,Z4274,Z7495,Z982⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5147 u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2338 45),Z5719,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3575,(R (R Z6862 u64 64) u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1137 88),Z4520,(R Z7786 u64 64),(R u88 Z1137 88)⟩,⟨Z1835,Z5279,Z1835,Z1835⟩,⟨(R u113 Z2521 113),Z5992,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z459,Z3774,Z7122,Z459⟩,⟨Z1351,(R Z4910 u76 76),Z1351,Z1351⟩,⟨(R u39 Z2031 39),(R (R Z5409 u60 60) u124 124),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2726 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4104 u76 76),(R (R Z7407 u16 16) u80 80),(R Z692 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5011 u76 76) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z5567,Z2230,Z2230⟩,⟨(R Z2968 u60 60),Z6432,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R Z6771 u104 104),(R u1 Z42 1)⟩,⟨Z1009,Z4314,Z7581,Z1009⟩,⟨Z1712,(R (R Z5184 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u45 Z2386 45),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3633,(R (R Z6935 u16 16) u80 80),(R u8 Z261 8)⟩,⟨(R u88 Z1182 88),Z4562,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z1866 u104 104),Z5318,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2553 113),Z6035,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3843,(R (R Z7195 u16 16) u80 80),(R Z509 u76 76)⟩,⟨Z1378,(R Z4937 u76 76),Z1378,Z1378⟩,⟨(R u109 Z2121 109),Z5447,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2768,(R (R Z6306 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z750,Z4148,(R (R Z7437 u16 16) u80 80),Z750⟩,⟨(R u93 Z1492 93),(R (R (R Z5054 u60 60) u76 76) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2251,Z5598,Z2251,Z2251⟩,⟨Z3011,(R Z6540 u104 104),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,Z6793,(R u1 Z90 1)⟩,⟨(R u88 Z1034 88),Z4378,Z7701,(R u88 Z1034 88)⟩,⟨Z1760,Z5210,Z1760,Z1760⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5806 u127 127),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3684,(R Z7009 u104 104),Z300⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4612 u60 60) u124 124),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1940,Z5347,Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z6092,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z556,Z3877,(R (R Z7296 u16 16) u80 80),Z556⟩,⟨Z1404,(R Z4960 u76 76),Z1404,Z1404⟩,⟨Z2166,Z5476,Z2166,Z2166⟩,⟨Z2805,(R (R Z6328 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z883,(R Z4188 u127 127),(R (R (R Z7453 u16 16) u80 80) u104 104),Z883⟩,⟨(R u29 Z1509 29),Z5079,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2297 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6604 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,Z6833,(R u65 Z129 65)⟩,⟨Z1105,(R (R Z4459 u60 60) u124 124),Z7734,Z1105⟩,⟨Z1819,Z5242,Z1819,Z1819⟩,⟨(R u49 Z2502 49),(R (R (R Z5872 u60 60) u124 124) u127 127),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3737,(R (R Z7072 u16 16) u80 80),(R u8 Z357 8)⟩,⟨Z1323,(R (R Z4700 u60 60) u124 124),Z1323,Z1323⟩,⟨(R Z1972 u104 104),Z5377,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2652 u60 60),(R (R Z6174 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z581,(R Z4062 u76 76),(R Z7345 u104 104),Z581⟩,⟨Z1425,(R Z4981 u76 76),Z1425,Z1425⟩,⟨Z2197,Z5515,Z2197,Z2197⟩,⟨Z2893,Z6366,Z2893,Z2893⟩⟩,⟨⟨Z934,Z4227,(R (R Z7469 u16 16) u80 80),Z934⟩,⟨(R u29 Z1564 29),Z5113,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2320 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3228,Z6660,Z3228,Z3228⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37865 ok37865)
