import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31078 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 16509829238) (lf 57349)) (node (lf 6510092305) (lf 9297843639466133225488) (lf 6510092305) (lf 6510092305)) (node (lf 8657575993) (lf 123159530176596) (lf 8657575993) (lf 8657575993)) (node (lf 1099008067021611172) (lf 5534689829625983565832) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772016811) (lf 1143993478645612560) (lf 15772016811) (lf 15772016811)) (node (lf 7449665551) (lf 9371810776238875213870) (lf 7449665551) (lf 7449665551)) (node (lf 17114718443) (lf 7969660049559096819724) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140957193) (lf 1135014318682636312) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 9371954879332323426328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 936833943771676680) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896665) (lf 972858889278455828) (lf 16577896665) (lf 16577896665))) (node (node (lf 118209782145171) (lf 139651064332414) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 1376328) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 130852286480432) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 936839990548758566) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3539277) (lf 1597579) (lf 1597579)) (node (lf 125906229469349) (lf 98965710602256) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839069255) (lf 819750800967778350) (lf 5839069255) (lf 5839069255)) (node (lf 16577847527) (lf 7969669054559328321544) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 3342721) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 8264843990133075312664) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206733) (lf 9371954894725486215220) (lf 15101206733) (lf 15101206733)) (node (lf 15973810384) (lf 9396289548) (lf 15973810384) (lf 15973810384))) (node (node (lf 936828446616682632) (lf 1134992876326379548) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508519) (lf 783718704608559132) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384981) (lf 1071941932861472780) (lf 14564384981) (lf 14564384981)) (node (lf 1040507) (lf 130851816718356) (lf 1040507) (lf 1040507))) (node (node (lf 48929945346057) (lf 1135014320695902262) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 138550008840236) (lf 1466523) (lf 1466523)) (node (lf 1040479) (lf 16846028880) (lf 1040479) (lf 1040479)) (node (lf 3244321) (lf 1048624) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707719) (lf 1134999474738790416) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 1008911880922333248) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 8781478916191355863048) (lf 15638257833) (lf 15638257833))) (node (node (lf 95118293082253) (lf 864770297789153296) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780147877691534) (lf 783718704340123672) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262711230546) (lf 8265096213702441074752) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664576181) (lf 1071934784022118414) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004497941) (lf 589891) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 810733699665920028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 16845537300) (lf 778267) (lf 778267)) (node (lf 1139548160517701820) (lf 7674674279463350894614) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 101715094446217) (lf 117660831105096) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107741) (lf 116560312827956) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095064) (lf 1048603) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506477) (lf 891813889879621688) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 8264952072126085890064) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 7896071249239915102252) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 8781587002582412951560) (lf 15906726093) (lf 15906726093))) (node (node (lf 96216999387271) (lf 10939990040) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 7084369463003828371480) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 9372081008709192351820) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783987) (lf 8781623034677966864398) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 7822338307344378200092) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 1062939682415673380) (lf 2056403) (lf 2056403)) (node (lf 70927023611969) (lf 114360215797796) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 85837127663780156267462668) (lf 1144030866671910996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 138003205849176) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 135253889826896) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 936857582734803014) (lf 77978150488493595035746308)) (node (lf 319523) (lf 6641530507245635469328) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 138552827412566) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274567) (lf 7305577260705321746440) (lf 7047274567) (lf 7047274567))) (node (node (lf 756683911430455428) (lf 3473789) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055082509) (lf 8265096187314162008080) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879407022094) (lf 7527091336166825705524) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17114718383) (lf 8707610877302113878028) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 13087506460) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 95667980976156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 698139315498287116) (lf 1777753) (lf 1777753)) (node (lf 16577667257) (lf 81372450783252) (lf 16577667257) (lf 16577667257))) (node (node (lf 7896026202252887867526) (lf 1008900880973979692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 352283) (lf 15033761888) (lf 352283) (lf 352283)) (node (lf 14832804045) (lf 12349300792) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 12348489776) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855906) (lf 112159850332176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117661100425350) (lf 1008901985317683246) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577781927) (lf 675614719486377992) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 702640711203520528) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 94568200896536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123159329734800) (lf 8265096208204882935862) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662547) (lf 8707908114877520871436) (lf 16443662547) (lf 16443662547))) (node (node (lf 114358941221000) (lf 11543273516) (lf 114358941221000) (lf 114358941221000)) (node (lf 93696104730989123407855654) (lf 954855490448949276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384921) (lf 85221681004558) (lf 14564384921) (lf 14564384921)) (node (lf 2056427) (lf 7674737328758622568468) (lf 2056427) (lf 2056427))) (node (node (lf 31337759285257) (lf 954868679756505152) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056347) (lf 105564793733166) (lf 2056347) (lf 2056347)) (node (lf 139653010940118) (lf 15570108443) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195173) (lf 108860241657904) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 2617319431) (lf 2617319431)) (node (lf 127005338427527) (lf 7084324422609508073488) (lf 127005338427527) (lf 127005338427527)) (node (lf 12101532535098123534344) (lf 123156577386568) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1908905) (lf 118756383326216) (lf 1908905) (lf 1908905))) (node (node (lf 112710479093893) (lf 107212047974416) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664227982) (lf 918826693161484312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509879316) (lf 9371909865326282195008) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547861) (lf 114358739402766) (lf 16443547861) (lf 16443547861))) (node (node (lf 86321931657363) (lf 13691805772) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 7527091322972686172188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 1130493676490096662) (lf 614427) (lf 614427)) (node (lf 115457138711704186634747998) (lf 114359276273686) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 828746454143238280) (lf 954875284275494988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 139650057355316) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 972886381565771846) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 114362497499206) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 128105521160329) (lf 7822239221555506102288) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871693) (lf 1008900880974020652) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 972852294893371400) (lf 15906676941) (lf 15906676941))) (node (node (lf 95667176464522) (lf 810737553325326360) (lf 95667176464522) (lf 95667176464522)) (node (lf 16308920467) (lf 7822284261949826400280) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 9372081014206750490710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 6789077440436839301140) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230218758660702340) (lf 17047249022) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288703129) (lf 8265096193911231774748) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 11141341222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1729453183732547648) (lf 135250937036836) (lf 1729453183732547648) (lf 1729453183732547648))) (node (node (lf 990895282651873428) (lf 1144031966183538774) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 13690830920) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 5534653800828964536328) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 130856380121176) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 9003056057440805912656) (lf 1335429)) (node (lf 1466531) (lf 7526974222785304559632) (lf 1466531) (lf 1466531)) (node (lf 12953551032) (lf 139654889193596) (lf 12953551032) (lf 12953551032)) (node (lf 7449927719) (lf 8781316786604770230280) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 9371954874934276915216) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448785) (lf 7896071253637961613364) (lf 5436448785) (lf 5436448785)) (node (lf 16040960233) (lf 101164465455116) (lf 16040960233) (lf 16040960233))) (node (node (lf 44533509398537) (lf 810733699330375708) (lf 44533509398537) (lf 44533509398537)) (node (lf 6936804533563976614036) (lf 10469572636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 85221546786828) (lf 53332287348809) (lf 53332287348809)) (node (lf 15638143161) (lf 7969822183543728963604) (lf 15638143161) (lf 15638143161))) (node (node (lf 1677910037) (lf 1144009971319816227) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 101163660148763) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 1062950674377408560) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1008905283852566580) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 9127198728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321394720907) (lf 13087408144) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060943) (lf 105563317338136) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 1008911876090298432) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 90169483231246) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 12080144436) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 6715389547731715719196) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272217) (lf 891797947900542990) (lf 15101272217) (lf 15101272217)) (node (lf 114852675792889672658419772) (lf 972858891963138068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5972893705) (lf 1135012667535679552) (lf 5972893705) (lf 5972893705)) (node (lf 4362575917) (lf 117659421818926) (lf 4362575917) (lf 4362575917)) (node (lf 6510288977) (lf 15838961772) (lf 6510288977) (lf 6510288977)) (node (lf 3227943) (lf 108863999754296) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 9371720687753653223440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 7895990184446622285868) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 135249057988616) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046280383705464964) (lf 954842291477438480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 7084324427007554584600) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704738771093) (lf 1008922871206674504) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 135249460641806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670547) (lf 14362632278) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 7822284264148849655836) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 135249997512726) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 972878684850667656) (lf 1144026463994478659) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12684992669) (lf 116560447045686) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 1107994370387132486) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 134153707094086) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279962468488) (lf 7822284257551779889168) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062963875027697804) (lf 8265096202707324796972) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906480301) (lf 7674485122781442850828) (lf 15906480301) (lf 15906480301))) (node (node (lf 9346855575561) (lf 878307490654584856) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 9371810764144247308312) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 698140414741495816) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 7969669061156398088212) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 98967322124340) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 9298167905236374257692) (lf 12416622745) (lf 12416622745)) (node (lf 8389402717) (lf 1044926383417786406) (lf 8389402717) (lf 8389402717)) (node (lf 3449251) (lf 91268055433254) (lf 3449251) (lf 3449251))) (node (node (lf 4362313753) (lf 83572547584016) (lf 4362313753) (lf 4362313753)) (node (lf 17114325167) (lf 16912449608) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 7674476113383164837896) (lf 7047258149) (lf 7047258149)) (node (lf 3211577) (lf 134155988795496) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 9371648630159615164432) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 94569274867756) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 6789077433839769534472) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 7084252369413516525592) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 7822338320538517733428) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723298000) (lf 118756651761676) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059469) (lf 918820090991370268) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332377) (lf 891797947766325260) (lf 53332287332377) (lf 53332287332377)) (node (lf 1108019664322756792) (lf 114359142055956) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1677910025) (lf 1008905279020490804) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 112161729380396) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 13288562758) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 15570108464) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 819747500822282256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964745) (lf 105564391145536) (lf 48933166964745) (lf 48933166964745)) (node (lf 197919140266056) (lf 7305739390291907379208) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 112710479093899) (lf 783705504496336912) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 117657945423896) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309182611) (lf 8265060184905422045248) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 9529851918) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 8264916049926136627228) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1130534357884059662) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 10066722838) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715094462613) (lf 112163272884296) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074909) (lf 100067638165556) (lf 4094074909) (lf 4094074909)) (node (lf 123710025179345) (lf 16375513115) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 129754720993336) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 92919941079177) (lf 7895990169053459496976) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 9297969755648862617644) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 8560181037701221892104) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 1171471) (lf 1171471)) (node (lf 1369129474381414416) (lf 810731500642664472) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1098997070630109332) (lf 1144037459110920264) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69826975031351) (lf 9002902898769591320590) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516071190661) (lf 15033172035) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719541) (lf 9371810766343270563868) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1071939182068457494) (lf 1827019) (lf 1827019)) (node (lf 1148555359906676926) (lf 8707754997987748134934) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1269907) (lf 1008922877850550356) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1071971070926241872) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 127557308317776) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92918464454791) (lf 3342711) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745468587) (lf 918813493921644560) (lf 11745468587) (lf 11745468587)) (node (lf 7449747527) (lf 7084369475098456277038) (lf 7449747527) (lf 7449747527)) (node (lf 9298226494919463764140) (lf 6789068428839538032652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175854089) (lf 963859940656201752) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 8265105198911463276568) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415255) (lf 10402988040) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323383) (lf 828743699055116308) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118207768879251) (lf 117660831776854) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524441) (lf 11678318638) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 2056240) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 129753513033766) (lf 3178761) (lf 3178761))) (node (node (lf 6510092317) (lf 7084234350616960499728) (lf 6510092317) (lf 6510092317)) (node (lf 4362592305) (lf 123158993305676) (lf 4362592305) (lf 4362592305)) (node (lf 15638241445) (lf 78074452492296) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 135255768875116) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 7969930297422576746566) (lf 90119)) (node (lf 1297071878934036496) (lf 9371630615761105649680) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 8657575985) (lf 138552693194836) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 666607514862911496) (lf 1892455) (lf 1892455))) (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633859947400709554314) (lf 7822338300747308433424) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12322920488879407054918) (lf 8265096203806836424750) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040943791) (lf 82472767504396) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 1144021517937393688) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025196665124454420) (lf 9372080980121890029592) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 972862740790706184) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896633) (lf 1044916484390125588) (lf 16577896633) (lf 16577896633))) (node (node (lf 819738705199775878) (lf 783720904101576748) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516123) (lf 13691584588) (lf 516123) (lf 516123)) (node (lf 15101305037) (lf 8590327835) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 8781623047872106397734) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 100065222246416) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 864786797241565230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 8707538817509052563464) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217674763) (lf 734170311808974864) (lf 42334217674763) (lf 42334217674763)) (node (lf 1062952877763674276) (lf 9297861658262689251352) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085556881) (lf 7527136373262611120182) (lf 123709085556881) (lf 123709085556881)) (node (lf 15839592656) (lf 7674737324360576057356) (lf 15839592656) (lf 15839592656))) (node (node (lf 936828446616682632) (lf 1376419) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 810740302372831260) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441764505) (lf 1098963530625744908) (lf 119311441764505) (lf 119311441764505)) (node (lf 2072827) (lf 134150351650836) (lf 2072827) (lf 2072827))) (node (node (lf 1677893641) (lf 105557948653632) (lf 1677893641) (lf 1677893641)) (node (lf 2056371) (lf 139649520484396) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 14496235547) (lf 15101321431) (lf 15101321431)) (node (lf 3293473) (lf 972886377069330480) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 127005875314855) (lf 1144006673993547792) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745161) (lf 1135012670488936512) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908965) (lf 828737106817253384) (lf 1908965) (lf 1908965))) (node (node (lf 112710479126669) (lf 878307490117713936) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176664260774) (lf 810740302104395800) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544200349672429731860) (lf 9371900858127027437632) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980549861) (lf 78073915899918) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 1597512) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 7896017197248293535772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 891797948303196180) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 7969822184643240591382) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119307280490633) (lf 138546787188803) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 1269888) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522861) (lf 936849886153408568) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 101716168319113) (lf 9297969740255699828752) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601153036) (lf 8265006130714777223212) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726061) (lf 936823497874341896) (lf 15906726061) (lf 15906726061))) (node (node (lf 783705509597364358) (lf 10201096216) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308936883) (lf 8264961083723387158552) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 8265105231896812109908) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 9002983963562884136974) (lf 16577880279) (lf 16577880279))) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107875993) (lf 8265060165114212745244) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728667) (lf 91269867372582) (lf 1728667) (lf 1728667)) (node (lf 70926889394241) (lf 118758262374436) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 121506572181645) (lf 1008923970718318659) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341879) (lf 123158187999296) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1071984265065775208) (lf 1925315) (lf 1925315)) (node (lf 3522869) (lf 13959692368) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8560262136579375169606) (lf 1106053)) (node (lf 1351843) (lf 6715317483540607893520) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 139652339056726) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 7674512142180183867400) (lf 7047274535) (lf 7047274535))) (node (node (lf 756688309476966532) (lf 3506557) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416805) (lf 9298113855443775946768) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 8264961099116549947444) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 828739301008605196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44533509398541) (lf 107213659275292) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 98966515908636) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 698140415009931276) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580633) (lf 101165002326036) (lf 16443580633) (lf 16443580633))) (node (node (lf 963870386017198214) (lf 864786796906020910) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178124558540946620442) (lf 16912810108) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 16845832248) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 891813885987192880) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3539279) (lf 872488965) (lf 872488965)) (node (lf 8412490009117514285188) (lf 116557896908816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126457193447558) (lf 819754099502661684) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 90169080578056) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217674757) (lf 878287698908119056) (lf 42334217674757) (lf 42334217674757)) (node (lf 1433647) (lf 95667712540696) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8265105215404137693238) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1062926486464200716) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1008898685977493532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 10403037198) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 7969885233938512265236) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 963875879145463872) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 11677532206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 15570526312) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 1071975465952673840) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 4764803079) (lf 4764803079)) (node (lf 127005875298439) (lf 774698305577123856) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101532535098593320968) (lf 1008922876038611028) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7449976939) (lf 127552476479496) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 918813493921603600) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622125) (lf 954855490180513816) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262711230484) (lf 9298167925027583557696) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16443547829) (lf 118756785979406) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190675) (lf 14228414548) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 8264961085922410414108) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 10403102742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634747966) (lf 118757322850326) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 972861642219094152) (lf 963882476215304259) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 105565330604086) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 1044943975603830854) (lf 843843) (lf 843843)) (node (lf 3506479) (lf 118760544075846) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 40133852274697) (lf 40133852274697)) (node (lf 828755251310133384) (lf 8264961079325340647440) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323533) (lf 7822338316140471222316) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 9076897037348888281096) (lf 15906676909) (lf 15906676909))) (node (node (lf 95667176464518) (lf 810731500307120152) (lf 95667176464518) (lf 95667176464518)) (node (lf 8929043885775664726162) (lf 7896071238244798824472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 9372081019704308629600) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783927) (lf 82473304375316) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957683957892) (lf 94569275613228) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 8265105201110486532124) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 16845684774) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 11006902308) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873420) (lf 1135030259721961539) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114341567) (lf 14227767368) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 630578717843881992) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 134154915053656) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1062968267906056280) (lf 1597573)) (node (lf 1351717) (lf 7822122127965194256400) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 783720904437121068) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 9076464691784659927048) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 9372080975723843518480) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223433) (lf 8265006135112823734324) (lf 6510223433) (lf 6510223433)) (node (lf 16040960209) (lf 7674674273965792755724) (lf 16040960209) (lf 16040960209))) (node (node (lf 5436219409) (lf 864776894858919964) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 112160655638556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 828747552983023628) (lf 53332287348761) (lf 53332287348761)) (node (lf 135256306680024) (lf 8707691946493453205524) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 13745439023113) (lf 1144009971319988270) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 100067101294636) (lf 1548443) (lf 1548443)) (node (lf 16980353181) (lf 101165472677944) (lf 16980353181) (lf 16980353181)) (node (lf 3277079) (lf 13288128560) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 139647641436176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 864791195288076342) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266084) (lf 936823494652854280) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 95117487743115) (lf 92369916657680) (lf 95117487743115) (lf 95117487743115)) (node (lf 25841409253391) (lf 10201137176) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916691) (lf 1144019866924679232) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 7969741115451901263886) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 7084324429206577840156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638552) (lf 936833944174329870) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 114852675792889672658288700) (lf 1098959681529741332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5973155865) (lf 1135014321366990912) (lf 5973155865) (lf 5973155865)) (node (lf 4362575901) (lf 123156980039726) (lf 4362575901) (lf 4362575901)) (node (lf 8657838169) (lf 16846258284) (lf 8657838169) (lf 8657838169)) (node (lf 3260711) (lf 114361557975096) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 7084333429808762830864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 7084360466799689891884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 9127854088) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980976582794) (lf 963877532305375248) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369129474381430828) (lf 7084333434206809341976) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269854716114) (lf 1135023662652096584) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664330421) (lf 9530507278) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86321931657349) (lf 14362001475) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542169) (lf 7896071240443822080028) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 936833944711200790) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678942) (lf 10067378198) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 972878684850651272) (lf 963886874261880899) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980091053) (lf 117659958689846) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 108862054072390) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 135253218738246) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205143287027277830) (lf 3162487) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044936279962452104) (lf 8265006115321614434320) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898132620) (lf 8265105209906579554348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 8707502790911056789516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140973581) (lf 89620398800920) (lf 1140973581) (lf 1140973581)) (node (lf 29140480991253) (lf 954846689523990552) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110881991) (lf 1130485978969063432) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310421719) (lf 8559964871516177481748) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256632912558071889926) (lf 107215269986368) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288604825) (lf 9371954881531346681884) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321693) (lf 1071947981182058534) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023))) (node (node (lf 6509797401) (lf 756688309945827344) (lf 6509797401) (lf 6509797401)) (node (lf 1144019871287656622) (lf 17046683720) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315693605) (lf 7969624018563054534664) (lf 7315693605) (lf 7315693605)) (node (lf 3227961) (lf 135255500439656) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 11275468816) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 918828893258481708) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 82472499068936) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 702645109585575960) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388905489) (lf 7896161325630509187124) (lf 44535388905489) (lf 44535388905489)) (node (lf 15973843176) (lf 127552744914956) (lf 15973843176) (lf 15973843176))) (node (node (lf 114908697059465) (lf 954852741669879836) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 138548935098396) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 936833944040112140) (lf 48933972287513) (lf 48933972287513)) (node (lf 135255501242552) (lf 118757188632596) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 3825410071) (lf 1135014320561684532) (lf 3825410071) (lf 3825410071)) (node (lf 1564827) (lf 116559775957036) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 16845946950) (lf 8523620447) (lf 8523620447)) (node (lf 3473693) (lf 15838576688) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 864783497096069136) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 918839888374759488) (lf 57729259986953) (lf 57729259986953)) (node (lf 197919140249672) (lf 7674674271766769500168) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 86321394720901) (lf 810737552788455440) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 123155503644696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 9298077853035035983936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 891790796242944014) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 9371720694350722990108) (lf 135802505322647) (lf 135802505322647)) (node (lf 761883) (lf 698140415546802196) (lf 761883) (lf 761883)) (node (lf 1139548161054703836) (lf 891795194289455126) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119307280507029) (lf 116553870278723) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389107765) (lf 105565196386356) (lf 8389107765) (lf 8389107765)) (node (lf 123709890961617) (lf 16846323828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 134152767569976) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402149) (lf 6715425569931664982032) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285802504266) (lf 7084369473998944649260) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68726792233005) (lf 8707754990291166740488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154255887) (lf 1143993478645571600) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 8264952076524132401176) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 9298113888429124780108) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386390102) (lf 9076689875064563744782) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107974297) (lf 918820090991411228) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056415) (lf 11007123492) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 936831194455736342) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269899) (lf 1135023662652096579) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 12885491776) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 114357799878683) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 129756331606096) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234443) (lf 954842291477479440) (lf 11611234443) (lf 11611234443)) (node (lf 5436399631) (lf 8264961095818015064110) (lf 5436399631) (lf 5436399631)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 963853888912908312) (lf 3288473615) (lf 3288473615)) (node (lf 64324987297813) (lf 9298122867041077215256) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 16845438984) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 9932505108) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834823) (lf 123158389915744) (lf 100615582834823) (lf 100615582834823)) (node (lf 7084382990303170461848) (lf 12080971828) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8389369933) (lf 108862053597232) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 135251071254566) (lf 3211529) (lf 3211529))) (node (node (lf 4362280977) (lf 684626313029550096) (lf 4362280977) (lf 4362280977)) (node (lf 8657575999) (lf 138552156323916) (lf 8657575999) (lf 8657575999)) (node (lf 16443613413) (lf 7305550239107557474312) (lf 16443613413) (lf 16443613413)) (node (lf 3473723) (lf 15838740588) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548871) (lf 3408193) (lf 8560226107782356140102) (lf 548871)) (node (lf 10625756967207180632080) (lf 85771570872336) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 96718788228421268288241712) (lf 139652204838996) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449944167) (lf 6789068426640514777096) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 8265060158517142978576) (lf 1417261) (lf 1417261)) (node (lf 12322848423588385046542) (lf 9298167915131978907694) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17114718439) (lf 90169349013516) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361882121) (lf 10940022812) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 11275567132) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 1071941932593037320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577798361) (lf 1071938082557001748) (lf 16577798361) (lf 16577798361))) (node (node (lf 963853893275631750) (lf 878297596391964716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 417835) (lf 14228455508) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 16845373488) (lf 16980386013) (lf 16980386013)) (node (lf 3293453) (lf 972868787567788070) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3408207) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 105562780467216) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 95668786495534) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911015) (lf 8781325793804024987656) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 878285499884830736) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 9371648634557661675544) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 8265006136212335362102) (lf 14027432081) (lf 14027432081)) (node (lf 7986913395) (lf 8707754992490189996044) (lf 7986913395) (lf 7986913395))) (node (node (lf 114358941237388) (lf 1597608) (lf 114358941237388) (lf 114358941237388)) (node (lf 65424633159703) (lf 864783497901375516) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 1107970729880502284) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 135249863294996) (lf 2089211) (lf 2089211))) (node (node (lf 3825410069) (lf 918839882200670272) (lf 3825410069) (lf 3825410069)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 17114603743) (lf 14496784472) (lf 17114603743) (lf 17114603743)) (node (lf 3326241) (lf 1062958370958917680) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 6420241635954756255760) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593321030) (lf 1144019869743693888) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15638241449) (lf 108860778528776) (lf 15638241449) (lf 15638241449))) (node (node (lf 112711552868493) (lf 89619861930000) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 819747501359153176) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632852) (lf 8265105220901695832128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549845) (lf 7305739393590442262542) (lf 16980549845) (lf 16980549845))) (node (node (lf 46732801155093) (lf 13691543628) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 8264952078723155656732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007699) (lf 1044920335634071572) (lf 1007699) (lf 1007699)) (node (lf 2089087) (lf 8781478923887937257494) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007061) (lf 139646433034307) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559213) (lf 123157382692916) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062288) (lf 2056320) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359023) (lf 9002983986652628320312) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355901063) (lf 3260777) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160357) (lf 9371756716550672252944) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802504204) (lf 9371810775139363586092) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104127639725) (lf 8560262102494514708488) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79174434898054) (lf 13087473688) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282388627) (lf 864774696171208728) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 9298122900026426048596) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 1071934785230585870) (lf 16577880247) (lf 16577880247))) (node (node (lf 7822122132367603810436) (lf 17046986878) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639145) (lf 9298077833243826683932) (lf 12416639145) (lf 12416639145)) (node (lf 2056395) (lf 1130504672680280102) (lf 2056395) (lf 2056395)) (node (lf 1729453183866994752) (lf 127554355527716) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 846763051944411276) (lf 1008923977362178134) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341871) (lf 138551351017536) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1108013062084804712) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 127557845188696) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 972886379753832518) (lf 1138821)) (node (lf 1368227) (lf 7084252365015470014480) (lf 1368227) (lf 1368227)) (node (lf 12953567420) (lf 138553498501216) (lf 12953567420) (lf 12953567420)) (node (lf 7986864231) (lf 7969660047360073564168) (lf 7986864231) (lf 7986864231))) (node (node (lf 756688309946753158) (lf 3539325) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 59926672416781) (lf 9371900831738748370960) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 7527136372163099492404) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 9395634188) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473609) (lf 878297595318222876) (lf 3288473609) (lf 3288473609)) (node (lf 103915996881045) (lf 100066027552796) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603593) (lf 738675560435449868) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580601) (lf 7305739396888977145876) (lf 16443580601) (lf 16443580601))) (node (node (lf 963870385950048390) (lf 878307492130979886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 17047027838) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1130512370469748792) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 936849882931986480) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 117657408552976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 864790095776448564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 7305658325498614562824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 10939924496) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 98966247473176) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 9371954895824997842998) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 5534689832924518449166) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 11678277678) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 1144006674798854172) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493337) (lf 16845488142) (lf 123709622493337) (lf 123709622493337)) (node (lf 70926889558125) (lf 8781541973183208931348) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48932092846101) (lf 963877535526600768) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 112161863598126) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 16846225512) (lf 6510338129) (lf 6510338129)) (node (lf 3309861) (lf 118755846455344) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 7527046280379342618640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 630859) (lf 1008923975550238806) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235))) (node (node (lf 6346382602072256233604) (lf 918841536031588368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189365777) (lf 1008898685709058072) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307530389) (lf 9371954901322555981888) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443416757) (lf 127552879132686) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108257235091) (lf 14227767363) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 864776895194464284) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 16845553686) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186634616894) (lf 127553416003606) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972878684850667668) (lf 1008918473160097859) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 12214403126) (lf 12685058205) (lf 12685058205)) (node (lf 942147) (lf 1071965573368102982) (lf 942147) (lf 942147)) (node (lf 3522863) (lf 127556637229126) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9739988966106397196292) (lf 3162479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936279962468516) (lf 864770298124697616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1062970472298815690) (lf 8265060173910305767468) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16980484301) (lf 639588116121894924) (lf 16980484301) (lf 16980484301))) (node (node (lf 95667109314694) (lf 819738699561877528) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 698134917183275016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 7305586274501646270484) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309060) (lf 95668787241006) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973658265) (lf 9298122869240100470812) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 891803996086911014) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 972867688056160292) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 1144037459110920259) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 14362001480) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 6789032397843495747592) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 14496563288) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1071975467160813656) (lf 1138823)) (node (lf 10773348923200854310916) (lf 8264843985735028801552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 810742502201393196) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 666607520231620616) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 85772107743256) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416017) (lf 9371810779537410097204) (lf 5436416017) (lf 5436416017)) (node (lf 16040927441) (lf 108861046964236) (lf 16040927441) (lf 16040927441))) (node (node (lf 82209907429028706310520840) (lf 89620667236380) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9002857885867424759956) (lf 116558702215196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106505241) (lf 10403020812) (lf 48934106505241) (lf 48934106505241)) (node (lf 135256306679992) (lf 828743703887020052) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 31337759301653) (lf 864790095440904244) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 105564659515436) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 13288128539) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 13959299120) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 774711504548495376) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453641) (lf 918834390816620598) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 972852292208689160) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112709673787531) (lf 774698305241579536) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810447) (lf 112160387203096) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309215443) (lf 7822338327135587500096) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 747675612059320334) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 774704902646890524) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1044920335231418382) (lf 778333) (lf 778333)) (node (lf 114852675792889672121417788) (lf 1107966880784498708) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092846089) (lf 1144019866924638272) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389140541) (lf 138550143057966) (lf 8389140541) (lf 8389140541)) (node (lf 8657838161) (lf 15973179502) (lf 8657838161) (lf 8657838161)) (node (lf 3309863) (lf 118759604551736) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 783705504831881232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 7527082324569524437036) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 7674737322161552801800) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980775231620) (lf 1008885487811190800) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369121227842879504) (lf 8264925054926368129048) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 990910679573217428) (lf 1008923970718318664) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9298262528114529304756) (lf 7674737325460087685134) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (node (lf 1405158271937331224) (lf 8265006121918684200988) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810587) (lf 1130522263792844822) (lf 1810587) (lf 1810587)) (node (lf 1148555360443678910) (lf 7674737329858134196246) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 237595) (lf 963886881576763476) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 123157516910646) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 972891879123910736) (lf 1876163) (lf 1876163)) (node (lf 3309873) (lf 13288603718) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205143287027277828) (lf 3252619) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1400875) (lf 9298023783451228373008) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 9371954890327439704108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590573) (lf 5534689831825006821388) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854093) (lf 918817891968114712) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 7822338305145354944536) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 738675560167014408) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421687) (lf 8781325800401094754324) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84023517546404981246148614) (lf 116559508168788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953526441) (lf 9372080982320913285148) (lf 12953526441) (lf 12953526441)) (node (lf 6241820749) (lf 101163324604464) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795))) (node (node (lf 4362313745) (lf 6346364587667236257808) (lf 4362313745) (lf 4362313745)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 6051171642093026263048) (lf 15906709733) (lf 15906709733)) (node (lf 3277113) (lf 15570305128) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 94567664025616) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 963864889532268588) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 7305586267904576503816) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3178881) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 7526974227183351070744) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395921) (lf 8265096207105371308084) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723298000) (lf 129751768203276) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697043081) (lf 954848888547205148) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 139648446742556) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287234073) (lf 1044920335097200652) (lf 53332287234073) (lf 53332287234073)) (node (lf 134155989614776) (lf 127553281785876) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5972893719) (lf 918834384642531382) (lf 5972893719) (lf 5972893719)) (node (lf 2056383) (lf 117659287601196) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 13959299099) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 16375513136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 92368640999440) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333810761) (lf 954868685393788992) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908967) (lf 7969822176946659196936) (lf 1908967) (lf 1908967))) (node (node (lf 95117487743109) (lf 810727102260609040) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458746023) (lf 138548666662936) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 9371864829330008408128) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 936826793187737614) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 7084333436405832597532) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 738675560972320788) (lf 778323) (lf 778323)) (node (lf 1139548161054703804) (lf 101165136543766) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 101715094462601) (lf 116561319460936) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 12080185396) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714764496) (lf 16510050422) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440941) (lf 135252279214136) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335497) (lf 810727102596153360) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249052440094493458444) (lf 7527091331768779194412) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13429788191944442740780) (lf 7969930263337716285448) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 9961448974183116652550) (lf 734172511369134104) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 9297969744653746339864) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854716052) (lf 9371900864724097204300) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 13798732086116386390070) (lf 7969930266636251168782) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 99516339626117) (lf 16912449571) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 954848888547246108) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 891802896575283236) (lf 1826971) (lf 1826971)) (node (lf 70927023841377) (lf 972859991474765846) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1286173) (lf 1135023667417153620) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 112163071557696) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 1044953871208480856) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 130855843250256) (lf 3424565) (lf 3424565)))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 1008885487811231760) (lf 15772000427) (lf 15772000427)) (node (lf 7449747471) (lf 7896071250339426730030) (lf 7449747471) (lf 7449747471)) (node (lf 8523735087) (lf 7305577262904345001996) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 963877532842246168) (lf 5435957263) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 9371909843336049639448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 891797947497889800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372058511608756486326) (lf 891794094777827348) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118207768879239) (lf 138549740724348) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 12215189558) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 114359611818032) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 11141120038) (lf 3227913) (lf 3227913))) (node (node (lf 6509764625) (lf 7822104113566684741648) (lf 6509764625) (lf 6509764625)) (node (lf 4362543153) (lf 139651667968076) (lf 4362543153) (lf 4362543153)) (node (lf 15906676901) (lf 7674485120582419595272) (lf 15906676901) (lf 15906676901)) (node (lf 3506491) (lf 15972958318) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548883) (lf 3473729) (lf 9002947965552190685254) (lf 548883)) (node (lf 303139) (lf 6346382602065745772560) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 123159664394326) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 81372987424776) (lf 7986815079) (lf 7986815079))) (node (node (lf 684626317392527492) (lf 3441021) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964965) (lf 9371864802941729341456) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879407054862) (lf 9371954891426951331886) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040911023) (lf 91268860657676) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 10469531676) (lf 3288473613) (lf 3288473613)) (node (lf 134702322573461) (lf 94568469331996) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 698136016963354636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 1107966880112836628) (lf 16577798329) (lf 16577798329))) (node (node (lf 963870386017198226) (lf 878307491996762156) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 417819) (lf 14362673238) (lf 417819) (lf 417819)) (node (lf 15101304989) (lf 12348489755) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 1071947979370119206) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 9664266256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200121538) (lf 918829992770109486) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781959) (lf 9076473698983914684424) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 734172510832263184) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674252) (lf 11275534360) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206673) (lf 9298023804341949300790) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 9002947933666353479692) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358941237384) (lf 11544059948) (lf 114358941237384) (lf 114358941237384)) (node (lf 93694038668630720082395158) (lf 92369446305820) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509721) (lf 747682759824424974) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056435) (lf 9933160468) (lf 2056435) (lf 2056435))) (node (node (lf 5972893717) (lf 954868685058244672) (lf 5972893717) (lf 5972893717)) (node (lf 2056363) (lf 100067235512366) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 16846094424) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 1098987168514752560) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 6641602564839673528336) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101460473106039095304) (lf 112161460944968) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15638241449) (lf 114358336749576) (lf 15638241449) (lf 15638241449))) (node (node (lf 95118293049477) (lf 79169669586960) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 864783497632940056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308436063486623764) (lf 9298122889031309770816) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549813) (lf 108861181181966) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801187861) (lf 13690830915) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 679963) (lf 1098963531162615828) (lf 679963) (lf 679963)) (node (lf 70927023792239) (lf 108861718052886) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 119309428007049) (lf 954875276826345539) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 138550545711156) (lf 12953559197) (lf 12953559197)) (node (lf 123709823844560) (lf 936857584546742342) (lf 123709823844560) (lf 123709823844560)) (node (lf 3408175) (lf 972878683172438072) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 7527091316375616405520) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 918828887084433452) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 9076770936559321677832) (lf 16980484325) (lf 16980484325))) (node (node (lf 783705509597364358) (lf 92369916723224) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308953267) (lf 7527136356769936703512) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 9371954912317672259668) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 675621311187435540) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957885309074) (lf 17046683715) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639129) (lf 7896161312436369653788) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 11140382747) (lf 1663131) (lf 1663131)) (node (lf 1729453183866765376) (lf 129753378816036) (lf 1729453183866765376) (lf 1729453183866765376))) (node (node (lf 990878240020267148) (lf 1135024766928781398) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 139650862661696) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 5460866824533992112136) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 129756868477016) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 8560262142076933308496) (lf 1204357)) (node (lf 1400995) (lf 702640711539064848) (lf 1400995) (lf 1400995)) (node (lf 12953567416) (lf 139653010145376) (lf 12953567416) (lf 12953567416)) (node (lf 7449927751) (lf 8707529810309797806088) (lf 7449927751) (lf 7449927751))) (node (node (lf 756688309946753156) (lf 3359103) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59926403915789) (lf 9298167898639304491024) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223437) (lf 7822284277342989189172) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 936825693676109836) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5435957257) (lf 810737553593761820) (lf 5435957257) (lf 5435957257)) (node (lf 134702322458773) (lf 105563585773596) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 747682759690207244) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443449529) (lf 7674674278363839266836) (lf 16443449529) (lf 16443449529))) (node (node (lf 1253401) (lf 918841538044854318) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 95669054717996) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1130534360702631992) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 972878680487821360) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 123154966773776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 954862088324022324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 828737101985349640) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 9664225296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 954868679756546112) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 7674521152677973508110) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 6420241642551826022428) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368537) (lf 891790796242771982) (lf 14564368537) (lf 14564368537)) (node (lf 70926889492541) (lf 8781587009179482718228) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3825410057) (lf 1135012670153392192) (lf 3825410057) (lf 3825410057)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 8657838173) (lf 15838576667) (lf 8657838173) (lf 8657838173)) (node (lf 3162407) (lf 130850474541104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617434119) (lf 3539291) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 7822194185559232315408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 1144037461929738336) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 134149546344456) (lf 15906726091) (lf 15906726091))) (node (node (lf 7526974222789667537028) (lf 954852740864573456) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622097) (lf 1134999475275661336) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510599237781) (lf 9372081002112122585152) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461525) (lf 129751902421006) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626131) (lf 14228676692) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 7527136358968959959068) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 891797948437413910) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186097745982) (lf 129752439291926) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7969822186296669536392) (lf 1135019264605519939) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980091061) (lf 112162400469046) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 1098987171132375110) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 129755660517446) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044928033423917192) (lf 7527136352371890192400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 990906280989769868) (lf 9298077842039919706156) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16980484269) (lf 78074720927756) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187857) (lf 864774695835664408) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 9298023787849274884120) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748167) (lf 698139315229851656) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 7674521155976508391444) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 107214062026798) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 9371909845535072895004) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 1130512369261789222) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 972868784883105830) (lf 3293443) (lf 3293443))) (node (node (lf 1946361873) (lf 5756068777307456864272) (lf 1946361873) (lf 1946361873)) (node (lf 17114325175) (lf 15033172040) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349)) (node (lf 3178809) (lf 129757942218856) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 1098997064925085784) (lf 1204359)) (node (lf 10773348927598900822020) (lf 9297861653864642740240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 864785697729937452) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 6124994647185017716744) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 6420169582758764707864) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223377) (lf 954862082686779444) (lf 6510223377) (lf 6510223377)) (node (lf 15906709713) (lf 114358605185036) (lf 15906709713) (lf 15906709713))) (node (node (lf 79724190736521) (lf 85766739353628) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 117658213859356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 16845471756) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306548920) (lf 108861583835156) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 48929945346069) (lf 918833285130903604) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 11543314476) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 13288824902) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 14496235568) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 783718703803252752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 1008906383364194358) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 101164197019656) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293049483) (lf 878296495001272336) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 116558433779736) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 7896125303430559924288) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 828740400520232974) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 7527046286976412385308) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 1071941932995690510) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 828744798566744086) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84122774184073) (lf 1144021520621748288) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 139649654702126) (lf 4094074925) (lf 4094074925)) (node (lf 106390194929471084095537232) (lf 16846274670) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326247) (lf 127555697705016) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335525) (lf 7527055287578597376016) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921869) (lf 8264952087519248678956) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 7969885227341442498568) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046286980976582788) (lf 1134986279256612880) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1369129474381430800) (lf 7084360455804573614104) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9003002018649834406036) (lf 1135024762163740744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 7969885230639977381902) (lf 2023543) (lf 2023543))) (node (node (lf 117108525703317) (lf 15033720928) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405158271937314840) (lf 9298023790048298139676) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827027) (lf 1044920335768289302) (lf 1827027) (lf 1827027)) (node (lf 1148555360443547838) (lf 7969885235038023893014) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1286299) (lf 1008922871206674499) (lf 1286299) (lf 1286299)) (node (lf 9298023808193998979228) (lf 138550679928886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876131) (lf 1044949473161969744) (lf 1876131) (lf 1876131)) (node (lf 3326257) (lf 118761215164496) (lf 3326257) (lf 3326257)))) (node (node (node (lf 84122371432583) (lf 3277175) (lf 84122371432583) (lf 84122371432583)) (node (lf 3154485291) (lf 9371810759746200797200) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472298815628) (lf 8264952088618760306734) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127393965) (lf 666609713886167052) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140973577) (lf 954846689523949592) (lf 1140973577) (lf 1140973577)) (node (lf 31339638464533) (lf 8265096191712208519192) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 85221278351368) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323415) (lf 675621316556144660) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100615582834835) (lf 116561320149076) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526425) (lf 11544100908) (lf 12953526425) (lf 12953526425)) (node (lf 8389369941) (lf 1269808) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 118758396592166) (lf 3547567) (lf 3547567))) (node (node (lf 6509797393) (lf 6641512492847125954576) (lf 6509797393) (lf 6509797393)) (node (lf 4362592313) (lf 117661435084876) (lf 4362592313) (lf 4362592313)) (node (lf 16443580645) (lf 639585917098639368) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 130857722298476) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 95667175669776) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 1008900885806055468) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 7674521149379438624776) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 3244417) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 7895909108658213191704) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 9298122882434240004148) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973843152) (lf 135249326424076) (lf 15973843152) (lf 15973843152))) (node (node (lf 79724123619464) (lf 1134996726765027356) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 774711505353801756) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 1062934733606715404) (lf 123709622509781) (lf 123709622509781)) (node (lf 1024123) (lf 129752305074196) (lf 1024123) (lf 1024123))) (node (node (lf 31337759301641) (lf 954863182198366262) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 123156845821996) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 13959913552) (lf 8523604055) (lf 8523604055)) (node (lf 3522845) (lf 16509747248) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (node (lf 127005338443943) (lf 954855489643642896) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852041) (lf 963875884648546368) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257833) (lf 8707691939896383438856) (lf 15638257833) (lf 15638257833))) (node (node (lf 112709673787525) (lf 864780748316999696) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384938639) (lf 139648178307096) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610195) (lf 7896161332227578953792) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664576213) (lf 972855590743572494) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801122323) (lf 1335368) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 7084360458003596869660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 10403086356) (lf 778315) (lf 778315)) (node (lf 1139548161054572732) (lf 7305739397988488773654) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 119307280507017) (lf 117653516124227) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107757) (lf 112162266251316) (lf 8389107757) (lf 8389107757)) (node (lf 1013431976714764496) (lf 16846340214) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 12349079608) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 7822230214356251344912) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124497688531386380) (lf 8264961094718503436332) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484331) (lf 8560226073697495678984) (lf 16980484331) (lf 16980484331))) (node (node (lf 96216999387275) (lf 702645109250031640) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 9371756720948718764056) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 9298122895628379537484) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 9076734911060837531662) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108525670533) (lf 16912769148) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719513) (lf 1008892084880998428) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 1130512369127571492) (lf 1728715) (lf 1728715)) (node (lf 70927023841345) (lf 108862657576996) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1946329101) (lf 1144030862041055299) (lf 1946329101) (lf 1946329101)) (node (lf 8523358271) (lf 116561118134336) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 118757658722392) (lf 1892515) (lf 1892515)) (node (lf 3473717) (lf 134154378182736) (lf 3473717) (lf 3473717)))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745452171) (lf 1134986279256653840) (lf 11745452171) (lf 11745452171)) (node (lf 7449698375) (lf 8265006131814288850990) (lf 7449698375) (lf 7449698375)) (node (lf 13503584176538450182190) (lf 7674512144379207122956) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 44533509398543) (lf 1134990677303123992) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025198314593337380) (lf 9298167903037351002136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 1130512367248523272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896681) (lf 936830091722620948) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782161559) (lf 138551552704636) (lf 118209782161559) (lf 118209782161559)) (node (lf 499739) (lf 12886278208) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 127553751547952) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 7674737338654227218470) (lf 3293449) (lf 3293449))) (node (node (lf 6510092313) (lf 8264825971336519286800) (lf 6510092313) (lf 6510092313)) (node (lf 70922862534705) (lf 117661971955796) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443547813) (lf 7969633025762309292040) (lf 16443547813) (lf 16443547813)) (node (lf 3522875) (lf 16375611508) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p31078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc948989141227a203a439c6e10bd1184e025861284a70834129461590fa21ca03ac209009201ce30a90e8800301cc000807486670ccc12950a38372428a8a2c3fd06a9450e14083aaa283082430b8238a15b187c85650dd8412067c18f90dd00e544fe15682368c27104c30984e3084521a643487b68f271344185816882e708240cd831f02e61e4c11c513d90a21ed289dc55908d918de2f68636a273188437e91378bc21a3a282c2af046d140e28185570a0944d6033902ea26712bc280507d8832019c83e47b3864a1eca434c80110d218ca898c61309ce108a3bfc8510efd44be0df834780ae022a1a2c345072e0d1a896c037022e442a863c207218d1ece10487b2a2571d5c347478984120ab411b80dd0f6221d43c45129801e002c0c15127801606123d9c60b009e08e2213c419084d1e4e3d9886f0f250c66030842a862f0c641c78316a0e3019c838512582ae163426b512389ea109a62cc3b5075e0ec462c418b8aa615341f78756830f062c00b8186a2431bac853511f841600fc113511d803a02e481d511b872a0e343ac51198e3e15ec05490c10cb60a5488bc8890f7f21c43df511583ce04bc81d47c390161f0a889c6090c6d444613b82baa21f23840fd8938a21b2ac4556834d155d43b61f6833ea05704bc0c24ebd85761c84815428f900221a210ac20700660a3c10a4e8f825e05a2738d0ed1d1e39c40838ebca217025406850fd82a243f2884c20d04ab18a412a510787d24212882c375011d43fe3a090fe8b8f0e441cc840c8b8b171c2a685c4a207226c3ffc38b10161ffa880c32b112a1fa643d87e8a1ff2aec0f78b18a1fb163480c50fba1f643f41008ab0a1fb2aec87dc1fd03f62f8a0f5c1d703d543e61ba84068823104410081fd03ee2a6287bd0f703f607d454a50f7956207bc5874e8f81f603cc74750f5812a033a879c1db03ae033a878c4b10d6543be04a80e4a1db03f408481131cd943ae107827b004d43a61908238a1cf0fa420350e58826014c21150e385be0eaa85cc1bf217143861c983a50541437e10686250bd1437611c90db81d61de2278c13709e212ea43fc05502491ea603787a910fe1dea3e9c8750fa5436631a823701d6217a3e7c87d0f9d435e26090d5910e20c643d8830a1a717a439386ad0ad143461ee8404a19f0ed439850cd806639ea406c87d1019432e10382148e631c7c39850c980ae021a69dc101021e04347474cf1834606640d78ee899df34ec678819119dd34ee0d181991a751aa639386a90ad1431e17b85f1006a085a862c7af10fa1fba369c6d30e7d430e097816481af11342b7845c81a7034c00680d68d9f1c942d386fb0ead1afe36786bf0bd143061df865b0e6911962d290ba88bf117c29c8464a17f15b428b85b6a17b1c8c2c586c50e8542ee39283eb0eb11d060fe81f7152910462088aa103ea2bb2208c1ef03f62d52207c58f0e8105b6391873f0e821a9c2fd85e882cf059c007816c811f10441c6840e811b023c005808ca173015c04650b7803a005c072476d8ef61dae004876d0ed542d63298452a167026423380d0885f019421750b18e4a1b843ab85570d6542be4478852885f106427d8627085d42b6106833104be094a855c5f1042910b620c842ca1530d9c38d50a787de1d52852c2e707551fc684f87f0a14704bc0c4475b8e4a1d6a3fac86f0fe910a620c8428a143428431b4d3984f20a82436c87d10d934de69c8d370ad14286430909f90fe1ea284ec34d158510a627b8428a1371874849442d89ee10b284cc1310755425e0978041061e05a204fc1db013d425620c8428a127106421550918c560b0a817c419212120a68178828a12318ac215508f8c52094a846c20d04a9422e0978182a03b161c80e508987a207a2411c8231122214a843c15f02a2009a842c279058d07a62c681e8a107054c0135081883210ba83fc41920fb18ac217506d83ae41b283dc20d0c56095283cc3c708191e0e43a8782a0ef0f24206506b83ae41aa83ac891104521ae43a886a8fc7160c23747778eee1f8a44fc875113d41ce3918740a0e318ac1294839912220e23b9c77310511eee44287ba9083216c42047718ee220f2837c84110b61faa832c1d720c941b62c8906b878e07aa834c3c520a9407e2c8901ea0cb164c83247558e4a1d52833c1db01c941961ea81eaa0c71f7443d8886a0c309e4161505f8142196482a505d878a101a82dc3692045416606481eaa0af083c10883aaa0ab09e415350358e3e40d2829c05501120034072503987b640e23cbc8850f2d1e3682184048eeb1dd43c6505184320f2c15047db910a1f6a827c41b083a15a2826c2dd0601412e0eb81e7039602840348114a093106431180650855411e16f904584f20f2c1d5504391062012820cb1115662ef481fc3cd02aa406281ec1f5144d27ee4fd81f103f6283a4fdc9fb03ea2a6a81dc1eb03ce0f340b4503985ba0caa81bc36303a140d62bf8732a0671e9c075c87d0f5d03a6074801501d540c644d840510131ddc40447cd8eee1f32815d02b0e9d40be4388896a05b01ec0bd81d0a057225c3e4c8710f911f1644887c4a05304bc0135027895e135a441c8851105223e448888ea04b028415350238786101a810c3cb0545407e0eb80cb203b0f440f5501b8eea1e720f4c1d702ae07a280cc1d703d1) (ReplayFast.packedGroup 6 0x222a901c4530ad1480632d884d015a47fe444881d08c147f606081eaa3c301048f051fb83be3c6a811c3e706b2408a8fcc041044d47de1b0808ea3eb08ec16051f38b0e41aa8f8c58703d547be032909486bf0f9c1af51ed836e40aa8f5c5f9007608aa8c7c12f037600f48c7502980ba40a28f4c617046d479e41684c88f5346dc08187a8a3cb04c417546558caa0eaa8c1c05f2305478e25684c0a28b01748a2818ca3c304cc0b151df857e03b28eec10100010e2e15d87c90715444e037877f10ce444a8edc09501d947662d28756a3af018482344cf80be133a8eac3c7080d1ee63fb87b90529474e01f822aa38701048e151d187561aae35582eaa39f20ec27451cd8be246da8e5c09921694726279806ea38f1f4c16a428f8c1210ec01785f1051d45e614183aa8cab195414144f38efe45e2078c02b008a03c2147c28f00dd13be27984ef0ad1471640e8846a32f096c8cb45058c2214128e1c2650bf20c2411651c18c2221628dfc0652135113e2278656a37b0b7c1a151bb8c3a0c628dcc62b04a1423e8478086a19306fc86451b780660a2486551b58076099c89751b3809e0c7c11c51b1898a46be4188848a35b17fc11651ab85be0fb41a151a98a9a14028d3c3cb20a946960bc8138a347015c0de808aa343099c01d8059232d467e2fc822a8b7f155c2df519d836e021a863c05701111fc617b90c70fe20d5a8cdc04d055a182c16b519980aa43ba8cbc61f0bf246561298251045a1ff4115519387320a9a3a5d1030e9542862f890a0a323427c4308632a31f13440b4447782aa0f342c8901888e311c42a88476a27b185c02980eb227a08da8c1c2bf20b3189484644cf857e4162266c4cf09990d7e1af840685370a6c3289182a31b1efc1c5518b85be0c428c4c62904a1461e14085e8a30b19548c1c097050546062ab84d4a2ff161439d5149809e45228bec58109a945ee1b28186a2f3219c2e4517797da05c45e6517581261e228b9c1ff17dd3d967b28f60a2e315642e14eb1878e406231cc6391ec118ee2c881e68c733ac48b7847b1ebd172631d85c90c7145be02d9094a2c7016c81c513188a2027a6afcd5d1abe15a2004c0090f693d967b28f5ea23301348b151158c1608da874c6232101436638e86a70e353d962198f648c8f191c382870b0d6617a2860c0b1004d42ae2c381e6a0b31894128503b8bda18ca81cc61d210104de827813682e7182c0b94789809a1e22448c1d7222922160eb903a90f7182c86c48758c1618e2438c3bf22311e4e0e2879290b701148b14859809244fa428c05321d1213e2099130840f081c855484d8e3e4302369c7230da5035e24780d69097164482c47378e3e1cda10bc207042d07860ea81e090170d3481c4233841208ca211c413084508de1048236846b082411a474b8e421d2a3a8c7210ea11d36390874c8e931c843a447338e3e1cca39ac71f0e691d3e390874e8fdb202c3f6479f90161e7a3c7c80b0f1d1fee42d87fa906b216c42c481f90b620d2400c85b103d1f5e40087d68f4b20043d2478190021e02004c8510011203e428880e8f4721443d1478590a21e1240ec8711039205643888148fbb21ec3ee47f9910a1fe23b7c8850edd20664428818908b224442247e591221f923d0c8750f41152e427854a909321242a548479096152a422c8450a951fee426854a8ff3211c2a5438b8ff60e2a3b7c7f9071500263b78008a297075c8a551418c46109a88dc0532281184e21c86128633106418c50f18e4e43c210ac5f3042913c620e84f0a19b169488d4035806a433285ac41b2169103e391840ea0bb0fa482e442980ca10a2216c065085940760eb901c8273076409c46b38e4e1aca141c20f05051d4e39287528eaf1c943ab47598e4a1d62128c20d04a1093e106824e88a7106c22941e583ae07920f3c1d703cd07b60eb81ec845f082c117422d841608b2114c20b045108ae105822a849b083412646578e52195a39fc7230e7d1cf6391873c8e771c8c39d42eb84220baa25dc41d0975089e10582268e871c8c3a15035878240d243bc06310ed42b603190ac8d9f0fbc367507b80ce41ea8b6c39f07320d028b5c58d02d145a635386fc8553015c81542a5854a0e44154516780b6411e31190928ffb0fb4823479d8f3a0e2c42d87fc8f6f20043db51658a9e13f288ec45108e50cb619683aaa1b3082415790d88c6317bc318508f801a039a43bc20d067a423a437c59122390cce10683328dbf1a9436f887710de219431951238c4e448a417c8550d53221441741378d5215a409b84ba8473082411c51498412182c8a440f181e201ba12ac063041a0cf412a45058412141241ec54b107a21ec42451638c1644fa31ac10300dd0cce3148332851f1e041478634a2c30a3c3c05159838245628afd0db00d9133626685688b13162426b515da18a0d5243ec61d0857106402d842a8f0f21f43c3515b8f9e0b528a2c01d01d90b5e10482d68f5f1ebc43e87ef2289070e0e191598072022a8abc5a50b851fde44887f7071545561f5840ca27f082489f5153821a00028a8c1c30072021a838c20d20e11376378834489b313642a784dca29f037c013514d8de2140a8a5c58d03cd0b5e11b82d70f9f1f3c3d7479190fa1e428a4c31f047101ce1048072a28f17742ef8026a27b0aac07350e98826)) (q (ReplayFast.packedGroup 6 0x1fec5cb85090a5214bc5f68beb0b2e12b42b6925924ca2fc4966859117d2213495d888aa59b49945f8856d031e410486bd2b70d6e435a965c08306f24b263248272a58f04ec26152659622164c1ea90652032030c09d8be90ada1cfc35a84c50d52215495c52599b0a2fbc1fc852f17d615b42948bed095a14240fc8b110ec616d45f8859307aa419480c873f20e60284061813b0d6a19645f4914f898a20cc40e8d91889a11826c2d2ad07f12ef629885c0956714c42e243f98ff60fd492c8ab303fe2fbc6c28bf107f22acc2c383d51b2241940619019172e0ec45f4813b01422acc5cb873f20e6196435a92290d8e1b145f68bbd17d6143c2568575098a20cc41b87bf0eee0a541c283009b230d4c9178bbc87f30fd492c8d8517e241940618be9156607fc5f7858707aa406420183f907fa2e04253873f0b8617142ca85a50b4613445f98bed17d6113439092c70e1e12b42ba88931b221fe26c2c3f524b22acc0ff8bef0b0e1fec5cb926524922fcc1ef84a71b0a0b2c1fe8bab1702453c9618beb259247c48558129071e0e341e6813b00722ef444886b7256e4a542d0888105ba223c5e6874d04761b5c1a452c9972e129c8a7858701862fa44268881111e4b1e32485c30d421654962c67b0e9d453e4a1893f0aee15ec5f58be9018642ac094812502be054403c914e9b0b36142bb92c49b0b49245f983df076236141e68bbd06a610144028883256e4b126c2d24917e60f7c0eb83b123e202840618be90cb62134444888d0f7e202414a840504ea09dc1a9835117562ef45e683ed05be36141d552498b0e4922932c3f524b22acc0ff8bef0b0e1d7c5f992498b4a45ce25385c28ff749241fa87fb24b2496c559928b22e51fee924818f0ff64b1c513903d04022c445f783d1203e42242c38be917d640648208575027607149328bf125921d7c2e085a517e54b2635b834b252a0b745e6836317014b1e96392ad17dd4b1e3fd8371177a0d9c5e682dd069649240fc8b1107a242248fe80c124ea2fac2b581e517e204ec35b876325294afe41884c4a57b091487652b58cd6198c2f4525380fa04a26c1c3df0e991fee92489430ff62fcc6c18bef03f208045888a2707a2407c84491fd01822fa45f5854d0ad6164c0f28bf102aa1d8c5de92b3256e22044459075106a047c09480d90916166422684870b6e19ec28587530dd22fb26c1c7fb17e649242d285310b82161c6c18b108ff749243fd87610ebe2fbc9578bf09b0749cc81e47fba4920f7c4a187fb17de07e4100859b1622289c1e8901f211247f40608be917d6153c2a6856b0b2607945f8813b02aa2ef495992b70d6e047c094888111160364245888f20ea20d495a874d0b6e113424286d70a16107c27e8bec8ff71c840c792490a624abc93985c517e240f42508b1117d242242c385a1089a15ec5f5904124524adc5f6888b095a1fec6c883fd1b0549265ed9253162249245f781f3257949265ed83c5249249945f85249a4a62c445ed83c50afe4afc92a808f081a2f341a5836b07322ef416e9249258b2fac961c52b24e54b062519202a57f494c5888bdb144e07bc95ed2691565494e5ed83c5203e2fa493492530ad6161c2c9858d17e22acc5f78beb0a322f6c8aa8bf30eba166c91a8bbd256e222c41a85b7091e2fba95dc8352573123c2db52b787761adc3995253a4d22acc80f8be9078a47f451381fd17de49fc5f992791756494c20683e701b612442d0844d0cfa2f342438773112e1d4436c922917d94ad6284888710621314256852917d94ace1e880c103ca05240a98077010643ac94352b1883e13f2059c0bd01654abe1e99264a55b14c493952ab84320c42059c0b3004d4aa616f8314a54f1e3439952a582f6090419f52a38b0a1cfa950c44d0e6a4a7e902845aa53b113422d52998b0e4a6294dc5a50b814a6680e9019007a02dc0a48026a52f0b7494ac3bb24861cca949c58720314a4634483f10586017c163528b87a24a2a947c4b302714a3607082c0a517161c8fe528986ee101a943c0c103ca0a9c150815325054a1615092838bfa08b2940c3eb0b4a102c3818756a4ff0f148aa527d82aa0c5293dc219062549e61e29224a4ef12bc27f527581824192939c4a70b89492e2bf924aa4e31614914526f8b46149c2e0526d889a121a935c07b04e549a61bb808ea4cf015407652658b0a498e3379072a4c3222c92fc8350b6d4976032908aa4b72acc0fd8a26a4b32c445ed81f11565495e88b8292a2071c8436c82dd220549561f383610815494e1f28baaa4a30f24912524f8c4e109a926c5a1089a4902925c2dd24930eec35b814706021f843ee901b110e078439b80a1248f196415352458cfa1d3a91dd23b0905490e8318300a4831d3c4148486a47f0e7c151523d87320a8a91dc8290ea148e62d29212a46f058480c523586d6023a919c839102d48c622685a1095a20f4910522f8d8e1cfa916c7fb113148ae41884c0a43302b490c52298b4614942e052278d8a1cfa881d1030ea148961f4840ca4470fa416352218b42108436c850d095a13a290fc5871d61487636c874ca4370b743fb520f8b46483a90cd2172412117a90bc3b70aea02b490ac14703c1484e29585810b8148461b9808ea41f147c2e0520d8c3e093a905c7cd1055482640e879aa40f189c21552059002) (ReplayFast.packedGroup 6 0x1cc2f984db0006012c3d48459886a367a001c5670aaa11cc00185f3236e1eac4358103051a01a41c983a5054e1e0c09191d71b8e373c22c865d0e5a374a3c1d3651499136e34a8214800717cc8db87ab0f06040c14680291ae602bc00187a90d2a040c146806907260e9415385670aaa11cc526812323ae1c2c26d8dc7087e372226dc43508723752039c21502060a349b3802907260e9415387d51836356c020821f04ca136c6c48d691a7e06a4024806d0ef203ac03986ff1b79136e2aa856708ea0e4c0eb85630e86136c6b98c55166e31bc63586b7028e351a60dc28d042a0e4c1d282a70ace155423a8c1b1ae71a549b24d1f87fe305a3eac103051a01a410a8393074a0a9c3ea84cf146a1a5409147d5842a096c3ea81db23bd1f5610a8103051a01a434a8393074a0a9c2b3855508e6048c7b08459149908561d2839b1ae60b1c155936703b61f5489482151a291f4684f87d0842b0a3416a87d1213e085467c803b1ab51f566b982ab26ce00a43ea8d1f1ab617cc86587ab0fa60b541d2839b26ba0b1a3eac3a5073635cc16182c726ce076c3ea912981de03923eac041055600a49b78d15051a0b543ea877f00da34fc0c781930352352c6c4833122514dbe0258d970c560c626b9cd731ab634546b98db51a3e08543d587d326be076c0768d2a81c7076c071535f856203d416a4d739ae636d28b0c61f04a135ce9b3803b07260e941538d731a2a0a3467c91611ad20944315861f1b2e36ac21d8c18a2c30abc6094d73808200ec68a828d19f234fc0818d731ad208de157861100920b543e782369ae7095c12d8d891b5606a43028d730c6e45848ee4d7387360e8421d84431b2e369483d907f0c5610b46b0c4f50685347e6b0935f1a3d3586144828d1ac1349e69382b1055a35ca693c5670aba15542b18d27055e34da9b6c1db01d94d9e9b38d76a6d735a41568d2aa6cf36c49b3828d1a294da686d806ea6cf0e4c1d282a726c54d966cf84591a294d8e0ec81db1256249c01353618236419a071c11b01c526160ec81db130a260c013535f851634329aec0ef20cd1b4e2c583cf0da54d6e100933aa6b308ec1b18270a6af1a1c84946698cc219a42f453558bf6134a991c3d50b264c8c83986b90da14d4e832803d26014d460fc81ff13dd4d3e2cd872103aa15cc3fc534d861e4c7a9a5c56f1b211b46333865f0bd11b0636086d10bd14d1613b80db26894d262cb859b19914d1e3b9883ea68b0b349a1c3e50cfa3af29a0c55f0ab21402986c52326194cfe2cd8be6a67b289499dc1f7161d4ce67f18e5308823fd299bc58d0d8a4c8a99ac55908dd4cce2bb86b70e6e4354996533180f2049a997c52524e54cb6256850f098947fe2bd91ff25a54cae29585c4a603164c980532982aa0c5a993c3b105964c52946c391071a08f494653258b264c8e1ea873ea643020c09452d18b264b4298fc5ff045d4c162c99304a63b1ba4324871aa6370d8c120826aa6330fc4164c6e90b4e1d5a162c2c907320b1298bc15722954b8e1e692e2909b15bc930884ca62b09dc14a5313895a2112988c23b06894c3e3449308a61b055c26a530b847645b4161530987e21d62983c587207d4c160aa9300a607030c832530187aa406297fc3d520ca11ac20752fd8cfa0aea97dc0c303cd4be61f5905aa5ef0c9c3f287d8a5eb1614839424f8c52093a979c0a103c921c613b82cd10e14bc635b8300a5df12dc09c528187921614940873ea5db00e404452eb87d247561bb91d4a5d30f2483952e780be093295fd2bf110d4b961f5840aa5c705540f2520b8576482c24352e187d2416a96fc3bd242e1adc3cf888d25a54b762bd8734a5b704cc35684baa5b30dac20542298bfa08a296bc6eb0ead418e17981e09703418c17f43f997020fe40478bda97030fe45ed837517014b56250858322ad483e2c0920ea4b708ec161506d8bfe17f43a15041818641b281ec66d081d2fae18087d90fc21fdc40f854709892f361e491548ff7162c1e4922687f31fec5cb8943127e0ec41fc925b144e40f40c7820116222fbc2c3904117d60d2c20083f7069a2e045e6853125362fcc32485c50b821c6c38e84a10b2a1b5c37786b517d21d34449888325a62fc41ea90730cbe05b2969c65b0af61cda968c3d520e52fae5cb8beb144d49962bd884c97d714c42c382d1076248a42e285c117da122c25085950b4a2fa45f980a9089a1c841ef8beb17e215ec32d875f08c21014404882097d7161c1ea901903d21cfc932813b17d61ad42ba84ad08c2205c40d88450fba0e1c18052bb87aa07a2932c65920e5496614a83010fba1ef26c2c6b725290fe692c8d8517de07e458883f9031e1fec932904105da4aec5c0808306f219240e8827103a609cc12a8153045e17fc38c52bb87f236145f781f924b22c444a1893f25a20fe46c28bef03f249645888943127e02c405d8b8101060de432481d103a609c4097823d004d499692c8d8517de07e458883f90ff62e5c1d8856b0b22164c5f48bf10cb61d8c39a8889111a1efc40e880924ca4aec5d592d301423642969c943127e4b465c0908381060de40e8811f03a604bc02e80df21054b3e3449120a59b10141c08300a5770ec413b82cb21a20a4c1a582131702020c96452659b0a2fbc0fc8b110b22123c5f452599b0a2fbc0fc8b1107f2))) (q (q (ReplayFast.packedGroup 6 0x1db206ec43b1b55011e3ea8d7a8003000c034806700c20004137812d00d2000c033800104de0e6c03083a5058236c43498d691b6a438469582b7182635746bb4001800601840338065006601a46d88dc904e203743498d77008e34ac000877901d635a442d91c11bc5011e6828d2b1b5626146b48d4b1b7a216c69f87b50efe011a06ec0690006019c6e4827100c2019402180331aee0fe406e8d35088234ca06ec069132234746ab89831bae00ac049843f01ba37743bc8dbd008e3512000c00101e234f26e4cd7700060e6c03083a500ce0b0401980691baa349c6e44dd5800601846d88693025b048c0964dcd890211ec6f186931bad36261ae8371030d34de01f8d369a03242c6804d7d8e1e1cfa69ec1991a1534de2fe829f045534c649e890903f2256a10ac1d726b60852694c46b21e5343608b80029a1310dc1fc4cfda1ee27c2676c00b006e000a3c2c0551afa1e1469444db8006015402d84da98ab0ab45bc4a47874a0e4c0eb81db019e034c01f82a2940f047401b808893eb07640ed820d00ce009a3c3c43507f103763c380dc92d7002c076421583ae08540eb896a931f04a407449879afe10ec6bd498588863692485c78508f1201e03391b88f5b1efc403478588fa11ec6e644798ace15742aa85631a6634dc23c8d30842b28140fc8a2e825b00cc50d40ff98aa3472071c2af22b61412057c6e909f900ce00180331a2204040798cf700aa34a2019c10d020e03ec67680551a0d000e00180e30ce2038c09680ff1aee07640ed8033041600ec01380af020e3452057c4a5116100ce0718d151aee041c22a812d01fe08546ad8d5d26c200cc1d2839b1a5602bc3c287ad239a36ac13082c11ad20ab448540e387260e9409680e300760a8410a807f1aee34540838d5d143925ae99e8a72921b365c6d584371b49038e68a81db03b225ac0138003025a03fc10a8d7707260e6c4fa869301c6097412c84091aba33d44c340e3874a075c1cd82c301c6349c4868985015a263a4fac1db03b225ac0138419000604b407f8215074a0e4c1cd82a104b2365c34982c31b6a038c67e496b800604b407f8d77074a0e4c1cd820b041a0a8434982c301c6349c6ae8984842b35dc1d28393042a082c1508d5d12d50e86156896c842b04b40eb8215007600e41d08d0d1a7a19760ef8b04874304b410a8393074a00ec1508b77007235dc1d082891a110e861c983a5025a085401d82a11aee075c68a82890cb908560ec81db124a009a07fcd9f025a03fc1068d77074a07641c981d70742076c68a810b042a098412e82590542362420c8027007201fc04083111aba34fc50389f50282291a6c4cdab1abe365c6ad8609214247326afc4331b2d085610a80ff1abe19ec1188d9708f6457a10ac0ff042a357e6cf80ff205e451c6cb4d5d9b12345258fc17f0de20d0a184c145266503fe07f83091b25242e6ea8984861303fc83380ff1aee04b41848393074a0a844858b1f23ae30962b3855d0aaa158c68c82891abd2c7e0eb93630072475c03f8d430cba346207fcd7726d603fa4c1cd35055a35c207fcd7701fe0e6c1d282c112160e4c18482a1163e177c4c182892126357258fcd9f1aee03fc085839b074a0b04485812d03b2076c58f8c25004d3756522807f182503fe1cd83a50582242c6cf812d1aee34646878d0701fe0ab46128c2790d6424a612c5670aaa11bc6128a57091a2952612c07f184a1234613490b9baa242c6cf4dd59b3e364c6ea83f9086636aa8c8ca79141e02b45254d93874a0e6c6c94d898512356a485c47b1a550c260968d77000634540ed81d9041600ec01385fd0076075c6c48263045a0c2469f81df121536261c9839b080e36246e7c3fd12792c7e20c8d968cbb077c58f412d8cba367c0968dcf1b56000c6cb8691228d457e6da8d2b099e35a28a3c4791b6944a635c873ea2271ae435950db9b1206d46d2509180de436c2824dd58d22000a6e9c04922be14126e7d09b025a36aa6e4c11f146d1976096865d1b5536f60ec81d700820c240e281629b270b0c9b64d058056345267ac3fd0806364a637cd9708723692590c041269904b6001812d0d262c82039ccf9087601ca590c3f9132333e42208d9e825b0fe46bb812d132210ec68a876d1b6a35cc6ad8d2b051247343e8935e932731bc590476d8ace15742aa85631abe1db46e64991825a35dc6768d0519ea1db630285f123224732096c3f919f2076c0ec820b1aee0e942ae839b088610ec6d28d151b6a365c01581030832009c0208d3f1ae60b1c6958093008a0ac43ac8dc30832448c2148dbd1a961d1c023812d132626443b64d73874a0e6c0ed80ed21220c626a3c77b00d933f62408d2a98df40bc1374c6b966a352a633c5e10cf131566868d19051f012c1474c1b99fa341423c8d0090f7014c43d44238096108a59bc64d21bd2cd60ec84f70309293611182a090d707640ed91468fab34a42408d808f53120469444db89b635ea3c1c5d90cf1197634b800289b735f423d8d2888e710fc1fc40039aee000c6d840f594962cd40538c66808f011c0c9806c815f024c07a80ae80070e4c1d282a726ce000c67c8d15051a075c01c8d3f020e077c503807f163d0856312935704a1000e68a821526ce00a4081800300e636ac02585ed0876444a039d0471b2d000e10a93670052) (ReplayFast.packedGroup 6 0x1a9e10c86a7062125b61e6896c82b7056c26c4d0184fe1de267bc67b057133d62f48ced048e0d02676c6e50dde17a2635c0a90529311e14a8461184f20043e04c25966a1a6a60dc3cd2031306613c82a2966b1a0c34385e8964f1ea49594173809e05ca437c00d10dd0c261dd830895830f249444a5980f64c6a52bc4af2619291607093309413123c9a549f78b424d124fac20126a1264e1e6927c809b013489f486b87c621aa3b6c3cf0ed9264602d8a06842b16ac10a498f80a647a24c6c0651669262e2bb92b6930f015c8f64985877e4b4a4c1c3d123f925b62c69236909f1064891405180a2213a425c1d710950c1e1e381e882eb17f40ba40ff860e03fa486c3c925e9242e13391ea90ff0fc4346823f20c121ee0f5935301a121ce11d90ec90d7167c90e485b8dca1bbc33448598b4a0fbc3ab48518b0612842de47d587a24a623dac23d04da09ac348805505891ea606092e28f2308fc34390608f0b030c98b477d8796075c06087fd0aa607b216ac64905a91dee1e681e88ef30fb48fa454b889a15d42a5476d8d8e1cf2353c39f071e08641514677879648fc189456787960dbc10c923f24f5136e374871688f7017c88444798b2207aa207c677081d11661f886890ea910b6373887285ab03041e8821906de4144139839f00f201fc188814f21d5081e10c827282eb00fc14f822e824717ec59b40ff82621aaa078c049222901ce2fe829d0455011e02b812f036e0622021c1d903b603c2019c05d031900060008cf90066010c02a8d0c8087010c6d2839b074a36c4021803307f2011c02c82c100ee01e402b8d771a5635a46a582ad033a2b02023cced000621ac07f90931b2e36942188d9e8067010c03980030066011c02d890d144d011e039800300b615742b1804300ae13fc1cd8059074a015416080331b621a440238d270246099c51b404780b6011a091c00300b601541cd8059074a0b040198d270246295452c8421184904f61bc826c80e736c46768072808704f4021805b19da309a09ec00119f1011607d91c68087000467c8043008a0fe46af8d9e825b10cc1fc404599da010c6d880ff008a000c09e8d7700b204b46b68d190c1645d209ec0551a5504b602c86091a2a45d46b44043808636aa091c033074a0e4c5228a3704ce0a8207fc11d1a51011e6bd8d8100aa1ea2021c63d1b621a4434b80010086000c02380ff00e600dc60d40479b26011c6c983a507360b0c00181d90726076c60d8d27006e1034091826919ea262c4c68026824707640ed896d12de009a07fcc1b00060e941cd811704c20b1c12840439b621a4434b80010016010c03980ff00b2017c68040ff81fe1e1467b40ff874a0e6c1618c1b00aa349c1c9839b00f210343888cf5184501ce0eb81db019a19c406740439b621a441cd85670d2e00041d28555006633e402a80590582136c2378d2710fe295452b80ff091a3762000cdb100020fe4021807281ff03a448584790902371a022c0ef1a5200ca021cd77008a00040348db1074a0e6c20c89f501fe000c019806105821a4402181231a4e287a021c419008a27d46b480011aee106402289f501fe00cc001806500c236c41cd83a505821a44021861d1a4e15742b1812d027a1c1c2808426827b36d486d8dd2825b00cc034839307361c44204811f19ea294a07fc0451aee36c407f80ef022203e46948d3300c2419a07fc001237636c40008691008a000409691bf01fd04b66d880431b3e34ac23e8db481ff106402289f51aee03fc6b48db51ba604b423e8d2a825b06646a94043805e075c0ed8d051ab611ac02140ff9b621a5c00040459b620004022807307f103760fc8a9480e71a5c22c8d9680db01b44fb8143141101b60a3814513dd0116005909b000301a46d883a503ae0e6c00083f91aee36ac21d84411322261406e8d9701fe002c014803d007e01cc69f8d5b1b6a35cc16385f11a56011407c82b1132604b40368dd30ef61de46b4909f0f2218ac83f907b042e10b426f831b027a05d46a5412d831e064c63540ff883236c40eb81db13ea34a406a8d6902320a1414f860b1a56356c42c802f2066081a078c20b007e009a06ec46b1b3d010e14f80d48003000c096805f1ad2000c096805f01e2000406e80ff00ba010c019860b05aa00ac6888d191a161ed4690887b21ba17bc68987031a450b560018043006601bc3bc80eb222a36d41578d7681ff000c02180331afe34746b88de30056424206ec0ff01ba372a07fc43b1b2d03c66d8864d000604b402e805f0002010c01986930faa03c423d876d0556038406e80330006010c000812d00be017423d80ff1a3a343c3da8609222a1a9c0758d2310be18c207fc003025a017c02180330ace075c2aa802b00de1de43be80eb0fa611bc53c8a0f015a0b546bf91151ac503c6001812d00be000400c801b006601a46d881d70cd217a42fe866b01e209bc07f8b27183202b462347d59b621a4c31087d51b9634646b68d4f1b8e3744015844126d21eca3eac7b500561f5406e8d711aae21446f247d5887647223dacd1d1a16343c692843b10a11db60968db10d2601a44c7447b9b9634646e3802b08824722096c0011b2e04b46d8876d0056341c240847b1a421a4c68d476d800610ec0218033239104b669a8dcd1b6103c64c380dd1b9634642208dc70d26)) (q (ReplayFast.packedGroup 6 0x163426a4e33818e0cde0a981e4826b0cdc09a4df19a7637c40838e32a7a3003400580e48d5b413c3568568a79f19d45b8c6c30e7904d609a93cc84d72dc40fa8cca843f0db410f808104d54f3635782ea890f168406d84868497092c1a24d198772346290ac37903a134662bc9214849b093468c806303914f2e0ea8b18a793162c26953bf8b22054c9df536782ee4d9a9e3cbe303ea2c62818d03110d54d8e1da834d1316410e82190d0a20319f488042f183aa4d8c17881e0a46f0f8c91b538182824e029e2c0a120c94f0e1e492549ee30adc7b853c1875e0c029dfc0c903cd4ef60ba8272a7770ed439a5243a4864ea29dcc6e3096a13f29dbc6e30dda4ad29dac14506014ece94c9044a763148436a50d38c4e434a99ec7dd26794ebe0a2932ca3bf09dc16691dea75b09dc1db876e9a1b19c468653ab8d6e3002243c67d090d4ea61dd8736a74f173c2fe91c0a26f176c89b53a5801a00740b453a38b5215a29d0d30126a605a217ac7bb0ede0bd4149440f87a6103a894c3d322514e7e10e82a4a73b0874136539b86f24e663248270a6ef007400b80e6a4171ba49bb432b869e0caa2a0c3c5272d0aee15d920b0f8e15043b7521b87c2486a9cbc3eb21f11ac635884b705d54e5633791ad0e794e4e09d82fca7230b9c1a042ff85ba0bfa9c7c75f18194e3611d83ed20c14e2e25c86b2a2030f8c91b86d902e244028b4c71b22d21c729c4c6d50e294e1e39382e907554e1600e80cea7071adc2bb8145252948de2cf9236a70305145b4537f84160834136537d843a1b529afc5290de21c6a913c58b244d0e161c282db26bd121e2268491090d4dee0b8935ca6f30b941a153778a4244ca9bac3c508194dce336873a8013104c00446738b1e19ca9b8c39125654d86136936104e14c6e362931a8ce719cc9b7c6c30e754db630e85e8a6d70e3c1a153658d8a4d928c6c6c50e750bc617b82f1231a0a429b1c3b726c50bce17982908013014c004898ea6d31de41cf8872a6cf0b9443953658a5e1c729b1c7950f361fdc3df82eea6c300ec98f535f868208c415c42ef870a0bbc148535d87c61b64880886aa09b1cb482653578d6a1c529a8c2a3007e4d362fc822ca6970b9c9a2c6bb21e14cf610982fe900f1bc40bf84dd100e4282999c6c90e394cc63fb8275054d4c6e2978716a61b003c00b8084a5fb1b242f451ad854e0a8c01f91aca5eb007c00880cea5af0f3c96c4d138d16344a969c3b105294ade0058164a5670b1c161805f21dd4a6600a800b01a14a261e6927ca22f445c01d8310a4fb05548e992e288bf117c9029264959b2b34620527b8786439a922c27f017244c2143c2870e6149060b88c06a47f1d7c68851158c7a44528f4c0630589445e18891e904550a5e88b8296a47b08fc16252378db21d4290ec2df0d961af467a51438e52450a68dc7271a3547f616382c10c4a094a8fac3cf245d0c2e1859324a3db12dc2b451d3a3d2474c1884dbd8d6a36f28f5c3ef25ad47a618885ff062906260328188a3bf0f9406d867d0b421244226920aa39304ec98051c7862617f469e499393260e5c82d51c184da09cc02c908ca3730a543dc87c10a922004230518780ba060a8bac2770521409e2909026a2bf19ec890515b87ca036c97e51478c921a8a89fc5290e35449634287548cc31a04330512383a60724294818c9ac702dc6b1802686170c2c98051158c521c52884c5a1248143ce02a8059058143b60bd92bca1c348f420450dd8cde1a6a86dc63d0e35431e25a86e30d7a3512850c5290a0542460e7830f0e3141fe16f833e82bb0f2c0ae80c703c94146042905100720792833c88120b3223c4355051806e021218ec05703050ace18e82b2a08b00dc043474b897615a2182c30507550ace1f0832105661d2a819c057031140be01b82a09f870b1c16086251f4701641294f8184e609b47adc0592211379602c90589bc7031c1504dd188423e8a127c24f20f609340318502844b0b7c11287fd0e4e3742566cacd06a230da6eec3b50e65376636393249af71f0424d8d7a9baf0f3c363876d0cce34f26eac3cf2079374e1d983b11671374616f87fd07da1ca467a46618cc2113a6e6c6210df9372e10c82a49b9319bc3b64dc78d96088418b4dbd84260c4a6dac5a1248936c611d83409b3f1af44c94d978c921a826c9c6490d3536461088d329b0309e41f8868908b2348c31490609aff1ca413e83aa844b0f2c11286cb062535ee400845e9aef125421084849ae7192410c826c9ae3074c86381cc8a47148c25791249adb076417090449ad33e047ad831f1f85344693292051a21358e136805904e5357e11190f484a3018c1284d5d829e05740134d118af6196c6884d5b895a152a6abc02101c9354e1ee8bb29a9f19341514d27873e0e441d28d269a97052c0134d4585c61aca69ec313062a01041154d3585c61af48584d3385c2009a695c6cb0e291be61668277077e15ec32d80a918d61f044008d0e8deb1be437a4d2985a2307a691c2c31a460b1a690d0191a4207aa693d057230e0eaa692c3db17a934761ee8d1c9a47017c1294d21807a034268ec3db18f5346e17183aa8d5b1ab42f44d1980b20932689c68d0bd11bd637a85e89a2302a4687c4911b2131ae32d8c6a9a1b0f4406582a69a171a2434d4d07848609b2682c7bf264d) (q (ReplayFast.packedGroup 6 0x36340298d649497188c347498f87fa069457048c98c421a3a341c6090c1635ba2f7c5ef1b75039e1e4873e80531a5401484a70942034c74d40298d06129c25080d31bde129c250869322ce00a446480d307f23a747438a3d1d2a182c2f688690c1601544c782ab01ce003404390c9038e3a0c8d98e90947b3a5421b8e98919300a425384a101a63a347378e871d42100c3d8c0fb2335011602287b08d7f21a488c4029a2ce129c25080d31d1a1a4c35f83f9005210dc74a40299d323a742f688c9005200ec7428ea11cde0a2c20180fb21961f463e882d8919301640438089038e09640478e851d4239bc145840301f6292235fc2bf01d11a0e25384a101a63a3425084a70d2a034c79984a70942034c34a86831d2a188c8238427002a42d474d84431d3216ec68b8d1509dd1a0e7b58069094e128406986950d26043446288c9149629e45078e730cb629fc2c29073121a1cec1c68391079e29b452e82cb147a295413786830d0e0b0459086bf23ae39f40a38a7a9ce73aac7548ea51d12475c739840323353dae25384a101a644d474a84a1094e1a540698f339d363b4e21d83f89b071d846c14de186d6439a6efc3c703c9370e338869e98430f3c2c2922e982b0fac3ab490ba7e62e2233bc6771fa90be632482f886270c4c73481ad1c290c4e0da81a91e610be6189800b0c361c1417c90930f9f50dc7ea42f986261f3c01b869700760a9437f870700720c5ca1a8f6b1f42242c17b82f91e65242e60a828b1ff51f3e30d831300161c1433b90931fa90c4e38283130f9e1a54a1a86771faa46ec769942f085e0b147fe8f7d1f423d4c158831f18421bc492747cf9ca63fb421f8fe28cef3fb421c8e52862750d438386ff0e0a4394a1b86970d2a0c4c7d08ffd011e0ff40d98fa11b8637147ff8ffb0cee4d348d082ed1efa0d5c02990c50a090c4e7d6901507fa3eb480990170f9e3dac33b828b05f243841898c148f9f377c6f0890b23420a147c28053055e14143e782d28cef3dac14582f9182e19dc61654379fda10c47f150e59faa186c215463580aa021a015c02b0c69185e30b90e4a86b1c1c7df54338842395aa18ce3d033a38627ddcfbb1f7e1cb47dc52778b4649da976d2fd25d950be83e86f120e13f167e3872d1f894ade00b92b6a1c30f14870431387860c4c2054feb9fd63fb43968fe6a85b1604269942b8aae1702a14c3c90e794dee16e937aa84f19b48c65425879240f2a11c34d080950861f88754a79f187421352bf93161adc95f516180be45829c5cf9908763e4a4c9c369132535ce1b78d7290df075c437536787a64f3a1b1c36326cd36d61f28db4a50f0ba49c543a5874a000432c8393054d440e1f191028c8f0f4494346418c82191a9c3c1d9270d507e58e81f3157d3eae55381f316093dbe37884fc9dc330e42888c3e9d672abc0f98b0c9827304c7598ee1055e3afa609cc131f563dbaa0ec1ff11c145360bf914c99cb0e341a14cd7961a21ac58e4cd3979621ac5f349c19382335c2858cd29383144428b8ce4937b27544e0850b1379506e294908093ab144428b89d49667052c599541983f22422a0bc59b0b2e302aa0ac59b1465504e1f983aaa82318ac2f4487790ee13f2a07d2e71c9150361668c6486270e5c1c68312a81705540e95409803a003c0684d5f87960a8c6af82a68e87164c3a153f98a222ffa16bc2af05ad4b9e7f2843b1f9532d62b7856d196946f62178718a34b2dfc9fc8a1a966712dc8d24b2fa37a2ccc1678b2ea37b0b441668b3ca3134b9c8c491bca80f15bc2b68a82a7df4fbc50e54058b26419404a887a8bef17dc2fc831285af184416b4b5996b232f40538a769be337c45748513197d37c628c850b15d52d862b9856f0ada2d826f6c5ab21fe27c40f98a04821737b4717810b1c7527262b7856d139137ae50d8d3b83fa2a9a084cdf11a7604240898dea88db163c2364c678ba6319aa01c0a7160d02fe05f8026a34b0b848d247838b9e1e0a5b2c5710ae615bc5b2500f96fe07e45824e5da006403c21d8e5ca8032f740fc8b1281bb037455881f3161d03760ff80dc9a9700e46a5808aa7ff016c01d8088a7fb02a40528b1293eb16ac4fa8411141a07cc4fc53eba7ea4faa9fdd35b144a07e450253f985a22dda7c1c5710ade2fea63ec2cd18f928de51b8f82997715c42b78cba9a67415c69983aaa7d72e545d482cd14493e0e61193eb182d304e15882ad1f0528de6098a369f570adc7d553f794362dfc1678b7888f3030c23c53f5a7ea2e3c1678a1ca7eb0b2c1688a1ea7e72dfc1008a1a86530f6c19453f1929224ac9328962a7df499451853ed90e22e529f5c2cd1475336e2b8856f0ada336a9f3c5ab21f627c40ff8a249f1f2de41658b7694730d4451c4f019df238d40d48f00946f4f9c51b4c1385a20b3c6094ef99f1e38bc0d58ef8a7d3165c27451ff8cb60efc8ff53e7859628d29f2c58d13054bf600b800b02d51aee35d92fca7c7020c093518d8b1646329f0c3df181d4a0e153804125054f7e2c586bf0e7d4f7619282b8a7b705ec1228344a7b317d42fd8714a2ab0f1c8aa5241a4822f5252bc58d14ad4f5e2c681eaa11f0154847516d86ca08ec8b68778a6ef17f41174033a6ee00ca920d2411575195600e82e50ca94f5661b8c31069a31026e3c36f1b8d378e10d8de2a7a7) (ReplayFast.packedGroup 6 0x144428b851d0c9213cc38e8e370e3613d44ee89e712021b348a6899b13420d344d9939b04e6423482e822e88ff0f0c972426584ca11fa27ac6490bba175400d80130ec61d7427a827304e214144f4890313c24d7c366908d24f208ba282c5d5002615049cb83c3045d13d64db86e9135913ce1bc837512021d8c47844d1883a4f22211c9d513ca14344ec40af8b4e02ba187c30f084610e420c82650cee10dc725841d094e38c420184d11186023c21088d30b461c1c27e44d1894e006c07d81071bf243bc6f74423861e099420c86770846129c20c81b11f26043420188c324d22292211c4191c890c3e20c8a79084611fc72484191f96106497380250026008426885810b0616142c384a7019e3a6408088d9115623348fd80ad02d622dc34b8feb061e0a92268c41b083a15a42d184a7003600840728ecb01ee1084469447f9c9210647eb84351f95108e20c8c6f1a05104620c841d1edd099613284191c8a10c4723440787863782057c419083a02ba1d4c44d253d0cf61e1840c865f1e7c2a5432d8e4a16948274265883210fc21c8fc8849b0cbc196423586420abc11a4227828a05045944209985e2c8c0a18ac283770aac15882af1d9645847bb412b878e4892078c0f1021a03ec6ff40f19d7e03dc71a40e7a71638c2071c1f1154d01d624c940080e3403c5c4406f8b0a039a023c4ad235e4cb2018d30d02d100b63a38a42805711fc422400987f20024018802b19f610d46d0402b801200b453c80470056371438887051b7e0e541ce869508121c946db8d791b161d1c1ff8c44808f011c6d64053a1fe37b45174051a7ce43ec517404b882227d44ff8a7303e22852023c009006210ec67d4031805a366a004c00900aa0164015839d074e0b046b58d2d18aa35e2004c03b005a00ac1d38395011600242ea822b045a00c450382a7008e014c34b8dac808f022c1ce905b038e35e46e78d8a80630e541d1804701c601bc3858dac801315941d3802b007602240048031003a022c01683950746082c02381c3038e012c05991d3044d012e015803b011600b42b283a7011200240188047038e070c897839d013e037c028918920fe0e541ce84070aa6406468b8d6b1af235046c58d4d03be0ff418f8b468063281c08d809e801300ac01d808b011200b41d3839d0746158410580270256012c0388a07023601446a58139037a05dc8fe824d1b36345c6968d6b1af23504018809304120ab40044071805a011e6cd8da10862369a016c04719f600ac01d805b01164ffc20c83a70aca082c01689910236027c0138051166645ba028c02b074e0e54113822d0bfa0a9a025d12f038604e2016c04719f6012c015803b00b6022c1ce83a3131e44bc0e3802d0f5d012e0288dac808f01446d6844300e200ac6d380471b76012c6b5907100ce41f418d904709be13d46db8dbf0c0a1b7a025c60b009218cc42f80eb04720c6c214804b1a9a0c946df40478832107c3948727041617fc38780470bd221a46c58d6b0c0601d2038c419083e00ac394856507520e542ad839d0aa60e8c10585eb008e434c6b58da70bde21a438783411b1637142048d7906420ffc619406f8386071c18a4051841617e463c404b8e4e1c943138a7a805b41c46b0907c805700ac89a802d1b35011e394872708325042016c04719f600ac12d8dad0056095c6c5806f1b7600b40c781b50352067c6d38d411a9a134484b402d80de36ec21d8609009600b40288422805b2044407878110ce01c48ee8637005a345c6d98d41061e05d2028c4df00de36ec015843b009601446a680f11b7e184c6d381bb1a2e1724433877f00e200b46a0830f231d06ee21d84f323b903c639387250c520cf437e405189ca01446d387011b7d01be21d86090056095c6bc863110ce1dfc8a981af1b1500ae6b5802b008e33ea015c02b01d6217c0dd806f1b4e110c43a406f95c21c3c01580eb10be06ec3058a5c805701240dd802b087635e42828d9b04ca36da015c1bb10ea012457081bb1af2219c3bf802b10be203428291190c1608e418d80f1055636dc6968d17012a23243d98d4d00ba292c6cd8617227a137c07790a300de00b46a04a4b8e521c9452548c99b6e1ca439288c91b7d099639483a7073a1c9431191d705821a3a0ddcae104ca36b20c4c12f16421c6427b81bb031131e6394872708324db2434c7290aca0ea42ad85531b7e366c20c90d280eb21a403a4ae1808e4e6253dc4f50df929e66d38cfb0872366a4c7c98f1b4d29762f78632931f10f46d04047808e29e413182590f5f35346b58d8b1af2452418f819b0f5d1a0e9fd93c7145d13e606e8abb04cf2f8c0f88b18808f011c2148047085e1064131825904ce1ca4393820b0e3217fc2f48623074e0e7416183a306820e5487c8dbf1ad6362c6bc8db706420abc52e404784b2098c1fc8a7909f2011a310c6ed09f913e602b839d0746014c0df84f90682422c1ca839d080e0e8c1a08dbf1ad6362c6bc8d410642263a023c39d0746011c1a08053037e061a071cda10866366a023c04700a7366c21b8da6808f366c34187270e4a011c37e8d6b06361c0488d85ef10d1011e37786210b9e00ec86480ef072a0e8c0238701062a08bc14285ef1af21a0c31988630fa60b641fe8d651b1e014c0714a7984ce36b252ec3fd18f12956313831880a7))))) (q (q (q (ReplayFast.packedGroup 6 0x2d32458c4ad10eb15dc95f486388f213e242fc32d1101203e02c826103851fd630f82611f451f46043803903d91ebe15f868e8c6717c43194749823a4112325c03900ae46722f6c4af0a3e134a2f1c0af173d02fe00980b5017d150600980bb2181089e6788e0503223862104c2270411010e6f885408007004c02180028a97003c8934541998233142878aec870750045fc40af960e07e45ca402582aa4aaa010c35b2355004e010802512aa004c43183f8804b1f444ad85410706253c009854b0c9627242cb850b015e25a43b085e312c600942db885f10aa1ea4441898b126500962a080250a95178e4ad80af09be17b42a045d5884236522a5c8750fe9150643a80211a6110769639300882320c440d4383883a004a015c59f0e4212b42b685b710a6223c41c874d0e9213a41c1802a80430084009c013116221d42a0841111e115060fd88e488370f4c33790bc865b223c6da40258916106c3d7401b8cb24b42009c013101e256a009c875127a0fe400d852b10ea178c2ea80250026152c2c3928b110a030c481867912c60cb44a4854112550cb61fc801b0a5621d42a5890312c60cb43af8968921316943a94903804a21a2480c5530ab6170a47ecec31ee23eba46cc0c10541234e3ae9264919b0dd496448c9838e06f428148c3878e0d7a45bc3e50cfa036c88448ab8866110472248a58a5605a243dc577095a051495f4875811e0dd4492486d8e22023a010c531004121a66ec93a090cb020c9cd48638a52006a318c88b0a12497a20dc41b0c61217e4b185710b6e215444193f08a97152c48447f58fea24f2318c5910c61215e17b8f6c8f4f0f443d3477f87d6475220cc43b1c8d02be3e887f5015e50643e840af8fa2203c20c8529015d10662cc841d0c9610644de8943129225544a78421095a3f546cc87630efe47244b14823903a215a407c80f0fa120462108482901f07fc472480d8ec637723fac2011161185e1f886168fa7208c2db47d1924a441449e47cf8e0e1a8a3d9c3c307d64b623d7c48f092626e21acc35908fd056e366852f02b51eae06081248f4f030482a441d82ae14bc20e478d8cde4b423c0c66d25a11dfe20c844d0aea130c6ca91ae8cff164c1ea92d1207a19fa36fc3d30cde1cf235fc3d324c519fe337887a8bf317e47db464b8836164431bc4a50c63030c23745ed8b5217b2313c66f25d1185e34482c6883b10749e9461387aa07b22f5c3c30bd5183e2c892fa809b01347df460b8d8e18261e783148bf338dc21d8fb086d30da404745f3876a4a9a2f7c3bb0f1a262a2f6c72303ae164c82745eb85be0d6418a45dd8b321726247884c8a9724f40f888e48a83196c7fd44d18b36360a235d0af0b6d108e2ae85c0882307ec49e432d83ae161c196430f8daa1c72017c5a309fd00861fc801b804200bc934801b00260aae882808a84cb0c7c8ae404585121f42010c93d004201141558265051600bc00d91590026468c044802108321c3438384a709b2140c21142ab804200bc145826904cb099420c82ab086e100c7c942ab88063e62145c04d1f7e0ff47d0426584ca10dc7fa426588323f520ddc5870b81013620084031f11011620c87cf004200bc02681bb008a004c00d802f004210648d191590e1a1c1c28184d90b8a108a0ddc04d083209a4022c04507fe3e4c2188f94809b10640268fcd087a3f22026c43708623f62022c4191f6610c47d840218b9200840dd86491249008649286491fca099401085c9124a00bc2ee801b002618247658fe70bda0a2c0228f7704ba3ed47cb830f0fa60134155908d06363fb41ff82d90c6603bc43280870fea063c1aa430f8b9218240108fe705a717b44318632809b1f4c16983ff1fd901167cb82ad008a0132145c5c9005e24941328ecb00423f9c1878f6305163e5a187c5ed0c1209647cb86bf1eed099600d802f0236355a010c02f00260084132811d08d61a5c0688693050a0a7c187802f023a006c877430f8b9224940178fe50c123b2c7cb8f631fd23fb415885f10c66217c43180eb0fa644641698f7707fe09747da42658b9200bc132811b0d263fa42408eca84cb1a5c7f28419147a3e5c7f68013003600bc043892506f23ed41ff9211020e230a0ddcfd708663f92017c419061e099420884f309a217ac34a86970cee15042f7854b005e25ec2e48fe71fd217cc145860f0c9606ec86587a70f5621b43e9867f0ec20b4a2f7c2650832104427985d50bba17ac2a086770d2e1a542688c6f061e29e400d8013045a08ac8ca876d07963ddc7f482af12fe25ec4b787631bc225ca2f5c4190822192427945c988323f2a2a5c4d11ec515067cb84d189a2106420884f30cee0c3c324897f12f61d742888981015e25e2268c419082213cc18784d10c9225dc28b897a89e74b9c21c84431f99104672484f309a2106433b8265061e1754009841d0846150434b864908221db4116870d0dfe38ac71b84fd0a9a41cc97483d31c9a38c41458d1e8a831064282ce4509eb10dc7254411861e13cc268842304ca106420e86970c921db439d94290a9a13f420887071c6e4f5428b897689a31b1426844f3861e256c27984f50a0a106433b875d1301141628280af1c92144428e926911f9141620c86770eba1d8c4db80af135a1444a1944f592fe13ce20c86770bba175400d80131c92) (ReplayFast.packedGroup 6 0x4dea302c60520752036004919689bb0d9c26e475b87e21d6a327c399101911a6234864e919b00246a442f5876e0bd2178c3bd05e10ace15b82b2870b031c4b9438187020e1232ac1d90ca923161f689789177167c881437d8bea4e9a177c37d05dd22ce2ce8d76915b0efc635422586ba0892453d35b278d228e1b3935e901b0e9c4b7480787d60b22156c2791a19007e00f8ee5055a3e1a3cec3d111b100461b780108c270d3416e93c08bcf50941e485930c4e34822efc4bb2405175e34982c489eb0d9c40344238eba21aa1d0c55508450ac62d2930e85570b749c142118ae22032105c59b0e9d03362c9861280470dd463c401f8cf623f415882af1d6900663ce92168023175c00880230bce082c06688a3114e007c36a81690032233447382ab042225c2155c8a71146007c00c820b119a25d2108c1451e461adc4be401980220064155420f834a38020d3c20f034e06c40d98e04841f083c71e81a51c19083e0d781a31e2106760ce820f0332068c778420f833a38340c88e20803f228c01192130aae14ac2c08011003e058c26a419d834e06c40ce8e00803f228c96180110032021c453820b119a007a106c1af03323d0a00fc8a70a5650b410792130aba156c10883c707560fa490785df11464b0c0088019010e0fe400f80e52102023c38684f301ce392410684f51c5a0e846fd48a79166033445d88a712be161c0088023114622b4295816920320f442928927125e161c80c83d10032177c84080110046221400f88dd119e021c46280d1028a128449648dd8c1e252c4a28951117f196c18448a7917622cc45180cd0bae004401185e702c6237445388bf24e614ac36a88e9028207c447089a691d3246c0a288e18d6e3c8a45fc9af03e2247a453c8bf03e2229a46ec99503e2243a45dc8a311c122ce451910e8cef19dc1fc48a3924617961bc8c7886770de44f2432d865a4342134c5812535040636c832a819b177c00c833b0a6214ac2929081120a0fe406688f911d200440118169274223740a384211e2d033619d85310a56149448280cd07f200642ef90810022179c01184bb02d21614391826900d24e842f2892d126a350c080426987f200442f38023097605a42c28723274209a42f2c143028a243a134c0190bbe42041348f168203179400f810084d300642f28011003e34fc703808b020200640118f190866061478e8eeb04d2066c78541018b724b02066c33b0a56008c29893a1019a23cc46281ef1229033619d8531004614ac9d080cd0022006404389050bbe14948408169116623a445188dd028e381c0808e7a916722ec0a28e0700d6229c4598935035e07c47868375117d24d621d8f1d035e1c4478548bb917607bc487492d9c0e3c5c21a8f18920b0cec295894a8677161419d83d5125a07ac9568904925b0cec99b802327412416008801f255e40f4068433b920a0cec456d27311590cee19d81ef11c10336008801f019a103c97a44e388420fe219dc585125e24b4914929b0032177c840833b158224e448281f5255a22b219dc951120a0044011838d244e252c0b58147126a0d9c0e68f0d1e220cec2718fbc926b33b41bc8922925b0d2c497820d0022008c4828cf5163e0e34913894b02d6051c6818939069a24d41f684dd12a224b44b285e50bbe006449f90810d1e108433e8f2c9a0716141f3922919d92c7e560834b0bbe00641088939069a24d44918b1f03ea10044568083210219dc49f4cf590b24a0449a834d127133b62ef80110032008c2f3818d0dfa073498d816a89bb05fc26e4c798c924dfa637c5a724150cae16e832a98ab1b9c37086d1231930be32f8c2f0eb215342ac90730722195a617c38d073241cc2a88656984b1bd4853475b8d121d6a59dc0a9014e2cea0d4cc251c3e3d040d48eee984b3094705819f1e1d30960ca81931c7525a6163896905812d1e2478a28819f005400580ce966f0b7c95e4b3584b23e8a594c2df06b60c52593c71f0aee1fe22a1c45d0a86130a244c59d092a10842444ae1825e4062561c6e70d1a508253dc2cb21a129e62ba846294db14c44f04a5d8b461702525c85f1315290e819800f219128f61b881cc93f7169460a432d865a200a4fac5a70ea517b62c286c50bd927a62c3922893cf10847ab49e58106074a4f0c5872535277614c829d0755276639f854d0aaa1d5c82b842c93ab1bc40bf90a08027025401e801292b717641ae82df0bb6173c4ad49c987a644a49b390730cca17a242cc6eb10b126f603090949373193431185e8936f489c8c6838f071a42c43aa86850da126ce37590a8935b12b42cb84ea8947160c25185c2846b183411a49a18232442a327c64f0132114a009c0132051266e0098d90931f004c699498180264f7a4bfc0131ab91aee00986ba92f7004c9db4979802648724bbc0131a2525ce0098d6292df004c69342258026089237ac0130de910b6009842c90b7004c42d496980262cda091c01302450b5600982d48fab004c3ea496380264ad24adc01319e925560098b34929f004c6124949802633b24a1c01326451b4600986d08cd3004c33446c180261b0249ec013210d02ce00980b29267004c841492b80262c9a320c0130c81249600990ea9207004c86f416d802605b22f4c0130bd1009e009802691e3169c374875291cb27ec5728a6d03de)) (q (ReplayFast.packedGroup 6 0x1b5c40948f7908e12344e548eb8b0e160c463848b0b42241c0808417082a1c84424883109821ad4261813b11be050c0a388f710261b6455988eb0bd623b247bc847156623ea463c1d5091a2462266cc6b1361117e33d86d7118d09a620b84150e42167c422410188be13344d4852b099a117c08089b504d226a2266c101099a48e44b348c7882e104c20a859d09064d1c2744813882e104c6a144cda4d223dc42389bb1a7e04044ef928113b61c7c266891d1a1a07544e98859133e05c42ce846c899b04041e384cd13be27ec1f589e10e12102a266c52b13c2259a1f1c5b90b0e3ac48f981d70e4a119448784cc8203237c4888813118e105c2098941129a241c4b683c7060e24c492a88e3126e14540b883e3020241bc2754911908e254a463c8470b3e254a409c81324d2237a409c8df129a07543908847082e104c20a87fb0a56484c2e285950916254c4a088e312c214542bf88c70ff205c44098825107624dc223848309d20d840cf87471f8d237e22f893a918f1c842cf846c908f149442348b9a4fe24a2454c5750823117420884c2908f168c0dd8d030b46117c20b84151a5a22a445c8721108e244c4d189a503aa126c053845d102e16844224847917222a42d18d031a5a231c0ea8947014e1c8420b84150b42211c2e2881d09161172463c8a9241e023c48e891701de49a41b5837511be24440b3808d00d6146c0a28e0c9173117c49d880712cd22a62d18d031172231c93985c5119622a446d927f217622d40568028918f117c46348b988be22e4463d273118122e639085a31a0634b420b8413082a49cc46588c7115212346b181d50b42235c5a08847104a2074241845b08ba19f432c865b014222e483488b49a5b15ac2e04d038b462142236c4170826340a22fc46d255a11b422f8d2c9aaf1a7c6a6c6b912a9117e22f89471a97161c2538d4181864cd4251446d88be350423688cb0a6207ec47a446d9a82149423689611a9622ba236c4a10b0619b42e1855908d9352e6a085310942352c96a89669a971d7c209894111c601ac24a900922de398a6a0c90508be251a698c8151a61349e032909288bf349c6a6845f1a4e278269fcd3f0a3614544e94d3f91ee143447d4d33884e493c6a0445f9aae117c6a584a71a7e4cdc483445f88be355c2538d329aaf349c2e2445f9a96259c6ab9317211202844b0875f128224a4246845e9ac716142e04d5d882e435a6a5cd4b129a35746ab4d618a1a0fe26aec5871282143491489529aaf349c6a6d2731a7e241a6a5cd4b120e34b40fa92ad115d352e4b38d270b0e115420992732452352c4b092af20ca4a6484a8fca9a97349c3af8fec9a7f07d44574d279a4e34fc4b34d498e5a130269fc5311a7e34b26a1cb41239d350634289089a7f14c49248d3391c607ec4574d31882601ac2234d278a4a14ac2988509129a349c696c8e303e2241a693cd27105a20cc41c881507f2105c20988e312a6167c2758199091a111a693c5870aea105c261813b1836238c0a289309a3f46bc2614d17a0ca50244344d1588b6344e20884c09a1b15fc2bc89da9a072d0441d84ea99eb499432d8ced911220742314c97a38a117263cc13b03a531ae4d288c12606244a29bd22b1091131e26385370995191610e864504e5315613c838f05ca0a8c82a803f004d10ee7fa843b1fa9182616f8608984b09e44aa8d9323592d7610c8f809683105420b87f8963f0fb49854af38b0a1c3c384873f071a476256cc06120712b060a4854080eb01d41fc4165807a4e140b24a4387aa50124f2c66f0d3d26be85389ae93bb09fc04f49c9804e058c0b480b727ad26e61e881ea936f0b746c249af93ea061a4a5c94b135e2a6c0a38af2935f05040a28b5c92972d0456c8143192d1d2608e803700aa43d43ea8748802300444a5491b8022246a470c01111c10e9600883a491cf004447340138022004a4d6c0111849269e00889b8930300444e4495b8022256a2a0c0110a8102fe00880be8d5b0044356497f802226024bdc01112fd1aee00886ba92ef00444bd48c5802223124b1c01112ed0e160088384844b004411246f580221bd2216c0110859216e008885a92af00444b14955802225524a7c011129d25260088948928700444a146d180221b42334c0110cd11b0600886c0927b004449e40b3802202ca499c01112651f5600887d48c830044320416d802205b22f4c0110bd1009e008802692730e3c39c86b29247113445945e58b1e4dca011c3e51d79004649185e5004600444ab89388023004463c49958b0a45ca4abd41d12ad25f61e6847892f30dc46eb455d873615743ac4975a2d607924b9c3bf24ca196c92b49718b461494428496f8ae249844c54965910e22343ee88092599257e25085c292a3087460c494b8b1a24f481349458ec22a4a43bd07110ed24fe350864d0d4524d6324833984e200ec136433586720cd41d5492f85ca4bba493c1bf1485247e2bc81470989246e2c586c5231a199c32f873f0e260e3c31e90f10bd12456321933288bf196c22f490f8132119c85a4905894217123a1c3d50e850e960ec80b3074923e60bb81cc91e704ec0f040e3960a038c5bf48e98d0a4482473c52f22420d9c37586810d0a1aec38b48e198aa1b144db48c586ba2312323c7a90c8d237628589ac91b300244ee48cf869e) (ReplayFast.packedGroup 6 0x23bc23681fd0999001e29a8907000e4c0493489b0800f001c4838535000a11b429b859b0e4204ec0ab85cb1352211c2948da28b97001c29a853712c2241c1bb84128a6f49a44d5453588da241c1008961115e4aec981894d128e08e420ec49907f1104e4a185290dda436a1c3c17f0de24c421bfc58d0ae24f940f380a111d900164838007000a259c1bf838722aa26aa1c3c80712750dfe4b0810106fe25642b88763070e254c209841511e219ec2cc848f0fa50e1e4a988af128e0b241c6847886ff0404100895884d349941659042800b09a496880050cda2742002c269000a1e044e5400587aa4c949688593000908e62b7841504720d7e9e2845c8473105c40d88310839001635c85fb0b9a00142e584130dd223c44d381231fa63f2c7b986db1afa21e47d887b7064208e2134c4550202105c20a92d1266e4c944a186590a6e1ad413484c11066207422d848f13c605cc4f6426993a6277c0b9c68511e1001e483846d000e251c13480070a6a0d7c0b9849d260204ec0ab90650142117c4a6435f82e6232c24793010276055c46893c508bd05ce4b088df06be0dfc236859702e623044658763091e10542db884d10aa22d440c83d125e611721bfc35f12c2237c08084151bbe02841bf88d5139a0e1c248845c870f040418389d7082e206c41884c10d6a1adc4c9899886ff0d7c6ef80a1060e258446f84150b2e25341bf88cb091e117440c877f10aa22a42db437f91be251c6ef80a1082e105424e845d103620c426086b50d6e264c498435f92c204ec0ab8155117a235c46380a1129a23dc2cb83c711be1c7c20b84130986211c41686a906fe0e1c41c885527d223741af8d5d0b6e12744cb435f91be105c26188370eee16d41af845f133a265c19192f091ef04044eb89cd0922117a45ec10112b2055c0aa88f70276237c45e88d1040226a245ec597082e130c354885511f635742db849d117923ee3b1893a91ef04044e689a5138e23ec4cb48c792c2235c463894691af05540ab810111aa234445e88490efe22a2463c3c702aa055c09d88df0202105c46b89d71332130c35b8831110e26149d489890cb2231a46bc157093a165c4a6882f122514d60038269020214d418392bb262e235c46f89cf0ade27aa46fc1010ae215ec4e648d78202235c4ac4463908a205c23148db82ee05ec2a048d791ee258229ac269000e14d429b846d129a4c04832813b0142105c2618833103a035c4a345378202236c4eb8575139914d608088d70ad614d429d8cdb207e14dc4f548d792c2237c080895902aa04ec46b87630eba24ec489c77f12cd237e4a6810111be2562488c4c121aa261246fc8df12c223dc971893b126223ee3b1884891ef028406088ed882a24ec49489470ec633d246fc417082610547588ddf0a9a028406089611252251c32d8463102e207441c888927d2234c36b8c1512cd236e2b6856f138d14de08089d70a6e2662003c2690202164400387852082030c81f90650c1e256409d896112761d8c46bc417129a21d4498400784d21e04003830708da22bc0b9c2011275001e4a6846d12c211dc49885710b2e137c20b84130a6e1adc260882d107213ac6dc84131b463654003907d1acd001e003870f0e1636a40b98d86909315dc6ae45378e3e105c20a85770d6e14da423c417082a15b468f426984d2238a3e9c7d3090509a6483846d04d217ac4248597082a235c820894d128e16342b7906b0142211c45cc8b90b6d235e0fe88ae9173208c22e48a991ae1d7446d4849929a1fec4b0875d22aa259a2f5c1ff127515e632d8462897b24f48a5446d82022562134c10112b217ac25e84df020209a42998da284d315b42cf8721082e09a4236882d0af118261ae8608905f15b420b90651bbe258409d875d098620bc2db45eb820210544ac890712ce07f42cb81ff0ada22bc49d9041128e17ac423845d08b6028483289610cb622e2423c101091e25622f5c4170826205c40d8839106217aa409c13b0c1d17ae27585798322130a22fc417082a22a2080c911128204042bc884711be14344b3846508be27ea2bcc8df0202105c39089110b3e21240ea857904d220b44a0850d1026130c26086d90276051c35a89370bd624c2424c849120d23ae2508ab2909323b42c188491222167c42388df0202105c758904102762504457850d11d6130c4718d31106523b64a388491222237c080841711da206c41889070b0e3ac44a0813b0a1a130a476c84711be105422e80a123e6241a463d19326e921260808575128e237c0808577284a2582423c101108e15dc2bc857511be212449089c3139e47cc061849511ad212646f83c9108e04042ba903d128d211e2458847118e26fc47b89c511da211c4df859f0b8a14242c389171566212247bc847118e26fc24585c50a12237c94089fb22ae270c36b85870e3e245c0ea859d1025231e24588c722ae259c24588c711da2442475c8df0202105c2098eb1078e04ec1af88ea91db170c2ca85c50a12237c080841708262acc42489071d620f1c09d925511d7130c416883909d21b6449b48498e42237c08081d51092204c23683e706c2495436b816f26d521263908417082a0754424881310621b64261814311d9231e24585c50a1223ac2c38583118e161424585c50a12237c47b859d091a27444e789fb0e3e))) (q (q (ReplayFast.packedGroup 6 0x5744c24993924a0eaa4b0d2690eef4f9c4b087771326105e3b187611462105c519499392c228923bbd3e711da26143bb49898b32123c4b7441791da105a3bbd3e70a5225841e881e90f1a26242d391eb144a28ac50f8a211462288c9b1877727ed26265198a2b143e28845258a3092c34f9c476898512c216cc80f820117ba12741e893e703d214a45dd8bdf17520f443c68be50eba1adc5f386cf11e20b241cc80e901b63b7477186930eee46b24b0d3e711da25844c2c15516664b8c05b802702fa259e2948a3c92c308049f3896117ce23b44b38be5082f4c048328149016e009c0be86e9082e42824b3c201177625845f3901f17ba0f4410093e703d22f7c4c5888120ea2ea42d3849d0dd21d4c33d859901b649b24b0d01f04022f744148ba892b314f443a482387ca208a4a2c7450f1a25124a9c6b702760b741a69294929b02dc04f855113710aae1a782aa928b25343b18944929b29dc3ae8a74804b0f44012445f88be28224a3d207226525061cc9105235924ee3bc926907c6164c3bc94250c4e23d249bd32512861c3434386a0922711a49d146f58dea1162471c017001605a2018c039006104c600e813122f11d0e98f81750e851de6516877912262f823bcc8e307c628b498090650276028449b867f0f024b449928095012e196435a8be103f62e745fb8ab9260e4aec5e18bff0aea343c40d88210fba1f0c309932717a62ec43bc8b86926f0f8c95788e29263126c90c492987a619bc36f93670d72309209ec23f027924863448c2f261e153422c86e70dc2245c368936e901b2034162491da6ce10b248bc42d284123d699b8d1691ab006c50442f38f760ebc1ee827705e64eb245ec0c7004d22be17280268ceb0f546ec922702d1199633a86650bd10f8e1f18c0890ff21fc34483f10c92342c3aa86e112ad0f8e47a83e3145a235445e9269115e245c15885310c920de445a90d90e3a1c6c365894f12aa1a8425086790f060a0437e891987da496a48bcc1d05a230fa45ac64906f2436438e88b50e3523fe31486fc915f22bc47f48bd87c649a445e491383ea2c5a45ec8bd11aa0f8c5168be103ea2c5c3ea890f170d232e25088ca921f08f403d939a8eef0de4324871b0eee1c7486c937d1f01241e4ab869a91ff31441678c6091eb23d460448fb8ade337a47bc0cf21dd23d61f1926911aa22f41588be111ee3e8245ecbe1117a07d451648bd97c223541f188f5145a14c42e284a1117a23de3af8c0a917b2ec445e8bf691eb23541f18a6d162d235646a88e291df255c959905491c7301c4718be091db0f4471948e3840228b246fcbc30d6e2ffa46bc37721cd235693483e291a3095438d438b8a920e2a465c671228d0f8e60483e31571231e324871487c70f8c0fd8a2c91831c9c852476b8272009a002c0050ed522f64148c0a90f31d7c41443e395720f8c43c47178d46196442d871691732b643504879945a07bc58b4849878a49523e5c1410286326a3bac5770d6e4ea2397c2cd04ee22b21f1c879145a2f848f9921f07c6028409d812b0e5e407c6058bb1173a212406d827722b61f2c3ba8bed00d6125408a472f98162fdc5d8857b0df212442268829090e2e7441293750fb620641f3808f246a11845e9834b17861cbc82642f591061c7c9dd90cf0a760bd2414c487105236d245ad3610c5208ec37e48af85a231f2454c75d0ec6332243ccc07145a07f455c4849973a0b345d845a58a624a6a1f1d21f23e6161c0eb87250b4a11944fd915713c2243c1f192db0ad1211e32d926510734814504482f92ae3152411c67d091e49323e9c5930c4d0c2e185808e8f6f1b9c48447778c922d7438d4717a6ae1cda163c955058d0cde2a083368df712d42f446db84324b2a236c63d0da10016002846d03e607e449d926911c517ae35d87150c864d2c2f445cd8dd647ac2ab85cb0316448434286810da24dbc2f445cb85ce444a29bc529218e1db436383710da21bb438b45358e4647d43b683cf0d8e153c2a686670cbe276421683970d661d4c34286d0899b246c333865f08c71bb437185e8882b19648c641018d0230ba040c6fb0eb50016080800512b1001e040836300f6009a002c907000a001c20a441791e2188c4a140c9817203240134007800e4cdc4b0437f8a220fe2183c6810859001e0038571082e0c1c8449317014224ec47680c306fd105e0028415847225321bfc201115d0d7e0aa8b3325c615040be8077039508e628b83f8800f0014471851d12810016483800508da001c1af823911c61d742cd8571082a22bc100893b060e2534424893108ee4b8c4a380a1093a22e211cc4170c1e15c43ae837f03ca0284060823911d90dfe30783c7079a0dfc49888491299105e3ae8417129a212447181551261105e0ab88e286bf17ac0fe88af047341042b884150472028406089471252196c67688d2847341044a3906b0b1a166c4a6848f105d001e003800508da241c11c89610b361c8447181fd115e41044a3856f06be105a22fc8230b6d105e83280a1082e105496886591b82118a1afd06501424c0409d85b5264a117c362894c8473001c2368239136207fc47f4239800e0014236890704721e043b0859b082a14d4266856f0b6e215440c835e8a6b123c266c1ff11e908e62368907099a26942478239266e26a2266c455000e) (ReplayFast.packedGroup 6 0x2a8c5534ce1a20a3eaa551c065220a0fe424c851d185e2e342b7859b08d5280655181f71401250632d80ad1071199640e8a088c4f309c14a4503a0f20e6491a8409a20a102227ed2350ff60f242c9894310d2023c9a993010c7a1bb400b8d7d1d1e1a84823850288130f1c060879d2506377a0dac3c90dbe19bc6e489410dbe1ae4313854d0a9e4d9c6e483c921f210249ca86650e1e09f427e81b50c4617a24a2c945266e338268fc0a92805343660892651745340e0ba869c99db0e5c8e341b58c4e43742a7854d036a274a647c2cd17452cee59d8a19015a29425ecc3e515552ef624b8d02924b2edc519466587a619923a4c92517b10cde00783368e871d24896430d891e33b2182c30d060900fe01f87429253161c5de402586da009243dc50f10f50ee61d783b88dcb372449445cb8dca172a4adc3ed12b50ace39082b28057142c0154385853e0e12104c18f041121a699b886880cb019464781ff156901960328ca7891e2f72572cae503e62d32360c3cf0d821cfa647c48f00c92b9e2478ae681af028406b4c6f84b20a9262dcca724ca316a53dc56f0ada2bd23a8c3bb0e3e14640a286b717d5159e447907507ca19f43a884830dae4ac2266c143191d0ef629084cd2319019603281ff01ba4f9c55a8aab0b320ef455e87630ace2afc6da88931132220c41a926515524f9455b8675a17e0fe22b3c6cf13f62adc1648399076a1d8c5578567155a443416e898b0d6e060c4438aa9267a1e722b3c17311e21a044fd8ab70dd2431c2b385e90696190c6954567879a169c37487630b3215bc0c18aa9130603040f2813b182a14242db885510321aa494e84c70cb21ad42b38aa6877b07fc9f3867520ca49d455f80a115521d846da82770596224c3dd801b25a509a61d88a7a83070ed41344065877a32ec06e93e715622ea45ee8be50b3201945f383e50cfa1d743a788931132220c41a88d30b6e2e5428c93e517bd01961de80dd27ce2ac45f28cbb1a1a169c37486cf05920e3468f8bdf18de148403290fd0305347e478867b05920e343678bcb0b4e1ba45ee844d0b324f9c28c82ab109a16dc5dd8b9510a6260c06090750a9e07946768483029e036420f8507063a047a686cba90b661b3c1648bcb071a0e641ec89fb17be347c5dd834f05ba0eec35b814513be0c0413b87dd172a221c0608d0c9a3f05cc47886810dd2431c67a85e90c861c541b78b7e9a2f00e408f4d0da48e1cda4efc71f0d6e0d3c16e814517d50ef606e93010276419405083d525a24c9491386590d6a32d45588bdd17be282428c881b1062132a00cc3bd03aa0b7400c46758e46169c47880dd0b26419498093532396277c33a446b88d636d2685d40d1901340e2478a6e99eb431c36585e8938f08bc020803f0199270e01b89c2800709e4001482f8d461a7c31e934d105e1a3a4c9c9c70e2923f69e68992803f007c47e4ced8b3249b2150c925054120be13e8d4e8b8f098c2e382a0800709144178003075520be1738247105d337e2a6913a99bb460c138427b84f6027a497c03909a906060c0892e9937087413746658dc619925dbc0db176d31f60da8500983b4d4415346218a9e153431046658dda1c0c33246b18e36307438e46658cca1cf20dad1bf09f9017e02f805504e106b67808ef9036a06b470145638ac61ac2635c27921e6022401d902e98ab076484c4c51819e4112617cb8d0eba2e2a612c6a1127e1a3a187d0d9061d30762ff8462982b153c4e9925d09f92fb615385fd054126a625789a88d63158435883aa97b3009c45e809e929b09ec4a643b987760ee45ab4b81889a15bc06b905f08b52d765c093a8968319241bc939c9567110c7234a5f82e604042f4480d81b62ea2111c2790796469c1518d5f0d36033c111880c949709f42f446a787961a9a032c4af09fa01948994a3d87be0f6c5ec44858b32113424784849427124c51340818b4e02024fec5710ae62d5a4fdc521095e169c3748c6f13ea412427e49ed8ae615b45a849eb8a0213f40be904693c713d432488a293c31b5438949df83b247b2036c06d142627f40a08a5e83db0f4445e892502a607b24edc3d12031272e4ed89cb2255276e2ed85e122552766471901893af086481049818b261bb44c049d593aa44d426e49d38a9e46a24e8c6570bd1273e2318506860b002418244199fb210647e449cd8daa18f438949cb85d635fa21dc43b1ca5271e2e786d4936309e44d849c5a26a475c83049c3807203324dfc4b50d6526ee0068169019926d6063821b054926c61e88de2935702dc4cf402182fe00824cfc17d133d22f605b88bc928b15b44a249a987a2153c25b89b92032031c0b449a78ada15bc5fa49458ade33723bbc78d17c91bde35b8bf4882f16ac20b86f38d0649a40294417882e1ddc93c93e6882f1ddc37b92790de6105c4a2931914ed1bce3bb927904020f44379878d134b2f9c3ae8be48def0f443bb86f30dee07a4515901f145250543c68985146228844c5888b134720d4477c3f90eb7126485f46f787a21ddc46b89a28de709e42d383f10d121d6c37986f711dd268e100901f17ba12741e881e917be1ddc3c68be5130a2eec4d1931917cd268e2cd8239847225ba4cfc179004d2676519875d1461258655f875d15791dde4b087771333023c1ba8dea932f05e40a481cc930b)) (q (ReplayFast.packedGroup 6 0x1c7c1f082dd069e144c2cb91550ade11340238bdf27ca2e5413b82af0dae0cac3f387eb0ede21042a384ec855f455422683bb05ba0d3c157868512fd011e38f8597028a1d4435b8389008d25fe9f28b950cb60fe421384211eb21a4c7aa42af8e3e0f843aa8753071a15340f5898301422e5413b865b2372118440b87e50fee0c9c1578d58831745545f092cf22aa2eec1f781d70e4a25fc8aa8be50dd644840c586810d0a260c5ca865b06122f7c2f5836516fd25fe3c6810107aa4b443338655935a1a1432a897f0da223048c289bb0505342e0b88bca994f0b7c1f786eb22420d7422c86810d0a17ac116c533045919961c88616849f2d9c127815f194e19946ec89a48ccb093c5b38ca702be15bc03289a517c22eec9689325266e419432c86b517be02849d786651065329e0af856f00ca329c91a8c2f878e4954095851320f2441404783d9069630bc3fd932526021ad409d8b8d16f62ddc5bc8b7d170a1c841db82dd04ee2faa653d105170d048e32483650d421a8c49f866712921c5435c812326c12d9e5b380dc918f0f3c363876d06ba0b7c333865f238e25244634c8192921c525b3c1f3220a2c125a1cc811a164c524e5c6b7275d20be4548cc6849f093c33783d325a2372406e9375220a18661cc93948aab212436f86b90dca372435f85550a9a0f4c337872313ca451c3518dcd272a20bc30c8399001e272a127c15f049e269428181fd1339093e1278aa383e62c6a127c15f0eba093c4d285031a611bd608086f50cce41ca48ec1010d7e1b7c2a69367123a1ae43a9898f8d0a17a20afc1ff02bd21fe344887f224236020afc1fd02be263c06e9065014201945f085130b2e4b4432c8ca70ade117a4c7c065131e057c5f085130b2e329c6a7415f80ca057c5a1851322aa2f340f98aa316352d0e8aa88d4949b05c451147cb8f962d0c0a28b66931f35744c78a2501ba0b545bf498f9aba0374512806527ca49d45dd8be117be21ec5f243a58e4a0fc46b682790796185c94880df074a02cc526898e9abb49fc0afc1ff02bd305613f89c882bf057c60a81fd1449350e62a81688c131b1c3044c1582be3054698c1fd146530560af8c1500ca24ec0fe8d31246a2882698c1fd078e233c92a8a22982b057c6f64b81a0b2214a46ac1f3162d1e4605088d48813175c968415f80ca102460a8be126922f9c5c08ca717ce144c2b785b710a6223c435815f17961e446a74b818a262e045d44c15881203725c0c56f1663123c235440980ca2cc41e3923524aa41e40479105030e0e64a0b8409170e144c5c08d31182a3042698c5931afa3d740b88b7c982b2f5c4678bc697032e3428985c91722233c5c9402b891e1b640154b3183e6019491a808f06c22c5c58e8b0b119e2c320afc12b02be334a318c5570d6513de8c6891b04a3199c32f8948845b1c6c1a183410c9218f4128406580ca2ad40ff80651a862f72040c4fb09ee1c4a032c06501022cc4558822d0ec24c6455f422d96624f9c032931901022cc4032822d156203749809065027602849928dd925a21e4435a8aad0cb22abc27ec4fd0c2508b655f8abd045a2aa49328889103a196c2b7848f253908b62cd8ab10ade123c06e822d01820f443d3898303ca19644bb854d182a18c49dd4b31810201941f48b31100e41dc4b04b3180ca49440328081157a49e4554865b24ca222440e812b152a02b45044a79896a444a532ca330ec22892531c6872479282e532875d14c5020604080651aba04ac9f349c987da438a3beca05015a287228cca0b01522cc2040c065263202046ae8d430ade01944d286e50f2237644a1932525a21a1c31e86b50cb21a842459301027607fc5e58bbb172a0d3c16e83b706024a741dec8010fc1092612482c4810307fc0408d431aba15bc0329319267e329c2db851917be0ef49f28be5172a1dde22692650cb64a7a040c0811a86357403288550fb62f2c3be8be50eee4cdc6ec9325172a2f7c5dd86b5069e34c23bec855110649945ca83d1091e215440c8b80810307fc040422d87da075c1e88279018208943ce877d03ca002402080e118aa2722040c22d1a8615bc040851d17b502060328081267e329c2db422d83fe08b23c8c3d50b26250c343863d048e0b14350811903d508b642a8883103235746a18065089a057c5ca926517ca4cdc968906517be19640508a7882bf0fb40eb83d104f203043d382250f3a2fb446081e512ae01043c8822c82a3057c0a8896981be038401348af81be038445740038012000a3bec3ed03ae0f4413c80c10f4e23045f68968860b1df4182879c934b26943b087631821357e09d92a89abb350c06e4d4f97ca21345ca4d4380ca0fa483c8ce09a630b741db93b4849f1d740f98b1c81ab0494093803701a901960328807049d2b2655a81f3162520e632d8838954749fc2ee8b06849f093c5648aa317592b261278bfc95472a8c1278065220a2b22551c24f15461d746988bfa954734c45518f831a7f166c6da8899106a16dc696c49307f12a8e28e83f889fb19943ef424f80ca093c8828b78849f019455183c924aa06d4882808f19c2164c968935320ca13f46968d7d0d2626842d9824f003d34c6032910507f214747d58d2d811e44140da83c924aa164c968935320ca13f46be86931342093c6094d2b8a2e25ba551c065220a) (q (ReplayFast.packedGroup 6 0x374c05683b30e421024041864906f24e6c9b2823f178a1b1c3b685370e2a1b44357860b0b4204ec0f0879f1802356c6034409978a0dc4363876d12f2199c1cb839f05c61b444aa911505850ece4908c0e865f0924490879716e62d1439091f50a6e1b4c2b58b6b16d22d7c2cf84ad0a0a113421092211b2a20f216dcb9f05b600641488d31065e0d345ea432f849201c449092cb0c920de49b28c0f065e14a435890d90ba2197c4a7432f8e42020c9cd823f05da0de4324890f116a506c2fc8cd1065e3352124c59307aa4064832894315821a1c070824885b70bb414880191a620ecc1a693d505b62d2a1d9cd3107662cac4878083259619241bc939b047e102438e90d90bfe1b444a74409a83629621d9c59307aa40648328943009a24dc5608687023209220b6c10108b24c3c2a6816c85b7164c1ea901920ca2b040708a45047a1022148c0191a622e2401fc0830c924d6200ccbb31a620a4400c803f18ae0dc4634804d183e020c324939b20f60a5607383ff087500fe6988291003200fc1d9857d03aa32a420a872107ba0b2c13b80ad178a0dc43b68659052a1ee43e082db203623cc305403f96720b2c01f8b5f1656020c324939b20f6039a01fd065260a00fc9658c308f2f2d2c9828c8a882b31d465083cf260a2dcc056876d244e19646738cd9264e1f04400845c803300645cf42f38e46075c2c983d520324194968932505360bc607f941280330ebc176829107ba34c465482cb04ee33dc0ea857d015a105439082f305e21f1c3cb8c3705ba00643dc8659231a312a3cbc3790f2d22ee33e88ba882b02b40ea827705960ebc1ee8d31195a0b741a68c4f00321ee420a8ce6989f313c1bc8d7499ef2c64626c3af05da164c1ea901920ca4c9409d80a1007e1ad4965801b0c2630da3dec01b0c251e6e14d91d0803709dc16587df0f7e006c14a42919a6232a43de8291118e2f12148cb9f05da15f41ee82cb04ee02b4148872105e20bcc3e3836717121e5e04192cb0c923a2c9cd8175046233dc34d42f385960ecc0ea879705e60782148c2cb04ee02b41d9825119ce485c3cd87bf0522084c9658c4e8f7b34c45cf87bd16324c145e247bd8f7a2c6259ccb39260a315a125c59307aa406483288db15824b4432f866712860d9c125425186ce4634128931a94b317e45af47bd85da164c1ea901920ca00fc5608a5909ea164c1ea901920ca2b0403b80a102764aec96893250cb21ad499387bd1062312c2ba8c4d095a13142848d62849725241254ca997662e7c2e68ca91ad614d45e24d6b84ee0b2c1d88b19015a238460092170f361efc148821325962e22654c59325764c141ea92d120324c94832865902761ad405093270f7a1f043ee8801178a184c654845d07f1191e9829353264a4c7c9658c2882b309e432383d111da03040f28159029225a26b3c721095a48b491b4d6587be40c26b1c36711b607426aec17f0a5207426acc52f262e055c46d81cc9a8f100c2008f908d1b01dc01341598106047a002c0051a8d052e0a58159004d1a2e8f586eb22420d9c2ab854d0d1a1a2c2e585e90d864f6439d4d4f891a0fe2698c8f51377441455348f595622aec4dd8ab519fa23d42c392290ef20fe42108abd1a6214ac94d8abf0ebe353c555882913e1353e2828fd49a6315ec38f844d07f210842c39229156e34c455f875f1b823f546179095102e005c005845d01422212698c58724520ac46998aab01d23b1c06d89f091eb4abc47a4d0588760fe24ddc9bb156933b613b82cb268526ee55d84a707f233b420189ba99db0fe42538cec98bb196c62e926499db12347f14c99a0ce499262ecd05111130be2ce9312865f167c197445d8aea1134246845c9837190c4aa4b1f8d1211643738d2290231674226848d10212776349875883c715440f1897b01be277256bc365163d0cbe0ea9217095a0cba564c00d05052b161f6823b06ca25249c84a67a13a2b124ddc48d1f2926b6137897fa7a218d2282c505084d25161e68c1b029e21062a081ea8f6f1a143db47eb8aea343a282c9bd0c4513cea0784f30a091dbe2868fec8ea32a64574814715ad188e311913505891bd611883288d831ba44844655917a4072195d2d10cce1e342c9810107aa075c39283ef06561bd432a45eb8c8617a2116c6eb06c244841f586850d121a0492a85eb071e08b2289c171179d13b62b893ba877b07fc5ee432b82021b042e7832a82bf057c157804703fe45545ee43898282050c64c432b8d0a26b2157c0470656057c157857112890cae157815f065616bc1c4432b855e15c40238bfa855f0cac023815f055e1d843ae8bfb0b261afc0328bf71bb230bc5ee43899bb201940238bf703fe011c5ee8bbf119e41dc1f38bce855f07fc157832b808e2ff2157c15f008e0abc91a8bdc855f01940238bf717ba2efc1e388cf24aa2f3a127ca67014a31720c5c76d0d8e0f3c6e4836b25ae4414676415f9592011e0ff804727ce011c12785ab22aa014a023c065049e2d9c023815f0a2645542d58ca7030e342c4b685331e95057e8aa8be0808f093c5b3915502be15bc0328be10a26062c0c38d0b0b6a2eec5e5834f05ba0abc0238ba908b20fe492784211e7e1c247ab42afa2aa1e349689325260241945ca86590d6a04ec05083b7089a0c041de8460808f16d48aa8be50776) (ReplayFast.packedGroup 6 0x2ad43b180dd109a2aa416a8aa69567376406e4a59a46a2962551c48f156929660ff85ab27ce227c0238bdc9413174c2e786fc91ab235455c475d95f61d7457e49e796da1d745b749c7824e049403b80be804748d401149738c921c724b5c69f0d4218f433444bf95462af2011c799004612fc3bc8be112d625cc0fc8b171bb21ea49718c09173a02843b18c5c92e7011c55c496b80462fdc25fc0230f320194294853712f2269425f89c700ca14dc4b58973082e1b6c807497380ca14dc4b585ab27f607e40578b1b04ee0b2c4b98213259601c24b5c35f082e08049718a31143a028462e44bf80ca14a44bc8537134a271c032852912f24cfc29b8be517ce25ac1af815b161e2f7c0ea856f091e11346da846b1126220c59384bf2069271e5ee80650b5608041c1835f145125ae20b93ed1449236e3248cdd0d41008e0118dd511b62f8449bc7631811236e6ea89a50b56136c44f88d88047008c4b58be089eb07e458b40238f3237542d588d911b6227c1b8852909ea25e406280af04ee24dc25285ab0b32271c0fc82cb163a19f401180d927c601c24e3cbe517ce0efc6da889311061ccc35a80710c9221943e3847b0e3126be5cd8517172d25e686386e902e623c43408cf50bd2190c389496b83f2236c58b49378ae215cc58d48f5824a499c09448db92fa23669f3847727f522ee0af8aea8f332e943bdc8bb24d223645d4820103f21d8c50f8b090ef61ea423b835f175e2e3c5d687991761092e16f83cd02aa4b8c46d824a89b70dc40b984db11e21a0467a44f586e214a4378817f09ea020c3249091259523ce294931c89b714a426d435f8a520d7a46ccba9176a07e49828b0891772e9491a88bb1555231e6e488c6917707fc5d448b58d9e329a44fc97d09f10bae17588d8907b1084801433984da0ce49bb483183fa2b7c3ae8adc903f214c42a888f110621ac62d8ca28fc3142c2888cae89c311349a784e109051f7e9938c2714111f6624985b68faf0ec416591748f8f12949f147b98a162cc2110c36f044247023ccc50b0bb91dae2cb8b30818b1294062867108e11da601e8d168aff2b8c58086d915f10a5e2bf871f076e02b414b92651102222c3fb901b20c519ce25280c30249191e3348470850f0b741db8805050e1f6c17f46198dd6448438a86810d0a1aea303c6890d41159e25280c326410a5e32d80ad052e4992143c71f100620143fb8883050d01f603e81c10ed50e063e283808a8b05dc9bc44d79b6a303a17ac2f51009131e16c8e4886d347940ab8368881f38fc0d18f1286d30f5c1d542d985b22acc7ec42d9887a10fc72542919cbe397421b8e54836b00344b540438eb21d542ab854d0e06135a00cc0191b920064148927507ea010c0c787fb2786059c0da818724820b649c08bc485b30a1439580ef1dce3bdc3b488a10fae0b62169c3010a361f8440f84c68523010c0c780190e5619bc20d878d0dbe059c1488c93198232c49c0851b1e363c9c78f870b0e021da478e8f25113e181c169429180321e3402185670032106c021818f0f1a059c36f8353270207c45b48b5f0a363c6c3878f0a80870064207801907a634c402183692422186420640438032372400c86e517c62fe41488bc48033010c6ea8043031600640c780431bb213e200cc0431a620da46ec8383008634c41b4801917c50f660b686290589092e0e48083222d010e021926904960f643c085e287b3010c934824b18c6063c00c8c6c8497092c5e24303876e09dc45d424b8496010ca1392bb24d22f8c2a280428497010c12587810cda12948a3926900e1092e1db804324d2092c3238cc11972329416e83d916aa485c0a387990fba20c4620857524d219241bc92cb04260c0c35a871d0a1214a426184ad1989191e125804324d2063c00c83830086092462686468497010c9348be30086092c2a2d269031e00641c141018b1e19b439d86b9207a0e343398101085a44942f443d9808649a416d92cb18810536311909282630b940a6928e8087010c8828b888087010c27c40ff8cbe199c368846314f1010e5e28be30086250c31e86870d421e0447a854506a6419408e811914c6188c1bd85f91891010e5e292d10cbe4cdc99283d503ae1514391804307e64c0407f813107562b240b44043a64a1ad44a1863d25a2197c2fd9337085a05cc34289af24821d541ec853326021c6c09d88e30696425431682310f72331402189e719611ee65ea82dd25ee184a2a2d3c30a891e5e2c7866d094a19cc6ab873a8a8b15145c4460b859630a22b3c1f11689151627c82db06ca19246838942899313240d7819b1c49132672081991e891056041903688130d9c6ae43b38106072a197c3511ac90b6e1ea859320da271a148c01907a619bc698841b123a1afc36f854f0a9a15ac35a8291065e34741d98c011a3a07540a38bb30b42113433e82db0a522f545f78613091a159c3ec42db8b42113439083af05b60b743098d670fb21f7c66a87f7103a09d4812845c85b7113416d8caa876707541d78cad19ce336416e834d028e0c043ec87df0fc2207440f845d099202842a29330865f07544ea8c0f1802301c3908147089a0b6e2568c2f23cd0a4693a8b18803334c400c829112420b6c19781d50afa0ecc62f8c5718ea14dc369872118e631c49188c6887670cbc2be81d50492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26cc284887487ef4efc2c8863b03d60fdc0a4838f071a0e441a6913114464a94013420b8ae208042cc86750f0a28ac0f4868d07f2284c10588931132220c41a87330b6e1ad428885230ef11e1633a859113162204447820b0d1a40640a4890f01911a361c69370841719ec344820b166919d61008599262e28ac4c5888b106a284c33a44cb82424fca1fbd3170c7628ac09d86b712ca262a1d6c6b7131643542654121887604842b38b7e824310ec23c8391075a183c0a4813b277e4c0c06187850d1a12942b3812101b225a45bb8b8b170a3e3c4b186b71316259444083f7069a2de43e2891716f9258e0108b7a922f457c888468d88f20e443078149277e030c2528567024203644b48b770b322e346768b78824344c4346812088774fec1fc900f010621943249135087505de0419214826305dc098403f97ae00fc5c545dd87f214442ee48f9894a1a2422c86e112d51dee3bd9320918b219499082bf0ef522c6962869c90ef1a24297930f0aae153448b864326aa1a6a41ec493107917d6344860716d617d448b43d98c2e0e441ec47d98b324ae23bdd2cb0c92340a304c609177515161b393db07da1514013460983f22c2a2f1ce7f05f63a9a2b9c52f02ae4f4a2b6cb3b150d14de288846a89c311348ff44078b2e1382188c1f916dd06361d7818c85f308c4432418d869a35920a5c50b116102fe285896e804300842b9856d0ade02fc0a5818d12da25f455b81fd1455063605f85ab09f20bb4203414b82be2a744b68af4817f00842b5903f0ada15cc0ad8b1480430f0c01093e700420f0c2d580bf02be01945548ab509f225b44ad85dd1bb22af205fc0210b560f0c44f40758a3a14445754021831a00841e6903f25c6092c2a680bb016202fc03a8371261e0d7c1fc8add24fa0e5c4cd875700ee0be4927843a817f05541e6850906e20c44a05407580ea00840c6824b08ee4c141af83f9282e1cf43ec4075831a0084125847712da2e8c5c98b9b1732166c1af83f9173a2e043ad402187860bb40108023017e165c03a8dd5138e207a03ac14b07860bb40108023017e165c2d585e300ea14d440f414b87860bb40108023017e1dec69f844e817f142c0ad821e804302fc01083c307f2052c288931904fd052e1fc931904fe1414210900c817f142401085ab0786178c2cc8921118a207a039cbcb03f22c32010c5ab0786178c0c6896306e2056c039821f0a6e0b7c010860921da09fc40f850b00ea027c252814b11f202fa29bc3c3031a056c10f89630b56178c1fc851716da09fc5998537103e01d425280be889f21dc5f3421f962a07e45ef407386e20f0c4b185ab0bc60634284852904fe2db416f8609043e43b440f8075013e052c252844f062e02fc594800f00e6467c3514b6d87f2258c5b68899106a1f625b6ccd303f2335a4b1c59b267e21de0fc8b1c903f2f940fc8b1a89eb193c32b427f89ea2f820c6c3c305da08545b6930512da11dc5b9818d04fe1dec0118597103e21545a388770b6d207e3dd888327de08045f2872f172909fe23b92e32532502481f854d02aa0f341b883f108da448c01b80d1011209fc6e38d1b12c64c220c6cb6d08ee25b498283c305da06343bd802316e6207c43bc50b1736300c4388a2a903f0f0c5b6847705da0634011877b166a166c97180a102aa25b498283cd06e2207c594918b0d6a084c1fc849f0b6e21543dd86a923c621da5b9cbdd040228a243bcb9b0fae2f7a40fc4df166a166c40f418d96da11dc9719299281240fc2a6854f02aa0f341b8846d224600dc89680d104fe2dcc28481cd031a431c43b4b7396da11b41e18b350b3611dc9828b730ef2207e1fc849f0b6e1cf440f8b8f840228725b9cb6d25c611dc94c940906e205542369123006e034413f912d207e15342a783cd218e14a44b38877858e49f443b839705812db61e193fa969707dc1008b50893f127c24c8a28968f2d1c1008bbc966b2f9c1008a32964f057c5934add81062194324907b1a09271e80785ab0bc64fec041864907f201d42529338918b4fec1f886891a6a231403ad40100ea2132469c83911a502fe04f89c701c202fc9298026880f101c52c43c387860bb41b5926921ce29623d6c7ad0fad087e1b682df04760d8c876821f004e037c680473d90a6215444788830d8e49945e78bf710d62ff2363cbd7182221ac6044311810601dc4cd9116858f371c531864f12aa0b1c1628397166a0c42236c155079a075c16f83ed15ba2ca2125c35b04950f6634483d928410f3e1e786c70e7e153c39e87151a8a11b2304c371079e1c8c5a5860896d71a2434f40218de200825b4cd1f27fa2e625afc7830d352d2e16f90ed1696052a5aac05d23d12d2e0ed8c14831b4b8c23b940925320632127c0a7049d0c161f6827903ae0c1257dcafb0ec62baa59ccabd0ec62ac257ecafd0ec22baa595cabf0ec22ac2593c0b5157e419c557495b956e142c55c48c5894a25aa05acab5157a4994554409f84fe037c22880b5013d113e4ad86cb0d7a2314327866912aa113a580c5730ade2a72105c3df04152be621a900a95bf399c71084e71cad2b768a188c495931c2c18b4ab391fe1c6a2fbc5f71a79021602c808494b3008c91a8a5892f725ec0f24a5994b203744b68597156e142c2d593e7113e2ad424785ab27ce227c5598ab1157a) (ReplayFast.packedGroup 6 0x2ee1a5808e8173051c0a5403f807e2e5401f80b901ae02ec5f28d111449035e21d80d714ae00fc0c4852907f230f4041837902ee4b2c324833b164246f4279418981720be401f80bb01ae14a41fc8c4301060de40bb92cb0c920cec20484f309f6062206bc43b017200fc06b837f073e0fe424c884d0a12144465f815706763b821cfc59717c10dfe05c80d705f3499444588351112207432d83da84232eec5f086b70a16478a06bc03f17ca02ee21d906501424c0409d92bb017200fc1cf8bde817300fc05c8bdc807f00fc5c7803f01762e8406b80b9173215bc0108b9108760fe424c8a57173626bc35b898b1a56221c29e922a81af00fc05d8ba1087600845c880b91732084440288191106262c5cd815701ae452a108c03f173a165c01f80bb174210ec0108b91075e02e45cc856f07f212642888d2b0b6e2e6c42988550a5e13544478883172615cc10884ed069a108c26285570d6a34349878f8f06f23f1205dc43b007e02e45cc92bb260241942088b9a807f105401f837f01760be4294843b004216ac1008a3127de196c4408889111622343f2881d106a20241d8890b06f207340ab8a2b07b7116c1fc43b18a520ec40b7817f14460f6c16e834d098a202c19391a50dae08c41bc864926c21c6220ec34d16f910561bf80bb0876080495d930120ca28ac208c13b01420e7e20883f885f300840c0c201144102ee010843b007e0dfc20e845f0a520fe405d807702fa295c0e581d102760de45c2856f0a2e0eb45c540bb86fe00fc294841d08760be405080bb01622b042a0899f03964bbc0c08083022e0e5c1cf8fc3171631745bc42f9807e14a420e843b06fe4c5c17c8c0324ca22043f28415093e060c5d789331709127e1a581d101062e1220ac16f02fe2f441ed82dd069a0c9c118886517090be621d9317007e10741bf856f0172008428b82f90fb24c5c294885510ba220c4048547082a09a45da89331715105624f841517150be628b837f007e10742b780b902de05fc17c87d8893f0d2c1a68b7d17ae020c63c83ac85f3008442988550fca220c2a38bd707b60b741a682f9064d124e4328b8a88bf2f1c932865b1112222c40e883507f2116c52b8bc088b712642b7875b0a7e116a20ec43b260241945608077007e02c495d841c882315bc24c851708be21542db853f0a7a104222fc8190d52150a20ed353133e14a40e883790a520fe45c285171fd90dfe1bf80b90876008401f8b7314ae2fec5df8f8317ea2e0c2948379010635740e98953179d0dfe05c8b73017210ec01f930120ca2b0403b817d0a5207441bc8b82807f10ec01f841d266e055c05c802106fe1de45fb8c0909aa07a48a5838d0722028405d8c5d08be2ec21bfc4930876107499b81570402452c050849f06fe28c462e8a1e86ff10ec20e815722960284010803f09264cdc05c88471f06132c1bf84d0893f10ec20e8157229602841008493266e127c518883927dd127e01f83f10172008421d841d02ae13540f4914b072202ec22f4493817200845df843b007e10740ab8b7303d2452c26a838d0722028405d8bcf069a12ec22f8bad0f5a09a222fc617163e2684462441d8b32008405c841d087600fc4d38bc308be30242a3888b106a2fdc4778bfe88bf2fdc2c983d52602419439f813b25a2028435a848f089a1964230881b10421f743e18613264e2f4c3458bb0883b080405c89a7087600842cb849f083a2884515850b08be28c45a3896e88bf41945a392d10142196422f441d807e127c05c89a709260dfc010841d09a3165c42685b7178e214c42e90750fca20242688bd7224219ec40883f889a30b741a68269176a2e2c344942110ca1b5c37a44c587b6508a249c49f0b2e02e44d3843b20ca4b44050865907f2124c288845e893f165c10080b9134e10ec0108bbf14522fd4256850b093e2fec696896e8977084c9658b82893f4c04832813b25a24c9405086590d6a131441987bf264e09245d6403f840200fc3bc849f0876055c05c85ab166a4aec0f4914b16e628c49f7838f071a02844408c5d111e287c21184d114461b5c1b383410476242a24fc03f01721de4a0b8021144228ac28584bb146225bc24f83f8897700fc05c843b03ae16ac391859307aa4c048328d21029202644a185db09764e8a2d4c57111f500fe21d80b9004200fc0ab914b01424aec29784d50b52211c5df8bf717fa2f3c16e834d26ba05bc1d98b828b5330446048bc70d8e2f5c44a82dd069a1b643f4832905f30be45c544d586ce3562265c48f17f500fe26580b90042505c01f84d507f100fe42a8883007e151e93282110dee2efa01fc73d0636269ca0b8bfb18223024601850b166200fc5da44d5934e124c85f93f90b6d132e21d83f78b560bbe980814920ca164c39181d725a2250c2d484690bb61d2a090d1c9098902e609080b904732e3c5ca420b892634aa05cc20b0b3210ec9df81210b2200845dd8a25092e0bbc5f284cb07ee02e411c8bdf02ae0de429781d300f6009c25984d487ef4c5c11c8bde85df1e0421d420b824208040108a21076210ec9df87811462132c10593f5143e03a41bc864907ee028405c82ef1456055c29783f9039a074c4cf916f0ef214446e842ef84020f7413b871f0762262c9b185ef110222244468a23111e1efc6da87d705de2cd417b87ff0a8e)) (q (ReplayFast.packedGroup 6 0x2e4a00dc3af260204ec83280a10036184c5be43158e3e1adc8d840a381460c5482089a4862b028c157896124d2028c4d242b78d6e2442051c3150ec6028c00282b7094a030c19d839f09be16ac2998329098a2fc21dec4a5018621bc092830501d90c5605184a501860c5419dc479071e0e341c882110cc21aec85886468653109c92785db0b9e273218ac4df0b560adc2999155014600141cf84a508f2183c1c688e3042242042628bda856f028c8aa856702da2dfa108c6e72249028e8aa80a3077905b63b18b8a8147028c3b1840307f210847c991350925052e9f4883f10861dcc3f68485056e0ca209fc4ad0842165c408882710561dc43e688dd27ba13a2051d1551976028c5f24119895a352494e40a383ba03bc0c782030f46219c2da85b322aa028c297815701570cec5bf40a397b61c7c5ee84df17be12b40518211098240fc1e6815506e21ad4396854d062a11441cb8d9d13ba36ba051c421105a20cc83a8815103a20442228605253900160a5800507aa116434483d902da186c350811920c9001620a814b025600143b188f9008e2af2002c14b261e15342ac8637207e05642ab84590dae10543b180ef0996063c26f92cf0ae6336c4e08bc71742300c5fd895d17e22f5c2568421069a0b749f4883b107e210c40c86a9102a1fb422e84c3088e0ca405580a3027e01240024451889a30bc40b929c882b10540a5812b11f20ef659c8047808e0ef220ac14b261e153481f81590aae04ac47c8573177632ec26f8be517ba2e545ef83bb0d6e196c39b90d50421052e0a5812b1349101e256844d0b2e1c843fc8825107612b4285881108421d1c9f4414b829604ac1248b2a829704ac4d29303055d02e60a580b5005607fc0f980b9208225f45dd40b985f216ac27c83c3161502d605c802b082a45540a5840710f607fc05a8bde882b052c17c8b668173101c0a5887b005612940ff84152082183c05c8bde882b052c17c85ab283e13e446791f71d6510460ff8be4880f052c01581ff080e41043c08be4880f07cc0ff802b05f2101ca1284be880f12945ab866d228e2c9214bd3030055052e17c814b052e0f0c556429780560be42d5889f1559052e0a5802b220a410417c8faa816b183c2c880c3094a0c1405a414b80560a5c307813b2606129417c8abd02962adc05cc0b9060b030c252867300aa04a205cc591018602d649e845108dd01d68aa88d480570be4032815f00ea02d455b895b00560be40af84d100ca2adc4ad8406816b0be40af8a9500ca01d44ad8ab715722ad405a80b9082249fc928802115522af496f8aac81732a5455b839f09a2059c0a380b9157a2f3483b8abf07ce023c7988eb30e121b6479a40b585f2057c03a80650b5613e455b895b016a00ae17c815f00ca2ae455a8415155a008418283a5155e00ac55f441585f2057c203cab51312126455e885520ca20643c840b585f2057c20a8ab500ca2ae455b895b016a2afc55584d1073e0be4558898909322af442e927506562024554910d04d102d617c876b155501d60af82f900ea101c9288ab5157a135493f9155155202d44a08a9489ab01d4203812b08230be40af8abf24a22af455a8a9524f21044554407582be0be403a840722aa2f3493f8a95156a2aa405a89411579101e14b82f902be01949f29337156a2aa455c85dd15790a5e17c80dc80eb01d420382f902be019414b83c715721fec92a8b26852f01d420382f902be134454a8ab515522aac55f8bd903aa09dc14b87fb1579104605688d280eb101c17c815f00ea16b42d88411266e2ad455485c9157901d6203807505f2057c5558abf1b6a224c99b88830169101e203815f05f22a8a208c41103f22b9a208c48f1539101e9f282f902be135420880650b32235455a8aab080e2afa26ac2f902be2a52203c67d08d6101c6da44d1873e2ab203ac2f9082201940af84d103f22bc4572934915a601d423544d185f21044032815f154a2a7c54b8a9b0b3614da1e9c3d31b9219bc4f286df26ce451c3519137235a18f452544079126225c3b9840688130de45bf430d8dd214a44f588f085f30fe417c803f09a2422493a87a90a062f945dd820b17bd0be601f84d101820f4484481e50f520fe417c8bc10a2e3fb47d081c505fb0ff47df42f9807e13443d4927501820f440f2908908f224ac094848b023e03644c1813b02b210242a691eb09aa0be401f84d112560304094848b023e03644c1856b21120f440f2813b02b249d43d48479081215348f584d5076a2fd45e882dd069a4a5c18688250fb60bf410992cb17090c36242830d084219ec47888de89ab2f1c6018bd70a2e0d347f681c51f7d10262048bbf1792208c3cc440989aa16642048d2b17ea208c60244d5976a2fec4118c1089a3135404188650c92134226ad269201d0a5614a85f889a344d468242f98a2e0be2204cbaf176a262c35b814b110e2ec43ee84090c262e9a262c51110790eb62bb83ac84171664105424f81de093a25dc0651175127e2bb89b6893315bc3ec445f875e131222dc859116911562e98ac4887715dc4e5424b8f52092a20aca7b1a6110460af8b0087b71b8c53c43b18f3231da1cfc2ed14b1008e1768022855f063c157404788aa011a0afc18f02bd0dfe1dd89de85f325644b741898a322d2206bca2103ee2c2a01fd269007d) (ReplayFast.packedGroup 6 0x87e1b389490e35079e76f8eaf09ce3b52080c0db175d011e02383eb03ce04041e3877f21f234ea0f3c005008e0fac08083c721f2286a080c0ab008f079c02380051242247447081010036289465a93fb04722dcc9f592d1076e09dc05486590c4e343a0f3c201008e0014490891d0b9a006c11c8a2327f64c9435a833a8313093c0c4411981b609dc166838b0575011e023800527cd011e2d5800505da011c03983790c9205e41f180a302322f2c47381f3144a028c1fc800501d216d440681e708424fac75d411981460014512800500360f8416e80a317ca1c7c17683f901d216d42d983e30c920de44068421023214bc5ef86b703ce08e40f98ec51a5e3b649d6870110763b6c19188dc83e7109c92785db1325079e9fd85ab203e12a476441198e36493c08c407387e211643448ac31b261b8433484a900e505e6374913e823303a45128bdb101a108476b40ff91e21a040b985a70c861bec18640a3800a1d8c1008a3080eb447c8fc81e6808f16ac002890a8037287c1008ba8800b006c002926900ca41040554005808e006c002926900ea1fec0c587230b5623540eb92d10b2641941ec930080eb006c9348047000a1d74157904103e6279a023c0470036201c0028074808f49a400dc0ff01461e5c08c87610036011c03282490a5205e40fc8b2c823303fc00280a30f2e12ec07f80a3023214a45bf817990ca0de49658649047e436435886d10ba2253a08cc119000a09fa08cc0ff000a028c3cb8249097503fe07f85ab09f2006c02380ff00ca1e044d240ff8036011c4f180a305e614a4807886506f2192446881768147006c4d24047800a028c252801b008e19b48a3878101fe1d8418840ff800a30fa051c01b000a0abc57e80470b560bbc13f4047915220bc3b08ce88037001400d9319124223e4051804715f5028e00d83f100e6122c0029319124223e4987854d0aae21fc49b8005198e32dc630865b000a32dc66385a904fe15cc81f8cbf01460ea43ba401b800a006c08c810101fe22ec0ff8ab88233006c2d5811900ca05b6164838d10c5046600d800515f607fc5f0401b80360014011811901fe2f0a08cc01b000a008c18540a399221d8c64f401b800a006c051827f01ff05cc1648397071a0f6c07f8b7114bd028e00d80a30036001413f86cf0232001400d827f0b6616ac1c189fb0b32169c4fe8be5043e2c3c226814703aa0c54255830c8037006c00281790ace11e41c6816d059230fa0bcc281000a1d8c604852902f205dc5c542818b6a001414089830a9e15341868be085032f84294817902ee30fc29485a70dd205cc47882c90d020e340bc89d30a0207ac25a80a10bd2190c38986b51886305c2708c3a82f30b241c685a702f205f42a081eb0a9e0c32128c5571271056e1c78ce4829719a40a54073a59e181c2fa82810c922c7a002c073000a02aa0a5c69f0d4604d634085ea815744149348faa80e704d40a58dd50da60014039815b01561d8439081d50eda19645b085ab0b6a0e0c2288bde815707e46e48dd502be1b4c6618cbd15e2319428580ad06e20f3c65986d70155056e0a581350da600146ea8b6102be137c0ad8761169e2a645a88371079e2d3492785d5080d056e0028073163904d609a876100e60014227413582b604d2101c751027e13320adc2030a5e052c2c586bf09be01cc128891b0d8a134c25888ff10ca489c6e6800502b607541c8838d058618246228c1718460c0c619415b82b6463434b936506f22c92101c14b0406163c336873b094a00148a38b250fc230f425686b50c12247c41b879f1a3202842384203800a27b403985ab040607545f3821f0706101c1fc4203800a2c3a0adc15b164a219409193e323061dea0adc6e507a5052e03989a4827f05040a28b5080e701cc09ac00501b902be1c88d22815712b4210845d24664fa2039c1350156040400288e116c2173448e89210a6a16ac2d985b5080607e420083fb070602bc304821f00e62c2413b82dd162212b4210813f0cf6052c36b87550ea60e342a690730e7e196435a8d13253904d63a280ab0e561d9445087a511c2040448e8535031e001407782030b560e0c5ca8bbb17be2f6c056921724121172055c0ab000a04d408cc119201d04d647c84a5201e21943e3824123b64c8208cc4a501061f1c1bc88da81571c9400280ab07e21164344887f259e1b842ae81190a5e056c43b83d70502450c58f8369026a0eca055c00501460464002815b06160ee45b28bdd17ca239c38f80050a5e02ac09d8ba917960f8416e8b0f03aa16ac5ed82b50f2a0784050840900e2020c4328649023e11ec38d43f7a2de4254030811e815714bc05542b5884241d43fb8811056a121208cc005014600145b28b0f17ba2f945ef81d50e3e142c247844d185e205c416811886172eec3b18bc681471d8c40f400581464b442c9872303ae137c2d5800522aa0c2c8358eb105de1fec1ecd3a10266244a177d2bb05dd00160518781000a0abc59580a32576001426f83f686531a14350400581461e041948047000a0e7c19585930d7e4c9435a8aad15622aa45558aaf06770ebc8329301014204ec3de43298146001400dd2d10b261afc3c08659264a1ad483280a1260a0b6c2e692cb16fe006c3cc8bbf0fbe2e4200dd30102764194050832900362de2194cb9909fa))) (q (q (ReplayFast.packedGroup 6 0x86934800500364b4432c878d25764194050802114da29dc6618cbd18ca12442268575076e11846138b428043001465c8a7318fe33046318491089a15d41db82cd04ee311a00dcccb14da333a002c02303f207fc00d8a95000a00fc015801b004607fc4be8aad0042008c0ff803f00360014015809f0c1e11e40238ab7127a4a345534047800a02e40234021807e0014015901f0042166c00d802303fe2aa45558ced01b219ca023c03f01ae006c01181ff1579008600d802303fe008455f403f8036008c0ff820113e1006e01183f5000a16ac17c86830036008c100800505f200fc20b8a2d0b2e0fd410a80212112407c5158b731466011c51880bf1442089451184231346226205fc02307ea001401f820105f2105c516901f2112011c5188a2b0a1605b200dc0230402001417c803f082e28b42cb83f5004216ac341801b1466422480f940714561ee45b940ab86e20864012864924d6266a051c6f11b61008e05580a30046077467040ab8146008c0ee80dc814749a4011800505f207749fd40238156008c670802301560372011c0a30256028c0558023000a4f9c01580c312fa027c5dd8305097a2f7c05cc20b07f1028e05580b90146266205ccd2d01562ea405f8021267e008c1fc80b90a3a2ac205cc0050ae211aa055d269000a0be401185ab0156229c50640ab800a0be4395803f082e0f8c2cb85710042422480f80b917be2f742858133093a02aa099c00505f2289205cc00505f200fc80f80b9017e2f74414801a817f00845f340b9800a00fc80f908905f21cac20b83e30b2e15c40108a7714e229bc3dc8a52815702fc2db80ab10a6223c6694023826603bc0fe8023017228049348b56817304cc011874124d204cc002803f004602e43728b3c8173001401f815f026602e42cd8497116e14e4235415f826603bc20b87790046142c20d8b4a804707f40118abd004649a45f2402381de011c12480ef004504ce002813302be285c17c84be82bf04cc0028181284a057c015926913dd060609980050b56283417c84f8826704cc0c080a314610606099800514ea0be40fb4133800a035c0c080d70047001401193e68173008405c8b1d03fa03bc0108133199e49a45814133800a04cc0c0c7d3007e08e2099c021000a008c57840b9804204cc05c800502660be401080d7283d04ce0108a93143229dc9348a0304aa0aba05ccccf01462dd2055c27907a2075c4618bbb02aa0d6c8c580091391019605b800384f20fb4460895504f20fb44609061048e000c4ab82a2808f0014011c78d007d008600285ab008e06040108023074a02ac34192e327cd008e002818100420f2c03280470b561e64011839f01721a0c80f815502664c149718cdb01422dcc5a3824f04020aec5f2424f99b6165c00285ab145628c428584ad0e3e12642268853108a12a46ed4181800a060417c8065049e07fc556424f80ca011c5dd418180ca011c0c08bba817f165c00280be80cb019402380050b5613e417c8682820304045154121940a036c58440b59462036c5da406580ca00140158479071a04840ff82f9016a0b2455c4065808e001403293e7211200fa099c1e927cd01961768005049e169c374841700ca00fc2c888f105920e34425901911c63a3c0b48133208e141a127c121008e00143bc93e7040200fc515891d203e142c518816d93122dca090c24f000a048401582f9008e16ac0b6424f8242001402380b517c107de2088aee8243011c0028121082e00fc9f34121808e1de42cb800527ce00fc80f9089196a2ef45ef850b095a25bc2db8be50242215206bc005052d01960028065082e00fa055c27907e21a2495940a3800a41040154047a2aa011c4038005014602e446a40a39bda011e002927f007d001605180470156001406b87611bb207dc58e40d7808e028c05580d71bb24cea023c00501ae011c5e48761177502ae00282b48147035c4d280058156001402380a3040214d451040a3814602ae06b8047177614d400280d7144a011c5dd80ab261e15340fb8b0f207e4f9a055c0d7000a289424b80d7008e2eec011839f0f322f942b880050b5602ac0aa824f17ba4b8c05082bb86e2289415d86f9089a205c5ca84610cb21a9c48542bba0ea2894406892317b5093e06b8047049e2eea15ac0d70575093e06b800511b1035e15a818b01ae0ad4a1282af008e2ab415a942501ae00142d5824f05de011c15a9425177e0f2446b879901ae2f248ef8b90849f105c12742b58786035c15a804724d220c215ac047000a282a06bc2b501ae4be4095839e856b011c15a82ef03fa2ab2177c047000a288215ac77f01af011c00287b301ad048699286a90d6a0482140c365190109563fd886f0bcd011e023800501560954140823913490a0612a80ab000a0a043c089430f1a290c1778201056a298c5bf42b585de0804055828120ca028498080050cfe025c9688659264a1e0495d83d50e4609540eb804702761ad42da85af0b6600145ef82b516e50bbe02382550577001453242b585e2278c3bc84ad229d0a0612a8047134909fe83a921b0a9222ca12ac0ab000a49a411c804704aa07f4934896084ab02ac002926904aa08e611c867e84ab011c002899c8157001405593fa849f12a42aa41cf8e3a1c6c9b08f811eb6095459081ce8493179c11cc01d10d1) (ReplayFast.packedGroup 6 0x7a429480e9129a267c03983790e0e05b408c80d9203207940e5854d09fe26443e7416d87a2075c00b93cd1afe1a3c254869880e7001400d893b133e265c0e681d1004e04ec03d93d500e6054a055c0e9003624ec4768529129a267c4e99229003624ec476894d133e428429489d326820f4480c80ab00b607440afc37902b901ce0988005181e30343af807282bb00145c44153800a29845398a8f152229ac544813d8ebe127a030c17d00c24282098c005188104661e881d702a60524055856511f903661e8854f096e07b42b140d7a71e303a055c15302921d22039c00517662fe44148c0e8037006c03992e1015601cc971847728124a6405f8371003611b40aa83cd224644b401b82c7011102fe1b882e31b3d02ae039930725c6057405b80ab121501d63af886a80e7006c97580070a6224140038a6d00e6035c05f80d914422f1c5e4875f00e90366003807300361f544878b7a817f006c37280be81af01cc5dd4075978e2e446888bbe80e7006c975800714da14c400d84df125217142ab8595094215cc03980d9017e01d406b8131027a0fe40af8c0517362f4408c8bf482bf28f425686b70aee14340af841d234a1d7c2f9413d86f2192406d936121b22aca098c5c5091630441fc8c030e4212b42868ba117f6113405485751b46325a06bca3107f2035c5468a83149e29a408cc75f1931035e26f8505095a143409e8a5102622a1a03ac073017e036400389290aae14c42e284a10ae6161c536801b09be0d9c08c80c900ea035c5c5816d180a2e6c91f8bf482db12b41fc850d234a057c1ef875f0bde215c43a415f974604c45fe40d781ae28fc25683f90a1a28d40988a87027b10843af900c817f001c29885c50942006c968894326a6419416d8a430d2e4a6405f8623011204ce27983f881b301cc00389290aae14c42e284a10ae603645f28bdb172a2f7c5ee850d095a04c62bb82b682330d9c11d864926c2036a06cc073000e14c42e284a100364b444a1935320ca0b6c5218697253202fc3118089005501ce00389290aae14c42b9858714da006c26f83d10faa40644878505027601cc06c8119171a1d7c5be834d093e2e1208cc01b0faa243c3728b8a81af29fc06b8a8a81b32f6c5ef80d78a1a10847e5407387da0d9c0bd8c6b03a100ae2798c38800f011c00d92eb000a006c0158023000e1d7c607800500e62e22003c005000e008c01583bb003600fc06b82ad1a4a2f545cf834d05a217bc06e8d6518021ad460781570a5e16242ab930e81af046400283bb10fe303c5ea8bf90af6035c84493aa800f0014011802b0036001c3af92cf181d001e002801b01b20ab40038b8881b3006c015803f023200141f681d707a209e446080d9171104660028b9f1a222fe206ec3bb080a17cc29d828681b70de44b940c9884e18740f940078b220d9c4878363047619249ac80c90672001c922809d08e903669c6823b16822552015c005181a001400d802b05b6250c5c480bf8c7a04f2015c6e5003702fc983801b174a49a406d802b017e4c1c00d80d901ba407c5dd8879177d037606c80db005602fc983801b01ba1d7c4fb8b9081bb4c1c2988c530df2241464640db817e29b400d9307179100ae93480bf260e006c5e38a6d260e00aa06cc0bf260e006c51040bf800a2ecc93480be81af419c39940bf800a006c0238097007e4b8c23b80a1017e0fe401182cf173e2fe413b88ad0cb635ea05fc0050036011c97188ed016e02ac5c440b9800a303204bc005260a3032023c0051789006e00d8047017e14c4536892901d2155c2b9809701721d7c06b8baf0ede2eaa05ccc0517e62edc05c40d78036011c05f85310b8a128404b8a6d01b2035c41489f71731036600d8047017e29b449485570a6217142508573012e0b3c06e858707a21f5480c813b01b2036a06ec18d26c6301206dcbf501b62fa206cc3f901b22f4406dc4ad0a1a21d206cc367205a20a45c640979252155c2b98a6d0a6228ac04b876f144d02fe002804700360eec38f84df1aa62ecc51782cf01b216340ab852f017e1d7c60788e717aa0b741a69089173e09dc5f780e901b6108424a827f02321e2c33d81e920960e348f780431d8902fe00280d90a5e055c5d98047145e0b3c00d83bb0e3e42245cf827710e22fe45f780dd181e06345ea8367026202fc98b40dd800a28bc16788e717aa117c06d827f10050366002801b008e28bc06c8bb3059e0fd420080e901b6242c1bc8eb681b300146008bb3059e4d8c4c58bd51102223c83a84d7000a2ecc890867b01b612245f740d7974621c45fe40bf83a6073402b80c8812f14c43af8a8d01d2249405c8a80808f49a402385311252155c2b980e9144a2f6c5ef880d0171011e93480228037011c5da801b000a2ecc023c047012e02fc298892917e2155c07480db0ae602e460140bf812e28c205cc50d1d95025e023801b80360fd41768a6d0057419498092d1053600aa023c005181a006c01f80050f1a1e045cf8bf925a202a432c93270f82200499b87eb180100fe0028a2e803749a400d88eb000a006c3c08cca8037006c5f2874505da164c1ea90652602008c9578d21012e00ae968865f264a17ec1ea872303ae14c44a186b90c7a087c0104023800a2f8a010d1e52825006e002802100361dfca1288eb19d5006e002801b0f02)) (q (ReplayFast.packedGroup 6 0x9fc90888a684ff03bc908848e814b03bc052417b85de07d413f40dd81b2062c1579269053603bc17880dd02f50a6e934809702f5093e0c082c081b302e40c58019049e49a400c818b049e00643418dd901b1062e0c7818b0172006414d804a898f006411c429b8032063c11c4105820a04c2052cd1f014a0a6a1e4c44f0ad10ede69a814a859b19ec6cb418b8172006401f818b031e131c1e49225284a07bc1518305008e0be4181807b04ee0b3405483b725a24c9498082dd069e196435a813b24b1131e00c87d300a512ae21588c88527220c3dd83bf0e6e36f4149443f919e0da20bfc15502fe259a21ec623085510c690389d280fb12ac1ec407780ee01f2148c291086210fc21e8e5687bb0f747d9433da4d20cf225aceff1dfa10cc78144a38332068c776433d811e0dd425a83e9081a0e3c19e907923ee129c939932f0e121c44387852b030e141435086a30d0e128c1ec83f9097e1316260848d08d913067a684331e8d12fe1048f188947128c3188668897716048c09212896b0fa419e90792586059a255c167034d0e962a5808a84ab26fc9438184815b03bc97180aa814b02941d280ad04a9029605480a504fd06ae14284ab232202945ad41a1834206ac0cb8de8834339d40d08de6840719343c1868e827f080c09f8b3e893b127478b44ab9a3e464224ecf1d086e3c6a24cc1a1088606ac77944979fa63fcc2198fe0892745942e043dd9e3206547a4436d86a20d4c1b64249859e0bc418a82ab06d10806100824907ca0892100c3df07ba0802248c64901190ece31e864303190ea61d983a906250b660a182d884171c8438f820a891f4c14055448994b6126c64442d387761adc0a282d285eb02a432d8d7b0e5d09a61ee827705ea09a20dcc5a30a4a06e221ec43108663992218c291087e10f42188e58887f110421f8af885230a4472e844308724012242cbdf03e22c5223dcb1303e22f7223cc54f0b7d11d6214912f083111762a5912e88331174455841888e32634677446d8a262fda235cc3b06a230d20b5d09b237e005c00581d103960dc40b5445d8832392c21a8fcc88b3213c8a0890887870f0c01144518aa245c220dc5870036106a227c4af096e05a2223ce311f2e10e47c9444598424cdc0b44425894e2922211c58312bd108605b841d933e259a20dd2291459083e1138cf1041d105e25086a2882b0f1c2c9873f243e47c401e940927421e4c00d85c10b4624ea209c34f05ba1adc92143a987520e1c15583b0882300e401b8dde881f103c0d781a51c1d102680f804a80fb06f403e44078dc21af469a82e30e2a0e3432485f6810b097404243fb8aea3452002c0050afd0fae0028d5287c300149c043db800a182a00cc00500310f660028d3084cf001413343d7800a49021e9c00527c10f3e00293ca8797001456643c3800a34921dcc00515750ece0028ad48753001464243a5800a2a121cfc0050ecd0e2e0028ce2870f001463d436d800a322a1b4c00519490d8e0028cac86b70014600433b800a2bda18ac00519810c4e0028c8286230014673430d800a301a185c00519890c160028b18860700145fc42f9800a2f52179c00515d90bc60028cca85df001465c42e1800a2b6a16cc00519390b3e0028c92857700146504205800a081215bc00515c50ad60028aa0855f001457f42a3800a2e7a14dc00518d90a5e0028c62850f001460f427f800a2d8a135c005168909560028a14849f00144ff4249800a31fa112c005199908560028c0e841700146754201800a321a0ffc36f040d07f6005801712ea26e20fcc1f9141e123450841f9892212545ad41f794662c740fa8be683e70c4c78a41ed8cd64e7a0eec6590cd6000400141c9819e281a0ddc587207e02aa0dcc5850b79063639387290bd10626077818883030e348c9417b800a09aa03dc00517650096077806100360db4012815512760b8497188ed016e22f44cf807b039101c60028be3255a01c4041837910ca192483e816d852a0fe20a9d1ef212a45bc97e81ca829319b466f40d981564c0400d893b0a52164c52e8781000a006c49d8529264a104c38681c10952036453e40ab803624ec29480ab000a2f8c06ec01b127614a405580dc81af001406b40dd803624ec06e80ff02f20de448540dd800a0524030801b12764f840238c0d173e303c168875f13ee2ecc0a985ef1802148c35a89d501ba2f520a9c00506960d345ea83871215052600d893b260214a499284130f02070438684a9023303641fc4105800a34a206cc4c705b23f942208fd680e738bc7c681051d150186934801b127614a4055801b127601cc476901f07a214a4030897720aa02dc06c84a90f9d036600d893b133e265c0e8802700f6242a030c01b127601cc06c8279203e0f440f4852902321e340b6837902f604ec0a481b90382054c85089d320e207ac45e806109520b1407883f905b21a4460e417b91da0f4480c81e51356274a0b6c01b127601cc08c878d11da036413c83d103d214a44cb816d016e26e40f289d3027606dc0a9905517da042434b830e82a700145308a7314d60d340a9416d8a52267c01390a103a21094215411990fe01ca06cc8ed0a520f44378817f0a8a274c05b81ea80e7006c49d852900e602ae2d181ba80e7006c49d80ab0de21ba41f989770dda2604476901f07a2) (q (ReplayFast.packedGroup 6 0x62209bc1971c35045e06983d902ce252c07a81a11d01033684a8015002e177a057c72b005a03642c2802b0e1e308401086c502ce48a42e2818722de128403ec19d07b1008601581090e5600b406c92af18421e04968932505b6250c99b84150cbe1ae438687b706f60084531823f135900861ea81d70e460082015c109047203340a0872b005a036425083d902124abc61085850e46059c047811700fa00ac29285b9015e1964333865f0002061c09b808d067208fc02c86d1010e1ae4006871508a61ab2057c0cd011e045c03e80070d3501f6395802d01b2161400386970c7a1924839838d015d00ae06681410e5600b406c8c2102121284003802b1b2601f2015c0cd02821cac01680d909421c74361871b21b2023c08b8c2102ce0f6408492af0cbe1b4423185050c524d840468209035a00ac78583ff03e50506395802d01b21b14295918d0d2e1c7209bc2270336083a08bc72b005a036406684a107b204246108585000e03a491484370ef2061c0b3811722de039a08bc227041e342c0b883531771039e0b390f7055e01b46858ef51d5a120477640cd800e365c073402187e6045c06693a50506008208bd4090f35039e016872b01b206e40c38109022e14ac61085850472170c0b3814901ce0f62091c16701a60f640c39177129603d473a41178e5600b42e280d882131cac01680d9094e1714395802d01b2129c2c2800702121cfc38586a082131cac01680d9094e001c350872b005a03641c7863d0e161c148bf86d10d66155c4ca40e784123bac5be8171170d00b606a86670cbe25240738585005a4ab408481170c7a1c2c38886d10e7e0b9c1c683410686018c12a4117805a039c25380070d410426016927301cd00b606a802d0cce197c07389430c7a04dc11c402d82820354333865f01ce045c09b866d0cde123c4a488c70b9a001c091802d06c243dc084402da78600b20a0c0d50cce197c08b8949000e0d94140871b0d721b44121862d08520d12091c0d50cce197c0738117026e25240038ad7024504de298821e82474f0c071411781ce161406a86970c7a1b442e585570b8504260b3806d01a628dc7848f051e0e39dc3a3856c805b0f640b38659011a04240368f0b035e3854708802d1c25042604680d307b2059c08482091cf2381403580f4821304240f78b2282130d4c61c8b25182e30ec4988c3c81cf4f0c00c80e7128618f4263801b11461de2073c0190d05035696884d1000e1a6c31e86430b0a45fc83986b90e160e442f4804b8cae00d62ac85c0800f00d400c80070c7a250c379400780961cac01a80d92786231c00c88a30ef2001c379404b8e5600d406c93c3003208e4025409181220ad41708147067502461f082d904d500d607385c5006a1a44385917e806b039c0dc914107f200d429880e70372106422e80350a6214ac09b85e522fe039c61092af04523d9432f8667264a059c1ec81b9097e04243e58091098a252424b84e71fa20bec2468bbe806b161409b873f07220e3429585e522fe197c333853118424c940b383d900de039c0dc92af050200d44aa850507f2061c04880d50ef2034c0b8811707ba1c2424b84e71e523a8c0c4806c822f12240fc81410213042478e40d58a0a024420c85310a56059c1ec846d01aa12341ee410988663c5a06ac07f0e1209749438969058102462608f48806b04dc8bf8c2101ce06e495780350122024e20c83f8812341f4874826f00164dda01ac13722fe199c32f828107f214c401a908f0122039c0dc9141026e14ac2f2917f00de4c949578c21124e379419c870915e63094301877902ce0f6408484c5035601b40f380931cfd00d604880e70372450409b852b0bca45fc333853118424c940b383d9255e048c03f81871bca08bc19c8f6515e600d46128603098a3e547ec86330be2218484f8217239a178a048c0e70372450429581370bca14c4610932502ce0f6403792af0b0a034c08b80ef0246455c06a83f9030e379489c8c250122180c0d587cb096a3c9c2018be08357125c2628f9503ce3d2427387891efd04de07381b90d721b0c8a0870f0e02133429892af18421c8c49f86a30bd2240c32c866d0e720ce43db800107f210640468137068a06ac0458015002e0a0c35583ab011e0fca0d5c00d138606d406a41378a9611d2073c72b0d261a543b6918d25a2135c266813701b2128425392af121a00a407a81ab0a4a14c4387914107b2059c1c480e7052a103c083828d08490e266f29361011906ae34992d10e5604dc06c84a1094e4abc01480f50b0a463426b890d099a1db434a81ab09e60a6c6f28a3726c20de41ec8167093a01b468f8389165d04de26b86b90d86133434992d1231a1a5439193c309be161425084a7255e41cc014838f071a0e4c07a81ab026e4fac14d41378a4a04da0d5d229228103d60d580f485370a6c7c9407d811a01f209bc5b90e021c3c1a083431206194c09b44df80321a4c96886f289af1a4c26ad2d122fe134600c86f2899b1b0c6a644cb8c7a1bbc34382470c59042607780d31ce225fc084448f8a5613da21bc6c50a5650b2157c1f114090a461fc913505210a6e7cb84371f310a5e03d8db5042909fe94281808317149c0e540dd876a0efc14b40d98316036406e827f07b20a6c3c082b485370f64a1281f505e509fe0ae80d901ba) (ReplayFast.packedGroup 6 0x3b5a03bc37700ed04f64e9926e816349bc2a789d3240e00ba03bc27f016201dc0ae81c703820a0c02d8089006e0a1c150829504f60a346b08779069600b4938836706e207dc0a38e7b014e28945188a23027a28820a3c147055e07d45dd429584fe0a0c02d808902ba071c2c0942b125d0a1e13f828300b602240ae81c7050e160449784af22dd0a1e0ae807704fe071c0de8283050e2c546b08779086249ba143c05b011200dc14a8a04850709fc058807702ba06f40e381c1050607241438b05054209ec15a80a71d32358415942b5855e3bac78d8f1709ca0ace14d8778855f051c1b88a2084f709ec51542a1945207d45ee429b8b4613fc2a785c0852b3a6407990531d950a368fd8e98850f05740e381c109750a0e0e385c502b90a060968fde806b154401a427fa55a057213dc1f517bd09ae7cb8d091f2502c60e3890502b901de0ae81bb083607042c39019071e42ac0e3811d016211e403b425187320e3413f424388920fe211cc44b07f108be24d83f8845314541fc422188720fe210fc44307f1085e22083f8841f14ac25d40a387da028a0fec3d103f90826431805083f3048c3a841f3805a34ca0f3c3cd12f5058e0c78162837703bc0dd40ab81de02aa0e9c5e108a9073e005833680a7308402941cb87e22c7a0dcc3bb16b906d62bb837e835b063435641ab86a60d4461541a794ce2b1a0cec587215600e444241978ef24a041f14179888e0fe2016c02d0d821494374922901aa41244e9402d805a201c0ce805082e70ee408cc1f106090426155835a81ff0db4084402d8b4e00b48f580d8805b069c0d58529005a1ba40b9819701fe23c416481790e260e341cc84ab235a1a4c08c41ab8d9e0be40d583b9005a011c1a9802d008e0b744fd835b05a60fe20d5c8070045069e403802305460674016801918b206840d3802d100e27ec164838d035a06ac02341ad90c60f620d5c35b0aee051420988630cb60c0a0d3c6cf05f1068600c80b8833b05740cbc37911e500b62d38807005a4c3c04b418987b60a1a0bdc51b07f1042e3bc92e907c503562d1849280d701ac1fc40ad892a0fe2052d26901de02b41b882a301de0fe405280d301aa05ec24d84a91d2d0356811830301aa0bd406c410387a20a9a039c0730206042a0bfc09323ae1a820b1c1d702ab43dc1578a2482a7015c1d2414992d20b1205ec1d3034e0f6204ec041017a1da203ec1cb00f9022e2348453013a047a007c00f002e022a059c0b30541045e08b83f8803b007400b80ec817b02f469c81b481eb0fe407a90391259014e00c8052827f157c25b827b004d048e0c7813e820704440818e92822f3ecc71b84351f61042615b834d05c102fe167830b087e0892029c0bf1bb2014a05fc72b01b24c149e18682815b02b4142847725c605541b8801b061a14a40e9912d02fe4c1405c8303014202fc1e68023022e317403d82c702b902b615192690212055409187a9061a00fc05680c708410426934802305460fd40848682826f01ec01182cb080204dc1b88f88826f008c6ec80d7080201ec165845b07ae061c0ae836f1e6d048e3d4801a812f008c04b8123026e0a8c0a0c2d502b904de00c80b906be0ee44be8303079a431c09b80d708b605cc47886810bd2190c110815c826f01ec62e926503060284440835103d6223c17c854d23d60a5a091c023012e006405c83b507d601ec27c83cf022e042415182770596136c10a82970b4219f444b889b19da1f2440482b921a208c415984dd05f1045e26d80d682131b6c0ae409780f600fc074868300a2025c0aa847706061be415188ed129a1072073d10502b9035693d807a819b31f438d40af89424caa016c52512f100ae3388416804314944f080078e5600b406c8585004214c4003802b0c7a1c1c386917f0e7e1a5c36882510b7901b621385db0bb20332015c021000e0de41bb872b005a03642c28531255a308421b92290ef2006c0a9872b01b24abc1fc91a50535001e395802d01b216140108531255a4abc61080070b4a10dc914806d21b21c6c92788ff01aa49a419c877900360fe4279802b25da0b149e88d7080db1cac01680d9004214c42c285c10ab2171400386430c7a1a5c2c2917f20e61ae41c889d080972da43be8a288057073c51b829a80431cac01680d90b0a00ac025806f0e1e042401092af284a1c0c38691050ff63084914808d030e048c08b907109e5012e010802b0e5600b406c8c210b0a001c1bd864900961cfc866806d0bda14ac48d84d3096212cc47f84d923c2058c01c826e80db1cac01680d90042308408480af21ee01b2057c72b005a0364610802102ce001c2c2804b0e7e43342f283d90056042495780af0a4a1c243bc88e5030e04dc8b7897f01cd04de0698efb1cf604dc70a8e010806342a09bc06b0ada3c8479287471e4d03d67038f1908823c72057c72b005a0364025917f0cce197c610802b06f6192438984630042059c927849d07f1012e016872b01b23084015837b0c92008408492af000e1b1438781670096097434d866d226a034c279894b01ea39ea025c72b005a03642c2802b0e1e1ae43618007015e1b442f490730722012a057c72b005a0364003802b0e0630841bd8649015e18b208bc3d902ce045c09b8f1b0932381a09bc0d307b201b403581371eee399c6f98e21064a))))) (q (q (q (ReplayFast.packedGroup 6 0x6e00d872b005a02441f18d6106b502ee0648f888123024405d847f0516008a09ac42722824f3c5af413187fa03262008fa0814b05ec114838a813b024404e80a50176101c34f86a30d0a04d2052c0a501220d641a0824b08b5029605d8091013a032497c840701da029409b8397251204c40a5868512d504de04880c925f202ec04e840701da029410883b702624b8c81f8d370a9a4ca43ac87570d960c1a098c09d004606241c18d4f1f29032605d8091013a101c07687b3019103b632486070d4224fc1be898e81930f2c07640bb81220d2c1b8836b01d902960e586510be902460489155004600b405d809d00361cac151830d008e138c09882f9069a057c0648fc108060292098c02d061a138c00d872b06ce4b3c064807b0596029205dc09d003602448aa80dd005a02ec1f783b90dd64b3c890867b00460a0c1f5871f0aee0a8c186804700f60b2c2878353028a10ec35b827702ba20b45f58365070102ee048915501fe03b2048c02d02ba04c4908809102ce0dd405d4131805a01c427c40bb845a0f5c0c380bb1dd103b60ae84f9005a192429980ed0c0e4c3c282854d0266047408d866503d503b601684f90772027400d83bd004603b41518137030503b614682a3061a0c0c45f8046813b00b4098887f24fe13e41e880c103ca02740a081fd274a05a4076811f0a66003c01183f70c92093c0238403055d04c6098926902b300b40384131a4d2103c01683d101821ea44c1892b02b2073c0f2854d0252047c4de914502ee071409887590ea6060437086e712ad04c634a918310ca05b40984177825205dc09982510d2a1d62207d1eb109215344c183408657138c186401b81b2068400d800723ee0bc200dc0d9005a0fd41a0877900360cac05c40a59f1610047d44073943602949838072814b00fc20a840f05722614052440f881e00fa20ac03f08ee103e91a90fa881325241a443f9947228ea1d7c3af07760bc21edc3db1fb50f862718e3887bb38dc7d88ed31f6d0da62c690fd10810d8e1b4875f06c509ee13d8b1487b73f3c3c38e4c82ff0f6c0c7817f094e352c003924917c230246058bf70ebe353c7f1417fa58649cc2c38eb1011e441491a871111c645640bf43dba55a0f6a0bfc4a702fe049a1edcd4b07b10f565f081f1162d0f3e7d98e37042e3eda196c3b50ebe0cb21d2c71115910d761ae8b7c87133f543c38e5286bf0d7c7ef437f9fce087c7f742219c9a3f9c1108fce86db11cc7f3435f9fa21e1c727434f835e3982066c54d0a9e033204bc587079a04a40f2807903c6025a1a0c02d09f201c434142f3803200fa148c29110c905866a7846081ff03fc0b082f2867317848f28d7e866f09e41f687fd1a850b8e55f83b925aa0f62135cfa71f4a1cb47d4424f84d63e620ddd105011906ae0fd83d882c303fc1b4834f059d044e3aa82110dc2241a082c03f004a0142057c0ef234902562718e44805702ac015807387b200ce0fd8b7e805702ac077802b08120412015c325094206ec01591d712e222e2015c0af01de0c940158a37094206ec19c80330b06044c055816100e602540bf869121ee039434689d905c61af42fb4161864a02ac1bd82e30d7a024c388870708f21aca019c4a119be108a015c02b01562a9c0fd8033055a43da019c0ef12e21de4114806b064a12840dd8113006605840b88c3282c338643888e20822705840898325049e058425081bb015603bc0d581a7069628dc19b83390ba60b8c69e83cd21ed0ce64b58c1b02fd0cde385817e83570584482824e82c30ff405581a7066e06ac36683d909b205840f78b2483570cdc05583d900d60ff419281aa866f02ac1ec806b07fa093c19280ef0a4a1de46198171030e386a0d5cc3d02f63922089c24f01560ff4563806b1866069c0298c43064a03bc2508971005619c46e181bb0ef2133c11481710226061c0d5403392e200ca0d5ce171c42388c190870b0e0a1cb47354113864a01ac0898e62834f069c0d581a718660d3c616432581de02ac046424f804a0f2a0ddc10d01f6044c6fe40ab81de02ac08680fb020e37bc8298e6e822334e41c69084819f175c13c824e8157009493481bb01de033c47b80250942009405585c4819f009493481bb015603bc08880370112241406742f59d963b1c6848ecc822303ec0129269037602ac0778df902223b2425080cf1d96088410f8ec721363b32173ce9b058f3a646848e94804b49a401282c685b7255448c40aba4d202aa15cc01b127502ae29880aa8133026415c42d984e20b4e83e809281570b4c012c8a7004a02ac23b80a485a714c4163c2c700450b261bc8076858f07d458280ef0376242a15cc46708a50ad685680bc856745bc4de8126855f006405c83b909f24f94141817b028a0eb2087c4e31d4503f67b08639021e03f46fa42958b0e006c937893a851b0a34143c3f5050628ac1ad81f503f62c540dd8ab685070a1c5cd835b25162c54141828d851a2f7a143c28d17be0a1c5fa835b0b06129c9568ab703e2350458a428da20a2e12143c28705062c52143c287180a001c601875f24ca22044478db5175e0d6c25389e917fe14142718d4f20110a1e1ad924907ea4ab42428ab6850707d4515835b03e24ab455b418386060a8c0c1807a84ff36d418941c786221d7c18a41c1830242120a3c4e30452) (ReplayFast.packedGroup 6 0xf64073803f000202e4073803f01820f4408f8983024a079407081e2800b039c01f8001026a057405c80e7007e00141da83bb01ba0f0416782d506090016011815d01ce192410a85a1026e007c05c803f000a0be419781f106a20c341828f8d080a0cb4401880500f6223c441874f0cf611f434e8eb70cb2017c06f87350e6215dc35a8011051900160ae8649042a007c05c83d9027e200c402888f11061d3c3a6867b0dae001434e86590e6a1cc42bb86b50676148438c413f803e039c01f8405113e03fa09bc1350696008c0ae801f01720ed42028803042a223c2d082cd0e9d04d601180d781ce0bcc06b411f81ce0bcc01f82f901ae05cc02382ab27ca0a3205cc0e705e602e2077c0010565039e07380ee820b193c16d40ef81de041208ec353008d046673487110231046e09b8e20823338a40cd8e42822706c410640d9878e1cac20683e701b20f1c04785930e7e1c3c07782950fa64c049a990650b8a4bfca04844482230a845894103a5fa424a067c3891fc502fe8828a1a81234adc8a8408b8a4e02c2038d223058a0e4412e90e680871604296929a803305541ec4001894e02440388019036a129c0488023094a010c1ec84a700020462021c0010122129c0ac401b8d2a1a5c7fb40018122129c01184a7003201c406b84a70036000403884a5003200b409a84030116010c47491210d261a0435d832b04d5010e25284a7000201c42018019005a04d40528001094a129c00c802d026a006c0f48157262e14bc1c6811d017a010c34a8132814b061c1eb832b1e75024625380e68117129c0d0408181ba0be4011830301020a8c2bd83050cb64994226896d110e222444680470fba2074404834d05ba118422f80a105124e4c8a540818afa02e4151844d240101c625384a50606129c03880d90af6122c0008777054501c68fb84a70002006405c84a509160c0c2bd80710cb60a8a038c0dd2541000600084a702b9014613c89c50581007e1e980228003441400086950d26129c00f808310ca44d431281330a5e14a400d8051023e1ebc038827d020501460608070803f129c02880010d2a1a4c2538081226a022c0ff8091003e13e2048c0010d2a1a4c040808b03fe44d42538019014a087412b81330a42024408f9183057e1bc489b9388814b000434984a7054a024606084f881170474637408180021a4c34a84a7003235cc04580810236047406781ed054a44dc131809104fa0a9c1e884f88123118c0bb4081811635cc00086950d2609c41378c9b06ca086c04081d701820f449f2898303ca07f44d48181067215347479047139d022e6b984a507b2000434a8693094e450400f82668103129c27c401f803203049f281ed054a14cc0488263061d000625384a50002020c08d811d07b2020405f93e5003e022c29980a5182601ea05fc4a7220a000404184f88117000408e825d03da020c32484a700320b549f2801f0a660c3a040c2c504b2044200fc00100fe046c03c811d027e020c324801f07a20b549f2898302821534747850712ee1a6a028c14b003500063249105003e129c0ff8001003600b4890811307861a6c1cb83990cd6198c2168133268a14bc4ab80ff07ae18b402382f9046200641d782dd064e1f9c3ed80510f3a13e2028c21304ae4d5c17f40018c9207fc882801f094e0064252800100a21a6c32c8081011603641b18189075e0b7405f93e5038d02fe2bb86b70eea06e444382130fba4b2c180814507b1022e32480be81031924028869b0002441400f84a7094a02fc3248133060a07fc06c83630312099c1ec92cb0a5e0a7414c924b038d014632481ff003e04cc25284a7003e4414000808107b2192400c8051011602fe1b283dc8117092429080be80a30f64324801903e20c1406083d127ca260c0f285330a9e15342b5816d06ca1c2438780d90d36141c7ff83b50cb23a3c39a89b111020ea444780510d6e0712040c64906f20f72000c649220a007c2538019094a122c1a5864504e209cc103813300020204297852902da082c11282ef05e20b3c18a830b0b4211342bd898b09c612b44408d951089020609985090696081c138801907b203fc0d2824109f205b41e8836905e20b3c1d6831480030024200869b044a0bbc17882cf0cb2198c14e8299089a000404083d901fe06bc0cd8949066a38943a38e2681030bbc284852f0a520c5418586b7095a0fea00fd135003e4e6400f913506ea19249cd8d7306ca1a6c1378c9b043605d4040802d07ed020634d86590002002433184a7094a0f6489a801902be4184162850502920e5c045831914aa176c0a580d90daa020438992ef09de04ec2b5804703960a1c18a41cb83961adc1b18ffe82bf19640008175023e0c642ed815e83970ebc20941c59b6a0aea0c4c2bb0ebe0b3a0afc3f3003a0baa00fc4a5094e046c08e801f078a171c047401f83da10ac2ec85db22de481c21e887d010644d400c8d7302ee098c1b280d913ea08041ec801902be1c4c284852109f21e7413a8189003e06d606b802283130c4c1d881b5070d057e00c815e82ef09b435893b10e29057e36a814ba7ca13e20a0c11d03c901869838060826f066c71e40c9a08a1f42048c5330265014613f8310804b224c14b401b8036024401f802d004a14cc028803f004a0ee4035910523ee02341eb81871c41)) (q (ReplayFast.packedGroup 6 0x275a01ec03f00090096002852b000a154c80c8001052a238c2929095000a154c0f5839d203200f400082951d1e238c8a8840d000a0094018803f89420f62018ccfb033201ac4668d51051e3d32012c729073a0e8c2b087050e2219041a181a71b1500464808004800700142c383d120320014945802507a20184008905100aa000c93c827903ae00fc1bd8333049a091c004818d006214ac3878711274a01d2018c00507a209e40eb824d2516018481587790062032c1ec907d00ca06640d88d5480cb2b7c67984e519fd00fe002805525160184008802507a24144001927904f201940d383ed048e019c01f818d0c8641f40994067800a000c93c928b00c2009403281a7048e0fb402a801120560f4429593a500ce0e8c004818d0686190c380807583ba1802033c00525160f4403081d7066e031c0184065800a4a2c01283d100c200448288055000641f46c5806504a6187c1ee406587da0f440088279007f315445e80308023407c002928b00c20f64002928b00c200fc4719279004a000c122837b00b2018c295801080ab00141e8858720320014001928b00c20154005806700c6238c227851f005d01560028655004a000c00b84b7025e015412986f1000a168c292850080ab00142d186290c56141a012c3d1004a015432489770dc601ea02ac005004a000c11e823b13624a2c03083d10b0e015480c80050b46422c03a4055800a1494012c005203a0014001805504764a2c0308187055a0f6411f823d13620f4445e806500fe004412f802480ff001411d82b1047e0214130916880cb08f413c807f09720ba40329151027101fe11f89571832096c03dc951129d019625c82e90d664e1c15e8d930c921c3c9de4055800a0ac411f823d047626c4945806107a209e42c381d70dfa282432485e10e4e1abc83e83ab057a365c04381330b7207ac04c81ac80474a4c0024003800a27a480f800500064a2c030818724f21de4032805500460f6403d8005251601841ec800324f2011e3bc8047149901ee08982291c410196002928b00c249e4001837b00aa008c0324075889e1402032c00513d21924282813280ab0014011800324f24a2c03083d10b0e407c0f59019018e14ac747816900aa0dec384870f0e22326c1379287053e253a02ac0050a4a1de41ec80552732069a02ac055149a3cf202ac06b1c32011e0fd8d0a804700149458061011a00144d88023251601841e88587010e4064002801713624a2c03088a4804700141e8928b04f2161c0f5919905820fc4002928b07a2161c0f59199008e015460c82630045015600285d70b89008e002804707a2161c0f580c7251601840118003010e01543248a6322d1011e002928b00c20232011c0050006008c94580610b4600fc01c844f09fe481c280403f800a0f449494023800a4a2c03083d10b0e2b8418e401da55e0012001c00507a2161c80c8005004600141f6928b00c20f440eb8003003a0014001852b03ae0f4448a8065006100460088113023500460d98010806340740024003800a4a2c0eb806107a200c419b852b0b0e07aca1680b70d92000a018c00507da4a2c030855b24261ca41d183650062238c74784090692173c32187090de2009684081328047031c80e401d866e3a3c1d1833e8023044ca18400582ba039c01f8649010200141b2801103a608ec03a850504da132c2fe810480230094002808101ce00fc008867107b2008c1fa801d017208543af836509f20b5408e8fbe804b039c01f80110772008c00e80e7007e004400283650102196402383f5017208543af84f907fa0a8c03d811d04ee0b7c4b683cd050e15dc1498024808f008c1fa801d0172039c01f8011042a1d7c040865909f20a8c03d8183059625f41348046803b00141b2864901ce00fc000861901390016073803f0022008c1fa80050002192400e807f0102255c01686a10c0e4504151807b0596029203fc0e7007e0004040801100460fd40028649127e027400e86bb010600b435086e1268a4a1c8a0838f012e024c03c807f04c602ca04bc3f501ce0bcc1048c668107192407686e10e29008e88280228103039c01f8001228d01d63788365014608ec8b682e5126a25a202fc873115e4da200fc4e31ead007631f83288023020c00e85290021007600080830c920b4c4324011800219241484005800a100c00880e7007e000405c8005003e08542d084f900be057417c801d05460b2c03d8a450102030c03a408181ce00fc09280df03ce12f40848046803b039c01f800107a203049f287ab0f4e26d46e581e5003a05a203ac30324ca220444786491161017e1ec80e7007e000427c80c30022164488e82b7017225f4307867311ea03fc170813b02a2017c24f8aca802313e4002840300220ee202fc3d9056e02e4073803f01fe0b8402f833b1026127a02fc0e7007e0f6404f80c300020202008c011000a017c1518075059601ea03ac2f900ea039c01f809f02ba030c00080b9008e0424040ca45097901d6073897d007d017e10a80110cb202e402f8881111e36d403d815d010202e402f8881111e222440e830301ce00fc00082f9089a02e42bd80e7007e01d41868a45128a025c05081608103039c17980b906060be402381091a9e0202008c659017219c400880d7042a017c42f807a80bf0ed496e83028023) (q (ReplayFast.packedGroup 6 0x138c70e808d002b45440488039002a005c02c88e301a2053a031c001000e023c04f8779002601d41ec85090e161c1434a86970c9203fc04684c900c63efc0d7811880c7138c03187471fa5018e031826b08063112031cccf03f62a4a009c0130002043c04180630026000400380f7011e027c3bc807507b2049c3858697012a01ac0d78fbb1481049e1ee81af0129018e097809f00ea061403a8055002a002c03192b711c62244068cd7301a1043e00980f7011e027c000877900ea0f6408781a502f5043e00980f700ea0f64000808f1e16027c3bc81a307c103de000805d813e01d42a590c8809b06940ce40138026027c4c3801300ea023c02a80f7025a46d402e83a501723c2c02681f881ef004c03a83d9013e06940ce864902a503d664a83091991017601b8649225d004e03a83d9013e045c07b8129024e004c02e81a501e903de07b81b880a701d402a8053264a059a07bc08f013e1de40498705031a1c2c1af86a5019e045c03a83d900aa192434880ff021604c406d817501ee0d3c0b2874716b2043a0dcc0930c92024c067870b06be006c39684d5022e023c2008c42836f064c1ff8be4836b1924235822f07f102d639680b48367384479787871e5906c67a48e1b0f0e3d1a018c3cf035a0d14018832316f905ee0d784e31c1105d60c680cf01fe3f743068747073e22740758615046a1b747ba831b241a04ac622414182ea3d2209ac85b068904065bf81fb154d03e667c8dab043e369204ec509012e00d40a0822902f6040404e83e281ef03dc07c400d836206fc1a381b3006e0154006800f068e00dc0a780e2801b003409a88f4833b067478c41b3a17206c62148092835b386c7a682171e9104b60968fb283270004085c10b1f2905de000817682e705cc1ec412580b604920bfc00105b104b67db812d1f610496000916321d21a82085ce310f0e3e4a07cc17f1c7503de0d181af1e1d006e00d83db003606c400d822100ea006c1108ffb01ee02641ec806b000221b438886491a8e28ea07bc01b0442020c000801b1cb6027c271810a8093027c9e7401b803603dc7f7814b279d006e07b8e4d226a3fbc7bc861d279e426c8df83191d9e064c00d8fdb024a0db200dc0490002006c7cd8ffb01f208dc16b828507fe4a647dc8e9d23860a247b341939e9e3c7c0c9815f07b1049605181ad07b103de72682170c5e0dfc7ed81b3007a18bc1bf82171fb63fec00080a3137a213c8a081251d9e3fe47fb80f70e8e28ca0d9c429035906c67f78e4d1da63f3a0d6cf4f033239320d3c3d903363baa0d0c19b04ca46ca0cecf1d025a3c5a022cff3008a3f840968fd2808b06847f98001031e40040228fbd033606940ce40458002023412e82631f3e3dec7b484030be21ec47688635006e3a7c0838045236d06867f98fd31da6394203fc3e300fe042a0cecf510c963c920cbc39b0726102c0b1418d9fc239443c38fd2803f08a400f418b8cee100c0bc4051a26a014204ec0b3013a12bc042c569010a00961ca8024831305841ea418388e20f620bfc1a51c1505560aa8fd1025a3fc20bbcf951f3204b47c94175825a3d320b9cd4f08f505568088281200d046e02b8fb080cf019c7cc40e7960a05d45bf40db815a353c51440b1a2c62b64093408b82aa33f2044c37300ed015e7db841f02e500be05980a301ce00bc02b83790236028c01f818f0112044c06d80b10e3606dc27d8fb11faa3f3478b84010fe23d7c2ff8f93061e0bb410c835701a61fcc74a87a1020e077c102408981460224045415181d20bd2044c0a3016612bc0a881b7128d015e324802e807717a44aa84f4805f00ec05180b300ae016c017854f010900ee03b80a3011200e40e6803b02ee13ec7d841778e3621f406a403b814601dc0448039039a00ec27d887d0e3505d60fa8a1a807701dc01b803b007227540ba87f501723c5c74a8f5f1ee6077c17b8b0d16460c8418b86ff1fa505d601c80370172028c7e682c702ee19740ba41778cba3caa044c0a3007e02220bacf1d1a123c5a0b9cfb51a123ec20b6cd091fe9055e20182fc8117055c25781b702a1001604580048087010c002416182fe00120afc18b000905766a58004816302c40024159853600120abd277000904f609e8004805f00bc0024151a2fa00120a7c19d000900860108004829725c400241498fc600120a2d2a3000900d601a800482830e8400240d581aa001209fc197000904e64658004826f083c0024135867a0012092c4590009047e0f98004823b1144002411ba4e20012089c9e9000904264948004820b1d0c00240ff92120012076d2490009039e428800481c30ac400240df90b20012014c0290009037690f800480df01bc00240d7a3e20012065d2290009031e909800481834a2c00240b9a156001205bc465000902ce2d18004814b16e400240a38a4e001204fc525000902762c080048133128400240978b8a0012043c5c3000902162e08004810716ec00240818b0e001203fc585000901ee2c1800480eb14c400240679f2e087c71840658c3a44d418c82c480c3138c55c40558a56001201fd273000900c67f98e51042e3f82012c005004a14c41ce84a1094e103400c4025800a0e9c1ce855303d640640129307029e149401e92d909420ecc2538073007e4a649d99095205600c201fc36f070a) (ReplayFast.packedGroup 6 0x2cc0638017002605f4051801b00460086849842f0bb6173c06683710041008e00b80a302f1006e05180b3018e04240b58178802f004c059800702962754051803f005e06f420f80cb012e00d404780d52772188400b802b20a6006c32186970dfe00ec7ce8eb91f4202d47cd401b883e093a00bc097083e1924127841f020e03ec17a810505cd004e00280a3002307441b880b30212028c0638159027a057c3768102801f02640258028801b025c005c00b00221c3c388809f00ea00940068013011a01741b78263006204741ec916f029200dc4f8863501fa005c556400d804a0044388809f00ea00344dd916f02ee01847ea840315610036008870f001e4c94006400f8036009400580110e22027c03a80550062059c95b836f0385003604f800d0312006c008802500161c3c388916f02aa00e40138171001e0dbc1ae400f80aa0a34008807511c6070c1b28022801b009400580110e22027c03a805506d60dd4007800d082205a406e400d801a059c018d16f004f00e40c8819c804b002c00887110126027c8a086a080472f5c35b8bb88037002c0088711013e01d48bd800c802f055417d819c8017027c03a8055014a020c012801722de026484a800b00da076c0eb81d903064adc0134017810600040088075002e023400983750116276c05c80992765005e000801b0062020c05280110e1e1c24388809f00ea015401980dd0122276c05c8023007a0e3c02280170a9642cc04284f104aa026494c403380ea00f40008075011600443848711008a000400d870f013e01d41b0806f07c6061c00bc01709463d1c0c88e088063004404f807503ae022c4dd8361030e33ba00dc0110e121c4403a809f0e1e014c01e804500020f8c018801700363d1a018c011013e01d402a8d8911c640aa00dc075007a0664722401789ce3d347698e1a8027004403a8055011a0dbc018401180220264009401584c225fc16240138026023c04f8075279e005400b8779003627e427180ad1f91006e04f801700ea00541718013279e006c3af8491019d006e00a801300ea001c3248ace802b027c00993cf0e0a1c2c008808f00ea015400a803302ba061c2a580df2186011c0a9811706be063406780d1000e190c06281b704561cb418b801b187a048c34880f50e8e06ca019c0130c92005404f8013279e01740678117011e00cc1ff810a806700cc51d40478c92004a018c8e322a10056009801500ea124400bc0110026057404780750c92038a00ac09f00264f3c0d8819b022d004e0098093085206b400b809f0026024c83e8271011e005403a810113e5005604f801300ea05fc0068aa7002e06b2009c075013e45bc096801300720054154804c802b01d404f916f05c6023c00a8aeb0b3e015457484ad0026142427184eb1076220c03a808f00aa027c008916f002a2ba40098039001a001c09c8aef15a2061c2bb83bf0e2d00560098039025a027c03a83fd0a9605dc864401382de005402d8011025a0164009807b011e01d4043811d19be11bc09a803113e22ac42008aaf015a35a2018c0c300f2038a00ac0750026023c04f8015208a03bc0bb812d07fa2ac200ac011023a0522009c09f22de066c0964011813e01d41ec801300c600540088083009245bc00bc19b079d004600b80a500020044009807507b2023c04f805502c601b200bc01700c6005404f801300ea0f64047924f20fa0d14023812502fe00c2008c0250021018e21480128093027c009907d0e0a0d1481c916300ea0f6404780550102020c95b80b1044e06d40d44015813e00549e78012802f01240094015802601d41ec809f00aa00540d68001014a020c012819700d90056009809f22dd004e00a801300c6138c7a34015802600540318f3d002e3d4c0d8807507b2023c04f8055012a03041ff8f388183024465f8b5302863baa04ac09f011e024403a805501b5018e00b8015002601d41ec808f013e018c04a80c107a9036e95b86490385034608b80cf07fe064a060c7050e1605c4068805303e22c6c58680df068a2c74407875f019d025600b801500aa01d41ec809f011e0244146870b264a1c1400980c108da2fec2bb809481831c1404f808f0122034409d8055051a12b431785090aea130c4198815018201a46a7823881a303442738fb1032a3c5a068cfbd032a3c9204ac4ad0c5e14241a2815b012a130c41988150182203c01140c1822e06340cf84e70485025609d802280c7005c382870b0c5e004c03a83d9011e027c02a850900c64c940488d0b051a2f745f2815b095a15d404a88330876130c6af8bba812b205440e8095144a08bc0358238812b030406b8b95014211342bc409182c21de2031c0170e0a1c2c00a801300ea0f6404780550a12018c685828d161e2f7406f815b095a050c0ea857d17ce051426187210b3e2f944168837078221143cf819b03c2115c7d9406380ea0f64047809f07a9017e518875f1465005e00a812d002601d41ec819b1e92005c06d403982823d1a00bc08f002a04b4009807507b2066c7a48093002e1a84351893f02e6001c01c809f00ea015406080ed0cf2080c9ec8a0900be070c59b88e2802f0f640d281a6802b004c00b8f3d002e018c03a83d903223c2c1ee800100ea023402a8014802f01d40098001011e027c3bc83d900aa06bc0cd81a5034e)))) (q (q (ReplayFast.packedGroup 5 0x4400d801d27d64fdc1e880130192016c00c40138002006c002809907b20084009401d8036001404c83d9002601ac00b800101d2002c089910512760234014401b802603ec008c013002e0004074800501320f6400880d9003602740059105011a03c200dc011000a02641ec801300d6000407481bb1bed0046002809907b2004c0358017000203a4245801f101a2f745d48007003a2f945f38011090e0f44415878f0036045200fc013000a02640d5401d801600b408f8147027d006e05080d68027000404c8017000a0f6450f8013003628ca009c001013228a4226848b0e8a19f42d0801f144a004c6da88970ee6120c271801c803f00141ec9235078e023c2068a2106960f9c51182dd220200760898a2c8037002c016811f01be04fc0c38a4d003d0066005864905e9005e0008099002e00140124017802e001404c83d9000207bc0904017804e0004074800501320f640f7801916122c4c011801b0cfa005c243801d26ea209458d8181103215ec32c86931a1e041c7604029845237fa013c099000a0004012c0bf0031008e0008005013231441ec802180d603a46fc401b9cde026400d80050002008493f808a80432ff40538b1c8037026400280010096034c014808b016e323c7364017960e2c248ef8b128027001c02f401197ba2e5437c8ba8800b002c0068001000a004434b807f002249a4324801b0026001400680110d2a1a5c00082b90132008400b401b8036004c002800d00221a5434b8001057202640e48077004602bc82981c08047055c512401380221924011801700260c9400dc011000a4f3c2718f928027008c00b801300ee00340008a250176004c006800127ed005e00d8005001a00449e7800102f237bc0c58107002d008e002800d00224f3c00082b9013207240bc926927ed008652380d304f2088c3468c1c80370034000800500224f3c03481790316043400bd2691449004e044808e8023001400880130e36493c0994013800a003400082b906ee0de40734011859200148b7811b002210040118fd480230034002916f011e046c86c871b0002001c1f182b90132122c0c78111089a167427180110026010c09b81f70c96005c0e4905305ce03cc17a40178dae45bc00b8f471ee6013c18f81a106aa18443f7923b01d60f941194017a2de23fc127823b01f60542009c27b1ac23f2a008c0011449001605980c7000a028c06580110146005c002813302fa0082002c0170026028c0178005037a023c02b801b0802008e0b68fec803700fc5124017a4d2192405180b3021200fc0734013802e004c05180cb003619241bc80cd085e04ca00dc0ab0196) (ReplayFast.packedGroup 3 0x2640008b550032039485b918701360fb416183310179006600a8011000e005c5aa8099058a053415a8132802f1a543438d2702650056003809900f9004e0028001011a004434a8014800f0014000808d0c92002c008897f087a004c003824e80270014000808a800f0014000801101320f640098007143a07ec5ca4007800200140468649000e002c008897f01c2026400b8a2914662894518805f07be16849328881111e1d3c3a6867b0dae0b1412e871a802f000404c800527660234324800b002225fc21e82d117ba02a4173401381020014046827900060f441b7821913ae1ed40644011800a000407480170102)) (q (ReplayFast.packedGroup 2 0x2200ac8f7220e034a004d069000f012c6f74003800200440038015002e000c00580050c9204cc07c808b226a1414040827104de02cc1b7800900820f22001c00b000e004400180670d2a01940bc40038032004404c80050002022c0398002803300048d24017801600d200ac00b0022001c00a8017000a) (q (ReplayFast.packedGroup 1 0x25fc62880710d2641a4007400787d2001c0288132800f034c00340138006000405f400980060044095809900021a5c34a8015017e00141ec806b0026) (ReplayFast.packedGroup 0 0xd000a02641ec80010022000c09580090016004c0358007011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31078 : (runProg 6 (evenMask 217) (s31078,get4 s31078 0) p31078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6277 := (m.poolC false [10, 54] [12] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [12] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h34 h39 h79 h80 h88 h98 h100 h103 h120 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31078 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R (R (R Z7768 u34 34) u98 98) u128 128),(R u1 Z3 1)⟩,⟨(R u16 Z797 16),Z4749,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u16 Z1625 16),(R (R Z5293 u15 15) u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2574 u98 98),Z6748,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z181,Z3873,Z181,Z181⟩,⟨(R u93 Z1083 93),(R Z4867 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1996 39),Z5541,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2815 120),Z6910,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 Z364 16),Z4116,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1330,Z5050,Z1330,Z1330⟩,⟨Z2238,Z5998,Z2238,Z2238⟩,⟨(R u124 Z3081 124),(R Z7231 u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z554,(R Z4312 u20 20),Z554,Z554⟩,⟨(R u29 Z1473 29),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z6478 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,(R Z7611 u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R (R Z4771 u15 15) u79 79),Z924,Z924⟩,⟨(R u39 Z1770 39),(R Z5328 u20 20),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2612 113),Z6772,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z3892,Z247,Z247⟩,⟨(R Z1142 u88 88),Z4916,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2070 120),Z5646,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R (R Z7000 u34 34) u98 98) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z401 u80 80),Z4183,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1369,(R Z5074 u20 20),Z1369,Z1369⟩,⟨(R u124 Z2271 124),Z6086,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7253 u34 34) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z574,Z4508,Z574,Z574⟩,⟨(R u93 Z1494 93),(R (R Z5220 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6540 u34 34) u98 98),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3471,(R (R (R (R Z7651 u34 34) u88 88) u98 98) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,(R Z4797 u20 20),Z970,Z970⟩,⟨Z1837,(R Z5368 u20 20),Z1837,Z1837⟩,⟨(R u124 Z2663 124),Z6835,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z287,Z4007,Z287,Z287⟩,⟨(R Z1195 u88 88),(R Z4938 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2157 u34 34),Z5733,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2979,(R Z7114 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z471,(R (R (R Z4215 u15 15) u79 79) u100 100),Z471,Z471⟩,⟨Z1408,(R Z5117 u100 100),Z1408,Z1408⟩,⟨(R u45 Z2305 45),(R (R Z6196 u34 34) u98 98),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3208 u128 128),Z7345,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z605,(R Z4568 u100 100),Z605,Z605⟩,⟨(R u29 Z1510 29),(R (R Z5240 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (R Z6565 u34 34) u98 98) u128 128),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3533,(R Z7704 u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,Z4833,Z1025,Z1025⟩,⟨Z1948,Z5458,Z1948,Z1948⟩,⟨(R u120 Z2763 120),Z6859,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z332,(R (R Z4054 u15 15) u79 79),Z332,Z332⟩,⟨(R u93 Z1286 93),Z4991,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2191,Z5816,Z2191,Z2191⟩,⟨(R u124 Z3026 124),Z7154,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z504,(R (R Z4247 u15 15) u79 79),Z504,Z504⟩,⟨(R u124 Z1446 124),Z5158,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2323 109),Z6382,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3274,(R (R Z7523 u34 34) u98 98),Z3274,Z3274⟩⟩,⟨⟨Z696,Z4672,Z696,Z696⟩,⟨(R u29 Z1564 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z6652 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3569,(R (R Z7746 u34 34) u98 98),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7775 u128 128),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4755,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5301 u15 15) u79 79),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2578 49),Z6755,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3877,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1107,Z4884,Z1107,Z1107⟩,⟨(R u39 Z2002 39),Z5589,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2822 120),Z6966,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4124 u15 15) u79 79),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1347,(R (R Z5059 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨(R u124 Z3088 124),(R (R Z7237 u88 88) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z562,Z4351,Z562,Z562⟩,⟨(R u29 Z1480 29),(R (R (R Z5203 u15 15) u20 20) u79 79),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2360 109),(R (R Z6494 u34 34) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,(R (R (R Z7633 u34 34) u88 88) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨Z931,(R (R Z4775 u15 15) u79 79),Z931,Z931⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5335 u20 20),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2616 113),(R Z6778 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z3979,Z263,Z263⟩,⟨(R Z1147 u88 88),(R (R Z4922 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5688,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u113 Z2927 113),Z7022,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4195 u15 15) u79 79),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1382,(R Z5081 u20 20),Z1382,Z1382⟩,⟨(R u124 Z2278 124),(R Z6122 u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7257,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z579,Z4527,Z579,Z579⟩,⟨(R u93 Z1498 93),(R (R Z5224 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6545 u34 34) u98 98),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3489,(R (R Z7659 u88 88) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z981,Z4802,Z981,Z981⟩,⟨(R Z1842 u34 34),(R (R Z5377 u20 20) u100 100),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z6841 u34 34) u98 98),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z291,(R Z4012 u100 100),Z291,Z291⟩,⟨(R Z1199 u88 88),(R Z4943 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2161 u34 34),Z5742,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u124 Z2986 124),(R (R Z7129 u34 34) u98 98),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z486,(R (R Z4220 u15 15) u79 79),Z486,Z486⟩,⟨Z1412,Z5129,Z1412,Z1412⟩,⟨(R u45 Z2310 45),Z6240,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3232,(R (R Z7354 u34 34) u98 98),Z3232,Z3232⟩⟩,⟨⟨(R Z612 u80 80),Z4596,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5246 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6574,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,(R (R Z7733 u34 34) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z1035,Z4842,Z1035,Z1035⟩,⟨Z1960,(R Z5468 u100 100),Z1960,Z1960⟩,⟨(R u120 Z2772 120),(R Z6868 u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4070,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1299 93),Z5005,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,⟨(R u124 Z3031 124),Z7177,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z509,(R (R Z4252 u15 15) u79 79),Z509,Z509⟩,⟨Z1451,Z5173,Z1451,Z1451⟩,⟨(R u109 Z2328 109),(R (R Z6410 u34 34) u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3290 u56 56) u60 60),(R (R Z7529 u34 34) u98 98),(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4692,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5268 u15 15) u79 79) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6715,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,(R (R Z7750 u34 34) u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7805,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4759,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5312 u15 15) u79 79),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2588 49),Z6760,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1116,Z4897,Z1116,Z1116⟩,⟨(R u39 Z2034 39),Z5602,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2867 120),(R (R Z6982 u34 34) u98 98),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z372,Z4139,Z372,Z372⟩,⟨Z1354,(R (R (R Z5063 u15 15) u79 79) u100 100),Z1354,Z1354⟩,⟨Z2247,(R Z6054 u88 88),Z2247,Z2247⟩,⟨(R u124 Z3098 124),Z7241,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4417,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),(R (R Z5209 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),(R Z6529 u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3422,(R Z7638 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,(R (R Z4782 u15 15) u79 79),Z936,Z936⟩,⟨Z1823,(R Z5347 u20 20),Z1823,Z1823⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z6819 u34 34) u88 88) u98 98),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z275,(R (R Z3984 u15 15) u79 79),Z275,Z275⟩,⟨Z1158,(R (R Z4926 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u109 Z2115 109),(R Z5712 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),(R (R Z7085 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4203 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R u124 Z2287 124),Z6134,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3180,(R Z7277 u128 128),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z583 16),Z4547,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1502 29),(R (R Z5229 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u16 Z2453 16),(R (R Z6550 u34 34) u98 98),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3501,(R (R Z7688 u34 34) u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,Z4812,Z985,Z985⟩,⟨(R u109 Z1906 109),Z5425,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R (R Z6846 u34 34) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z296,Z4023,Z296,Z296⟩,⟨Z1215,Z4955,Z1215,Z1215⟩,⟨Z2178,(R Z5769 u100 100),Z2178,Z2178⟩,⟨Z2990,(R (R Z7135 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z492,(R (R Z4230 u15 15) u79 79),Z492,Z492⟩,⟨Z1419,Z5141,Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,(R (R Z7360 u34 34) u98 98),Z3237,Z3237⟩⟩,⟨⟨(R Z616 u80 80),Z4619,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5251 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z6594,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3546,(R (R Z7738 u34 34) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3830,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1040 u88 88),Z4852,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1973 u98 98),Z5489,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u120 Z2776 120),Z6893,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z354,Z4080,Z354,Z354⟩,⟨Z1310,Z5011,Z1310,Z1310⟩,⟨Z2219,Z5966,Z2219,Z2219⟩,⟨(R u124 Z3035 124),Z7181,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z522,(R Z4262 u20 20),Z522,Z522⟩,⟨(R u124 Z1455 124),Z5185,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2332 45),Z6426,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3333,(R (R Z7577 u88 88) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4734 u15 15) u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1594 93),(R (R (R Z5275 u15 15) u79 79) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6723,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3582,(R (R Z7756 u34 34) u98 98),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z4767,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5317 u20 20) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z6768,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z4910,Z1128,Z1128⟩,⟨Z2041,Z5618,Z2041,Z2041⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z6994 u34 34) u98 98),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z383,Z4155,Z383,Z383⟩,⟨Z1359,(R (R Z5068 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2255,Z6066,Z2255,Z2255⟩,⟨(R u124 Z3102 124),(R (R Z7249 u34 34) u98 98),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4451,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6535 u34 34) u98 98),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3454,(R (R (R Z7646 u34 34) u88 88) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),(R Z4787 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1827,(R (R Z5363 u20 20) u100 100),Z1827,Z1827⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6830,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z282,Z3995,Z282,Z282⟩,⟨Z1170,(R (R Z4931 u15 15) u79 79),Z1170,Z1170⟩,⟨(R u109 Z2128 109),Z5720,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z2973 124),(R (R (R Z7108 u34 34) u88 88) u98 98),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z455,(R (R Z4210 u15 15) u79 79),Z455,Z455⟩,⟨Z1403,Z5097,Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z6156,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,(R (R (R Z7333 u34 34) u88 88) u98 98),Z3202,Z3202⟩⟩,⟨⟨Z594,(R Z4556 u100 100),Z594,Z594⟩,⟨(R u29 Z1506 29),(R (R Z5235 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2466,(R (R Z6557 u34 34) u98 98),Z2466,Z2466⟩,⟨Z3527,(R (R Z7692 u34 34) u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1018,Z4820,Z1018,Z1018⟩,⟨Z1940,Z5441,Z1940,Z1940⟩,⟨Z2734,Z6850,Z2734,Z2734⟩⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z4981 u100 100),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R Z2186 u98 98),(R Z5782 u100 100),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3018,Z7142,Z3018,Z3018⟩⟩,⟨⟨Z499,(R (R Z4235 u15 15) u79 79),Z499,Z499⟩,⟨Z1440,Z5147,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6277,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3261 u128 128),Z7365,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4656,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z5257 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z6614,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3563,(R (R Z7742 u34 34) u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z173,Z3857,Z173,Z173⟩,⟨(R u93 Z1070 93),(R Z4859 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1983 39),Z5521,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2785,Z6906,Z2785,Z2785⟩⟩,⟨⟨Z359,Z4098,Z359,Z359⟩,⟨Z1322,Z5042,Z1322,Z1322⟩,⟨Z2225,(R (R Z5990 u34 34) u98 98),Z2225,Z2225⟩,⟨Z3043,(R Z7227 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z542,(R Z4292 u20 20),Z542,Z542⟩,⟨(R u124 Z1459 124),(R (R (R Z5194 u15 15) u20 20) u79 79),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2336 45),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3351,(R (R Z7592 u34 34) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z793 16),Z4740,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1614 16),(R (R Z5280 u15 15) u79 79),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u113 Z2552 113),(R (R Z6738 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3591,(R (R Z7761 u34 34) u98 98),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,Z7769,(R u1 Z8 1)⟩,⟨(R u16 (R Z798 u15 15) 16),Z4750,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u16 Z1626 16),(R (R Z5296 u15 15) u79 79),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2575,(R Z6752 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z184,Z3874,Z184,Z184⟩,⟨Z1091,Z4869,Z1091,Z1091⟩,⟨(R u39 Z1998 39),Z5567,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2817 120),(R (R Z6922 u34 34) u98 98),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z365,Z4120,Z365,Z365⟩,⟨Z1332,Z5056,Z1332,Z1332⟩,⟨Z2239,Z6002,Z2239,Z2239⟩,⟨(R u124 Z3082 124),(R Z7232 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4314,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1475 29),(R (R (R Z5199 u15 15) u20 20) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),(R (R Z6489 u88 88) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,Z7614,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z4772 u15 15) u79 79),Z926,Z926⟩,⟨Z1789,(R Z5329 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6774,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z257,Z3974,Z257,Z257⟩,⟨(R Z1143 u88 88),Z4919,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2071,Z5654,Z2071,Z2071⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7001,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4190 u15 15) u20 20) u79 79),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1370,(R Z5075 u20 20),Z1370,Z1370⟩,⟨Z2272,Z6090,Z2272,Z2272⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7254 u34 34) u98 98),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4515 u100 100),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1495 93),(R (R Z5221 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),(R (R Z6541 u34 34) u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3473,(R Z7653 u88 88),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨Z971,(R Z4798 u20 20),Z971,Z971⟩,⟨Z1838,(R Z5371 u20 20),Z1838,Z1838⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6838 u128 128),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z288,Z4008,Z288,Z288⟩,⟨(R Z1196 u88 88),(R Z4939 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2158 u34 34),Z5737,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u124 Z2983 124),(R (R Z7117 u88 88) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z472,(R (R (R Z4216 u15 15) u79 79) u100 100),Z472,Z472⟩,⟨Z1409,Z5121,Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z6198,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,Z7346,Z3209,Z3209⟩⟩,⟨⟨Z606,(R Z4583 u100 100),Z606,Z606⟩,⟨(R u93 Z1527 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R Z6566 u34 34) u98 98) u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3534,(R Z7711 u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1029,Z4836,Z1029,Z1029⟩,⟨(R Z1949 u34 34),Z5459,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u120 Z2764 120),(R Z6862 u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4055 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1287 93),Z4997,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,Z5838,Z2197,Z2197⟩,⟨(R u124 Z3028 124),Z7155,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z506,(R (R Z4248 u15 15) u79 79),Z506,Z506⟩,⟨Z1447,Z5160,Z1447,Z1447⟩,⟨(R u109 Z2324 109),(R Z6402 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3280,(R (R Z7524 u34 34) u98 98),Z3280,Z3280⟩⟩,⟨⟨Z715,Z4675,Z715,Z715⟩,⟨(R u29 Z1566 29),(R (R Z5263 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z6658,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3570,(R (R (R Z7747 u34 34) u98 98) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7776,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4756,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5302 u15 15) u79 79),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2579 49),Z6756,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3878,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1108,Z4887,Z1108,Z1108⟩,⟨Z2030,Z5593,Z2030,Z2030⟩,⟨Z2828,(R Z6971 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z369,(R Z4128 u20 20),Z369,Z369⟩,⟨Z1349,(R (R Z5060 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2243,Z6038,Z2243,Z2243⟩,⟨(R u124 Z3092 124),(R (R Z7238 u34 34) u98 98),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4378,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1483 29),(R (R (R Z5206 u15 15) u20 20) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),(R (R Z6496 u34 34) u98 98),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3392,(R Z7634 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R (R Z4777 u15 15) u79 79),Z932,Z932⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5340 u20 20),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6796 u34 34) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z266,Z3980,Z266,Z266⟩,⟨Z1148,(R (R Z4923 u15 15) u79 79),Z1148,Z1148⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R Z7030 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R (R Z4196 u15 15) u79 79),Z406,Z406⟩,⟨Z1383,(R Z5083 u20 20),Z1383,Z1383⟩,⟨(R u124 Z2280 124),(R (R Z6130 u34 34) u98 98),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3158,Z7258,Z3158,Z3158⟩⟩,⟨⟨Z580,Z4531,Z580,Z580⟩,⟨(R u93 Z1499 93),(R (R (R Z5225 u15 15) u79 79) u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R (R Z6546 u34 34) u98 98),Z2435,Z2435⟩,⟨Z3491,(R Z7669 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z982,(R Z4803 u100 100),Z982,Z982⟩,⟨(R Z1844 u34 34),(R Z5398 u20 20),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u49 Z2682 49),(R (R Z6842 u34 34) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,Z4015,Z293,Z293⟩,⟨Z1203,(R Z4945 u20 20),Z1203,Z1203⟩,⟨(R Z2162 u34 34),Z5745,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u124 Z2987 124),(R (R Z7130 u34 34) u98 98),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z488,(R (R Z4226 u15 15) u79 79),Z488,Z488⟩,⟨Z1413,Z5133,Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R (R Z6254 u34 34) u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3233,(R (R Z7355 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨(R Z613 u80 80),Z4599,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5247 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),Z6578,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3542,(R (R Z7734 u34 34) u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z159,Z3813,Z159,Z159⟩,⟨(R Z1036 u88 88),Z4844,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1966,Z5474,Z1966,Z1966⟩,⟨(R u120 Z2773 120),Z6881,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4071,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1304,Z5006,Z1304,Z1304⟩,⟨Z2211,Z5868,Z2211,Z2211⟩,⟨(R u124 Z3032 124),(R (R Z7178 u34 34) u98 98),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z510,(R Z4254 u20 20),Z510,Z510⟩,⟨(R u124 Z1452 124),Z5178,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2329,(R (R Z6412 u34 34) u98 98),Z2329,Z2329⟩,⟨Z3319,(R (R (R Z7530 u34 34) u98 98) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R Z721 u80 80),Z4703,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z5270 u15 15) u79 79) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R Z6719 u88 88),Z2522,Z2522⟩,⟨Z3578,(R (R Z7751 u34 34) u98 98),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R Z7826 u128 128),(R u65 Z23 65)⟩,⟨Z883,Z4761,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5313 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6762,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1117,Z4903,Z1117,Z1117⟩,⟨(R u39 Z2035 39),Z5603,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2869 120),Z6984,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4147,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1355,(R (R Z5064 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2249,Z6058,Z2249,Z2249⟩,⟨(R (R u124 Z3099 124) u128 128),Z7243,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z567,Z4419,Z567,Z567⟩,⟨(R u93 Z1487 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2365 109),(R Z6530 u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3427,(R (R (R Z7643 u34 34) u88 88) u98 98),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z957 u20 20),(R (R Z4783 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1824,(R Z5352 u20 20),Z1824,Z1824⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6821 u88 88),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z276,(R Z3986 u20 20),Z276,Z276⟩,⟨Z1160,(R (R (R Z4927 u15 15) u79 79) u100 100),Z1160,Z1160⟩,⟨(R u109 Z2116 109),(R Z5716 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z7100,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4204 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5091,Z1395,Z1395⟩,⟨(R Z2290 u100 100),Z6138,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3181,(R Z7291 u128 128),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z584 16),Z4548,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1503 29),(R (R Z5230 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u16 Z2454 16),(R (R Z6552 u34 34) u98 98),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3503,(R (R Z7689 u34 34) u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,Z4815,Z986,Z986⟩,⟨(R Z1920 u103 103),Z5432,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),(R (R (R Z6847 u34 34) u98 98) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z297,Z4028,Z297,Z297⟩,⟨(R (R Z1223 u20 20) u56 56),Z4968,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z2183 u98 98),(R Z5772 u100 100),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2991,(R (R (R Z7136 u34 34) u98 98) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z496,(R (R Z4231 u15 15) u79 79),Z496,Z496⟩,⟨Z1425,Z5142,Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6262,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3258 u128 128),(R (R (R Z7361 u34 34) u98 98) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z617 u80 80),Z4651,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5252 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R Z6598 u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,(R (R Z7739 u34 34) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3850,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1041 u88 88),Z4854,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1974,Z5494,Z1974,Z1974⟩,⟨Z2777,Z6896,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z355 16),(R Z4082 u100 100),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1315,(R Z5014 u100 100),Z1315,Z1315⟩,⟨Z2220,Z5968,Z2220,Z2220⟩,⟨Z3037,Z7182,Z3037,Z3037⟩⟩,⟨⟨(R Z533 u15 15),(R Z4272 u20 20),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1456,Z5186,Z1456,Z1456⟩,⟨(R u45 Z2333 45),Z6434,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3335,(R (R Z7588 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R u16 Z790 16),(R Z4735 u20 20),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1604 u79 79),(R (R (R Z5276 u15 15) u79 79) u100 100),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2529 49),Z6724,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3583,(R (R Z7757 u34 34) u98 98),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,(R (R (R Z4768 u15 15) u20 20) u79 79),Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5318 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6769 u34 34) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z4911 u100 100),Z1131,Z1131⟩,⟨Z2043,Z5632,Z2043,Z2043⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z6995 u34 34) u98 98),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z386,Z4162,Z386,Z386⟩,⟨Z1360,(R (R Z5071 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2257,Z6070,Z2257,Z2257⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7250 u34 34) u98 98),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u16 Z571 16),Z4464,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1491 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),(R (R Z6536 u34 34) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3455,(R (R (R Z7647 u34 34) u88 88) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,(R Z4788 u20 20),Z967,Z967⟩,⟨Z1828,(R Z5364 u20 20),Z1828,Z1828⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6831,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z284,Z3998,Z284,Z284⟩,⟨Z1172,(R (R Z4932 u15 15) u79 79),Z1172,Z1172⟩,⟨Z2133,Z5723,Z2133,Z2133⟩,⟨(R u124 Z2975 124),(R Z7109 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z459,(R (R Z4211 u15 15) u79 79),Z459,Z459⟩,⟨Z1405,Z5101,Z1405,Z1405⟩,⟨(R u45 Z2301 45),Z6170,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3205 u128 128),(R Z7334 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z595,(R Z4563 u100 100),Z595,Z595⟩,⟨(R u29 Z1507 29),(R (R Z5236 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2472,(R (R Z6560 u34 34) u98 98),Z2472,Z2472⟩,⟨Z3528,(R (R Z7694 u34 34) u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1019,Z4826,Z1019,Z1019⟩,⟨(R Z1945 u34 34),Z5443,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2754,Z6851,Z2754,Z2754⟩⟩,⟨⟨(R u39 Z310 39),Z4047,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1254,Z4986,Z1254,Z1254⟩,⟨(R Z2187 u98 98),Z5800,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3020 u60 60),Z7143,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z501,(R (R Z4236 u15 15) u79 79),Z501,Z501⟩,⟨Z1442,(R Z5148 u100 100),Z1442,Z1442⟩,⟨(R u109 Z2320 109),(R (R Z6362 u34 34) u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R Z7376 u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4667,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R (R (R Z5258 u15 15) u79 79) u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z6625 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,(R (R Z7743 u34 34) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z175,Z3861,Z175,Z175⟩,⟨(R u93 Z1076 93),(R Z4861 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1984 39),Z5527,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2787,(R (R Z6907 u34 34) u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z361 16),Z4099,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1327,Z5045,Z1327,Z1327⟩,⟨Z2235,(R (R Z5992 u34 34) u98 98),Z2235,Z2235⟩,⟨Z3044,(R (R (R Z7228 u34 34) u88 88) u98 98),Z3044,Z3044⟩⟩,⟨⟨Z546,(R Z4296 u20 20),Z546,Z546⟩,⟨Z1460,(R (R (R Z5195 u15 15) u20 20) u79 79),Z1460,Z1460⟩,⟨(R u45 Z2337 45),(R Z6458 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3352,(R (R Z7595 u34 34) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z794 16),(R Z4741 u100 100),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1616 16),(R (R Z5283 u15 15) u79 79),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2553 113),Z6739,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3594,(R (R (R Z7762 u34 34) u98 98) u128 128),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3615,Z7770,(R u1 Z11 1)⟩,⟨(R u16 Z803 16),(R (R Z4751 u15 15) u79 79),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1628,(R (R Z5297 u15 15) u79 79),Z1628,Z1628⟩,⟨(R u49 Z2576 49),Z6753,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z188,Z3875,Z188,Z188⟩,⟨Z1095,Z4871,Z1095,Z1095⟩,⟨(R u39 Z1999 39),Z5579,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2818 120),(R (R Z6949 u34 34) u98 98),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z366,(R (R Z4122 u15 15) u79 79),Z366,Z366⟩,⟨Z1341,(R (R (R Z5057 u15 15) u20 20) u79 79),Z1341,Z1341⟩,⟨Z2240,Z6014,Z2240,Z2240⟩,⟨(R u124 Z3086 124),(R Z7234 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4316,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1477 29),(R (R (R Z5201 u15 15) u20 20) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),(R (R Z6492 u88 88) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3378,(R Z7617 u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,(R (R Z4773 u15 15) u79 79),Z927,Z927⟩,⟨Z1811,(R (R Z5330 u20 20) u100 100),Z1811,Z1811⟩,⟨(R u113 Z2614 113),Z6775,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z3976,Z261,Z261⟩,⟨(R Z1144 u88 88),Z4920,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2072 120),Z5658,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u49 Z2895 49),Z7004,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4192 u15 15) u20 20) u79 79),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1380,(R Z5077 u20 20),Z1380,Z1380⟩,⟨(R u124 Z2274 124),Z6094,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7255 u34 34) u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z577 16),Z4519,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1496 93),(R (R Z5222 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2411 109),(R (R Z6542 u34 34) u98 98),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3475,(R Z7655 u88 88),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,Z4799,Z979,Z979⟩,⟨(R Z1839 u34 34),(R Z5372 u20 20),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u120 Z2667 120),(R (R Z6839 u34 34) u98 98),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z289,(R Z4010 u100 100),Z289,Z289⟩,⟨(R Z1197 u88 88),(R Z4940 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2159,Z5738,Z2159,Z2159⟩,⟨(R u124 Z2984 124),Z7119,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z475,(R (R Z4218 u15 15) u79 79),Z475,Z475⟩,⟨Z1410,Z5122,Z1410,Z1410⟩,⟨(R u45 Z2307 45),Z6210,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3211,Z7349,Z3211,Z3211⟩⟩,⟨⟨Z607,(R Z4587 u100 100),Z607,Z607⟩,⟨(R u93 Z1528 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R Z6568 u34 34) u98 98) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3536,Z7715,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3797,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1030,Z4837,Z1030,Z1030⟩,⟨(R Z1950 u34 34),Z5463,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2769,Z6863,Z2769,Z2769⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4056 u15 15) u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1292 93),(R Z5002 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨(R u124 Z3029 124),(R Z7169 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z507,(R (R Z4250 u15 15) u79 79),Z507,Z507⟩,⟨(R u124 Z1448 124),Z5163,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2325 109),Z6408,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3286 u56 56) u60 60),(R (R Z7525 u34 34) u98 98),(R (R Z3286 u56 56) u60 60),(R (R Z3286 u56 56) u60 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4676,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5266 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z6666,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,(R (R Z7748 u34 34) u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7781 u128 128),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4757,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5305 u15 15) u79 79),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2586 49),Z6757,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3879,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1111,Z4888,Z1111,Z1111⟩,⟨(R u39 Z2031 39),Z5599,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2831,(R (R (R Z6972 u34 34) u88 88) u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z370 16),Z4136,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1350,(R (R Z5061 u15 15) u79 79),Z1350,Z1350⟩,⟨Z2244,Z6046,Z2244,Z2244⟩,⟨(R u124 Z3093 124),Z7239,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4380,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),(R (R (R Z5207 u15 15) u20 20) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z6500,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3397,(R Z7635 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,(R (R Z4778 u15 15) u79 79),Z933,Z933⟩,⟨(R Z1815 u100 100),(R Z5341 u20 20),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2626,Z6809,Z2626,Z2626⟩⟩,⟨⟨Z267,(R (R Z3982 u15 15) u79 79),Z267,Z267⟩,⟨Z1154,(R (R Z4924 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u45 Z2084 45),Z5701,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z7037,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4198 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R Z5087 u20 20),Z1388,Z1388⟩,⟨Z2281,(R (R Z6132 u34 34) u98 98),Z2281,Z2281⟩,⟨Z3169,Z7261,Z3169,Z3169⟩⟩,⟨⟨Z581,Z4532,Z581,Z581⟩,⟨Z1500,(R (R Z5226 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u16 Z2444 16),(R (R Z6548 u34 34) u98 98),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3495,(R (R Z7672 u88 88) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z983,Z4804,Z983,Z983⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5403 u20 20),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),(R (R Z6843 u34 34) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z294,Z4016,Z294,Z294⟩,⟨Z1204,(R Z4947 u20 20),Z1204,Z1204⟩,⟨Z2166,Z5746,Z2166,Z2166⟩,⟨(R u124 Z2988 124),(R (R Z7131 u34 34) u98 98),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z489,(R (R Z4227 u15 15) u79 79),Z489,Z489⟩,⟨Z1414,(R Z5138 u100 100),Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R (R Z6256 u34 34) u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3234,(R (R Z7356 u34 34) u98 98),Z3234,Z3234⟩⟩,⟨⟨(R Z614 u80 80),Z4603,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),(R (R (R Z5248 u15 15) u79 79) u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2502 49),Z6586,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3543,(R (R Z7735 u34 34) u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3818,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1037 u88 88),(R Z4849 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1971 u98 98),Z5476,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u120 Z2774 120),(R Z6889 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4075,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1307,Z5007,Z1307,Z1307⟩,⟨Z2212,Z5954,Z2212,Z2212⟩,⟨(R u124 Z3033 124),Z7179,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z511,(R Z4258 u20 20),Z511,Z511⟩,⟨Z1453,Z5181,Z1453,Z1453⟩,⟨(R u45 Z2330 45),Z6414,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,(R Z7551 u128 128),Z3320,Z3320⟩⟩,⟨⟨Z722,Z4707,Z722,Z722⟩,⟨(R u93 Z1590 93),(R (R (R Z5271 u15 15) u79 79) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6720,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3579,(R (R (R Z7753 u34 34) u98 98) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R Z7829 u128 128),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4763,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5314 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6763 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1119,(R (R Z4904 u15 15) u79 79),Z1119,Z1119⟩,⟨(R u39 Z2037 39),Z5607,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2872 120),(R (R Z6992 u34 34) u98 98),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z376,(R Z4150 u100 100),Z376,Z376⟩,⟨Z1356,(R (R Z5066 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2251,(R (R Z6062 u34 34) u98 98),Z2251,Z2251⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7247 u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z568,Z4426,Z568,Z568⟩,⟨(R u93 Z1488 93),(R (R Z5211 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R (R Z6533 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3451,(R (R (R Z7644 u34 34) u88 88) u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z958 u20 20),(R Z4784 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1825,(R Z5354 u20 20),Z1825,Z1825⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6822 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z277,Z3991,Z277,Z277⟩,⟨Z1164,(R (R Z4928 u15 15) u79 79),Z1164,Z1164⟩,⟨(R u109 Z2121 109),Z5718,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R Z7106 u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4206 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R Z5092 u100 100),Z1400,Z1400⟩,⟨(R u45 Z2297 45),Z6146,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3182,(R Z7292 u128 128),Z3182,Z3182⟩⟩,⟨⟨Z585,Z4551,Z585,Z585⟩,⟨(R u29 Z1504 29),(R (R Z5233 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2455 16),(R (R Z6554 u34 34) u98 98),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3505,(R (R Z7690 u34 34) u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R Z4816 u100 100),Z988,Z988⟩,⟨Z1924,Z5434,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6848,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z298,Z4031,Z298,Z298⟩,⟨(R (R Z1224 u20 20) u56 56),Z4974,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2184 u98 98),(R Z5774 u100 100),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2997,Z7137,Z2997,Z2997⟩⟩,⟨⟨Z497,(R (R Z4232 u15 15) u79 79),Z497,Z497⟩,⟨(R (R Z1438 u20 20) u60 60),Z5143,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z6268,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3259 u128 128),Z7362,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4652,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),Z6602,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3550,(R (R (R Z7740 u34 34) u98 98) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3854,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1042,Z4857,Z1042,Z1042⟩,⟨(R Z1975 u98 98),Z5502,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2778,Z6901,Z2778,Z2778⟩⟩,⟨⟨Z356,Z4087,Z356,Z356⟩,⟨Z1316,Z5022,Z1316,Z1316⟩,⟨Z2223,Z5974,Z2223,Z2223⟩,⟨Z3038,Z7184,Z3038,Z3038⟩⟩,⟨⟨Z536,(R Z4286 u20 20),Z536,Z536⟩,⟨(R u124 Z1457 124),Z5192,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2334 45),(R Z6451 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,(R (R Z7589 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z791 16),Z4736,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1606,(R (R Z5278 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6734,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3585,(R (R (R Z7758 u34 34) u98 98) u128 128),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R (R Z4769 u15 15) u79 79),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5321 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z6770,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3887,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1139,Z4912,Z1139,Z1139⟩,⟨Z2045,Z5633,Z2045,Z2045⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6996 u34 34) u98 98),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z392,Z4163,Z392,Z392⟩,⟨Z1362,(R (R Z5072 u15 15) u79 79),Z1362,Z1362⟩,⟨Z2260,Z6078,Z2260,Z2260⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7251 u34 34) u98 98),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u16 Z572 16),Z4479,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1492 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6537 u34 34) u98 98),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3456,(R (R (R Z7649 u34 34) u88 88) u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z968,(R (R Z4789 u20 20) u100 100),Z968,Z968⟩,⟨Z1835,(R Z5366 u20 20),Z1835,Z1835⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6832,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z285,Z3999,Z285,Z285⟩,⟨Z1192,(R (R Z4935 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2136,Z5724,Z2136,Z2136⟩,⟨(R u124 Z2976 124),(R Z7110 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z465,(R (R Z4212 u15 15) u79 79),Z465,Z465⟩,⟨Z1406,Z5104,Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z6178,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3206 u128 128),(R (R Z7343 u34 34) u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z599,(R Z4564 u100 100),Z599,Z599⟩,⟨(R u29 Z1508 29),(R (R (R Z5237 u15 15) u79 79) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2482 u128 128),(R (R Z6562 u34 34) u98 98),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3530,(R (R Z7695 u34 34) u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1023,(R Z4828 u100 100),Z1023,Z1023⟩,⟨(R Z1946 u34 34),Z5445,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2760 u56 56),Z6856,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z321 u15 15),Z4050,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u29 Z1255 29),Z4989,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2188 u98 98),Z5801,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z3021 u60 60),Z7145,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z502,(R (R Z4245 u15 15) u79 79),Z502,Z502⟩,⟨(R u124 Z1443 124),(R Z5150 u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2321 109),Z6366,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3267,(R Z7382 u128 128),Z3267,Z3267⟩⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R u29 Z1555 29),(R (R Z5259 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z6630,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,(R (R Z7744 u34 34) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z178,Z3866,Z178,Z178⟩,⟨(R u93 Z1077 93),(R Z4863 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1987 39),Z5536,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2807 39),Z6908,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z362 16),Z4100,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1328,Z5046,Z1328,Z1328⟩,⟨Z2236,Z5994,Z2236,Z2236⟩,⟨Z3051,(R Z7229 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z547,(R Z4306 u20 20),Z547,Z547⟩,⟨(R u29 Z1469 29),(R (R (R Z5196 u15 15) u20 20) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),(R Z6462 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3353,(R (R (R Z7596 u34 34) u98 98) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z795 16),Z4744,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u16 Z1623 16),(R (R Z5284 u15 15) u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2555 113),Z6740,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3595,(R (R (R Z7765 u34 34) u98 98) u128 128),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3617,Z7773,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4753,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5298 u15 15) u79 79),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z6754 u34 34) u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3876,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1102,Z4875,Z1102,Z1102⟩,⟨(R u39 Z2001 39),Z5580,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2820 120),(R (R Z6961 u34 34) u98 98),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4123 u15 15) u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1343,(R (R Z5058 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2241,Z6030,Z2241,Z2241⟩,⟨(R u124 Z3087 124),(R Z7236 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4328,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1478 29),(R (R (R Z5202 u15 15) u20 20) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2359 109),(R (R Z6493 u34 34) u98 98),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3382,(R Z7629 u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(R (R (R Z4774 u15 15) u79 79) u100 100),Z930,Z930⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5331 u20 20),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),Z6777,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z262,Z3978,Z262,Z262⟩,⟨(R Z1145 u88 88),(R (R (R Z4921 u15 15) u20 20) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2076 120),Z5661,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2921 113),Z7013,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4194 u15 15) u79 79),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1381,(R (R Z5078 u20 20) u100 100),Z1381,Z1381⟩,⟨Z2275,Z6118,Z2275,Z2275⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7256 u34 34) u98 98) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z578 16),Z4526,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1497 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R (R Z6544 u34 34) u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3488,(R Z7657 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,Z4800,Z980,Z980⟩,⟨(R Z1840 u34 34),(R (R Z5373 u20 20) u100 100),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u124 Z2669 124),(R (R Z6840 u34 34) u98 98),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z290,(R Z4011 u100 100),Z290,Z290⟩,⟨(R Z1198 u88 88),(R Z4941 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2160 u34 34),Z5741,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u124 Z2985 124),(R (R Z7128 u34 34) u98 98),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z478,(R (R Z4219 u15 15) u79 79),Z478,Z478⟩,⟨Z1411,Z5127,Z1411,Z1411⟩,⟨(R u45 Z2308 45),Z6222,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3216,(R (R Z7353 u34 34) u98 98),Z3216,Z3216⟩⟩,⟨⟨Z611,Z4595,Z611,Z611⟩,⟨(R u93 Z1529 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6570,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3538,(R Z7717 u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z4840,Z1031,Z1031⟩,⟨Z1954,(R Z5464 u100 100),Z1954,Z1954⟩,⟨(R u120 Z2771 120),Z6867,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4058 u20 20),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1293 93),Z5003,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,⟨(R u124 Z3030 124),(R Z7176 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z508,(R (R Z4251 u15 15) u79 79),Z508,Z508⟩,⟨(R u124 Z1449 124),Z5172,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2326 109),(R (R Z6409 u34 34) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3289 u56 56) u60 60),(R (R Z7526 u34 34) u98 98),(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4688,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6714,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3574,(R (R Z7749 u34 34) u98 98),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7797,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4758 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5306 u15 15) u79 79),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2587 49),Z6759,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3880,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1114,Z4896,Z1114,Z1114⟩,⟨(R u39 Z2032 39),Z5601,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2839 u103 103),(R Z6974 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z371 16),Z4138,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1353,(R (R Z5062 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2246,Z6050,Z2246,Z2246⟩,⟨(R u124 Z3094 124),Z7240,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z565,Z4388,Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),Z6520,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3399,(R Z7636 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,(R (R Z4779 u15 15) u79 79),Z934,Z934⟩,⟨(R Z1817 u103 103),(R Z5345 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z6818 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z270,(R (R Z3983 u15 15) u79 79),Z270,Z270⟩,⟨Z1155,(R (R Z4925 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u109 Z2110 109),(R Z5710 u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),Z7060,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4202 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5088,Z1391,Z1391⟩,⟨(R u124 Z2284 124),Z6133,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3173,Z7268,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z582 16),Z4546,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1501 29),(R (R Z5228 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2451 16),(R (R Z6549 u34 34) u98 98),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3498,(R (R Z7684 u88 88) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z984,Z4806,Z984,Z984⟩,⟨(R u109 Z1905 109),(R Z5411 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R Z6845 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z295,Z4022,Z295,Z295⟩,⟨Z1209,(R Z4950 u20 20),Z1209,Z1209⟩,⟨Z2175,Z5752,Z2175,Z2175⟩,⟨Z2989,(R (R Z7132 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨Z491,(R (R Z4228 u15 15) u79 79),Z491,Z491⟩,⟨Z1416,Z5139,Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z6258,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3235,(R (R Z7357 u34 34) u98 98),Z3235,Z3235⟩⟩,⟨⟨Z615,Z4615,Z615,Z615⟩,⟨(R u93 Z1533 93),(R (R Z5249 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z6590,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3545,(R (R Z7736 u34 34) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3823,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1038 u88 88),Z4850,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1972 u98 98),Z5479,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u120 Z2775 120),(R (R Z6891 u34 34) u98 98),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z353,Z4079,Z353,Z353⟩,⟨Z1309,Z5010,Z1309,Z1309⟩,⟨Z2217,Z5962,Z2217,Z2217⟩,⟨(R u124 Z3034 124),Z7180,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z512,(R Z4260 u20 20),Z512,Z512⟩,⟨(R u124 Z1454 124),Z5182,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2331 45),Z6416,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,(R Z7571 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z788 16),Z4733,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1592 93),(R (R (R Z5272 u15 15) u79 79) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R (R Z6721 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3581,(R (R Z7754 u34 34) u98 98),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R Z7831 u128 128),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4766,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5316 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z6766,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1120,Z4907,Z1120,Z1120⟩,⟨(R u39 Z2039 39),(R Z5610 u100 100),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2878 120),(R (R Z6993 u34 34) u98 98),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z380,(R Z4151 u100 100),Z380,Z380⟩,⟨Z1357,(R (R Z5067 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2253,(R (R Z6064 u34 34) u98 98),Z2253,Z2253⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7248 u34 34) u98 98),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z569,Z4435,Z569,Z569⟩,⟨(R u93 Z1489 93),(R (R (R Z5212 u15 15) u79 79) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),(R (R Z6534 u34 34) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,(R (R (R Z7645 u34 34) u88 88) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),(R Z4785 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1826,(R Z5358 u20 20),Z1826,Z1826⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6829 u34 34) u98 98),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z281,Z3992,Z281,Z281⟩,⟨Z1167,(R (R Z4930 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z5719,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R Z7107 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4207 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5093,Z1402,Z1402⟩,⟨(R u45 Z2298 45),Z6154,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,(R Z7332 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z593,Z4552,Z593,Z593⟩,⟨(R u29 Z1505 29),(R (R Z5234 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2456,(R (R Z6556 u34 34) u98 98),Z2456,Z2456⟩,⟨Z3506,(R (R Z7691 u34 34) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1017,Z4817,Z1017,Z1017⟩,⟨Z1928,Z5438,Z1928,Z1928⟩,⟨Z2731,Z6849,Z2731,Z2731⟩⟩,⟨⟨Z299,Z4043,Z299,Z299⟩,⟨(R (R Z1226 u20 20) u56 56),Z4980,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2185,(R Z5777 u100 100),Z2185,Z2185⟩,⟨Z2999,Z7138,Z2999,Z2999⟩⟩,⟨⟨Z498,(R (R Z4234 u15 15) u79 79),Z498,Z498⟩,⟨(R (R Z1439 u20 20) u60 60),Z5146,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z6270,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3260 u128 128),Z7363,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4655,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1552,(R (R Z5256 u15 15) u79 79),Z1552,Z1552⟩,⟨(R u113 Z2510 113),Z6606,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3551,(R (R Z7741 u34 34) u98 98),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z172,Z3855,Z172,Z172⟩,⟨(R u29 Z1044 29),Z4858,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1976 u98 98),Z5516,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2780,(R Z6905 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z358 16),Z4095,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1321,Z5037,Z1321,Z1321⟩,⟨Z2224,(R Z5982 u88 88),Z2224,Z2224⟩,⟨Z3042,(R Z7187 u128 128),Z3042,Z3042⟩⟩,⟨⟨Z541,(R Z4288 u20 20),Z541,Z541⟩,⟨(R u124 Z1458 124),(R (R (R Z5193 u15 15) u20 20) u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2335 45),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3339,(R (R Z7590 u34 34) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z792 16),Z4738,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u16 Z1612 16),(R (R Z5279 u15 15) u79 79),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2550 113),(R Z6736 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,(R (R Z7759 u34 34) u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z923,(R (R Z4770 u15 15) u79 79),Z923,Z923⟩,⟨Z1765,(R Z5322 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z6771,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z3889,Z244,Z244⟩,⟨Z1140,Z4915,Z1140,Z1140⟩,⟨Z2048,Z5641,Z2048,Z2048⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z6999 u34 34) u98 98),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4182,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1368,(R Z5073 u20 20),Z1368,Z1368⟩,⟨Z2269,Z6082,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7252 u34 34) u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z573,Z4487,Z573,Z573⟩,⟨(R u93 Z1493 93),(R (R Z5217 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),(R (R Z6538 u34 34) u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3458,(R (R (R Z7650 u34 34) u88 88) u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z4792 u20 20),Z969,Z969⟩,⟨Z1836,(R Z5367 u20 20),Z1836,Z1836⟩,⟨(R u120 Z2661 120),Z6834,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z286,Z4006,Z286,Z286⟩,⟨Z1193,(R (R Z4936 u15 15) u79 79),Z1193,Z1193⟩,⟨Z2139,Z5732,Z2139,Z2139⟩,⟨Z2978,(R Z7111 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z469,(R (R (R Z4214 u15 15) u79 79) u100 100),Z469,Z469⟩,⟨Z1407,Z5116,Z1407,Z1407⟩,⟨(R u45 Z2303 45),(R (R Z6194 u34 34) u98 98),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3207 u128 128),Z7344,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z600,(R Z4567 u100 100),Z600,Z600⟩,⟨(R u29 Z1509 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2483 u80 80),(R (R Z6564 u34 34) u98 98),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3531,(R (R (R Z7696 u34 34) u98 98) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1024,Z4831,Z1024,Z1024⟩,⟨(R Z1947 u34 34),Z5449,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u120 Z2762 120),Z6857,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z329,Z4051,Z329,Z329⟩,⟨(R u93 Z1281 93),Z4990,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨(R Z3023 u60 60),Z7150,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z503,(R (R Z4246 u15 15) u79 79),Z503,Z503⟩,⟨Z1445,(R Z5152 u100 100),Z1445,Z1445⟩,⟨(R u109 Z2322 109),Z6368,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3268,(R (R Z7522 u34 34) u98 98),Z3268,Z3268⟩⟩,⟨⟨(R u16 Z682 16),Z4671,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1557 29),(R (R Z5261 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R Z6650 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3568,(R (R Z7745 u34 34) u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,⟨(R u93 Z1082 93),(R Z4866 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1989 39),Z5537,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2809 u56 56),Z6909,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z363,Z4115,Z363,Z363⟩,⟨Z1329,Z5049,Z1329,Z1329⟩,⟨Z2237,Z5996,Z2237,Z2237⟩,⟨(R u124 Z3080 124),(R Z7230 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z548,(R Z4308 u20 20),Z548,Z548⟩,⟨(R u29 Z1471 29),(R (R (R Z5197 u15 15) u20 20) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),(R Z6470 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3357,Z7597,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z796 16),Z4746,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1624,(R (R Z5292 u15 15) u79 79),Z1624,Z1624⟩,⟨(R u113 Z2557 113),Z6741,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3596,(R (R (R Z7767 u34 34) u98 98) u128 128),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31078 ok31078)
