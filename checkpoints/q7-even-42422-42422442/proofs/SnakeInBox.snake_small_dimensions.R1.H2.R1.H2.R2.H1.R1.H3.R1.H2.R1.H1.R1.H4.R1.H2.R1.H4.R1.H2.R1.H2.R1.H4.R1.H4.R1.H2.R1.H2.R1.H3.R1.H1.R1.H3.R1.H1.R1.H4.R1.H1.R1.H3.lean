import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s39511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 101166210285606) (lf 57349)) (node (lf 11745452171) (lf 98961281540148) (lf 11745452171) (lf 11745452171)) (node (lf 125908377247941) (lf 7379562416274619760686) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1130538759554515012) (lf 1990891) (lf 1990891))) (node (node (lf 1122313) (lf 3375425) (lf 1122313) (lf 1122313)) (node (lf 132504104607919) (lf 1144026463994478659) (lf 132504104607919) (lf 132504104607919)) (node (lf 15772246155) (lf 1144026463994495052) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063176) (lf 7305703361494888349704) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117110136283269) (lf 3252619) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704818709) (lf 1130531059349127182) (lf 5704818709) (lf 5704818709)) (node (lf 132507191877809) (lf 8560027918612425900046) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 417827) (lf 16912769148) (lf 417827) (lf 417827)) (node (lf 4094074909) (lf 136352864600136) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 1107975678689460260) (lf 1827019) (lf 1827019)) (node (lf 140204310421687) (lf 6494001593950499291158) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1597579) (lf 3440925) (lf 8560181059691454447664) (lf 1597579)) (node (lf 103915728511117) (lf 1116992774085738550) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044231) (lf 9150449850652492824628) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876165) (lf 1071971070926241872) (lf 1876165) (lf 1876165))) (node (node (lf 42333143932933) (lf 3293511) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339638579237) (lf 1008922877850550356) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432077) (lf 891797947497889800) (lf 14027432077) (lf 14027432077)) (node (lf 16175112365) (lf 8560226073697495678984) (lf 16175112365) (lf 16175112365))) (node (node (lf 100065692762246) (lf 3441023) (lf 100065692762246) (lf 100065692762246)) (node (lf 66524816023607) (lf 112161863598126) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839151175) (lf 828747553519894548) (lf 5839151175) (lf 5839151175)) (node (lf 66528306159701) (lf 8560172033800502018062) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 8412526040113556504708) (lf 918841536836894748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 17046683726) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 1130534359494672422) (lf 6241820701) (lf 6241820701)) (node (lf 66528440295481) (lf 7674737329858134196246) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 8781587028970692018232) (lf 10000343173)) (node (lf 91277957943850287122169894) (lf 1144019866924638272) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259986953) (lf 918834384776822838) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1130538762373087342) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828892453707908) (lf 3408215) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973625493) (lf 1144031961552699459) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412361) (lf 792718755963994124) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 8559964867118130970636) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1261038683465875464) (lf 13087703092) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16711688377) (lf 123157382692916) (lf 16711688377) (lf 16711688377)) (node (lf 1108003719927611542) (lf 747682760361295894) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028021) (lf 6125057704176870785044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11879637157) (lf 900827139401121836) (lf 11879637157) (lf 11879637157)) (node (lf 1144019871287656622) (lf 136355548954736) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510338127) (lf 1130531061630828592) (lf 6510338127) (lf 6510338127)) (node (lf 136905574121656) (lf 8781397866791225835556) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 9002947965552190685254) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 1144024267454660680) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147913) (lf 1080973869248528456) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196226605860044872) (lf 8781316786604770230280) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 12013723795) (lf 3260771) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 94568469331996) (lf 65424767508503) (lf 65424767508503)) (node (lf 131956429430988) (lf 698139315632504846) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080995317913796782) (lf 7305577264003856629774) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 157234323701774) (lf 14228414548) (lf 157234323701774) (lf 157234323701774)) (node (lf 1564851) (lf 109964048269376) (lf 1564851) (lf 1564851)) (node (lf 8120967241) (lf 1107970730551590934) (lf 8120967241) (lf 8120967241)) (node (lf 69827109511223) (lf 101165002326036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12416589961) (lf 918829986596020270) (lf 12416589961) (lf 12416589961)) (node (lf 614467) (lf 9298113862040845713436) (lf 614467) (lf 614467)) (node (lf 15101305041) (lf 1071957876786708536) (lf 15101305041) (lf 15101305041)) (node (lf 14093884496544902398014) (lf 7305793448880598712356) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 108862791794726) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1116991674574110772) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 7896107279136445759534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 936857584546742342) (lf 1990819) (lf 1990819))) (node (node (lf 109960357789828) (lf 3506497) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174817457) (lf 117658683621454) (lf 16174817457) (lf 16174817457)) (node (lf 12249052440094493458500) (lf 1144050653250650190) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1925323) (lf 7305739390291907379208) (lf 1925323) (lf 1925323))) (node (node (lf 954862087049461892) (lf 3187075) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 11543363628) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 1130537656418992142) (lf 117112149942421) (lf 117112149942421)) (node (lf 132506789224625) (lf 6789149494732342476814) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1466531) (lf 17046986878) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 116561923440716) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 1130500274633703462) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 7305703369191469744150) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1089541) (lf 3359007) (lf 114361021104176) (lf 1089541)) (node (lf 12684992653) (lf 900825489529700416) (lf 12684992653) (lf 12684992653)) (node (lf 8486466154191170060422) (lf 7896107282434980642868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 13959913552) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 3440973) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 1117009263874179139) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028331806791) (lf 1098963530357309448) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980418765) (lf 5460875833932270125068) (lf 16980418765) (lf 16980418765))) (node (node (lf 117659959222406) (lf 100066497421366) (lf 117659959222406) (lf 117659959222406)) (node (lf 8120639541) (lf 123156980039726) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 1130512368053829652) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329300533) (lf 8781541969884674048014) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10847144912193109418018) (lf 954870333855924252) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309039) (lf 136353669906516) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 1130538757541249062) (lf 15101305045) (lf 15101305045)) (node (lf 8121131065) (lf 114359276273686) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 134152767569976) (lf 11074117765)) (node (lf 105015240155279) (lf 109962102161480) (lf 105015240155279) (lf 105015240155279)) (node (lf 7047028805) (lf 9371954895824997842998) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 16375832692) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301723143) (lf 3391835) (lf 5301723143) (lf 5301723143)) (node (lf 134702322458773) (lf 1144037461594194016) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843418185) (lf 891797947766325260) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324271) (lf 101164465455116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 139650057355316) (lf 499755) (lf 499755)) (node (lf 8120885333) (lf 828747553654112278) (lf 8120885333) (lf 8120885333)) (node (lf 139104664461525) (lf 8560027921910960783380) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416589991) (lf 1008900885470511148) (lf 12416589991) (lf 12416589991)) (node (lf 1441187619047702584) (lf 139654620758136) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604055) (lf 1107982275759226928) (lf 8523604055) (lf 8523604055)) (node (lf 1007723) (lf 6789194542823244169252) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4765048839) (lf 3522869) (lf 127556637229126) (lf 4765048839)) (node (lf 62125695688749) (lf 954875282128011340) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035209) (lf 9298113886230101524552) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 6789077433839769534472) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 105563585773596) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 747682759824424974) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 9002677718788222386190) (lf 1974385) (lf 1974385))) (node (node (lf 1288081174635397134) (lf 14362632278) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1466539) (lf 117660629778496) (lf 1466539) (lf 1466539)) (node (lf 12691900407449786155080) (lf 16845553686) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 69826975031351) (lf 9002947938064399990804) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 828759099600830600) (lf 1116988376039227438) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663171) (lf 7379508371979579588652) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1130538758749208632) (lf 942183) (lf 942183)) (node (lf 1148555360443678910) (lf 107763145932836) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 7231952435987167510576) (lf 1335429)) (node (lf 11068262641749675245580) (lf 864791194952532022) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 47834058006599) (lf 8855355985369596788782) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 1071965573368102982) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3195205) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 136350381572174) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 130852286586990) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980517099) (lf 101164197019656) (lf 16980517099) (lf 16980517099))) (node (node (lf 450583) (lf 3416479) (lf 450583) (lf 450583)) (node (lf 9076626847213796245654) (lf 131952938975276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 16845488142) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 96766553096206) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348927598900822020) (lf 783715955829489692) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980123837) (lf 138552156323916) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956932425629850) (lf 1130511269750145062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968232630) (lf 7231952421693516349462) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 7674728341350577111096) (lf 4630585349)) (node (lf 26941189316623) (lf 105558351306816) (lf 26941189316623) (lf 26941189316623)) (node (lf 4899528773) (lf 7822338320538517733428) (lf 4899528773) (lf 4899528773)) (node (lf 7047274567) (lf 1099005862830047336) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 3359055) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 1135023667417153620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465414) (lf 698136016963354636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063198040268) (lf 5534689831825006821388) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 188437) (lf 11544059948) (lf 188437) (lf 188437)) (node (lf 12416639157) (lf 139649654702126) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 1130534358286712852) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028083) (lf 9076734911060837531662) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745419399) (lf 1116978477548462108) (lf 11745419399) (lf 11745419399)) (node (lf 8523341871) (lf 131955757547606) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1130504673351368752) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554745) (lf 9076897045045469675542) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 108864805060676) (lf 13221798021)) (node (lf 105015105872015) (lf 954873085252239432) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416009) (lf 7896107289032050409536) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 5239505895649074839560) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597698182) (lf 3318163) (lf 9597698182) (lf 9597698182)) (node (lf 9002839869819446395028) (lf 1135043456478969976) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716465226540220488) (lf 1044920335097200652) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192090799) (lf 9002947933666353479692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1279072875734867980) (lf 13423370312) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 417835) (lf 12214452278) (lf 417835) (lf 417835)) (node (lf 794711) (lf 891797948437413910) (lf 794711) (lf 794711)) (node (lf 9298276040563618513108) (lf 91269397528596) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15637880999) (lf 1144008871808360492) (lf 15637880999) (lf 15637880999)) (node (lf 12953575609) (lf 7822230220953321111580) (lf 12953575609) (lf 12953575609)) (node (lf 1040479) (lf 882806692436803640) (lf 1040479) (lf 1040479)) (node (lf 2056427) (lf 9076590807967389319204) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 9076870055333542608976) (lf 13355786375)) (node (lf 1369155862660497452) (lf 1080976068271767619) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1044945627757707400) (lf 9298122893429356281928) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 8781325793804024987656) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5704687637) (lf 3391851) (lf 5704687637) (lf 5704687637)) (node (lf 93696104703966975552176150) (lf 116558702215196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 828747553117241358) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 8559964868217642598414) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15033958556) (lf 15033172035) (lf 15033958556) (lf 15033958556)) (node (lf 2056363) (lf 138551351017536) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 1130504672546062372) (lf 680011) (lf 680011)) (node (lf 136905775538359) (lf 135249863294996) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1044936280432230536) (lf 1144009973803499566) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926090784102505085681668) (lf 9298059827641410191404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 9076689887159191650340) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 8560172052492199690288) (lf 1335431)) (node (lf 97318390292621) (lf 100060793167926) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821735768159698950) (lf 9372062977818008420398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908965) (lf 1130538759688732742) (lf 1908965) (lf 1908965))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308953267) (lf 139646433083459) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 738675560167014408) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980467885) (lf 107761266884616) (lf 16980467885) (lf 16980467885))) (node (node (lf 3691175943) (lf 3539325) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558581) (lf 98967723868206) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098995421161226388) (lf 747682760227078164) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880243) (lf 8560117990604973473806) (lf 16577880243) (lf 16577880243))) (node (node (lf 12148056197) (lf 864780749122306076) (lf 12148056197) (lf 12148056197)) (node (lf 12684992669) (lf 15033172046) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 1130517866820010022) (lf 8389402717) (lf 8389402717)) (node (lf 2039929) (lf 9076626829067826954262) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 7674737348549831868472) (lf 2483200005)) (node (lf 25841409253391) (lf 1116998271643877440) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 16846225512) (lf 7449927719) (lf 7449927719))) (node (node (lf 918820095354028164) (lf 3178833) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 99517816152213) (lf 1117010366271782998) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 698140415009931276) (lf 1712209) (lf 1712209)) (node (lf 1135035764260307116) (lf 7231790286609372577804) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 3825377289) (lf 11677491246) (lf 3825377289) (lf 3825377289)) (node (lf 16711622839) (lf 112162266251316) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 1130538756333289492) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 6789077440436839301140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15503515783) (lf 1144000075715338268) (lf 15503515783) (lf 15503515783)) (node (lf 17114341567) (lf 131956428636256) (lf 17114341567) (lf 17114341567)) (node (lf 14832738461) (lf 1130512369932877872) (lf 14832738461) (lf 14832738461)) (node (lf 1121531563521933496) (lf 6789149506826970382372) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 127556503011396) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 1117002666804314179) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147973) (lf 9372062987713613070400) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 5534662808028219293704) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 1144050653250650179) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579145) (lf 1130537656284774412) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485231) (lf 135249326424076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12684861581) (lf 13691805772) (lf 12684861581) (lf 12684861581)) (node (lf 1548467) (lf 131953610063926) (lf 1548467) (lf 1548467)) (node (lf 8120967253) (lf 1130531059885998102) (lf 8120967253) (lf 8120967253)) (node (lf 9298262528114529304756) (lf 7305739396888977145876) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15637815461) (lf 900815587817930787) (lf 15637815461) (lf 15637815461)) (node (lf 12953526449) (lf 7822320292945868685340) (lf 12953526449) (lf 12953526449)) (node (lf 139653010940118) (lf 936849887965347896) (lf 139653010940118) (lf 139653010940118)) (node (lf 1711436586065559612) (lf 8560118002699601379364) (lf 1711436586065559612) (lf 1711436586065559612)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 130857453863016) (lf 11208417415)) (node (lf 106114751783085) (lf 1117004870861127756) (lf 106114751783085) (lf 106114751783085)) (node (lf 5302231115) (lf 9372026963314640552008) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 90169080578056) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136283283) (lf 3408241) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 138548935098396) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933445) (lf 891797947900542990) (lf 5704933445) (lf 5704933445)) (node (lf 16175194345) (lf 6125057700878335901710) (lf 16175194345) (lf 16175194345))) (node (node (lf 1335331) (lf 16107724912) (lf 1335331) (lf 1335331)) (node (lf 4362575917) (lf 116561655005256) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 1044925283906158628) (lf 1810635) (lf 1810635)) (node (lf 136905775440087) (lf 7305649325995941199894) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 90068884478223274941366282) (lf 900818886352986164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747322053) (lf 7379517380278345973806) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1130534361507938372) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 127554355527716) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 9076680881059448520742) (lf 90117)) (node (lf 15772016811) (lf 954862087988478004) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 9371810776238875213870) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 13154607172) (lf 1925315) (lf 1925315))) (node (node (lf 1188989884648439812) (lf 3408193) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12953460909) (lf 1144026468625399884) (lf 12953460909) (lf 12953460909)) (node (lf 1053954476615417994) (lf 9298113888429124780108) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 7674638242969750470664) (lf 1925227) (lf 1925227))) (node (node (lf 810733704834072708) (lf 3277175) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 105564659515436) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852433429) (lf 1071941932995690510) (lf 7852433429) (lf 7852433429)) (node (lf 16175145169) (lf 9002749776382260445198) (lf 16175145169) (lf 16175145169))) (node (node (lf 1351843) (lf 16912449603) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 138551887888456) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 11007123492) (lf 2056415) (lf 2056415)) (node (lf 135805995245751) (lf 7231871356900223533078) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335443) (lf 3473693) (lf 9076689893756261417008) (lf 1335443)) (node (lf 11879686285) (lf 1135007172595253302) (lf 11879686285) (lf 11879686285)) (node (lf 1035945575462789314) (lf 7527172400960118521908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876133) (lf 1130534362313244752) (lf 1876133) (lf 1876133))) (node (node (lf 42334217805837) (lf 3342663) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412517) (lf 1080980466318344259) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832738501) (lf 936833943771676680) (lf 14832738501) (lf 14832738501)) (node (lf 16980517069) (lf 114358336749576) (lf 16980517069) (lf 16980517069))) (node (node (lf 117657878806662) (lf 3473791) (lf 117657878806662) (lf 117657878806662)) (node (lf 8120639543) (lf 11677581358) (lf 8120639543) (lf 8120639543)) (node (lf 7986667591) (lf 1130504671472320532) (lf 7986667591) (lf 7986667591)) (node (lf 68727597867093) (lf 107761669537806) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368103) (lf 85767142006812) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 117661971955796) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 1098969578946330662) (lf 8389369933) (lf 8389369933)) (node (lf 8121147449) (lf 8560181045397803286550) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 114361557975096) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 918844280247222307) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436416069) (lf 7896125297933001785398) (lf 5436416069) (lf 5436416069)) (node (lf 16577798375) (lf 15973179502) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1117015863829921888) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843434569) (lf 828747552983023628) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574767) (lf 82472767504396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1286299) (lf 12215148598) (lf 1286299) (lf 1286299)) (node (lf 1116998273120780468) (lf 131953475846196) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108007568553853078) (lf 1130494776001740822) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205973) (lf 6493992585651732906004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416508069) (lf 918828887084392492) (lf 12416508069) (lf 12416508069)) (node (lf 1581121) (lf 138554572243056) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 1071953478740197424) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 9002758795676143108132) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764852231) (lf 3309873) (lf 9076734941847163109446) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 1144024264971190339) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035269) (lf 1117002666804363336) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196226605860028488) (lf 81372987424776) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 14161207443) (lf 3309923) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 131956429430984) (lf 698140415144149006) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788374702) (lf 7674512145478718750734) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 157236471185422) (lf 14227767363) (lf 157236471185422) (lf 157236471185422)) (node (lf 1564843) (lf 112163071557696) (lf 1564843) (lf 1564843)) (node (lf 794697) (lf 1130538756467507222) (lf 794697) (lf 794697)) (node (lf 66528440148023) (lf 9002893894868871446548) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15637881009) (lf 107214061289518) (lf 15637881009) (lf 15637881009)) (node (lf 680003) (lf 9298275991627431346204) (lf 680003) (lf 680003)) (node (lf 123709958095056) (lf 1130534360702631992) (lf 123709958095056) (lf 123709958095056)) (node (lf 14093884496544365527102) (lf 8560172045895129923620) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 8781587019075087368230) (lf 1106053)) (node (lf 24741897609229) (lf 1135006073083625524) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 8855337970971087274030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1130517868967493702) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3522881) (lf 1006739467) (lf 1006739467)) (node (lf 1080969475564880044) (lf 117653516173379) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344237589254090412032012) (lf 9372063014101892137072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925291) (lf 7674674271766769500168) (lf 1925291) (lf 1925291))) (node (node (lf 7822230220957683957892) (lf 3219847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319253) (lf 1107970730014720014) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367650955440) (lf 91268994875406) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 117661435084876) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 828753601303609382) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 8560081966206000955414) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 872488965) (lf 3408159) (lf 127555160834096) (lf 872488965)) (node (lf 6936768500368374268044) (lf 900825483422752832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1035945575395639430) (lf 8265042163909842763828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 16846028880) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093899) (lf 3457357) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 1117009268907638868) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523106831) (lf 10402988040) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980418733) (lf 5534662810227242549260) (lf 16980418733) (lf 16980418733))) (node (node (lf 963870385950048390) (lf 10940022812) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120705081) (lf 131953073193006) (lf 8120705081) (lf 8120705081)) (node (lf 103367511432038389123694614) (lf 936833944576983060) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 9076689875064563744782) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10847144907794593103878) (lf 963856087936163868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 516151) (lf 138552693194836) (lf 516151) (lf 516151)) (node (lf 15101305037) (lf 11141341222) (lf 15101305037) (lf 15101305037)) (node (lf 8121032761) (lf 9076843001849941131286) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 131403519221903) (lf 109956397858883) (lf 131403519221903) (lf 131403519221903)) (node (lf 4899512329) (lf 7527172407557188288576) (lf 4899512329) (lf 4899512329)) (node (lf 16040911047) (lf 16846323828) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301985295) (lf 3473755) (lf 5301985295) (lf 5301985295)) (node (lf 6936804533563976614036) (lf 1117024657037197379) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 1130512367516958732) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438094895) (lf 7674728317161321299980) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1279055281468375052) (lf 13087801408) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 516147) (lf 105565330604086) (lf 516147) (lf 516147)) (node (lf 712789) (lf 1130504671606538262) (lf 712789) (lf 712789)) (node (lf 139104664461493) (lf 9002749779680795328532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11879637129) (lf 1116987276527599660) (lf 11879637129) (lf 11879637129)) (node (lf 1441187619047702576) (lf 139654889193596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 778327) (lf 1130538758212337712) (lf 778327) (lf 778327)) (node (lf 2072827) (lf 7231916400593078714404) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 134153707094086) (lf 9597689991)) (node (lf 62126769446959) (lf 954875276826345539) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044949476249747652) (lf 9371900862525073948744) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 7305586267904576503816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46731190509587) (lf 3260777) (lf 46731190509587) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 109961632350236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309199059) (lf 1130494775464869902) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 81373390077966) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15101075613) (lf 14362001475) (lf 15101075613) (lf 15101075613)) (node (lf 1466523) (lf 123158187999296) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333)) (node (lf 113038991888536552793096246) (lf 114359142055956) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1044936280432230564) (lf 1116988373153112110) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1728707) (lf 9297978762848117375020) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 12349300792) (lf 843843) (lf 843843)) (node (lf 1148555360443547838) (lf 8560181053094384680996) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 7305739412282139934768) (lf 1597573)) (node (lf 11068316686594672508940) (lf 900819991971561526) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 98531217821735768226848834) (lf 963865983540903982) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 3227973) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 136347495546947) (lf 12148170899) (lf 12148170899)) (node (lf 14027432139) (lf 698134917183275016) (lf 14027432139) (lf 14027432139)) (node (lf 16175161549) (lf 7305793433487435923464) (lf 16175161549) (lf 16175161549))) (node (node (lf 712727) (lf 3441021) (lf 712727) (lf 712727)) (node (lf 9076653869361651826838) (lf 136350985551916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 698140415546802196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662547) (lf 7231952417295469838350) (lf 16443662547) (lf 16443662547))) (node (node (lf 12148121765) (lf 810737553593761820) (lf 12148121765) (lf 12148121765)) (node (lf 12685058221) (lf 139651667968076) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 891803996086911014) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 7305739397988488773654) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 8560172056890246201400) (lf 1409392645)) (node (lf 61026184060967) (lf 107215269249088) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 9372080995515052818484) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1108013062084804712) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 3408207) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 1144030864524427348) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100948774286038799349235726) (lf 1130481581190922252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063198040236) (lf 6051198665889813790732) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 3825393673) (lf 11543273516) (lf 3825393673) (lf 3825393673)) (node (lf 136901614297269) (lf 100067638165556) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068487) (lf 1098963531162615828) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320661) (lf 114358739402766) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15503581351) (lf 1116999920441557020) (lf 15503581351) (lf 15503581351)) (node (lf 1040447) (lf 136353804124246) (lf 1040447) (lf 1040447)) (node (lf 16980353237) (lf 882802294390292528) (lf 16980353237) (lf 16980353237)) (node (lf 136905775456441) (lf 134150485868566) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7231862348606289805445) (lf 3457325) (lf 8560226106682844512324) (lf 7231862348606289805445)) (node (lf 131404458746023) (lf 1080973869248479299) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729796874249) (lf 8265042170506912530496) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 5460866824533992112136) (lf 15503777959) (lf 15503777959))) (node (node (lf 11678113930) (lf 3375457) (lf 11678113930) (lf 11678113930)) (node (lf 9002857884217955877012) (lf 1135043453861691459) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078771784) (lf 1071941932861472780) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735783) (lf 114358605185036) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10478164998020038557708) (lf 13690830883) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1007667) (lf 116560447045686) (lf 1007667) (lf 1007667)) (node (lf 8120885321) (lf 1130512368188047382) (lf 8120885321) (lf 8120885321)) (node (lf 9298276040563618513076) (lf 6789194534027151147028) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15637733513) (lf 1144021519279570988) (lf 15637733513) (lf 15637733513)) (node (lf 12953575601) (lf 9150395794262824747036) (lf 12953575601) (lf 12953575601)) (node (lf 15101321431) (lf 1130511270958104632) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 96768029491236) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 130855843250256) (lf 10134610055)) (node (lf 1369155863667154990) (lf 1080976073842098252) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1044949476249747592) (lf 9371909869724328706120) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175145189) (lf 9002686722688942260232) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 117658213859356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309182611) (lf 1130504671069667342) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662138928) (lf 8781325797102559870990) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 15033958556) (lf 15033983072) (lf 15033958556) (lf 15033958556)) (node (lf 2056347) (lf 139650862661696) (lf 2056347) (lf 2056347)) (node (lf 12765696389844770111562) (lf 882795697320525860) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204444672231) (lf 6125057705276382412822) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1044936280432214152) (lf 1144021519413788718) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 97926681079912863791333380) (lf 1080958476085739564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 936856485035114564) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 108862657576996) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 8781532981377116962864) (lf 1597575)) (node (lf 11611234469) (lf 954863187500105782) (lf 11611234469) (lf 11611234469)) (node (lf 127008023060679) (lf 7084369478396991160372) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 13288824902) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 139651063988302) (lf 16308920467) (lf 16308920467)) (node (lf 13758980237) (lf 747682759421771784) (lf 13758980237) (lf 13758980237)) (node (lf 15772262573) (lf 7674737322161552801800) (lf 15772262573) (lf 15772262573))) (node (node (lf 5838921751) (lf 3359103) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 100067235512366) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 1130494775867523092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 8781478919489890746382) (lf 16309182643) (lf 16309182643))) (node (node (lf 15369412773) (lf 900805692213452828) (lf 15369412773) (lf 15369412773)) (node (lf 16980091053) (lf 16107044942) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 1044926383417786406) (lf 6510321693) (lf 6510321693)) (node (lf 66528440393833) (lf 101165136543766) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 9076689898154307928120) (lf 4630683653)) (node (lf 34637770711055) (lf 1135012670153392192) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535120453641) (lf 8265042165009354391606) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1099009161364930670) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828891447050372) (lf 3211601) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 1117010363385823299) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523156041) (lf 1130485979237498892) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039062795190444) (lf 7674512144379207122956) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 172041) (lf 13087653934) (lf 172041) (lf 172041)) (node (lf 12953526453) (lf 12080234548) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951430) (lf 9933119508) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 134706483601589) (lf 7674521155976508391444) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100617059360903) (lf 783720904101576748) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 136354475212896) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 936845489918836784) (lf 16980353181) (lf 16980353181)) (node (lf 136905708437688) (lf 7231871364596804927524) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2617319431) (lf 3522863) (lf 130855037943876) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 1117002671837872200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 110514274869385) (lf 9372081002112122585152) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044900) (lf 5534689829625983565832) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 1144052854756982908) (lf 31339772796951) (lf 31339772796951)) (node (lf 132506252353741) (lf 1107970729880502284) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452463) (lf 6051198666989325418510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14832345229) (lf 1335374) (lf 14832345229) (lf 14832345229)) (node (lf 1548459) (lf 136351656640566) (lf 1548459) (lf 1548459)) (node (lf 794709) (lf 1071941933532561430) (lf 794709) (lf 794709)) (node (lf 9298276040562678857908) (lf 7674674278363839266836) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416491657) (lf 900815593925050414) (lf 12416491657) (lf 12416491657)) (node (lf 869299194305118384) (lf 7822338307344378200092) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 1130517868027969592) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 9002839860469435924516) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 134155988795496) (lf 13355901063)) (node (lf 132503030849709) (lf 1135019264605519939) (lf 132503030849709) (lf 132503030849709)) (node (lf 7181279307) (lf 9372081006510169096264) (lf 7181279307) (lf 7181279307)) (node (lf 16712081641) (lf 91268592222216) (lf 16712081641) (lf 16712081641))) (node (node (lf 99516339626117) (lf 3457393) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505339063) (lf 139648446742556) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135158341) (lf 1130512367651176462) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194321) (lf 6493992582353198022670) (lf 16175194321) (lf 16175194321))) (node (node (lf 303139) (lf 16644333688) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 117661166649416) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 1071946881670430756) (lf 2056413) (lf 2056413)) (node (lf 136905775440055) (lf 8560027923010472411158) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11745468587) (lf 918833290969448500) (lf 11745468587) (lf 11745468587)) (node (lf 125907840344261) (lf 7896026214343152943150) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1098986071620747332) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 6789194543922755797030) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 107763280150566) (lf 90119)) (node (lf 8633859947400709554314) (lf 1008905283517022260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 7527172397661583638574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 13154345028) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 3440961) (lf 13490004103) (lf 13490004103)) (node (lf 16174686381) (lf 116553870327875) (lf 16174686381) (lf 16174686381)) (node (lf 1679437) (lf 9150666036628746534988) (lf 1679437) (lf 1679437)) (node (lf 13355992209000575352874) (lf 8560081958509419560968) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 954848892909928580) (lf 3424633) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418967) (lf 109962706092076) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 1130534357884059662) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145137) (lf 9076536752677232869390) (lf 16175145137) (lf 16175145137))) (node (node (lf 1368227) (lf 16913031292) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 139651399532616) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 16845668388) (lf 1826971) (lf 1826971)) (node (lf 140204310323415) (lf 91269531746326) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597587) (lf 3490077) (lf 108863462883376) (lf 1597587)) (node (lf 12684992677) (lf 1135007169977540662) (lf 12684992677) (lf 12684992677)) (node (lf 963880284776317062) (lf 900818886755680308) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 1130537660848177232) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997285959254020) (lf 3375437) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638464533) (lf 1080980471888609364) (lf 31339638464533) (lf 31339638464533)) (node (lf 13758931085) (lf 1044920334828765192) (lf 13758931085) (lf 13758931085)) (node (lf 16980517037) (lf 127552476479496) (lf 16980517037) (lf 16980517037))) (node (node (lf 117659959222418) (lf 3506559) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362543157) (lf 116559910174766) (lf 4362543157) (lf 4362543157)) (node (lf 5839052823) (lf 882790749048438804) (lf 5839052823) (lf 5839052823)) (node (lf 68727597867061) (lf 7674737325460087685134) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30239724199943) (lf 954852741669879836) (lf 30239724199943) (lf 30239724199943)) (node (lf 532543) (lf 123159530176596) (lf 532543) (lf 532543)) (node (lf 6241755165) (lf 1130537658029604902) (lf 6241755165) (lf 6241755165)) (node (lf 8121131113) (lf 108861718052886) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 127555697705016) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 918844280247222339) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 16846274670) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154239499) (lf 3277145) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025301) (lf 1135030262339436640) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192783) (lf 882790748511567884) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856700463) (lf 6125057699778824273932) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 12214362166) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 136351522422836) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 792718756635082774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 6789140490831622602772) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11208532105) (lf 954857689941966892) (lf 11208532105) (lf 11208532105)) (node (lf 11806208975238779568176) (lf 139654083887216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 1130534360165761072) (lf 794719) (lf 794719)) (node (lf 1040507) (lf 9076545771971115532324) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 114362497499206) (lf 2617434119)) (node (lf 1450033) (lf 112155421147203) (lf 1450033) (lf 1450033)) (node (lf 114912455598217) (lf 1144024264971239496) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 6124994647185017716744) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161436819) (lf 3178857) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 98966515908636) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 1130485979371716622) (lf 1728595) (lf 1728595)) (node (lf 1144046262788341934) (lf 8559955861018387841038) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 157236471513110) (lf 14228676692) (lf 157236471513110) (lf 157236471513110)) (node (lf 1564827) (lf 12885540928) (lf 1564827) (lf 1564827)) (node (lf 991329) (lf 10403102742) (lf 991329) (lf 991329)) (node (lf 69826975260727) (lf 107762072190996) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15637815433) (lf 954858789453594670) (lf 15637815433) (lf 15637815433)) (node (lf 1614019) (lf 7379481350381815316524) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1098979474550980664) (lf 843877) (lf 843877)) (node (lf 115457101795695841518534718) (lf 9002893903664964468772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 114360350015526) (lf 1138821)) (node (lf 26941055082509) (lf 1144013272338382900) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 9150485876150976970798) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1044943975603830854) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3547567) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 117660831105102) (lf 1466419) (lf 1466419)) (node (lf 12249052440094493458444) (lf 90170356359204) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087519248516) (lf 3375485) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 1130538755930636302) (lf 134705007206597) (lf 134705007206597)) (node (lf 1990771) (lf 7231916388498450808846) (lf 1990771) (lf 1990771))) (node (node (lf 10773132750418740527108) (lf 17047249022) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559213) (lf 131955086458956) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 1130504672680280102) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363734) (lf 9076590800270807924758) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 130853695766576) (lf 1409359877)) (node (lf 1433647) (lf 900827140743299136) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 9298059832039456702516) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1071984265065775208) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835723) (lf 3490125) (lf 112711552835723) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 1135023665269669972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028331806735) (lf 9127813128) (lf 61028331806735) (lf 61028331806735)) (node (lf 15369609389) (lf 6789041407241773760524) (lf 15369609389) (lf 15369609389))) (node (node (lf 1543675913) (lf 10469531676) (lf 1543675913) (lf 1543675913)) (node (lf 11511308769138242404404) (lf 136351119769646) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 135804116164807) (lf 1044920335634071572) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582389332) (lf 108861181181966) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10847144912192639614982) (lf 1080949679992627228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341879) (lf 139652204838996) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 16845684774) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 127553416003606) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 8560181070686570725444) (lf 11074183301)) (node (lf 96218744414351) (lf 109964249645128) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729259970569) (lf 900825483825446976) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 16510050422) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961593105863866925062) (lf 3490139) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 1135039055815114819) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 936833944040112140) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 107761535320076) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1279072873654419468) (lf 13423108168) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516139) (lf 109963377180726) (lf 516139) (lf 516139)) (node (lf 6510272585) (lf 882790749182656534) (lf 6510272585) (lf 6510272585)) (node (lf 139104664330421) (lf 9076536755975767752724) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15637815463) (lf 1135001675037114412) (lf 15637815463) (lf 15637815463)) (node (lf 1441187619047669808) (lf 7379508363183486566428) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8523604047) (lf 11812429872) (lf 8523604047) (lf 8523604047)) (node (lf 2089211) (lf 7305703376888051138596) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 135253218738246) (lf 10134560903)) (node (lf 62126769446957) (lf 954875284275494988) (lf 62126769446957) (lf 62126769446957)) (node (lf 936859236700815496) (lf 8855401035659521736776) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712016103) (lf 7674521149379438624776) (lf 16712016103) (lf 16712016103))) (node (node (lf 3557007381) (lf 3309929) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855654) (lf 112160655638556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 792718756098211854) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 6051207674188580175886) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1573020) (lf 14362894422) (lf 1573020) (lf 1573020)) (node (lf 2056371) (lf 131954281152576) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 792723704772952100) (lf 761931) (lf 761931)) (node (lf 140204444672243) (lf 127553281785876) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1044931881714614408) (lf 1135002774548742190) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1613893) (lf 7527172396562072010796) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 16845832248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555359906676926) (lf 8781541981979301953572) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 101166881374256) (lf 1138823)) (node (lf 11068316686594672459788) (lf 918834390481076278) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 98531217785703672605851654) (lf 1116988373153202222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 1130537660177088582) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3260741) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 136352529055822) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082829) (lf 698136016694919176) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175161517) (lf 7674728314962298044424) (lf 16175161517) (lf 16175161517))) (node (node (lf 5838921751) (lf 3473789) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 138550008840236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990909030104334484) (lf 738675560972320788) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662515) (lf 7305739393590442262542) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611185285) (lf 819744752848519196) (lf 11611185285) (lf 11611185285)) (node (lf 12685058205) (lf 14227767374) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 1130512369261789222) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957162926262) (lf 7674674279463350894614) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 8781532985775163473976) (lf 2483134469)) (node (lf 61027123601455) (lf 963875884313002048) (lf 61027123601455) (lf 61027123601455)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1130538761970434152) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552966797) (lf 3457359) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 1144030862041055299) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929465358) (lf 698139315498287116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080992568731861164) (lf 6493920523659648335884) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 188425) (lf 13087637548) (lf 188425) (lf 188425)) (node (lf 12953526455) (lf 105565196386356) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 1130537656821645332) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641320629) (lf 127552879132686) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282290311) (lf 1134992876326379548) (lf 12282290311) (lf 12282290311)) (node (lf 12953575607) (lf 138552827412566) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 1130511270421233712) (lf 14832803997) (lf 14832803997)) (node (lf 136905641238713) (lf 135249997512726) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1105927) (lf 3359023) (lf 9002947964452679057476) (lf 1105927)) (node (lf 131403384938639) (lf 1080973874818842696) (lf 131403384938639) (lf 131403384938639)) (node (lf 7047028745) (lf 8855337980866691924032) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266164902) (lf 5534653800828964536328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11678113926) (lf 3408225) (lf 11678113926) (lf 11678113926)) (node (lf 9002857885867424645268) (lf 1135043458626453624) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078755400) (lf 1130534357749841932) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 127552744914956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312397) (lf 13691543628) (lf 10537312397) (lf 10537312397)) (node (lf 11585104751533025017898) (lf 117659958689846) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 712777) (lf 936833944711200790) (lf 712777) (lf 712777)) (node (lf 9298276040563618382004) (lf 96766955749396) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12416589989) (lf 810743601377476654) (lf 12416589989) (lf 12416589989)) (node (lf 12953559225) (lf 9297969746852769595420) (lf 12953559225) (lf 12953559225)) (node (lf 17114603743) (lf 891813891691561016) (lf 17114603743) (lf 17114603743)) (node (lf 1711436586065756220) (lf 7231952429390097743908) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 134154378182736) (lf 11208351879)) (node (lf 1369155863667154988) (lf 1117004868713644108) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1044949476249731208) (lf 9150593976835685220424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899593) (lf 9076473698983914684424) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 131951865233436) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 882790748645785614) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488242360368) (lf 9076473702282449567758) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1835200) (lf 16107462768) (lf 1835200) (lf 1835200)) (node (lf 9224227824150015983770) (lf 112163608428616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 891802896575283236) (lf 1827037) (lf 1827037)) (node (lf 140204444672215) (lf 6493992586751244533782) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1400875) (lf 819754099167117364) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 9298122878036193493036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1044942876092203076) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 114360215797796) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 107763951239216) (lf 1204363)) (node (lf 11611234445) (lf 954863182198366262) (lf 11611234445) (lf 11611234445)) (node (lf 118210990497927) (lf 9150404814656219037748) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 16845946950) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 3211591) (lf 24740957888523) (lf 24740957888523)) (node (lf 8929043885775664726162) (lf 963886879429279828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432133) (lf 828747552714588168) (lf 14027432133) (lf 14027432133)) (node (lf 16980517093) (lf 8560181037701221892104) (lf 16980517093) (lf 16980517093))) (node (node (lf 118209782145171) (lf 3383707) (lf 118209782145171) (lf 118209782145171)) (node (lf 66524279136309) (lf 105564793733166) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653250196) (lf 792718756500865044) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9224480056519836713138) (lf 101164599672846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125906229502117) (lf 900827138327379996) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091037) (lf 16643981390) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1130531060959739942) (lf 6241820749) (lf 6241820749)) (node (lf 8121147509) (lf 7674728322658879438870) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 108863999754296) (lf 4630814725)) (node (lf 61026049777679) (lf 1135012667535679552) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047028807) (lf 9298059833138968330294) (lf 7047028807) (lf 7047028807)) (node (lf 7986798631) (lf 1130537662861443182) (lf 7986798631) (lf 7986798631))) (node (node (lf 918828892453707914) (lf 3244369) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103916265447589) (lf 1117010368419266646) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412365) (lf 738675560435449868) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999))) (node (node (lf 466965) (lf 12080930868) (lf 466965) (lf 466965)) (node (lf 136902151184565) (lf 116560312827956) (lf 136902151184565) (lf 136902151184565)) (node (lf 999917328870719638) (lf 16845537300) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028069) (lf 9002686729286012026900) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 127005875364007) (lf 810742501865848876) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 138553498501216) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1130517867491098672) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 7305658340891777351716) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 8560226107782356140102) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 1135017065582231619) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035271) (lf 7822338331533634011208) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 6493920521460625080328) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 3539297) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 1144052852273938499) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353737) (lf 1130538755796418572) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 6124985643284297842702) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 8117414155484147122316) (lf 639043) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 138550679928886) (lf 1548443) (lf 1548443)) (node (lf 696393) (lf 1130534358420930582) (lf 696393) (lf 696393)) (node (lf 2023543) (lf 8560117993903508357140) (lf 2023543) (lf 2023543))) (node (node (lf 15637880997) (lf 900815587818102830) (lf 15637880997) (lf 15637880997)) (node (lf 565315) (lf 1080949679992717340) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 1044936279022436408) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2089087) (lf 9076626836764408348708) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 135255500439656) (lf 13356032135)) (node (lf 12953460911) (lf 1135019269370642508) (lf 12953460911) (lf 12953460911)) (node (lf 15772262603) (lf 1080976068271784012) (lf 15772262603) (lf 15772262603)) (node (lf 16175145161) (lf 6789194527430081380360) (lf 16175145161) (lf 16175145161))) (node (node (lf 117108525670533) (lf 3482023) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 95669054717996) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820741) (lf 936833944174329870) (lf 6241820741) (lf 6241820741)) (node (lf 16175194289) (lf 7231862345302922264590) (lf 16175194289) (lf 16175194289))) (node (node (lf 319523) (lf 16643981379) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 123158724870216) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1098968479434702884) (lf 1810587) (lf 1810587)) (node (lf 136905775308983) (lf 9076536757075279380502) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11611234443) (lf 918833285130903604) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 8264961095818015064110) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1130537660042870852) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 96768163708966) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3211529) (lf 8560181054193896308774) (lf 548871)) (node (lf 1417261) (lf 1080962874132160564) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 900815588220796974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 16845930564) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3473729) (lf 13490004101) (lf 13490004101)) (node (lf 132504104607917) (lf 116561319460942) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388872717) (lf 1117024657037197390) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958123) (lf 7231952413996934955016) (lf 1958123) (lf 1958123))) (node (node (lf 954862087519248530) (lf 3449251) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322647) (lf 112161729380396) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704470319301) (lf 1098963530759962638) (lf 134704470319301) (lf 134704470319301)) (node (lf 16174948529) (lf 90169483231246) (lf 16174948529) (lf 16174948529))) (node (node (lf 1400995) (lf 17046683683) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 13690847308) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 792724804284579878) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 6789194535126662774806) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 8560226095687728234544) (lf 7158066364012550996100)) (node (lf 11611185293) (lf 1144014371850010678) (lf 11611185293) (lf 11611185293)) (node (lf 1035937878814244998) (lf 7822320306140008218676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 1130538760359821392) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797121270128132100) (lf 3391821) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 1117009266760155220) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117504253868195217548) (lf 1071941932593037320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174915757) (lf 134149546344456) (lf 16174915757) (lf 16174915757))) (node (node (lf 963870385950048390) (lf 3539327) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023605) (lf 117659421818926) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986667543) (lf 891797948303196180) (lf 7986667543) (lf 7986667543)) (node (lf 66528305913909) (lf 8560181040999756775438) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10846928735012479320070) (lf 954848888547205148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523358271) (lf 131955623329876) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 1107976778201088038) (lf 8389369885) (lf 8389369885)) (node (lf 66528306077753) (lf 9076734915458884042774) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 130854232637496) (lf 10000375941)) (node (lf 131403519221927) (lf 918844288233209928) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120437257) (lf 9150548930943806783542) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1130538762775740532) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301723147) (lf 3359067) (lf 5301723147) (lf 5301723147)) (node (lf 103915996881045) (lf 1135030259721961539) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395977) (lf 1130511268005314572) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 7674674273965792755724) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 12886237248) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 138550545711156) (lf 499763) (lf 499763)) (node (lf 6510272597) (lf 1130500273559961622) (lf 6510272597) (lf 6510272597)) (node (lf 136905641074869) (lf 7305649324896429572116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15637733541) (lf 963864884029186092) (lf 15637733541) (lf 15637733541)) (node (lf 11806208975238779568176) (lf 138555109113976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054863) (lf 1130537658700693552) (lf 6376054863) (lf 6376054863)) (node (lf 1007731) (lf 91270471270436) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 9076843028238220197958) (lf 4764917767)) (node (lf 35737416622125) (lf 112163272900684) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595131529) (lf 7896161336625625464904) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 6493929528659879837704) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 100066027552796) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167571) (lf 738675560569667598) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 8781316789903305113614) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 157236471513102) (lf 14362001443) (lf 157236471513102) (lf 157236471513102)) (node (lf 2056383) (lf 116561118134336) (lf 2056383) (lf 2056383)) (node (lf 991305) (lf 10067337238) (lf 991305) (lf 991305)) (node (lf 69826975162423) (lf 108861583835156) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15637880969) (lf 1008901984982138926) (lf 15637880969) (lf 15637880969)) (node (lf 1630403) (lf 9297942734051098345516) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 1130537659237564472) (lf 876645) (lf 876645)) (node (lf 1148555360443678942) (lf 9076680879959936892964) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 130853024677926) (lf 1204357)) (node (lf 11068316686594672508964) (lf 1144013269854871604) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1630279) (lf 9371846805035894243374) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1130531063107223622) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3178821) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 131954482479182) (lf 3691421747) (lf 3691421747)) (node (lf 12249052438445024641036) (lf 96767426125872) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15772246187) (lf 8781478916191355863048) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 123156845821996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 10403037198) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913395) (lf 8781442890692871716878) (lf 7986913395) (lf 7986913395))) (node (node (lf 10773348923200854310916) (lf 774708756574732316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 136353133035596) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 882796796832153638) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363702) (lf 96767089967126) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 7305793459875714990136) (lf 2483101701)) (node (lf 26941189349415) (lf 918839882200670272) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120453701) (lf 9371846808334429126708) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1130534363923857512) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049477) (lf 3539277) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 1135023662652096579) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197523471) (lf 16845438984) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980222125) (lf 8781289767206029213708) (lf 16980222125) (lf 16980222125))) (node (node (lf 3825393685) (lf 13087506460) (lf 3825393685) (lf 3825393685)) (node (lf 106115288719541) (lf 138550143057966) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 1071941933398343700) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434528969722038816768052) (lf 8781587005880947834894) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282355879) (lf 1116982328255512604) (lf 12282355879) (lf 12282355879)) (node (lf 516143) (lf 123159664394326) (lf 516143) (lf 516143)) (node (lf 15101304989) (lf 828759098861748272) (lf 15101304989) (lf 15101304989)) (node (lf 136905775554793) (lf 130851950936086) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 9002902928456405270596) (lf 13221666949)) (node (lf 131403384971431) (lf 954873077803057219) (lf 131403384971431) (lf 131403384971431)) (node (lf 7047094345) (lf 7822320312737077985344) (lf 7047094345) (lf 7047094345)) (node (lf 16577781959) (lf 16846340214) (lf 16577781959) (lf 16577781959))) (node (node (lf 95667109314694) (lf 3539291) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 1144046255204073539) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632502292552) (lf 1130517865075179532) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203907735787) (lf 108861046964236) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1279072875734867988) (lf 13422362691) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1007679) (lf 112162400469046) (lf 1007679) (lf 1007679)) (node (lf 8120967255) (lf 1130511268676403222) (lf 8120967255) (lf 8120967255)) (node (lf 134705544077493) (lf 90169885884436) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416508041) (lf 1144008874291871788) (lf 12416508041) (lf 12416508041)) (node (lf 1441187618913452080) (lf 7527082315773431414812) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778319) (lf 16845766704) (lf 778319) (lf 778319)) (node (lf 2056435) (lf 9002803831672416895012) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 127557308317776) (lf 11208302727)) (node (lf 1369129474381430828) (lf 963882476215304259) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8560226109437932765320) (lf 9150548940839411433544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 8559964864919107715080) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5704491029) (lf 3342697) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 10469621788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 1130500273023090702) (lf 16309215443) (lf 16309215443)) (node (lf 62129856716849) (lf 7305586271203111387150) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1835164) (lf 15033720928) (lf 1835164) (lf 1835164)) (node (lf 1400987) (lf 136352327729216) (lf 1400987) (lf 1400987)) (node (lf 1007711) (lf 828752501791981604) (lf 1007711) (lf 1007711)) (node (lf 136905775538391) (lf 134150351650836) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1044936279761125512) (lf 1135002771931029550) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734412161093) (lf 900814488709169196) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 9002902910864219226148) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 7305793455477668479024) (lf 1204359)) (node (lf 97318390292645) (lf 918834384642531382) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 9150666020136072118318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1107994370387132486) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 12282388627) (lf 138546787237955) (lf 12282388627) (lf 12282388627)) (node (lf 13758980293) (lf 698139315229851656) (lf 13758980293) (lf 13758980293)) (node (lf 16980467917) (lf 8560172030501967134728) (lf 16980467917) (lf 16980467917))) (node (node (lf 3691175955) (lf 3506557) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 139649520484396) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364884) (lf 1130493676355878932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880275) (lf 7674674275065304383502) (lf 16577880275) (lf 16577880275))) (node (node (lf 15369347237) (lf 819740898585133084) (lf 15369347237) (lf 15369347237)) (node (lf 16980091061) (lf 14362001486) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 936839992360697894) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 8560117995003019984918) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 107764488110136) (lf 4630618117)) (node (lf 61026184060943) (lf 963875879145463872) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416071) (lf 900819986267308086) (lf 5436416071) (lf 5436416071)) (node (lf 7449927751) (lf 15570526312) (lf 7449927751) (lf 7449927751))) (node (node (lf 774704907278172292) (lf 3539279) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025331) (lf 1080981565829988419) (lf 134702591025331) (lf 134702591025331)) (node (lf 100949364644899552838074382) (lf 666609718919331852) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063197843628) (lf 6789068428839538032652) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 466967) (lf 11678277678) (lf 466967) (lf 466967)) (node (lf 136902151184567) (lf 109963242962996) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068439) (lf 1107970730417373204) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576213) (lf 130851414065166) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15503646887) (lf 1144003926019784732) (lf 15503646887) (lf 15503646887)) (node (lf 12953575599) (lf 139652339056726) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 891809493645049904) (lf 16980353229) (lf 16980353229)) (node (lf 136905708437736) (lf 6494001601647080685604) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 114362363281476) (lf 1006706695)) (node (lf 131404458745999) (lf 1117002669690388552) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912455614661) (lf 9371846814931498893376) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841))) (node (node (lf 95667109314694) (lf 3473761) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 1144050655733727352) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 1098963530625744908) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 134149814779916) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12684861589) (lf 13690830915) (lf 12684861589) (lf 12684861589)) (node (lf 1564861) (lf 123157516910646) (lf 1564861) (lf 1564861)) (node (lf 991319) (lf 1044920335768289302) (lf 991319) (lf 991319)) (node (lf 9150688575524852891828) (lf 7231952420594004721684) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11879620745) (lf 819750800632234030) (lf 11879620745) (lf 11879620745)) (node (lf 12953559217) (lf 7527172387765978988572) (lf 12953559217) (lf 12953559217)) (node (lf 17114587351) (lf 1130512370469748792) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675216444) (lf 7305739405685070168100) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 135253889826896) (lf 13355835527)) (node (lf 11879702701) (lf 1117004865827602499) (lf 11879702701) (lf 11879702701)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 82472499068936) (lf 16712016101) (lf 16712016101))) (node (node (lf 117108525670547) (lf 3375473) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669491) (lf 136349911810076) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 1130511268139532302) (lf 1744981) (lf 1744981)) (node (lf 1657386792661942320) (lf 82472901722126) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 15033958556) (lf 16107044931) (lf 15033958556) (lf 15033958556)) (node (lf 4362575925) (lf 13422411848) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 1130512369127571492) (lf 1810643) (lf 1810643)) (node (lf 140204444672183) (lf 7231862349700968775702) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3154485291) (lf 864790095440904244) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 9372062976718496792620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1071964473856475204) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 9076843009546522525732) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 7674737344151785357360) (lf 1335435)) (node (lf 103915728511141) (lf 1008906383028650038) (lf 103915728511141) (lf 103915728511141)) (node (lf 127007083520135) (lf 7379562419573154644020) (lf 127007083520135) (lf 127007083520135)) (node (lf 2007269) (lf 1044949473161969744) (lf 2007269) (lf 2007269))) (node (node (lf 24740957888517) (lf 3227975) (lf 24740957888517) (lf 24740957888517)) (node (lf 1482805) (lf 963886874261880899) (lf 1482805) (lf 1482805)) (node (lf 114912724033677) (lf 882790748243132424) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175112397) (lf 108860778528776) (lf 16175112397) (lf 16175112397))) (node (node (lf 118209782145159) (lf 3408255) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 109962840309806) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 1130500273425743892) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 7305793436785970806798) (lf 2007157) (lf 2007157))) (node (node (lf 125906229436549) (lf 918820090991370268) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 16912449614) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 1071947981182058534) (lf 8389369941) (lf 8389369941)) (node (lf 8121147497) (lf 107762206408726) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 8560226100085774745656) (lf 9463472261)) (node (lf 91276186993368266130636814) (lf 1144019869408149568) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 4899528713) (lf 9371846809433940754486) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 1108016360619688046) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980775231620) (lf 3293521) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447573) (lf 1135024762163740739) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843434573) (lf 747682759690207244) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574827) (lf 6789077436038792790028) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 466953) (lf 12080144436) (lf 466953) (lf 466953)) (node (lf 16711622837) (lf 117659824472116) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951382) (lf 738675561106538518) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028053) (lf 82473304375316) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8486322024707295297670) (lf 819749701120606252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 139653010145376) (lf 17114325167) (lf 17114325167)) (node (lf 6510338135) (lf 1044931880975925296) (lf 6510338135) (lf 6510338135)) (node (lf 136905708339384) (lf 8560036937906308562980) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 8781587036667273412678) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 1135017070347386952) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614601) (lf 963880277192065096) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 7674512142180183867400) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14161191059) (lf 3162467) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 1144052856904466556) (lf 65424767508519) (lf 65424767508519)) (node (lf 131955422757064) (lf 10403020812) (lf 131955422757064) (lf 131955422757064)) (node (lf 9372026984762366017710) (lf 6789068429939049660430) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6375530511) (lf 1597518) (lf 6375530511) (lf 6375530511)) (node (lf 2056381) (lf 139650191573046) (lf 2056381) (lf 2056381)) (node (lf 991317) (lf 1098963531296833558) (lf 991317) (lf 991317)) (node (lf 69827109511255) (lf 8781478922788425629716) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15637717129) (lf 918829992434565166) (lf 15637717129) (lf 15637717129)) (node (lf 581699) (lf 9150539909450900865052) (lf 581699) (lf 581699)) (node (lf 15101321425) (lf 1130531062167699512) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544902529086) (lf 101166076067876) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 135256305746036) (lf 7305658333200028598407)) (node (lf 16174686383) (lf 1144026466477916236) (lf 16174686383) (lf 16174686383)) (node (lf 13758980235) (lf 1117004865827618892) (lf 13758980235) (lf 13758980235)) (node (lf 16712016073) (lf 7231916385199915925512) (lf 16712016073) (lf 16712016073))) (node (node (lf 117110136348821) (lf 3277173) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 98967589650476) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852433477) (lf 1044920335231418382) (lf 7852433477) (lf 7852433477)) (node (lf 132507192074449) (lf 7305649321597894688782) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 352291) (lf 16644595832) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 131954818023496) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 1130537657895387172) (lf 1827027) (lf 1827027)) (node (lf 140204310421719) (lf 90170020102166) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15772000427) (lf 918841538447507508) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 8855256906177794457646) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 1107993270875504708) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 7231952430489609371686) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p39511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x480603b842685ab1dd43bb812485a30b541ac82d0a3ff1f142e183b30fc22f7e84681648253118c30e8680824b04a400b81248eb7036c08147558e561c945ef46bb8eb617cc3aa46b78d7617c435b485391fa214a8fec6310cbd47ee31481a0a3f30c2418081eaa3ef14242c851f5811e02da8f9c7110ea547c638886250ea50bde17d82f706e947be1dd830aa3db036c09148ef90fe23ba8f5c0db021147a607f82cea3cf1a1c35c51e5811e033a3cac7110ead1e463c885fb0f29478e0c281bf8ca206fa8bbc3b722ed47861f285a90b5610328efc92710fb0d54446887ca3bb0bbc490886f920e21ba8edc78f0f1a0c2429e51d9811e02e28ebc147028602e28eac4eb0e39474e04780d0a3a3061c0fe8026a35f01748d751cf85be06b28e6c22d0dc1472e00c860aa39318fc20ac3df0829471e1ef8069082d471641d88ff91ea23fa8e1c29106e947061ae836f045546fe0c2864d0c15401e02d805d200d46f63728804a34f10ec8d351bba3762d1c3918b3ca3771c943938baaa373020c41bc837236f242c40351b591d221864808860a36719740d591ab8dca239245fc8d1117d2176484885ca34f469c8d58082a363467c45c51af87be10548d6c083113646ae48488049bcf07ec12c4d359bce0a9469a51a98c161f3c38b8590a34f0f7c0be8841113606b43b18416a34b0e8c1e3490586f60f223fec7fd1209468e1be87d487e70f741f951a1806a00f475c519f9212226a8cec57d0b1e129a0c7c17b031d1f563e187d4a33701b4044519984b21b828cbc7c307061f52389c7cf0e2546561ee860f088a0fca8c9c1fb06e91c4e3898590a3230a9430880390321463e30784490cbd46363a687da8183036c08240bd817a0034060518b8b620fe425351898f9a175c3c487eaa30f0eac0888164a30b0ebc0658166a3071f343b687eaa2af0e8c8ab51818e921cdc305517f870e1f628bec5dd0796236446d8888a2f71f341dc85d50fd619241c885ad0d0e04328bcc5d522e945de0fd827904bd23e62d188f8a2eb1f341dc87ec821b1f2c3ed87110c3e182a083c107001e04328b9c04f080d1fde00e801701a11fd600487f70fe945c63468482885701ec215516f8f9a1db43f5857f0e3945b62ee87e322d7422c469481b920e206a215c3e70a72193c2155169877e1fba8b3c61d08094596376862d0cc1458e308818e8a1b0ef43f445078a0e14342c85161871e05ba8afc123003a0342897c1750b5e05b2003c007000244ba8aec29906e9456e1f3845d0c8a10a28acc291061945568aa80cea2af0df41e55155803a048a8a9c90911c9454606d81268fdf1f343f7487391ea21ca8a7c3e503060144013514d89d216428a5c4592269452631084a30819451e6828d030b21451689d88e6a287115c89551418c520144204489791a2225a89fc121227b0074067513b921620da89cc29f068544de22e91358c8a44aa899c0dd06e944c606d883f809a0b2408447fb8ff620fa04cc147013144be307865f21ce0fd2462c8f5118944b604a80d0884b0f9c212512b87ce109a894c64b224f194c12d511987ce4462888c195004d20a68888828a24b1af412f5123896644863ff882ea23f034484cc01d024122d684c88b4a23b1a1c36e511b8f9a06fc32686510fdd44663298426a22f06140df511581c20482889c0db024122c64589111923a234a887c0fd01ee009a886c14902dd442e2d88514a213193c883c3e70855441687985dca2070f9c329842aa203061432981bea1ff16ac26b84a6a1fb13a428d48139202204a87dc91d116143e6388875090d316ac2534803900621a287bc90b112143d640f88d48fff1ffc45a485192222142879c90f11a9230e3fe88c2a1e309f41ed50ef912e234441e50ed8cfe11d2875c867120e2082874c3410cfe1efa3f4c7cd0fd1439e448890b11cd43960a380d0a1c709ac58f50e18e4a0e0c3eb50df8d0e1aca47bc8f70ded437643389071225436e0fd825aa1b3190c34050d78bde1e3a86ac5fb0c021b72869c5ef0be21b72868c801122d246e324878e91ef246c48e88f6a19f42b448a86f711f71ffc47d50ad870a42b2866d08b121943061c090c0a1970c541b48262a193061c0c48374a18f1f142e683a70d82431c1e450898f8a4222863d0850fc542263609088a18b42945bf509d8f864272861c07301a143063e185a70e4a1f5a85fd0a1079142f6441881f9222207a85dd0a1078d42e60c9839304552fc61be837917e142de158888310cb244443250b587d20fac2c850b392a2253401350b1856a42a2857c3e70c9601ec21350ad8b4e1f62855c291215307ec1c98374a14f169c0a750a584da2c12851c7c3064e1c941e387d52143243c441509f81962dda84ec5a70fad426e312840a91bf20d4372c90910811b8e842834481ab1b8c2fc86e481a7034c00a80d49117200c445485b9006216a3f9c7f311be17b284cc8fd1245215e47e885690ab247442a509789d2145a47cc6f70fb223e4487c911121d425603580d0a1272204848c91d1051423e0b3908d924a20c646d8830a117247448d5089874e17343f190878796421648d891d110120064008824879f2c4c0518b8e879b13142e085dc868b0f3c1a283cca107166c1bd814e990b17141d2816498ff31fc64284bd190d420618f83a1079931fe26284cb18fd) (ReplayFast.packedGroup 6 0x467c9658feb23923efa965d2a71f7a4b2c969c63108294a9e03092a6a5a318cc0d552b59f9a1bc47df917b246122fe45f88eca557183c32e525da362134a918d1c9242f489491b5213890e4652908c7c10e221efa906c63f046245fe8bf91c8a417188420451db8f461eac7fb51b3a59e18fc118917ea34f43543c6518d819a482c0d5517f9146212c0d54fe1888610dc7f04fcd9f9a1bc47f5517b85ae04928b1c44f086e3faa214c653085145563228428a27f18f48d3511f8c92485a88dc65123b523e63e188f8a19f1f0c86750e18c6646ca856c6332569247631b9230922301cc89f490b80e64552484c073223d241e0c2911a893f0f9424f489b80f2226a481c43d2555240602b92a691fb016c91a48f587ca484a478c06924b9238e1ef920c91c305ec8b148db8f8645fa46cc7cb231923468bd9178831b05ec0c6419182f606421f8c3dd07e10fde1ee83f6834f05f40d3441787be105a0d5c17d035506a60be81a88fbf1f143ef47e58f8a1f923f0c7c50fc1233e3e190ac919b1f0c87047d78f861f5a20cc3df08311f663e187d88fc71f143f1488d88924842419c88d1065209e446882690ef236c43b48ad91b6236243fc8db1159203643f880c91432344450481991a2206240ac8d1102922ae47e88aa90cf241c433468592221a12426c91110991fe648887f8914f24444534879923a21e2435c91d10d5232e47a8902917b240445e4811921620423f8c9090fe11a1647886848bdb238c2f648c991c217b22b9c8cf0ae5231e465857290f3231c2b94877919a15ca426c8c90ae50d5643c83548ff321dc1aa41f9909a07e2004c7f900111fc63f88008a59f18fc03484ab08294b363258422a503018c940523780d248da928c43f24a148061f39200a3f7060c8fd51d58f9e47528e4c0692391468601c91a0a2e30fa48b851858b9e46128b9c3e522e545261f29148a2cf0f948b340e7828a039a38ec7cf0e3908160c382048fcf1f343f347eb8f9a1faa3f6c7cd0fd9120e1f4848282bb050c0ae41a183060682203c3e5080d10361f2840c8fb71f2c3ed442987ce10a214ec189053913d61f584f4a13b0e2484e440987ca1022202c3e508094a5e3279296a3130ef48c4510180fa44028a0c3e522814b2e03180691df1127e24f8408a43f0da41b1830c882718c41ef921f08254b26274853aa58f1ba436e52b788924ada962c7110f2d4ace3278301240506b6319817d256606b2961c071225508a61148374a42300ec90852c1803a02da95fc07124b3192c89552418d0e1ac28a9c30702412106318884122a647f2855c62124b121ee1dd90aa904b20941aa88db10f5226e06d92be909721fc425484182fa0f7c420889b035a490420b52bf8612049a95ec04123354aee0358088a36705f411986ed23654ae62eb9168a56f00ec8c790e724214ad63d091cf256746ac32f515f80da457a958d21d0cb949363d8924ca4230f743079210a5530f7c95451f78a1e47da1fac3dd07e94abe0be81aca4d705f4319926aa46305f4940823d246106fe03c8185061206fa956c15502054aae30687a523f94aa62928416a43705f490d52a78c6648d2952c077220d4a8e307862d0dda1972950c90910824812926c7110c4a493294fc6890b214a7610e8374a53701f488148ef901a23bc32e525791de2032299c53324ad202e405827111a2218a94cc645084f0f9c213529787ce01ec29c8428a52b16c428b4427885a109a8b6c5c322d94a4e0a49291878605b2479c90111e5217642e8270a51f035c1168270a51b10b4044528b808a022243ac91d10ea0d52924c645249148d60be9234a513020c31f83df101a202c43f88d11146212420b8115246d4a1e05a8104a50b1c443c652838c321a1c37c86b4a50318dc2578414a4ff1804370527d872e0b2a93dc041011149e61f3864508c2109a28ec77d0621146628c85770a3949960349264a4ef0e34115440b87ca102a93ac0cd102e227a939c5f10dc149c62c385810a75217642e8840a4df0d6c12c526d807e0222935c2dd035949661f2804b24b149a619d816ca4cf0c040925265844248948e7c17d239d498e1628106a4c305540b6525f8bfa17fc013525d87be0ba49069237244b4894450525b87ce1864025845924b3129420452498c3a492292bc52d0b2149560aa80470171494e3b6860aa4a30174110524f8df24912926c511058a1d5a8e7c63d239d492e34386b4a4931164340524787ba00c41fa52458d0e1b82921c6f90c821b82920c51f05ae049a91fc6f9223948f637c86e0a477207c41551b784060dd2448d1b7112148e60189218a46f05f431f81aca46b08c40d55233845a035a918c8a1244a06aa917c155245b011c060422187be18ec29184168433088410c8374a45705540bb5229a1ee2272913c7910f2619248bc522591a22122911c6490f2e488630086e6a43f197c90ed19f11c9486e11981aaa4330f7430984ff07e9485e3c786d90c15150e5ce8bc10d822f222a0c5410afe150a88cc07d22314856274853ea4271c44312860aa42314041fa509b87ca426a8ecc04702aa4762907c2e92409483631d8529082d0c4e468880a86230c441b08312a32305ec8c8520582fa4812905c845102f240440b5209801e002c09052078016048a902c63300ca06b2901c7110f621e4a211c3e70845)) (q (ReplayFast.packedGroup 6 0xa3c1bf8239047621d44278212a4ff17ec93f5323805a112c7f6530d8c524c32990c6ff02514c7e424842d0626020a98ec37526371c5414e53198a6a441a98bc61123554c563148051081945c60499170a62718c4220802f11df1844477531181be13d27f7c6110c5a1bb47f791aaa61f00ac02b8082a61b014420548ef91de020a985c4910b214c2624283f2893f115c24f53078582040a8d9c62d0dd612a48d953058c3a118c24f52db809e4b6a24fc04b093d139e1fa83f30b3a139c981c48d118f22ac463521b8c72486a8fac15523e94bfe03e914aa5cf18e447e52b1854e4ac296fc07b22694ad624292b38c2e0fca915c645245548c631c802b24614ac630a8190a553185c95a52a18c6e00ac25491aea4f30a441875275885a3f72935c073019d48c611e8083237a06aa915c45d2401483622c8408a40704445a851e58de210e432e480f8fe2203c05351b5885e22e28d9d2b1082946ae01a820d031d469e03282dd255d458e01e8433032245148fe510385220eec1874ff984e246d43304ff78aea14fa7f8d2352356463a7f7d13b11ce19727f6c50107e93fae036846701113f9e01e86111fce0fd444790f70dca239c0d582690cb93f9e2248fdc9fcb05540b74fe3808602227eec617031e43bc1fa4fdba3be1f7a7ecc07124f13f5e03891349fa700740844fcf88be02227e6c24b23c93f2e43682ee9f7f18fc0348233095245fa7a3c03b1e8d3df631f80690dca48cc0d54f7b97662eec2a38ba89e9b095432691169e0f14947be489f9fc6484a033c0672551134e398860a843b3c1c44f81d3113e073c2694091843a1a2c0484f49876a0f6a77ec84d11a9226e0319281046e49d2269cefd1fb2134c7fa84ab113e04dc7bd8b970a4604f47fb889b1e913bf67fa84d30956018c7df842d0c6210548cf88e51f963d3477e86609f7b0a441654f73863e09ca269c89f039e227c0378ff509a63f3c037864d220e3fca782c5511765134e7e58fbf085a3fd47de8feb1f9a3dcc33088e9117a3c142694fd18406182a7e7d1031fd93f2e0e5889e9f8f0bf40924fc58a2210327e1c23716453f062fc86b09f7b227c0379102812302441024fbb871e0e2c3ad4f79a5be3de27dcc649234d3ede3a385129eef144c0844f7582da44bc0ae4f739fd61eac7eb4f4d8f563f7a7a3c50107e13d162d585e29e87176c0b74f418bb605d2782c551172d3c0e03691ec9e03192c8834ef980ca49aa776c2c50a253b6e43c881c913f3efc216889f08c207947e38f071fea3f4c45c8ff2913f227c7fc4ec58b52145245cc0612365227e7838ff51f7e3d140f588b91d8a10b402f8edb1dda3edc7de86f1095618c420a889f117a15942694eed9f7e10b47fa879f0f4a11ac7808fd3254e212445092cf1fde49340988f469db710b422d8fc70c661e7c3d28efd1db64a9c37288e51f713b6e3198fcb1fa23f3c955864f2406239416b92a09d8b10b47838edb1f8d22e67838ff51f7e3d140f58ec51dda10b49068ef91f6e3ef4255856511713be62168ff50f3e3be40924f0180c23fc48d98fd09df30b5c8fc8ff1095648c2776c085085a116c7808ef91dda1e7c3d28f0525663c0a780cf730f3e1e947e292b31f853be631980610f3e1e9477c860f1dfa197447388e521ee1b9444692a7255e3d0c7808f749dfb1bc47e94ef99eee3f9c9598fe49d8b07ac2168ec51e0e3b6c7db8fbd0de212ac031863125cd3b6e7ea8fd29d8b0214043842d08b63b147768ef91dfa18cc30792b71db6036c8a882d7066206b408484f7000d3b167a68f731f6e3f047dd86f10cc2239c47490f7117a484c44684d31d8a3d042ed9151066a48aa7a6cfd51e9a3f2a7ead2a70de21b943314f4d8c660184307918f256e06b447282d70dca4a9c7ba91511e853d167a281e1026e3f7a7a2cf071efe3efc2168f451f8e458c0308ff51e9a45ec9574fb9a5563fa27a6c84911424b3c7f94f4583c23efc042842d08b63d347dc806123da3f643198fd51e8a3f7444692b70c9e223c3cc87a50dca3f6c957871105ae1e4a7a6cf4d027a47b47a44f4d9e9a04f49814f4d80c204f47f4860f1e9a4bfa7e0c4ad220e192c7e04f4da15a0b5c09380db08563d32981d1ed1e814c0634388f4a5ff183c3d581aca5fb03e407352fb8c1a1e9c32f5213806e484a97cc3b525ef0f6c1ac830aa5eb184c1fa52f38226044461c520d9ef212ac9064fbf9f7e47247bf92f182262dea977c60f21c1002600480cca5af011496ac61d0811458e319863f1fd53efe7fa8fbf23b6079c8b14fbf9fea47247df92d5026e4b5a976c8491142044c20c4fbf9f7e4bae02292e980e20222973c415243a19827bec5231ef948367b980611ef248347ba4fdd9faa3d147ec8fdd256d4a1632187af2509205e2f283f28013205c00452e5a452105a971c5150b0e129a970c50116f14b7e29285271fe13f8645e88929f7f3f8403891551f7d4b7613690888cc72394330c6630bca198232cc8e50cb13fb625684ab1fd94b6e288909aa3b701c42124fdda3b63f743cf8fd8a5b301c48aa52d7886e3f5a96ac4371ef14b2e23f80989aef35d46bb8590a1970eec86552b5890e0fca8e4c06d2336003c0914fe3a1ce4aaa7dfc44f08863f8a780c2d722a13bfe8488164917322e47808eff1df21bc492e91c891734ad426988b90dca) (q (ReplayFast.packedGroup 6 0x386c2ab913ca7c3016c04153319b9a325c3d59263195243dc47392a30f3e18c43198d5f1c35498e018879f0c1e201c18990f711da0fd4951854924c618c43198e1b07ce522a931c805233e44f470d83e7062623b495188050dca201c87b948b1202016c0d5822d28a944f602e8416992f325c403831321ee23b4a42918e992f325ca47860f195243dc47392a3231e51fc8fe86331bd6357c6648e111c2e364c98782ff227a33e26afc1471abe369c71f8cdb26624c3c6854d5f885604d46b24ca98062183c1f68147111a0fd490c84f71952330c98780d119e132a60418ca900b6050c6d192631a3132a6041805d026a05140a38185038632a46938053291932a60a193e1020e0b146af4c9d828a050c0268104992f523c6498c9d192e18cc64d81c319324c5c41e88972909325e01b860f028a050c32f92b711ce325c87b913b07ea48649a184f719523264162804d0215523e09f8caaa91b0f9c01354858c6618c4317862d290a32aca45d2391c9b392472694898c3e1c447218dab290f1a1c8df548587ce386aa41c3db02d93bb60a281430afa162c0828eed02055206310947aa8ff18bc3cf865ea8fb183c3088db300a235b2a3dc49d081151e639f87daa4bf05140a3925ea8ef17e435c54758fb61adaa39c73f0a2d51c637f84dea8df022c053546da1ca33faa35ccf92662364aa34c43f08a23822a33c3f3112322440415465828e4cc2a31d13b10bd5186872825ea8bf35346e8945d85fa4822a2dcd2702723752a2cc145027204b46b78d3f28af0bf40905455828e035c687545380b6486aa28c13f1985513e11b8270a89b035c8a3544ba89608dc1188d9ea897163c2c2857d0b1633a41199146a893051c06b5447895650f2a22d1bd0105510e1d283c8a8831b84a1fd0e504b150f68728cb0a877044c0b148d98b660e5c46c469f81460542349c6930d3e182aa1cc4bd0b2e028c0a89353284950de310861f0a2550d62cc90bf0fb150ce2dd94150e62508aa18c86f110950be3e8868d0b2150b60c3818504b150ae2e187c50b362132a14c4e90a29509e164940ea84b165c9e454238d3a1a44305474b8e721d2c305535d875a4d72a10c667283f106c23543498c4a4b6c20580b102b908562c385810a7d084610a83490421506e13f941aa4971bec925541d8b6a1cfca0a541b835e0972a0cc7c32755505e3448482a82b0e743ed5413a2e216420b4c3b302d1501e1bc8267280d50463008758a81f189c0d0540d8cf61efaa05c3bf28131dd4130c5d70fd50976130836304b9501e0fb8212a80b06bc18854038dae4fe29d5d3ab0fb150060d793ffa43e096a9fec26d097e4f0a9fdc5d527f30efc3f6424381961b2c12153f7a10a1f829fac4f101cd4fce2bb853ea7e34a5c214830ca7df1b0c9f6c3b30ba21f8a9f5c5d722e94fa6065885b8486216c25a4c6981d231a29f3c82712324f5a9f2c7db264f187c99386b4a7c7168c3ec51df8f8a1d8414791df0fc14f8617e807922254f7e38c933a82d342340b45125818644929eec7410599216642c8242a7b71ddc3f54859906221620a9d3d721a2054a3efc6c30fbd4d762e1935ca7b307dc1348212a7af168c3eb53d58b46236a9e9c88b115d4f461a88209055d4f3e3959394a79b0d2c15853cb8cf607ca9e4c47909194f1e3a087daa78b187c92553c3874e1b042e688f6a783062c0f653bf8d421a5430553bd874e4e262e49388a7770e9c3f0538d8b9a4e329b4c91926d14ee61c1872b0fad4e3e2d6839b0baa0ef43f587ed0d324e3a9dbc5cf07664e329dac19305954ece36187e2a7631df429f53af85220b3a9d6c62108154eae43b8916a17742ec3eb53a98eba043c18853a78ba24d7a9d2d0a10fb14e8e36088f6a7430e6c9cfc5ad0fb521fe43f8488a73b11e4244539b89ca144a9ccc28f27294e5e0d182eca72b0e0c86ed0dd0fad4e4e437882ca7231894204538f8c9204329c6c6c10fc54e2e48787d6a7131d7c3f053878b9e032c0b453858712169c3ec538183260b327d8c4e90a7931a638f82ce987b30f49c0907f0ebe1d8461c4c3d987a30b46388c690ec2046c3938fb0a70711e425a53818e461c94613537f858a1aea9bec07b222523de47b87e2a6f7448425a53798766423c3f053778c921e329bac64f084522d645a84b0a6e71b2c3f1537181da053a86ed0dd05614dbe3f188b509694db62748512a6d7167c39187d6a6d31c8c84e5367923e1394426536590ee24929b1c3b704bd4d863b487e0a6bf0eb49aec7610fc14d6e1518874a6b3219c15848c7918e12229abc37f0b3a028c0798152a6ab068c12d485b90b622da9a9c8ab10454d4632792c290ff21fc48b534f890616429a6c915115612329a5c22b03fe1ac29a4c04f24154d1e30f87530c021ac263ec10f0eba0c3a5f9c1af04b12f765f98c7d01462f729a2c07b08494d0e30b91aaa5b3118496c534181b6453a99fc63f03554cf68dc91aaa677037414e53398f32198289ec0751e9904ae039913d02554cde0398122a66b045491b5333805e46e498b533184aa035a1aac63300b64b44957828f0752090c42b8354a65f18cc30886f10cb94cb62ea87eaa65701dc92c52f58a0a4bd2994c6330f56463a993c6010ead4c9604581a7109f045c3fa423b8c2200bc3198057100e201489d86e511c2064448092d1255e) (ReplayFast.packedGroup 6 0x2f9437c86871b9a014c30c858f06de0d742be822b1072129c35a4be59e8e326c0298ca31926109c6e6836f028a0d741b2814704b6329c11986ef180a453c22c822b193208345f24c059946324c2c7857d094e327c2438c050cfa30427a3cdcd00a6109c1f3858f0afa3d1c65f805b29064444253944101062014372921b1ef6334a888d4831e8e32fc02d8dcd084e05140a3914f08b2444452a8cd3237b020c8de921aa9073d1c029845119993d1e21392991e8d44461ae836f028e05148a7822b084e37341b286f92656492412c81e90682401a7bdc61906de05141ae814722213d1e6e68053084e18641f3858f06de05141ae857d028e3dec2538f4722231a1c37c86b50456060c88854618e621f6a7a3c02b07ce05140a391450306009c026946100b6020c403880521ee1b9490d8e211bee34bc2438f46a8c345140a3814507ce060c013804d255304ec68c5145805645146cb8d8f1ad6452e9a190ef25514516015805b0106201c402913b0dca486c6bd93431bed3dee8a584269073116437c924903d20d047bd442780a6029c6e68145028e33446528e1f1b36520c02d802b090e111c0418807100a43dc37283f30bca23f40d5914519fd014e0538dcd1072014c6688e2d194a00aca309495292e366c02d921b1086212489d8313010610b48938cff084e497c027804d1bea4d0c6bc549787ce05140a381850ca6009c027804d1bea35e49a1883d062651b4213c427261d52560538053194a521609d8d2ca8c3029c029883906de0d9470694612909522e0a28143009a4c1aa44d45d1aad52160538053194a20e47168dcd19a2051c21f8c9701ae33faa41cdf5229e07b2a39ccbf1b3e364c64b8ce880a720e48728dcd06de0d9412f8147028a0d74029822b030606540e38027289624eaa2bc25b2891510601580311989014e41c836f06ca51840294f7ba18a2d82029c8391ef632ac02994411b9a5124a2b9483289651caa41c35d06ca07441ed5473963e44d4a2a54578e06401c6e654419ef6163c87f9262a00f401c9a48b0304d22db29a4c26704d62c42931c14302dd014e381835d0afa1adc02987daa00f2cac57e826d1639014e0a380d100a6117441c83650b0a1c0c3f68147028a186435a86030c0a009c2fc86011ef615f42c5867f200e1e3c942911b0a7a0c040f4804d033250a43ab500780a611742c585850a7619fc41c8dcd06de0d9412f87ed0286401c0e8944b164e2cb45988afd15c62c843af80a319b5401e1ae814306ca520a029c7030d6e051c0a286190d6a180c3028027005217e47bd81430d021ebc3a0873f200e071c0838052a00f3dec65588391b9a0dbc1b2814704b6033c9318e3f1b3e340c31e9006a4c736ac31c8d0f200f015c47e8849062644dca2a80829ef71c0c30c857d0b1612742319349080a1ad435b85f928e604a26b7c333059d325646f81aa945b1ed43ed48399b9a1a1c37d94891ade401c30c924b090a52140e38a2d1926326464f820d268600d441c881328de519464a4a2d8d0e1beca4281c7226e35bc52a945514592956017802b197928b60a3861924961a1c37d948501a2071c2428d6f1b9a498c02e8a2d1ae63314106808319ea201c408946e945b498c02e86870df618649259485090a35bc2c781d1145a43fc33f8083100e201487b919f07e60fc42f284f7227a147c2a48f7a945b1a1c37d86190d6652140c286411b9a0d742be86810fb61acc1ae83650e620f6c30589c1145a09b452a52638c32492c24286870df644dc3208d6f1bde3324931889907e6185ca458d74a4c72034931930f289233e2803d4891ade029c6e68cd1194a37d401590071af24d0c30b883d0626510499e930f00b633fca328d9aa88310b421a92591c19401e6529457288218ac325864d200e366c041880521ca5242a20c6870df65104a4a805728ca33faa4ac623249612146b78df50106201c87b83f30c2638c4a498f471a59524e0269426a9231b9447e8cfea913029ca448e36a91b01748d69250a917071ca20548986ba0dbc11581c70df61a1ca42c64128830dbc1b29440a8af051c0a2914f085a496465594559c0610d470d40a7814e11546555331889a380a893c36f06ca051c06b912724014c4e3728900a4c700ac987808319f2016c12a8d929adf18846b75145845a51227f7d0e519cd3d366f78de51ae534fe2558d3e9c77180435c4de580ba4c4a654c06921c1325e045889b895e226a053cc97195632a40538e029a7f439467a40a79b9a0dbc0a2835d0286051c8a7822b014e32f4308802f1a7e239c89d8191053e04d409d8cb9196a357e027875a9a7f051c0a2914f197a1844330916523fa1bc46698cc9199a115c92c40a78c4234fc6af80a69a7f051c0a2914f0c4234fc18988ed0cc245943788d7b1fea35be24e924a9a7f00ac0a28083027e04d402d8d6f1a7e515c6b54d5f8c224c5c8a2947e814f00ac106931726663fbc41c883d2276001402e805b10260c4c47380a70cc2121437486b51abe1a1c7084ca99b9a05140a387ab0f4a1e7c701914f24c632a466b8de51afa4ccc7f7805b00ae38ec6d18d0705fe3d32931ccdb1b024ccc7f7805b00ae38fc6d394651a1532a60a38145229e0f9466f8d8326663fbc02d9488992f32ac6e68c970f3e1eac01892631952223c87b919f11ce4a8c99893e11abe)))) (q (q (ReplayFast.packedGroup 6 0x29549838cb480a708b4069400587fa00140298bdd010e163c1b7835d02860d942be858b02da05bc26e90ff07b6076c7768341067608ac28a8d3e80a700141b7835d00a608ac0ca808880a700147f18c0d000a0ff45ee8dcd028a050c2c58147187a014c4988ae1126a009c020910b1a4a03bc5854c3d987a00dc6e6800507fa2f746068c99198a185c2429343107a225c2ae83f6998b163c2c2857d0b1611242188d79226e35da64cc1450b16051c8598b050082014c106910b25c2345261ec00507fa2f746628c0d028a050c2c58147193230f48598aeb008232d488580ef16f13266a248cb119323d1e84f8b1e993311242188cd1226e332261ec00507fa2f741b783651932097c12d91271879326600283fd17ba0dbc1b290e524b2096461ec1d31e8d30361fe835d06de001464c8043045630349258dcd028a050c1b2816d07b6079c0e7833504b60484a24944b187a2c7a69fd3e50d6d30f600283fd17ba32f42c2858b1ef6193c29f91da981b00141fe8bdd193201040218011002637341b7814506ba050c2c283650afa0dac2c585f30bde187c169851b1a7e1beca1187ed1fde44ac0b683db039e0cd41a090e504b6512c090878f181a303c2a08c3c9fdf18642f78f7b87fa00145ee912b19793d1e6628cd10866332269fc61f06ba0dbc0028c99008608ac2be9474997b34fc2248cbc9a7f37bc21e8df4997b10c47064c9b8bea17dc0134c99811200125eec621008a1194a3d4bd79bde12a46fb405380a63312521c45b2655218e2c785850afa162c664820d1aed202e67f82311b3518ee6b5823119cd109e343924287fb16140a1857d0bc605ba0c6c4ab19cd035e5ba8aeb01462c12053c36f06ca515a029c20d1ae500160298e2919562f741fe84270c76001404e8487288e332204ecd3f1bdd00161fe8cab17ba18ec25f84bb1b9a014c24280a7084e02742c7836f028a0d742c283650afa162c0a383e5229e08ac9418bd7101635dc708820d148612b442f886319f2204489d831301ae0634041825b000a0614052802701da013c693480b8b1e16142be858b028e017425484ab1af6451c10680d7010608b44054bd797ae33225eec145028e29548a794408c7732ac2138bdd199210ec6e6805307fa1214053809d0c320d742be91af0c5618dc31f863b19a632fc66d86870df20614358895f02192f761fe84871c0632ac0158dcd00a60ff424280a7084e02741b7814506ba050c0a3914f04564a0c64c8bdd0dde13246bd8e1100ba46bc2f2933c9933051c0a2914f0b1e16142be858b193635dc10694691931326e0a38145229e10ec64c820d1b05326633e8bee87fb0ff46554a2d86ba15f43408a2d03d10ff6029842728d20ff2521c1470dde513c138923319f10ff66e68053014e109c04e83fd148633225ebc4a919a5290e02e8145028e290c65e914f28823314041880721ee0fcc2f29447235d290e02e86191b9a0dbc1ae818b005e08ac0418807100a202487b919f117a4acc6628c9b19a61a1c37c92830d663dec65f92cf28790ff66e680a700a6109c04e858f06de0d742be802b17ae062c64c822b07fa129c6f79283254237da1feca4317ae0d741b7818b04562c1c1f2835d06de062c1158145028e0ff4498802687fb0d741b7818b04560ff45824bd79b9a014c0538427013a163c1b7835d0b0a15f42c58bd7045635dc02e802b0c324a840418d7b100a1a1c37c9283233e3fba5ebca430056373402980a7084e02742c781450afa051c8a784a717ae071c0ee8d931baa016c0418807100a202440886e510c251bc90d8f4697af00ac02e91ad00ba163c029857d028e05148a784a7148600ac6e680a7084e02745eb80832542201c404881110c251bc7a3c1c7030605140a38d8b0d0e1be432092830dc206540c9822d004e27fc1378a47064e19fc53c4d8b8b1e0dbc2c283650afa162c0a3825b2899326e37784a909a12f5e0e381dd1b164b3c8728cf094872f5c402919f0dca201c6e6820d040e014c0538427013a18645218c9b25423d1c6bd86870df24a0c7f7c6b3233a3dec6b592cf1fdd3dee1f28641028a0d742be8147030a46fc01383fd28c21a027a3d2a121ee081c015858f028a16142be858b028e453c25392831bee0fcc2f291af0956329e872914699370834103858f028a15f40a38d75229e129c9418e11243630160e38d929487373402980a7084e290c04e4bd79b9a083402980a7084e02743fa8a4380ba016c6c981c71ae91fd6015808281d735ec0ee8de0813b163c0a281430afa051c6688ca51c3e3834015843b07be01746028c9b041a35e40c1914f094e11bc6fa8bd71486291c04e8027009a34b407583f1900e020a075d0f70fea03ac1f84c9b99a2329470f8e0d180a017421d802b0106201c408946f28d9301602e843b005605140a384871bea453c6bc820d01064cf440485e510c246bc25584bf251e33fa213c0a7084e30146528c9b028e05141f38185004e013ca424c9b9b9a029c0298c05194a109c6fa8147028a0f9c0c280270052334470f8c991af2013469681c30272377264cc4472295324e398871c980b109c0e88c049823112c2288df2980b014c1ae836507b615f42c285e3028605c25f2c13f1ba120e609f8d20884f109c94c8053084e0f9c2c781450afa051c5f28839229e129c7bd4839884e) (q (ReplayFast.packedGroup 6 0x16c0a1814704661bb490d90e110ba211442485e70c1e081c47983130d9a020c01480bf094212945eb8df280ff014c0408143028e361c6c98d9f00ba1bb46f28d6b0c46089c02481f1034202fc16184a11b46365c30691b280a7001402a827500fe01d4039805325de0ff44718cbf1b26350401586312602020a471c00500fe01d4029827525de0ff403988f1288200ac0168cc1199232e44718cd3196a32a4099860d1986493466b48f1800a01cc02a8083100a1b9496888f1046604d46a248f1800a01cc8d643fd800a01546df8cd11b3638b401591bc80a709d4977807f07fa1a1c002807300ea09d402a88f100a633246c98d510056020c40286e525a2483c11694471c2d014e002805504ea01fc03a80730d0e0ff44788c0d0056020c40286e5233e336c6a0805325a1336e318806691e338346688d9b1aae00ac31f88f1010638cc40293e5288d0ff6343800500fe01cc03a827500aa1bec66d8d611c360ff411686d7087e001402a827500fe01d403986e91c3617cc7268cd1197e238c31892d10e221b9466b88e50c1a1972726c6e9000a01fc03a827500aa02042c781430afa00ac041880510121b9443081ed1c9a129c2378b7515d6028c1388dbf25a2361a726c00500fe01d4061800b010239348a08b77170a07c42e786a7076606840b38331067e20c45a68b81124a4e9a726c275010211ca6b0c00500fe01d400c801b0102182c31181ec99b71bec374864919b638346648d931aa2382470b802b08a651149074cdb91c600ac66d843f1b36355c4788e3299b7110404188050626467c476866119b635046aa913f1ac1336e315806691c7334465c8cbf19b6110447843fd800a01fc039800b11c600ac65c813307fa330a471c00500aa09d403f807500e6386c471843f1b364a246ab48e38bf61ba4343800500aa16141b284410c62020c18988ed0dce19743f5860d0e22392203fc27500fe386a0c6c10d0b0a0d943f5407f831a09d40028055001638dc220863100fe01e48bd802b010646bc4028313233e23b4471806719c5238e0028079095e359402a88e3034618c400d8e4d038637aa726d2fb1c9945ee3188441196232e48bd9301900a467c033517b997251d4666c133198501fe3188441000a01541b7836504b201fc0158cc1196232fc480891d117221246698ccd11421a1c37d8417288e148c66d407f8102001403f86310882015404188050dca467c20b851f260245ec6745301888218c40028055010620148cf84170a3e1b941b2836f04b2020403f93011b0e45ee8bd9236a60318c422091af095616141b292a728e6365c34386fb289135d630783f2992f18fc47e41b983621b820c6c275000a01541b7836514aa4bbc0418807227606e40c681b104b106e67068db710c623846ba418d800a02040f681b900aa295413a92ef010620148cf8c970c6246bc0c692e71bca444499986ed19a5063634386e10dd21bec6f2818d1fe9325e002808103da06e403c805514aa09d49778083100a467c403913b003236fc6bc8cd119fe355c9a1933d192e238c6fa86151c5a38cc9808e30a5df10fc22a8e0ca5cf339c9408d7aa22344446db8ced1b7e370c3169231895e46ba13ac005010201f413a81ec998b115ca4046398c72486c0d5823d19d909d61b2800500ee0dbc03e825900f60154005808103e209d46839307198a370c6d98d8719da36fc660844d2461331666292e71a0633fc67492ef19e94b9ea3a880506261b94476931312024b9c71653139b36367c9518d8ea60f115ca364d078d0e192c37d86e0998b10b4a368cc5089a3534a45812d1a4909d6040800500fa07c41b2807706de096403d8dcd04ea1154662cd57291604b4696427580ee01ec03e805504ea33446ab8cff1b36202c98342758016015403e807b00ee045c13a944b163e2c8c20e8b27198a044c6714cc5a8ea12b440293131b3d045e67e8d55199a365ca3a802b011608c408b427580321a1c311801b0c96182c03b807b00fa0154378827519d2338c65886330056020c40283130dca23b4907865d1a1618343888d0684eb1bc402a800b28ea202443086230016050c66281430b0a15f413a83c30bc605caa3ac083261e0ff2882d1050fb151b624e9140a8af365c1188cfca89f51cc6c342478dfa091a408c223094202f2123c64d048e4912052c8110149513625091d6993316141b7836504c6162c29e8ce31a8235446ad8d610a4608f464c4c9b828a051c64d509f86ba15f435b86b50c3e1f6a6e4c145028e180c302802698271614087858b0a8a0d941b782591b7633b46db8d871b86372484f823d0a52304aa24c0d50fd6511e32486e0a87b010408253e5845a1b940d5530780564c3c0458117822e2012970caff01462ce2950c145028e061403e8026a37300fc05c518d8c2e00f43f8d1b9031d092e12580d28bd708f431c84ad2319045e0be86e50356069c2f581170fe14a66229863311dd4a3e1188b20a4d317440b3524380ee5122919cdbb1c42486c6cb51ad826a356a8a5d185224f424c1e451119b7e11046db50b39ef6427e25684ab1c213fbe2568cd2879f0f3c57b4f7b8b1e16142be858b19fa451c2548cf89ddb050c0b64d3f8ba24e9c846918690bb08cc42e921a998b081c93481a0993312bc6094c3d8eea14ea606c13519710ff60a28143005a) (ReplayFast.packedGroup 6 0xfd40c8804701e234b213ac00300a609d41f392a1008e34b409c83551bba0164a4443558006014c11d8df504ea0f9c95080491af2185c0238d2d00fa00c4041880721ee44ec36683f484eb050c0a38e0d04ea35e41138049016d09d602e823b1bea09cc0238d2d0c2e01740188083100e43dc7f64273847637d430b80310286051c041918d100e081c87b9309017d08ee025807f894a475a001c0530102050c0a3800307ce08ec1398029006200bc01692a1113601fc05f8795044e3fd2139c23b0006014c139827506aa139c1f392a10096011c1f8c13b1a490d56029800304e60f9c1aa92a10096011c0248db31bee1bb42e3435580a6000c11d827304ea05140a383f1229e1e547fa8e211b76365c308835487e3363c872805b07e2020a3cac621093d0fc66d9944b07e109d644d800b23ad09ce11d800300a609d4139800b00aa01dca268dbb0f8e365a139c2750476000c13984e789ce365c02d879509ce43943e3ccfd288a2402273c36f06ca139a3cac36f06ca36ec273d43f1a0d09ce13a860f07da08ec029808104e636eca26804903d909ce872944b04e6015c04183f1900a0c4c37288ed25a24c4a139cce904e60d5602d90e084eb014c00183e725420124023807d0c1e08ec3ca813b1a3a345469592a3094234bc34394650df6338402b918d040e427a139c58f0b0a15f42c58ca68477000c029827507e2002c0258047009208ec1aa86f109ce51942e3860f0f2a4a8c95586611af634bc3178799027238fc6f082ff23c608b44468893113221843fd827303220f0c89c47958016239c47690f722760c4c1fa808300b21b34689945d10711b363e394588b8f35cc69286111bee18b432e88e722764644096945e89cf1bc40258049008e0f9c2e38d731a4a33d430880570106201c189913b11da064432e82ab0c5e18b46fd8dff09ce37da2e3c6f10092011c2e3889921ee203447380832556015c02c862f19c6342c18492088b8f183c37883f50b8e239c2af86608b8f183c1fa913b0b8e23b4189808300ae339c3e38ce08b8f44ec30783f509ee4aac330862f0f32171c68a8d3703220a7c3938d330c3e1e522e3d2ab0c5e4a8c89d860f07ea0f9c97a87c71af636046be84e78d0e1c4430f91be86ab014c13a83f10016012c02480471ada36cca3e8d1d23a633b402b8083100e43dc89d87c707e908ee02983f1008e09d411d808300b64aa211dc05307e20124023804b002209d4001809b062623b4273835500b608ea1aac31311da201c87b83e71b0e363c9898d190de21a1c32592f52556368c317861f1b4e1c44305423b8c22201c89d819111c20dfc18988ed100a1b94997929925a2323c37581f704760d52273cd731ada35ac30786f10c6619721f8c27500060f9c0298145028e4a841f88485094a139c2e38083100e201487b86e50d9a46546b98d8f03062404013807711e1171e0a2814700aa016c01381831ad5139e00183e7254202049e043f1a3ae014a13ac00307ce014c0408143028e00a4018802f005a09d495086f100fe1884252840d017e081c1138d151ad614446be87a51faa3fe4478822d248501fe6b98d250c46089c0d082c103e1000e02980810286051c00186870b8e01fc0148031005e2f5c25c86f107e2129447943f18286051c05f8227191a35ca03fc143028e0fc427380b9289a02dc4778207044e226403f8ff491df12146ba889a89cf0fc427388070106015447744e78de2026c2c781430b0a15f42c5814721ee44ec6488c0d232a121405f8207044e23842738d76992312e40408c8d88e642aa606c143028e23ce7a688e3844e02da1f8c00b0096012447988e3090a0fc487b8d751bde226c6b986f11bc923ce024804b0016026c2c785850afa162c10383f121ee44ec4708d7709ce35ca1f8c3f111df051c02e805b00ae51aa471c14301791f1e078819089cf183c1ee805d0c62020c8d788050626467c476841709ce1f1c3e48c8d02f61fca2e3c143028e36dc02e863104ea020c403831321ee44ec47685c70d9a02fca3e865d0dd2427a366c485094212946dd91951b65171e103822711c235b213ac143028e238a03fc7fb11c1000e0298145028601fc0c282750006171c708862d0dda1b34951860f11ce23b487b831307ea020c27b805500b2354409082fd1baa04e49168d268d9b05140a38def07ca012c01386cd00aa23ba2e3c09b0286051c02e8631235e020c4038805062643dc89d919f11da105c6068c91197e139c6fb88f3094a238410380be89cf171c318860f23ca139c1f94cbf9922171c318809b009601246fb8d7b0c1e4acc8f284e788f2139a606c6ed09524a8c5eb804b00923d325ebd1d7113712842528df2800706140a28143028e00040148003006200bc01688f30dda1b3444d88f100ea009c1f28f4d1a4a089ca1380bf1bf6128430691b31be51b362c781430b0a15f42c581471aee1b346f748f38286051c6fb86cd1af523c60a1814719ea1b34673427580fe014c0a1814704ea4444471c02911c509d603a90e480ff0dbc1b2825b00fe016c13a8db71b8624740698cec91c700c40178db31ada1b3625285e7844e02fa1fec00b21c909d603f805b06de0d9412d8053013609d464883fd001600a402480831af608ec6c543fda89a09d4708858f0b0a15f42c58e211172034c8a342758c66))) (q (ReplayFast.packedGroup 6 0x14c6f7944d19923734075800500aa020c403913b268635dc40286e50372384431c8c04813b01fc04e8e1a822f0dbc1b29198813b02741fe91d307ce00a4950811700b6015c674411786ca0f9c01492a106de09646e68147028a0ff401381831b920274001925b0c8a48f408b43fd813a000c92d83e700524a846e6836f02860d940a3805500f601dc12c823b2896045c11381dd017e12141fe80310106201c40290f70dca0fcc2f281ab1b550ff66a681331ba108ee322924e822f08ec08b8df3246600c4a22423b8286051c6bd8df7005e46340418207100e02fc87b92b4822f050c0a386ef022e081c05f84850476486c4228849117a0c4c2688083095a00c467a423b9ad6363c01788912565045e42e8d6b231a363a04ec07f1b9a00a4001861906de0d94002801b022e02741fe92a100ee483411d825923824a0ca25914516463fbc65843fd8052373403f8005022e027402a80190036000c30c8cc90056020c40286e507fa01d46c9921b1c221a1c37c86410bcd0ff61b7836519f206e470890b304be3f0a11dc0291b9a01fc0028117013a015400d80030c320dbc1b292a100f601dc90682592882020c40381dd0476333465c423b86d60d94185823b1b1e350467483dd090e022c4a9884f169d08ee1fe81331a9a08ec67143fd9ba233c411dc487251d045e02a801b1c124a8403d80771aaa045c0998dd8813b467424280050032006c6e68029000618641b7836507fa027432292a100ee096458f944b0d0e1be436f860b0476492204ec00500aa01fc6e68003199209d40158083100a202437288bd01390ff68ce807f0006116470d409d80aa3844377921b09a2364c03a90b280ff000c04e802b00fe29540ee945080ff00a404e802f00620ff403f8d728bcf1b740c686b087fb00a41aac143028e238a075c02f0062050c0a38053288235cc25085e6813b00a4075944d013a03ac02e840f1b9a00a40018355038e1f1c0418805233e4b9c1fe8f7b21664a0471043fd80ba020c40390f70286051c8d783fd0c6e081c05f8485094a4acc6fb47c780ea474a1aac36f06ca096c0698795081e46bc7bd90b306aa365a04ec0eb0006186434386f90c821f1c35886b3090a12842528207044e205c25284a10c821be434386e1045a20e40d8809c9073129402e8083231a20146c786e5267d205e02e8ff51ae6020c403880521ee1b941f985e5235e12ac3708ce7045a095499f8d6a8f8f03ac01487c6813b017404188072276103c0c7918d0bca37cc04e91ae8f8f050c0a380b90d5e02da1f8c01b23950636343835d0afa0632075c005000603ac0dc80750c821a1c37c805d0106201437286e1045a4cfc6d541b98c821a1c37c836f06ca466432086f90d0e06e400240eb80ba020c40286e5000a373400187c707e201e440b85e50c6e334c6ad933d026603aa40bc05d010620148cf91af082e205c2928d5a902f12bc2928ce28f8f01740418805233e1b94002807500e61e5420b87c7243614946a047c780ba020c402919f000a01d43ca841700e61b946cf93351ab51e5631b863f1b3d0fc6207944f28964cfa13ac0190036186434386f90c82182c34086dd047716141b291828273050c0a380b9016e121410382271ada185c053c3f321de063a029c463290100a66e6800b000a011c014800300a6029c13a823b07e20744a2d87c70272002c0028047005234bc3ca8ce08f8f378467887958c6e48c21fec807100a44ec8cf84150bca18dc0c78d7a87e3002c8e9800484eb000c05386470016001430c86870df20ff2053c27500a6002c00280030c321e5400580050096363c6c984350052367c0538637246233a213ac0530016001402580030346016ca2a827507e2029ca2587c7100a1b9490d81ab0c7e38423e3c02901051b362c283650fd90fc6381800b000a186434386cc84eb002c002804b00a651540d180490006186404083f108da1a1c37c8641145a09d23cac6870df21b3632083fd87fa09d22e3c63f22fd0ff6343801100260d742be818d0db90fc60d180290016029c1aa8cf919fa3efc681435580b6068c04188050dca467c90d9233259e384211dc00b000a012c216823b06aa10d42238e0886ab37bc21d8df284771c0c25084de80a7002c0028003010208ec0d1805300b619140248047009600a460883f106aa3454041918d100e201410390f70dca4acc90d8485250634ba1aac04b1822016c0148083100e201487b86e524364c8c02485e50c2e06ac6bd822d0022004c30c835d0afa1a1c37c86df031a09d635880b30d6508ee09d823a84e703c40778ae48477000c00580050476011c09f81d11a4108ee0058005008e4aa2029c645001600140248619028a16142c5870308ba456c34081e90f660ce4090853e8007014c001842d21564cc40018053085a42ac2258df48007014c0018dbf047637d401882751b360d5470682730c7e016c04183fd29222012139c00304ea366c02d8053047637d4018808104e6020c6bc88070c46089c0d090f703e20b041618d2d25ea38c21aac00304ea366c02d80531b7e08ec6fa80310286051c1aa800b00ee09cc67f80831af2201c402822721ee1b9405f923509cf121440b435587ce000c0298145028e0d546bc81830092009a1aac05304ea000c6cd805b047637d40188083100e44ec87b861704e6) (q (ReplayFast.packedGroup 6 0x46141d78858847f08fc17181608f0f16e40ae47818f0e1e026b5cd330016011488384729ac343247e883749ab7064c0f64d578cf21c2a6aac29506e935461f283e708d5241e03c89069a9b449c8c34d45a1260f126a0c04b081934de38b860a9a6711d42358071220d34be0fd8393000642c411542b5856a0dd2696c0ff02b934ae36d860a8f031e043054d2789d6144a692c88b0791347684e80e90e3e146268cc3a502cd345608881609a17046c2e581649a0f246444588169a070e4c07f80b502b933fe07f83f90a3133f63058cf5037a0c3267cc19b0c1533d63b8877b0c1533c60c981f299db1b4436a860a99d318cc7f84ce78f8a45b20c7c63f031d01fe21c807e8bd701842f54ce386fa50d2670c3852871336e21f948c99af0dfc9e84cd38c2e458a44fc445113d27663a389d8869318941a44cd187624eca42ec5b510b920e613d883881d71834075409d8c2a0272666c4bd284933262e5943a998317449bc4cbf87024dc265ec393270132e601e8fdc8f93018491a46858f921a120fcc17f03f132c61c2869e9203174448048e3875a238a31cc3890c71329e01e92b2993301a499f4c918b3e4ee2647c44b2471323601d92f498d3192c98c434b86fa428a15dc6230695037615d80dc87fb18941fe4c138b765052608c46725ad10a603e8428981b01448fd4bf3876642448458bf2980b4edc8b583cc97e7174448081650eba043c29f4be58b2e132c2ee469f8b4a1a7a5ebc5a5079242f434f4a558b8613149d14a2da28242ac11541b5836a01ac0f640fd81fa05724ecc29101fe35ba48ec5d1121a2464848908b1116059c9f6823722ad24061d987e091e70e242d3881f121e053c634909c91e3167c0778389029d23be0d791ee91c717249b048b98ee21dec349489b8b920e9c3af93f7102d224e2ea83bd0fd522462d584db0bc50d2620285b90691218e2e890912116059417087e090bb03fc427c7470a2d20e60d986d521b5205e19583449017172c08981648f2b0eec5f9463b86fa4daa31cc5a702a1179e1df86d70fd1171e2e787eb0fce0e7c35e937b02cd163e3b9925289470d441d083c505b208fa1a5c049044e0682179c49709461642178c2f306960bc2273c3bf01a5037606e931a89a3016c96843fd809e3f121aac4671fad09d60369150831f019c91291a682731a1c08bc64b0db903ae317879b0cbd0276155819080ff01a48d94055801644aa029c7a50cbd000e0018cab09a205140a3807f000a51348eb84a500a6061401383e703a60272029c07f000a474c03f800509a20d5402a842d23ae129409c814706de05141b2825900a618ec49b893b004d014e02a842d09a201fc002944d06aa475c24284a5028e050c05b82070272014c0a283fd014e0f9c2308df51be6009c378897480ff021402ac36f0b0a0d942c5807f000a01c4037806b00da096429e805501d6063c6df8db71a8a045c2928b7a831f01fc002836500de0dbc035825901d6015403885850b1601b429e880b022e4bc46a0823119c5045e65e8bdd089e063a075c0710b0a162c036853d163e1554593405580fe001403885850b1601b429e827500aa077c075405580de01c46db8d870f2a0152075c00500e201ac1b2806f06de0964a2580eb163e2c9c591841110c501fe26885850b1651341aa90ab022e497c038806f00d601b429e821d07fa32f4320864300fe304c64c43fd828e050c05b820723ae12141aa8139014e0ff208bc4d12156139c08b8088813b475c0a38143016e1a6c103848506aa014c65e8139013a35e46fa80a78c2e029a08bc4d123ae051c0a180b70d360d54029944d00e201bc0358cbd022e01fc09c44e789a242aca2681d303ce4b0c273827500d601b403f8d45026e36ba273d26d00091346005803f00090ff66f78df31b1e22e467a409d8286051c05c8485016e081c0a2925f013a009c268860f014e0ff47fa44d19be60ff63788978813b439404e423b80d2171a053c03d014d04e66b68db3007a04e204ec185022e256c8598f7b013a382471081b980d224720c7d4571b75063631f80690dca47340d540eb86de0d7457e81df045501fe03f858f0b0a15f42c58d9f1bee388470891b5228d01fea25836f06ca096c03f4075807a185c0c740559b6e01a46e1806b00da33b431c8d45095e4bb2029c143028e02dc014c6a70171000e001802900aa01d4a2a805328d101fe0698b2321663dec2578e0880eb01542168dcd0052000c1b7858506ca162c1f38645254201d4002807b00ee096411d944b00fe108c591809d0a7e03ac2288e2081d70d941b7825906d603ac1858b1b031a12b46aa82dd1bb1063667182dd19e103ae3d98567165902766cb8ce9095a367a03fc00300aa00a403a800500f6014c30c8645085a1c0c34085850b1601fc3d9853f084501fe2258be480eb015421690ab182200a4a2640559b9a00a4001836f028a0d940a3809d01d601d41f392a108ba48ac12c8d072896276c013805500f651341b2836f04b2512c4ec89dd0106201c40286e500fe18e46d5407f8b1e16142be858b19a6367c8a393251ab501d60018029013a03ac029870300fe373430c8def289a001400d801900aa020c403880521ee1b940dc80751b26486c70886870c821b74370818d045a1ac427381aa8373161403f857d0b1e162c0018029013a) (ReplayFast.packedGroup 6 0x50faa2fc37728951f962e487e4a8bb4e048688c90a8b70c948d68cbea8b3060c0c281eaa8af1df43df5455866e0f6aa28c5b328f14cc60799330a89f0e3414193d891c70454471544d903e32fa9f2d3e51101512e1d39449864e0f229cbc761272d5116848908b24d24fb40619444a78307ac9e081f0a88b1af41315397875a0c7414785d1120233048ef8921018607d4437939704b15106388878ea87f0edc13e943b86820f6aa1cc3910fb538ce1de8e3289a716dc3ed86970d52134a9ecc3b51b4f0cd41ed469fa7b2369c34f4825851e209434f5435835e432aa16c67f03e14ffe1dd81af04fa0cd4a168831124a24049f6875d0d7a4ffaa16c33504fa0ecc2e8926902ca030c0879425a84a1e52a13c3ab10d6424417581610346030c12c542586d223ba104c20910e94f06021940ea3bb4f049d148e3875a1da48ee88e2a82b21f448c87d4a8270c0c12c540785321ccc8ea53e5a12249a29edd091211631f41b48de4a7a307ec9b7891f105637929e7c19f0b0e462a9e0c827123243029dcc7430e6634aa9d9c61b0eb14e8e2d38cbea7271d0c3e0538187021684079814ea6f3169c07993cea6e7220c9b8536989d24da29b8c3a107914dbe1c485a71b6d37961d98de4a6d31d7429f53618082040a685c3ab1a154cfe2f78752a66b046c2e582ef272605927f6c2811fd94cce433882ca66343ac158532f922e200465f48538e86182a31cc5a70712214c31c5325803e004405c5323874e4e3298cc379041d34ae36c8d2aa62704447c75309a3a601dc035846ea603002c08252f5a11a1d92978c015001602ea431c3ad10c62072977c5d107660592934c3b324d1040620181012215198e372842d0cc5329e2168ca6a5db482404452e7a412466a96bc3c921261d92968c20101564b2a95cc25b04ba080484a52b58d7a030c12e47938c0217e43c952b389d2067e1fc910a81f703ec0cf82d0a35f19948d752a99be61f8a379c8fb0de54a862eb87eea53b4e4c175508fa7da0ecc2e8908e8f8f097c3e3825aa5330344a16528f80d6474a944c6230d654a1e0d9825c8fcb1da43f2473585221d1439a8cfca36f1f448db424d849a47ba941c4e924e716c41fc8512a4bf17e435942e7a116429c3e283ab2122422c93482e7018621d40fa825ea4b70edc1c583da85cf0eb42e8890105ce05926aac7cf1aa9494e1cb93c6a29b16c48a6524f89e21642172c2e50ff149361bc83ca9b0f1d346c352438cfe022291ec18303120b3291cc747245b16d49165235921a1f6263ec5d1076642448458c7ca4670ef49ed52318596189c16751b583ee46d267cc0ff1b0e0b4414a8cf8a45b03fc84b481b870e4daa0a0c82d10360502906c9250fc947ee0f581f300de445a8f4c6790f7d47961449144a39b2494418880a8427369c10951cb874e0f2a8e2c6790f814706850909ca1cb03bc87251bd8c9e1e3a8dac6c505c546ce328878ea28b0ee41ed4853904e4512108c82310a608427edc6411fb546be32887b8a35b42f41e4518d8b4246328cec5cd26dd46662d0837b231b03bc0a7518380d601bc12c4fe587260a0c19d83db03260cec14183931fc91f7e1d487dea2ff1f2c1c985bb18260b1415b929d02b945ee1db827907b537be3ae810f1bdd429e35e93ec8ffb0e2485347ad92421ff419187aca2db13bc3b787351ae545ae2eb93f897bf0ecc2e88bdf27d93f161d98fc4a2c70cec1ed4ff181363fc28add0910ec937761c485a71bb9453e0988e62a28b24643eb4029805208aa89fc751059944e60368120a24b19a43054fdb8c861fba16cc2d91fb5444640f86389a0716d468150ef8c861e3a872c389214e42ce4139368a16313d42c850a99062249448050a38b960ecc471811b17bd0ae615c8374a13f21ac40e4fdb87520b7c11c8fda9ff3245c40088f09fe3200431c4fef80da049a7f6c3b707b53f160fd825921b6030c35e8fc524d13f961b0836305963f9485c4fdd885a197a7ebc1f303d601bc8f14fd580820b427e8c3c302e93f1684693ec9f8713fc81b4e2d815e08aa696c11105dd1fce2da8d2c8ecf1d7408783148ecb17448c346598eca1d9c3f98658833b0a440ce887b0f9e38b27bdc3a1063e0f220a5c0e902953d368e2872e9c9b0da41694e3f86fa1f5a719c7890fdd38c63a08c128297026c0a547df8ec21f7a716c29110f60eec3e88cfc9c4319243cb4e178eba1af43f24e118db645a26e6d40706f221446e64e098c460b4a6ffd0b5021937ee2e69372992b019464a4df78cfe1f026f9cd25124d37be5ef890098fb240463e816490b3062442c4dd1874e37426f2d3ed224a49a26eec7d921a218e26ecc361059537563e881ff06e906761c9819d0e8a0b3211fd09110aa08fc43a4dd1921a24644318d248f0f02d43c34dcd91060f2a6e4c19d0e8a0b426e1c71f197936fe84981649b7719ec142819303d536de48787d89b67051414990a89b5f169c1c4814f21a242726d5d4071b4f214c4114da387f250a26cfc15b016a504a07ac0f501f6009a6cdc5cf230d365e84981609b2742f41e54d8fa1260f2a6c5c3a50656449c4054d87872a47a26c0c5ef24e535f63588047250d35ee1fd8d329af30da41ad836f1ac135de1b4835b059931160898c449ae70a5438e4d6f872603fc2da815d044e0b426b6c77525712166149802685c7))))) (q (q (q (ReplayFast.packedGroup 6 0x174c7d855618afe178aaafcb7f098e2e32a93c38b2a4e0f6aaaec5b10a25556e2668b74a603005c9805555aaaa04fc2259036aaab3a647488431026e3a7c94b8e76aaa70d8c1ed551f9fe610c47f4551b8b5e05729f2c5a9212d4a86a1b86b10fa24a7a8b5c7fd2476059252accbf2476202a42dd3e506891d26136924c8adb0df413693a52499153e2cd955b15d2153c57d83a72a3e546c35186af15ea2b841368a5515dd0f1e13683c68a9f166caad8ae92aa61654578892b125e547ca8d856b0ada0e94577916b10b62bdcaaa87370e9a1d245728377064e0f244409091230a153c5718af3077e34ac95055558b3615b42b5951b2a3e1654578955315de45ac42d8af70d46166ca8d95550b2a2bc42c985db09c60fe42a7955c90b71cfc35794510d522b841ac83570d4645bc3f4885b15e945aea8f951b0d46166c577955b15d20e94aaa859515e2547ca8d85930bb62bd427183f92abe0e6c570826d249a2204848956115e613a4289874922d555862a78d0b15ee1ddc573555faa3e546c2c986a922d61f6aaaed36d15e545ae2cd955b15d20e942ca8af1125624bca8f87370e9a1cfc5728af706ee0c9c1e48881212246142a78ae315e634ac8b5485b925624bc35e8d2b15c607dc13480cb075e216aaadc59b0b2a2bc4a8f94c30aca2bdaaaad5530b361654578951f2a362bbcaaa856515ee1cfc3578ae115ea530c574826d125624bca2886a920520d641ab869705164f0c57d858f22de34ac3f45559877e1fa2aabc64508455556a8f86a32a35554e2cd951f2a361a8c57a84c515dd55461d99388aa9f032c9bd554d8702053a6ddc33f1b7533fe3a38cfe9bf70ec46fd49d9872a276204ec039013951e614d947898d301ec634484180d221027f3c6331fcd50661be9418a3bf0eb48ef51058b3244129f8c07b27e121661ca80f510b20b4aaa5c2f9042954fe1bd953ea8eb0514a3a55498efa14ea48ec3a31239551e1b38590aa8b0b3496d82caaa870e1c3eb5541870a05426dbc37d1b6d54fe8d68150aa2f1874a8b553d903e23c2a9dc625081954e686893d4aa6f0e94405553580f247b2482c3a5120954ce9ea8b02aa630f041ba552fa4aa0b2aa96c015001602daa95c6530c1554a61d98ce6857b129415e54f18ac653c2a93c36106ae0b32a92c01d001e02eaa91c0df020954861d38ce6aa3f16642cd8af88fe70e543f9551d8ac6547297ec4ed25f954762b28b80aa37166c2cb8aec97af0e145eb551992b2131c4a855178096102aa8ac37b02a1544e2cc8595156154461be91caaa1f232c3b5550d8b2e16545c4550ba9ee2d8a858c61d08152ae6849924c953b2ae42a7855915392ae6553854715710a4e14990b09c7717cc71d50b186da0a548585509830606140f754fb830653eaa83c267163d541649b826712614bf614992fca8ef17bca3b5503874a0f2aa7fd14129fd54062cc8597172153fe28a82c90a2553f6a1b86b89e0b159478254fb830a07a2a7cc81f196135063108404857b18846a042b5857a0ad2a7bcb2104ce2c1aa7ad091230d53ce2fd85ef0ea144fe0c181890c1217dc89f4f538c760df485f48298bba20a40b34e7d9cfa04ec7a954f18ab62de2a77c37906fa2c52a76c323169508e61d7823890a71ccc42954eb996242f492654e98c0e17d43ab421181460844658469f81461a7aa73c3af10151bce3798922a78b4f1460954e58c3e1ad2a71c5b323021f6a436cd2d051e52a443654e199a243349f14239a12221ac43a816104720baaa6fd0cd0fb1537699788cea9b70a3ca544da7871e369a622c111188952b61d594aca9b3189c3a94f359e6a1eac78e54d7866a0cec14e40cfa92a033c305521f867206bc90f8794a9ab188c0d054d38cda1efa716c38f290506560ca8e2ca9a304bc7b554cb860a532aa67c00d0016034269bd0b51a6e1642067c3f10042033aa66c7f70539532e07094c98e320a72a13c28f266b0eac99a54158c3e1d623c3c3990f0d4f6e088942681fb16d41cc80af01f9445603c91148fcb0eb43f242a187764f6a105c37f04160a9c150941482830eb42e8811102820592a63c77d024553161c89455876a5152a61c39128a1530611e8ffc85630ddc15854bf809a08aaa5ec223051552ee1be87d8a9731dbc277853aa96f1dbc3bc93bea96b4bc493654b3845e0baa8d4c64f235152c6021919aa95f1d943b094ad905a52ae4378d2c98930eac1d98c48a95307dc1bf87f89a5b0a3c18d8d2ca94f0e0c3eb51cd876647349c454a586360ac27e9c00d1fa537be0e987be85470eec0d783b30ba223bc6f7830c841f21443fc82a3041d528e3be87baa943434c920549f8e261d62a18c1c304550bb614783a126e250c417640b3832a02caa30c39b28c1527618c8d44a533007c00c9298a9370e6c1ba549986720c32892c6732249525e11586870c461ac2998c38126624e02a4ac01f0032033aa48c095090552363ba9214a91748ec65f548986360bba875d0eb197d52160238102816702cc1155483877250eaa40c71b09e20a729e8c279076e4f4296bc3b325ad51f614c830c9f8b09dc0d783bb1f8951ee13b81af0776436a954c3a7255151e6279871ca58b1efc96287c0a487490c0f454758f9e0a6c1ba5473803a003c05c546b803a02e26f2d09121163792a34c72b0b3e03c49ca5465871a) (q (ReplayFast.packedGroup 6 0x37143658c36800f000402192b7000e486468f84f71b8e0b248f550018dca467c3e8858d06e6160c2bd8183200236e41f390498c4646a2800cdb11df2351c3e68c99246e1cb411682d70a3e488c6e281b922be33ba7f5c1831fd53efe0ed81d7038a077c0c188e51f7e37046c48db11fd73fac6e5863325f6371c3e893290f5636d433088f50c922f746e286eb1b793fae31987a10cc2197c3078db51bb62f746de92651fbf1bac6dc864b1b893f0e8af82589f7f077c0e281db11ca225c71c4ecf8c921b9a6edc7d10f9e060c1f286290c15374e11686e6912f010c3e8858d0f9e0dcc2c1857b0306225c1f38dd30c5246a4305864b1bb61eac33091650de233147114dd38fa21f347678d8d1ba618cc95192ab1bc61ba408b4ecf87ce1f442c687cf06e6160c2bd81830c4646a4305862b0c963b3c6fc8e010f424592767c60f2546197c3d08e40912f1f443e68ecf1f7e3fcc7ef822d1bda225c6c88fc32556192496348979c3a326442488a10e5a147c70380690f9a183c9558897215a1ba43cc8fb91c9d3f7e7f987cd1fd6374c7ef92aa9fe718c43198d949fd71f443e68feb0c921b7c37492ab1c0d3fae72787cd0f4219847efc6e901a93f0e6ca8d911b521e8444b4fbf8fa21f3c0c183e50c52182c3248fbf1b1a36a43d0866117ba1bc46cc4fbf9bb61eac33086f11f7e49945ee8e0a9f7f2f747134ddb9bd21e7c33086f11bb53b3e7678dd71c261eac8b24ecf9c8a45949518e071d9e3efc3d58ddb97ba376a767c7ab1b1908ee119823a9d4f467c37292a71b424a046ca4e7b8c1e18346fe4e79a61a135c98a48df8c7e1f2446f80749c5318949f24899867a3fb244bc60f086647f2425c6330cbd21163d791f2907b0e941bb828f078a08e444048358ba20ec48c286cb1062483240ac3692825204e3618ce68c270e942e2917c8bd3032c8da45e5870e44122ecc5c50b3220a229bc3970b5a4f1a287c32126e10d561dc87ea85e7016421682f306aa143c0e99565252e04dc7c2450f85e610b43d9955487ef22647e18e9e86ab1ecc02c82f306aa10b4aaa8137027a3e7c95e8f6486ab1ebc02c867b05e610b4225843106aa4a5c44a8e9f20d6077c30984ff2a3e00f4958883d112e0fdc24284de86ab0bcc3d9842d06aa143c0ef955486ab1ebc17987b306aa10c4225906b20ea55ac753450f80b210c428781371f49143e3cc805905e61ecc1aa84ff0c26112c287803d054e4ac409b883510763ea473b86e511fe48ac0f2872f1dee3e3c2f487c88a1f10b432192c31cf10d5621684b9112a4a5c221957085e7143c1798537086e0d547ef81d320110d561aa845125fe39ea29bd00d03a64bfc7ef42f38a1e10b402c85e51fbe0114179813723363ea2179c50f0bca3f7c6088677085a011420585b109ee07940ef85d900b21ebc3cc843720d6212c7f982a70c2a205441a883b0dca23fc39785e9234e3e94409853705e6425a409c43720d6204c09e8f66902710b47f982a70c2a20547ef8045081613dc4094815a35642ac7674813906a20ec37288ff0e5e17a48d38f031f490bce2168fdf008a102c28482f31c5210dc70d45e580b2143c2169297026e3ea422883551ced176628783e5085a016433b87b30f5e190c1af87cf0fa2392c715860b08a210dc0c18185247a32bc70e8d851b5a4b6494b82a70efa35a416e89f48a1f2f742874035806a0834a3785d9102a179441e91aa8bb31f24a3788131089143e33b8059085a398c027840b081214242878491027e32bc65581370b2239dc2ef853705aa17627efcfdf087e11448324fdf9d4610dc74f4e63827e04f47314895912a419422190509f87112c8284c8f826e39da44cc431087e3a6244ac40f086e55ca425c3552049016642580590f6610b444c8e91087e40f494b889491330d5481e843717ba410a425c7b300b222647488355207a119c02281d3200201a431f8c8f1f36019c451884b0112079403581ab202a08c478e4c8f80b21ecc44c8e91008a3faa44cc7b3112a01643d98899207a116494b48fd8efa048244cc7b300ba23f444c900091fb01643d987af209219fc0e681c7202a3f7c30a802f267a42ac764489980b21ecc44c88050dca467c3d9872d0a3e48dc64c82d7045a04ac78e9281084e411a44cc89911461cb428f8fc32086323c47e4fc38e5a147c96788fd9e3a01cc09d91ed1ec1226631f805d1096226478e88fd202a32e40ec8fde997300bc0414c8fa60a4c3c764489980e6212c09d92371ec2063616b911280b31ecc81b87af209206347488c8f1132203401895690106017402c903d1f3619fc94b4895826a3e6a3fdc13b1ec106363d9818d03ca4052396c63f238d06363d99575208655a43d79049206e184c7e186770c861e640ef8fdf007a4864447889511321b9447f87fb0cfe19ec0e98cb92002081c0c690471f7e486c81e8065252e55ba0c6c6e50d0e437c0c687d3207a1cb499585e90f923c72abad5690f5e1ecc7e1903703be19ec7ef8cb9040e083476484a10d6e304c05e55698f6640dc321842d2ad155ce82b843120c955c681b81371f3d55be7d98f9b1efe00f4958556d85563d6aab5c071226d364e6c99082a7ef0e9c2e493f72a213f0e7e190489be737cc9dd55698862112c74892c32079559e2d48512aacb402421890048af3161c2bc8512aac7) (ReplayFast.packedGroup 6 0x486c24f812b1c461bc432a82c3058238f4698860d005a197492b93e08cab016c90d862907ca18cc95782d70fa216341b985830af61f340c186551c8246a47098bff0fea316615d8cd497ff2014189919f11da1cb4330851f0f321e4232ac05b24361f3c3e582bb19aa1fd418988ed01d6198471e879929b104ae24f8c371bb61344116863300b64abc0cd87cf0f96192432a8bff0fea323409580eb17ee0aec6678cd90de24ce4a6c4bf78c521f443e582c30326336425286b8825730dc0cd863300b64abc953849f1bb6192432a84d1045a2ffc646920f0fea0b5c3e688e5233e1cb428f87630ed204ac19f819306762fdc1338c58825732ec09582bb196532ee15d8cba991b016c3fa8cdd010600b469c82c105752ffe31987cf0f961f344028313233e23b439680d50dd2198432e87990ec618345ff8e468cab376c324864b254e1f3c3e58cfb1c32382c90786f11aa6195418988ed01d6198470a879917ff0b0ca6c465580e6016c3fa8083199600b404793411a51127e02d921b186e4a9c6ed84d1045a18cc32a88e511da0c4c3fa849f0c9619245ff8cfb1c32332c907808f24d6354a5ffcddb186e18cc953805b2436195447288ed06261fd424f8649233e4abc16b872d0a3e18cc033813b24a2358c69c8bff1a19127e8cf86291a0a335424f808f1c263df403380731ab9195602d921b1bb618a41f28c37033607740ea80010fa216343e783730b0615ec3e581830caa19248d48e13093a1ae44818d5b1c7a1ec4a6c46559bb619543258c8c8cab376c9838654991b376c268822d0f9a195437d80d4986f066c0ee8e3897ff01cc8a84bfd8f9e1f343c6878f0a3e0b5c0d54a438fee4cda485c75f1c9d05a62e881688357485c39641a5827e37b20cdcded027e00046574117981e1b0460540078fa21f3408b4001838a075c0ed8001085a0694003819b26a206aa44bc06119d106ae1b68367061610b402183710f9e160c3e685890a7a06ac3cb86290812192412d8897087a36e46ca8d531c260b743768233089e2ffc5fd8e0b09b615345fe4897887a375a0cdc007034a00040ed81c503be066c2c185890a8a0db41b3830b085a06ac21e930d1bae36546a98e19112e0b74293812f188e34a428887bc8bd7022c2f548978f3e1eac6f441ab887a11246f841a78dda39120d2c1df1c71066e0008071085a3f8a032c7d10f9a290a003c001085a52c2000c1df0002001c0328e0e800f00040ef8fbf0dca076c6ef81c51b3a075c6e080071ab2467c3e680690c7e326491b872d24361f2411682d7186e147c9118e2e80cb00040ef8fbf0dca076c6ef81c51b3a075c6e080071ab21f3c3e680651a0208c403087c9034e473c31582d719e638d2032c1df038a075c0ed80011b823efc3728ddf1b3a001c6ac842b19dd001e3e887cd00ca469c16e921b0c56069c6e98e2e80033efc37281db03ae07143e883670f9a0db400380010616066c31992a703561f3c2c187cd0b12352c672806b112e358c0d28d530a7a01a43cb921b0c92357244bc5830b121d7416f92650a7e06a46a982331e0235720d5c065234e483c0d5921b1bc637a41168ece833700040e28d4303b604dc6c64001838a075c0ed8fbf000e225c47390f7000218ac319819b1fe500060e281d703b63efc00386e50f9e1f34000890b254e06ac957822d05ae30dc646864f19e714e43cb4c8da33e1b9490d92af05ae06ac11692a70b1a1f3c2c1857b0f9a162464687970c9224448a34c8d8a3e105c4888cfa986f0b5c0ed8c37122233ca61bcfbf0dca473c4888d0c921700040e281d703b63efc003919f1216365420b851f191a30dc3e8837106ce1f343248ceb9f861b9a646cea722be33aa61bc1c51b2a3efc8cf82211b51242e0e281db1b1a075c7df8007112e239c87b804306ce0db40d2830d0336242c09e8d1a921701b413a841b0111066e0e283e700861f443e7857b0b12060c6ed860b1b22189c0cd8da5191a346c06d8f76834b0f9c3e8858d06e6160c2bd8183209100060e281d703b63efc003889711ce43dc37287d10b1a1f3c1b985830af61f340c18001034a30dc1f3864f0a7246a46ed87970c4e0b5c4858d9124323692485d2a7035208b44858cf72432342261bc1a5000207140eb81db1f7e001c44b88e721ee1b943e887cd186e01a46a38d891b3208cc7678e129b3306a416b89109b130dc41b3825b0c92376c6f8860f07ea13dc44692191a5244c470a4c37838a06940eb837106ce30dc12d86491b2a018c675806d0fa21f3c3e6818301a21b74010862319d930de6ca806301a633aa0d2c1c503ae076c7df80070dca069461b8d471b2a018c6754d47a54e01a467d4c3786da0d9c61b41a5834a33be1b68367038a076c61bc30d1211069661b81c503ae076c7df8007112e23a443086e500860dc41b38259034a33bc9538d0d05be33ca677cd8d19de366422f919a99df1bc47b941a5834a33ba61bc36d06ce07140ed830d03ae3efc00386e50fa20dc43e68c3704b22c6c67792a70466290c6824cef8fa21f3467582371486368261bc3e706da0d9c0e281db061a075c3e883710f9e060c488825b0c96188c3054a438c961b9a003c6e506ce0db46c48db10c663be46a38feb11ce43dc800830d1b960b7c8e79237035201846dc8cef1b62372c3d087cd000e36d422d8a43187e))) (q (ReplayFast.packedGroup 6 0x41c4932900a93e70f9482d86c10d8a27ca6a9c013004202e41f383e508da30cc69886030bea1ad41cd816d03ca35460f381df2aa608aa6a7cd4f097e25626a7d0411a971b044c64d398b5a2a0e2ea85e293a72a0c9ea89d2986730cc30185f50d6130ce1fb8d4b0bea180c35983e50b560fa425380b51a7224bc61989849a97180c2fa8d1f0d6134c630185f507ce0f946a3846b09ae34c46a5892f028630dc3e586b09a970f941f38d4708d611c469884d70c0617d400d8021029246e46a587cb186e001435a828302d9352e44a89849a8f0fdc4a84d438ba614ea69cca5f112a2672698c3e707ca13742354d298eb21f0268fc4d712a134762e9853c84df083413793429a370edc6f34d0d8b5a34262e985e2999f006c01080d084df518c13743f7999e0fda682c43f08aa112c8264d01886210f474b4cfb8716451267bc5f500263354a41838b03410fde1f283e707ed33ce2248e9c986f0fa41f58cf2912b16fc8868c3707ce33dc44a84311c3533de61b83e70862387244ac3e707d20f941f5889519e71784677c5df0b2130de1f383e5186e12e444a4ce9888610c474d4ce58726064c72690b8996732cc3fe4cdd85220e4c9da4ccf885a333a66cd539196133561c682832905333e00d80130111332e0bf81810ff1331e1c5889898b309ac8ab49ff8b4e21fc9c245bf8b7e31644ff4cbb9ff24e124ffc9ff12c931e61f383e509ba30f633e846a93ff31e44ff8972954b040c28c4a8f8e3e36ba4ffcaa513fe169c54785dc8b7f331c4ff8c370b4e0f9461e8ccb197623542df89729997332c4b245bf8b7e1772665cc3d198e27fc61b85a712e616fc2ee953d11a930f64ff85a70b7a30f42ee88d5103e23c41f285bd13fe169c61e85dd11aa32ec4b24c3d93fe30dc4b945bf87ce0fac2df85c10b862a3461e8a9a950f17045434cc792fe27fc61b856512e530de66385e1186d331e1f2905698c303a43fe4c3389ae30ca4ffc9ff12a12af62e08a9494cf0e9c1e449ff89720f941f3846b0cfa299c25c83e507ce11ac2368c6103ce077c4b984b902921f4c2fa80250026181c63c81050ea20b446198abd14da51744ff4c6189720f941f3867f08d530ce2d58c60957b25e425f895e94cf299c552d36f11a92a3e2e0895e94f315942a88abc94e70e2448793e294cf169c25c83e507ce11ac2ad8aa51866299c33c856514f1299e5398a6709962a3a539c4bd098a29ca53cca79097a2a5265dc81f121e34743fe4aa589720f941f3846b0aca2aac33c8aa5079a2a1a659d0d1270931e61f283eb0b5231e428a8c8d8e3e03a46d74c7987ca0facab34c6187d20f942538c5b8136377262cc4ff0a0236ba61bc3e51c06381c2ef90b498670fa41f283eb0b62144c253871f013618e25ffc4d91aa12fde3da8752908717bc2fc86b48feb0b7c11981a88fe3017401787f08fbf184432e4721870e1a162cc87d88cab011484d45ed8a2a4e4428b449f807a0fd223dc5ad2871110632788f4862714946b442bb871242fc9c2422f88b6476a032c22d00c900b690c90e70059069e03184ab25a5069633c8d5083371f3c3e6865105fe1e3a095c12b0d8a1b2c63c412b98ca1b0c63040078fa21f3c1f3952a80030004657800703860692075c7cf0f9a19441848796800f001c6d640538f9e1f348de40078002001c657402d8f4a463a003cc37033600b442190f70256014c61b802d0dca2394003844102562124189805b0fea18cc3e887cb1cf6197437481a701d608bc66c41a7986e00b437288e5000e1104319865d0dd247f43cc805b033607546e790e110920c4c3fa88a10e5a147c3e681a705761e44324833118b10aee3e887cb19ba08be1139288834f1f443e686dd17fa3902095c19b186e00b442483130dca239400384410256016c3fa890319b22fdc15d412b8c521f3c3e5822e800f00b437288e5108643dc61b8633033607543e787cb000e04ac31481a7045f0b0c3ac8511027634f20d3cddb0c520f943e8858d06e6160c2bd8183034e18341178dc71c2a114c37891a90cc21e7c7234007800e04ae0298e7b025611ec018844d0abe0fd223dc7a51bf904ae22a884a80a71f3c3e582c30c4e1d6427b8e070c1e1134923400789721f3c3e58053045e0b0ca6c812b0f32001c22a866080a718cc3e787cb00a60b0ca6c812b0f32001c32d40538c664c1ca368e15085a014a0d3c1a708a619743788fde834f1f442c683730b0615ec6de8e0b1c4a46a43258e271c461e6c376865a805b30dc22a802c800f1ba40d380071c3908be3068e25260e3852016cc37033600b41178e070062127a117c19b03aa30dc0168dcf045e11ec02d819b03aa30dc0168dcf11da0c4c3fa88e524364a9c268822d1bf233dc663808f0bda483c6a7807300ca3df46f845ed9bf21f443e68ecf1c0111ee0cd81d5186e00b46e7822f11da0c4c01893e0845f39ec02d921b0c664abc16b84d1045a197432f86e90f3217b4075865500620f74268826b045e016c90d8633255e05f49f08807062643dc6ba847b248d19563e787cd1c02246c6fc45ed8f9a035471e447b8f961f3439387230e4217b423d8685123e1f7c62d833b1865127e30787cf0f960b0c313875929b213dc3cc83f521ce212a016c19b03aa00b46e7412b8c521f3c3e582c30eb2144409d8d1e805b016c61b86330336) (q (ReplayFast.packedGroup 6 0xcbc8ac43eb8762204a1f4cf11298240b21f2c3b704f2436a0dcc1b907ca226c4b980130d4e17141f488d32122004c2df801b004203448bb89e287d335742ee43e58026226c4b986a7125d06e644d8940834b0a249ec40139136004c0b74025865e49e2009c3e9113630dc1f281a509420fa400981b9004a0e3c2dd815d021238c451943e987d6252c1f481b9071e06942fe80250036004c2dc84d901121284381870702ba51540848899067a445c0f843eb8c0625b21f4c89b12e6252c0dc9513034a12e41fb83e911aa243c1f584d912fe24d44c2838727aa4dac53643eb9382297c52d881b14a10fa62ee8abd150d0f9627081a4837317d43038143037216d485a889b12e6069449785bd09720f941f585dd11aa243c289871f07d126a61d9880a8c0f17d40d2889b186e13822fac5f5298628ca2fac94b034a006c00984d90112226c61b85b50bea181c1f283eb0a261454a49898d01fe1d4a4c6c28906824f2a1f4c935130a1664aa143e7872250ea0d2cd47131a226c4b983e907ca0f9c253918b13a616e42db81a5135127ce144870a87cf351c4f983e707ca30f24f9c013004202dc30185f50d6627cc519c89b1ab625ca4f9c391113650fc6a849d387d20f9453c84a6933b0e148c6498d913625cc4c69519131a226c30185f50d721ad461b83f70026008405f899d1da5263630185f5131a1ad24d0c3b721e12636144867d0b7e1c2a4b6c5f50d71252e30185f50d6506e63e586030bea1acc66783e70b7e0fdc0dc8a4d1a2225b470e41b983721f2c30185f517fe1ae20dccccf037207344a541b987ee16fc1f38d111c3a39140dc8dac92971f2c1af858306ce15ec2fa860712960f6c19d8bf692db12bc7224959819624ea4a5ca3313e516fe2df8895913625ca2dfc6bd1b4a26346de85bf12b236d44a545bf9b5225b41db88951b7a38ac2ed9263131a170c6d285bf0d7a268461b838f125e3fb42ee8cf12326274a6decda51ab936e6084815c9a8b3514a9b498d92da16fc4c64ab187162ac26dac5972a4136c61d68ce69b5325b42df86030bfa1b9a44ac6fb12d906962ac81a5112936964b686a70d4616fc4c68985214e247c48785990fb20e1c49a4da1a9be4fb26cec3a50e9129e630185f514f21ad2678c0250c0e535a56fc28319e11a7e1c2869e957b17742ac8abc92db180c2fe896d0db9274e46988d52116243c9f689d315bd36661c783da9b2b09e468d4a798b6e1aca4d0c9a12a5125b644d897312da0f9c1f58a790bae14ec44d897312da0f9c012801b07d629e429e8789024136461be93e29b1b0ddc19293709aeb54dc849944292db33844a583b9281225b268fc979098a257a309c59b06f6184a67bd55f0996556a46bc8ab11ad16fe2df8ce187863d0256ac3bf1a3d29f6a7c88d4936712f42ee48959366225456a49658d7a12c2497c5990b2e29f22dfc5bf129624bc4c285db128330dc0b7492f9ab6257c4a0895905123354716893519c224ba4a0ccf709b225944a0838b1ae933de00d801301120a241a0867b19ee07ca4b2c01307d20f9401089650b621a9c25380b71b130e3c6bac2892905259614f87d30bea009400986070eb204244b280f10e563da26b1c3af14a916fe2df8d5d0f9a24bc0a185b9216a175c4b6c55112d916fe6ae86a312be13042df89849abb35744ac4cfb865e33ea6aec4bd12bd26862cd85971341356e2b2897e9aa324ec6a886af126a30dc4bc82690bd2257a6a8cc37182616ec1ce81430f96180c2fa80250c0e1ad41418d5102ba02441138d5b1aba515414e837507a2006c2fe91170026490c8fd4d5d87ca0fac28a94e89ab70e742dd815d044e050c6ac83d122fd35666ec83da9aa330dc30185f50d6a0a0c1ce83e707ca05546a38d5909c235442354d5987ce0f94270846c986f0a2460986a5073a16ec61b815d292625cc2fe8d591fda0f6c1da8d470cfa47ea6accc130d4a0e742dd8c3702ba1a8c0a187cb004a004c1e882c5021251449ec85f507ee180c1f383e5004203741ba82051ab219f423584712496333c0e7825c9ab3159452d4d53897e11e49a64d4f9eb63d642558ede9a970c941e442e383ee032c1714d31897e4f2268fc6d704bd31e68509442986f004c01086a30d4a02ea619c39d02b92ac61978f4895570df46c54a9587162a5218ec28f063a1d8c99a4aa186fa42ea54dd0bd029d2a56148832f059d2a361be8f7a948f0ed4185499d933a291c05189c082c7030c0b14a33946642d41ae87db07ca380c0a183eb0a2613fc4d4cab1112a26a2519c3e51c0e00046c2803d07ce38741f583f71136144c90c84ff111e2944550919f0aca1544555872d1b5a37dc33f81cf08e127ce1f483eb1c92392c2c849e392be461449d489b9a8e31e444d495181963cda44dc95f07ee226c68f8979097234c430185f512a2278c13286b504ee0a0c213894b0d9a4f0c4c64951913630cc3e58c3691370fdc4a88c3311360f942d683e9094e008400986af016e34c433f83eb0f96050c2c885d302d625fc4a5893512da0de46c549e38036004c8eb800491370fdc4a88c330b5a178c66785d30c0617f469c86dd1a6217d41f383e508da354c0b58c13250a1ad433f81e503ce074c0ef820704ba08744bc89f3153628cc54a8a8d13c609ac44d49f39a720fdc1f38d4f13e6029c25f8d4b20be) (ReplayFast.packedGroup 6 0x1dde3bb8892914701dc212489d8d0e192c11d489b8cf21eda3f4d45106b20d5c8b787e90da6182a44ac67b0e1521668508a8c90a7174c964484b8d12024c241401380262162423c01329c503d600980f49083004c429480d802652da269c01309a51cd600987348feb004c69547df80264ee23d1c01319f11e060098d608ed7004c6bc419d802606723a5c0130f01163e009858e8e5b004c45c46c78026521a349c013277d197e0098cfc8cb3004c6764647802633d231ec0132865182e00994228a8b004c34944fd80261d2a209c013221d0fc6009938e8627004c88f42ff8026474216fc013237d0aa6009918084eb004c468410d8026043211dc0130c15009e009802684430e2c6ac41ada25617e424141ab8bae1dd43f341a7887249740d341a9866645620cdc04723e9063e022840682f7036c956412ba13a433448041298fa21f2c30c86b0822f0c7c96b40eb800203ac6b88d7f0552345a075cd35054e0aac691409d80b632e2033c08900820572032c5a72a7d014e0958117180d001e03380651c72001c70e8053087e079c657406780ca38e4029809d0026014c0038e1d00ca38e4033817b0fa21f3c3e680eb1c8a190430c860b025229820bdc7b30a46393a094c51f0f9e1f343c6890b14ad03ae00986bd0346019471c80071c3a014c3e883710f9e0d9c3e681e31b9e096c119823b13b6303c3609125181502760e88dac80cf019471c80071c3a014c0008d8503a2079c6d68caf0e5a00bc451880d27c101960038e1d07be014c0008d8502f6160c3e685890c2210f40758e4500ca393c29d85230f3e31cc637841306721b043638659187101960758e45000e387421e80530f9a019c0cd8dad17fa17bc032879105ae0c0418981aa80cb001c70e80eb1c8a10f40008d850c2232a46e7863100a6147c39681e100ca00bc6574067887a18c40008d850c221e643d8865f1c96239c472913b233e027403392811a7a35a468880db060201cc42081271b5a147c0e7913d195d03ae0038e1d087a18c402987cf0b061f342c480eb1b5a1934094911b05fe073c3d88797195e392c28f913d243a240a094c0130f9e1f440038e1d01d636b48df864d030a10f432b8053062e160c3e585891c9e14ec291879f18e231bc3db87450e3e214c3128c2918ce381c27e8501272a0a3c19c8c3881d710f40008d850c2201a40758e4f28fe487411040eb80d200046c2843d0c6218443248bfd0f32212c0d688e505ae467c0d44065800236143e887cb113a228489d88ed11c21f7c10386e90d65001e0758e4f0b060d9c1b68589000e381c0328d690a7e149c2148dad062a0ba461c8449089638e496c8cae80cb001c0758e4f00ca4b7c71c4065800236147038617007a014c3e787cb0c5e1e7c224802d256e463c7258d3d11ce0b1487b849f09ee5052003c0eb000e194c3228e3900ca04a422a8caf031b01148cd412981d6001c329864500ca01ec6d6818d04ea32ba032ce4f1c721e7c6d6858306ce0db42c48d690a7e0c5429382e9188e04c403287b6800f03ac72780011b0a160c2c481291c7218440c7947f11ca1b940038d690a7e483c2148dac800f03ac094818f00f609d4657818d1b5a06143108006831b00046c28e4f1c721844a3f88e50dca18bc02d813b255e063469e427580f64a2a0c7c1291c7211542278caf17ba38aa094c7d10f9e18741f8912a81d7193c07592c3195d03ae94b81351ad1019696d8d3c80a737b4029813f195d014e6f683710b060d9c1b68589112a373c029806b00de01c40368d1104b236b470e8d69061608c416e87f51c9e15142948bfa80a7014c6d69119002606143e887cf0b061f342c480650a76194488d860b03a6187c3e040659c3a01940948ded01d6393c3d185231bde31ba094cded026e35a2032c013030a1f443e7843d086238e470386470c3a182a029cded112a01946b480531c3a226c0c74053802635a46f682dd06ce0db40d1830b0fa21f3c09480530c9e09d417986771426182a13ac1a3000207aa094c1a30002160c2c4853f22aa07aa032c1a3000237b444a8dcf06ce0db40328847119604a494b8e4f061a1e8c31e82df03d6004c3e887cf22aa191428f876b0e1e392c30d89430c1504a66f688951b9e019442488a103460d9c1b88e1d04ea04a4722825b11364a040698d10913710dc2188e2b17ba381a3fac0010f9e1f345fc8fd705e643ba13ac1a31bda160c1b3836d0b120c3429d8275027a34f2094c0690c7e068c3e8837106ce1f3432481a905ae04a40d5851f19d504a63248437087a10c47158e391c0e1bfc1798128835319243e787cd12361e5c28f8417087a0bcc71c406580ca387431f923719321f2416b822d12223442032d2971c9e18f416f87f5035201947224895912a079471c889b08924a2c703489b83ca38e444a8071087a387244ac8951136079471c489b9bda00046c286110c661eac32f88e711ca44ec37291911df234f495e8d68913317bc3c64895839636b240dc3251ae9204e077814c8c0f000c43d41538712028c0a9460386d20d6c16545fd801e481a2facdfb211a4612009c8950bb6004c0ba45bf86ee352a0dcc5d50fcd00861bd8a6680370ef43f64013837225e4009889b12e616fc00d80211a3e257c06891771276256436283af1e5e13842ec86af130900961da802487ef)))) (q (q (ReplayFast.packedGroup 6 0x3e12412c6bd07d208dc1198f0a84132ab41da92f51285042e43e80eb155a0edc1da83b9073e27245648a1f13ce271450240bf8e3e21f46098011003e2ab41ab87db0b6e02fc2c980232986042c1db83b507720e7c4df8209141a289c4f88a7f136e2acc1bf828f03ee4d5c05180f3103a32dc43a420980460044085820913ea27ec4c980a312425502104c37f0f8a08244d289e5143629a40fb882484130dfc3e281830412275c50a899503ee4d5c05180f3103a4d6c759420986fe1f140c1828f138a26444ef938101e6028c40e8eb304123ad24e2c28f0f8a52a44158764937f2ab41da83b9139e26f44df89c5131e4e04490d15b103921f638f8aad076a0ee41cf887d08f628844e789bd139626fc4e4876126ba52ac4904a2190fa2ab44bd871f08f60edc1da83b906ae28843ed85b31522170c561855914052b0e1bf872713ca34f450d4a91941a1c9c5594a219592287c4f38d4f140921f655683b7076a0ee461c8d5107720ed41db8387144221f43928a0d0ba24d7c48f890f0fb24e142cc899302d62b0a43eca21070e282443e8ad69443288439289f490fb27a40fb87c3073e1c94147887d124e37ec5484a7594ea27ea6a8cadb15a2282c51189ed1a9f0dfc2e88d3d83ee477a523c10f148d2ab66a785f70c122ab43e58d510ea634f47254d5186822ab41af83da9a9f2ab41af91629a931d845114d4786765162556c187031235241c88aac94eb1c9453a4aad9a8e0dd2553caa715a2282c3938aac954f2a9c5018723141135260018d4921912a9e392872b154d35261c7838b1a91352e99787d69a9324ac4c0893d0b4e4cbc9c24d478022006400f8143016e0012562c18703120e34001837495872b0c5028725158934f64bd89810e4a24f269ac3411bed28a619b8a2880530e3400881870306007c14380289a5703b44d24d23864a431a61bc5a909d2425c3d8853e981f0c641a24a29830a00640118189076a303c52348fd87764a62454d36f26e503ae45485f70022061c0118609031228a40b5810311fa1d6469183d907ae0f4c61b83750f9a03ac5068a031416264c1d985d1129a45ac0878111148e27d2691ca291a430d0468fc185002200640c1924328b123f60118011145205ac08188a9127a23f40b5898112d224ac2d38a5507660eac4c48777128533f62d38a5498cf13746ab4a47830a062452348fd8b52174c27488fd0bc633f428a4a299452258463385d3225e22a447e85e30c0a17fc2fb80191a3e44ac26b86b09a3f17fc00c84dd225523f62e9801900463ec447e885299fb17fc00c9142951f03b45474cf5833e05548c5481b86ee206a633cc67127933ae3b48bfe98cf251c45489810706206c4b44a89851e51a251ac28f26f128a65448011004613dc08485f70c1222a43ac8019127a33ac51d872b18ce28d479e81230efa157451483390cfe1ef251ac185021e044c51a83390a39319e00c80230242319c5084ceb930232a61d28ca91921319e0888f3c951303c449e4a498b52178a4a6c0ef01e2264a454ca49283a304c1ce8143127a16b40088023021205ac0ae82bd12c2251c1bb871f0b5a1f2c00c801f1152178c2e980d1129a206c544494d803217fc883832501e200446a787b51a66022452f894c91530c9407883770136181400f84b90bbe1284241859109ca25544ad859d08f2173c246930311520d4c9ac4a49927a0044011810319ea24ac4b0838119f216b43e5918d0aba152c40e909102da0e444b485d30bc633ac6338a4899d705b430285f7030e060c26b84dd0d6a08ac67583d3186e4322633c5cf230a461c49b8943066e319a67ac5ad0e7e145cab08cfd19e9345e26b85e299eb16b42fb80110e7e145c67a85190afe1024689c4dd0bc533f639f849d0a3133e6008801f016e1abc9924cf58c0a17dca28839b0d6933c67838f7899db043c9774ceb8022061c0c1801f02da02e41ec822a99d3304c23d816c999f1cfc84b4cb99bda4322657c38128b532a648c8c73911616fa637c5d7291930de00880190046050c6378103186e048463981111a9204f46894c738046006461b81210022050c6378103132a27d40768d21026e344a61bc365030a00640118189186d31be00880230312060c16682cb0e8e0412633c1850032008c0c483bb181e47ba623c1430f960e748644c3d910215ac77f4c39939626f439289cc986f0c2c607d4c706192ffe147948897fb1dcc3b6860a97f71d2c2864bf98f0a250255ec4bf27052a6e32292a4899b13345bf84c516ed133626684c117352a1e0d7915894f32eec5df876116ad29b612f86c704b129863b08bb294bf34146748a5b9a023a4a52bc015001602e2528c77d243d29368938164946716a41fc90ff0b0e1452509c74d1add278ea258bf31101276e849918493a7099c8d249c18c3643e24c2c10d0fd525fe3c2877f047525e61d3832b2712421401049739fde003c8cd496d86fa4e941e5495f874e16fa38ac3750e2a1f6a1aac5d506a925661bd8a9b0041252e28b8d5f0a25235e46b84889283175c3f3493b8b76304c45c94e4926b0caca21492f872e1f6a485c5d50b5a1fac08687ec91db553c8c248e186f60cac112d1ad2319086e10d822506e9234625f88f8919700c4223805b28cd197e2fc8333052217ec2f7865e9173518435586990475043632486870219) (q (ReplayFast.packedGroup 6 0x1cd6199873486d7099c1b5421b8002086a409c5a11025054e2d28152953b10fc6804a918c362fda40ac361102917a613485e891970e5c4654a298b523422513c5b3199d288e1c6917a87ef0ed41fb484b8b524db20bdc04702f5211630d88448ed70d8c3b5449b8936212a510c45f257d0afe15f8157020d083e1bf820e85b308f416c423f875208fa505c7cb1bfd28260a18d9e89470d1c25142ed86320bb239ac3bb0e690dae1d18dcc85270dac1494a03875652ba0cec33303390ad600082b493e30ed46d349e9875634b24ebc28928751dae1b8876a934b175c4bf87ea930b175c1c883b9104b26148ba47d98772502236fc3470a1d127e27685148217288430285ff030a0994085849f071a000c4e487d90d4a1b7c49b9495046309944128f370462403a3ecc9a513ae1f640b58a2912de15944bd47d982d624dc4a1898102220ea44b785990b8a0594415893d121e0e0c3ec49d784ca0e340c381830456269405a80031392280c4f489d704ca061c0c1838d045602d40c2801f24aa52544db83d1142236b41188d1093d306240c1801f067a54ba4ebc9d713e234fc4f44a038312060c00f832f2a5d27260c381890f9a0ee41ba49a5930209940c38183071a08ac04d8ddd1255127e0858a21128e26941cf89c90d4a1a9c0c280110032060c132898112aa0df42d187d9093e246444583c9062e02240f449a5934a272649b826b12e926ee3e5949a934b1a94353895504ca000c0c38189134a0dd41cc9290934b1f3400389c9093f09944c0837d0b4619f43ec945912320c5c692410b944206140c3801903060994085838d1a36474c115410b928e288413283c3093e042c501929107320c5c19583251a3e06240c18a09227e03fc165410b893e0c5c1e18149021626ec4d2898093770f0c19289ba82171a94085449fa526099494c82650c0a17dc1e18a0325220e640c38183045602d4358849f030a0eec513837d06ee2b6c5118a0b1a7e36ec5684a878b4636dc4414a039256311c1dd83bf128626240ba8d3f140529fe1df837494d30e9c15d4a27830a510c43e888314fe2b6c4878d9090fb21f4a214a2184ca0ba250fd269046e4fb250dc33f01d5263e1bc837b131d232e0c4818327b9185e30b88ca93ab0cc44ea4a158b4a54fa508cac5017d28161d2949d1a15280e4e5897a93f70cac69f8943077624dc371c26b0dc64fba4fac319051e0ac224fc185030e127a4f6c37b1b25279e0c4818324f927962d685e293bf424467649d59a7e28424e7c681011254224e4c3a7074627c2085c011003e272408586af0171273637d870704b9272e29b80ea9393061c0c182651392042c1cd822a9393061c0c18391045602fa4e2c59912d9184e2628612937f1b0425f88f6937b0dec2d2814e8de71bcc9f649bba52227da24fc3bf093d26de0c4818307260b2a4a6c71f129926be9f985e292d32b6c4b48900934b0e4c4c941a78956069a4cac331150d264e0c4818313230b3464682ca92d3352456849298baa2242490c7890a7d23f62ea940290fb2204848908b069521b61be832718f223323d6c5c5230d18d68e083c8844b0dec112434ba4d24ad49f642e985d218d41988943126202fc4a3834b0e3e21b44c08a8d1102220c848890f0f5a550a436c2e90c6a0cfc4bd834b0e9a157c4b04635817e0d2c174886d0c6a21f44bd46358bee18243cc87530686311c1de83bb131224dc2fa895a893f1b5c12d434b91fa25ec24f83a511fa0ba405f886d12520d0c4c8817512420e9418b834b1aea25a21a5c93d0b6a4f949b685d302ae264c4c086350695264e0a181870f96311c8fb82f72a95264624f82e9062e2642494c86d093e0ba418b839512520e944c8c9611ea6304c4c0494d81d24f92494c189030603fc169492186ee0de44de48fd85d20cfc0758339062e02fc4a3894302ee25bc1d08c1319c6260243ec0eb02e921b605f816c8f5b15ac8c347518bfe17dc0c280110032060c044868103d91ca61ca951a8d9325346958a028c6b23f4a8242e9817e0ba44a3449f817e251a174cd1f05d20cac4bd42e99a3e0ba44bd94fb28b202fc0c280110032060c044867d08ce1184085901120263f247fd86170c7e01a42af855725ca127a174d4fb0022006494642098b7630ca085c947126209b44ba40bf9a422ab41dc8989017e0cec0c18aad06ae02fc0c482cb01d20b3438f810b073e17dc3048d470cae08243a880ff0ba20ba45688daf135d0ba63b087ad0fc10826a7d80bf1a8e060c556835703120b2c166860907720ed42ff878f00220064011874d024204140b5808908c225bc2a08a9c82172ab41da8942817f02fc55683b9131102fe05f8aad076e042c6908aad076a0e7c4a187c512f624f4498876110d9042e4dd83b5076e275c4ea87c50032008c0908111021605e641592ee82170ed41db89d706360a3c1bf839f10ca1fe466b83d11f0d02fe55683b7076a0ee41cf80bf0216273456d8a0b144627144f6410b82162ab41db83b507720e7c3e185c502f228344e78a2713e20e0c0fb828f0ff220ac8c34179955a0edc0bc89d5076a0edc4eb801900460484088831b07a23e6a0bcc10b0b8a21f43cc8aad076a0e7c0bc8019004608243f093ed0e1e18d4364893d0e520484174892911921544a8742e9830a24847fe82e91f1d24860c282330222) (ReplayFast.packedGroup 6 0x45e44bb86c1131524ee1de85f6926f135c4ab48b78b9e032c1ef83e1097212cc45b88332309242e4c194c312c523d60aa94bf021122e61dd81af04b621f41b483170545227614281931fad211e65f909f17fd21061f083e3109920961dd9400901b16c46d7909d01d2245c7f892e28feb1a5c00f47e98cf2136423a47df86360c7c6104105808e51ac08247a384ee1e5232fc49d1a810f1e1bc83c68b6f0ee41c885b70cbd184e13686128ea7149c2918f928ea304f472e474b874e271239acf930a463e62396c72d01da03c45ec472d979a03bc61342ab85563d340c846c98c3e1a2400f465b8c22196a008c01118711ace0088ad68d2700443f4465f8022209232cc0111309191e00889a48c7b00445fd460b80222272304c01112fd0436008810c8c0b004445c45ff802224ea2fbc0111215163e008865e8883004422040138022004a2a2c0111a6d146e008884681eb004407a44fd80222102269c0111019104e00884d287e3004439a43d780221fd2189c0110fbd0ba600887a2833b00440ce42d980221d2a154c011141509d6008858e84770044396418980221a4a0c3c0110cb1061600886468307004431e410b8022182a075c0110a89033e00884fc817f004420940b980220fc205bc0110625029e00888f4804f00441544023802209d200fc011047500660138011802205bc05b8183030e0ba41cc822b02aa00440858019004605d49ec8dcf1eaa048416c8f8f07a204bc80a4011821602dc17481870032008c0c4818300221a941cd89cb0456000c4dd801f128e25ec4ba89fb13120f5c0909313128500a62e99106803f05ac67c4011816e0ba4008801f02d600a200fc947003e03ac00880b705d21a9c4ad89810216029c85086b2814f52ec8d185a314e9007e008810b016e0ba40c28189030636ec1c986a7014e0c5c198801f05a61c7c05c80bf068a2204441908b121e468c4b440bf867628e44ea8a3e817302dc17480110d4e029c19d895a803f02dc1748011030e1a9c85c801f24a9029e0c380b705d242e400f9255136d00464e480b705d2081c2ff85f7030a00440118609030602fc28d80a703d207b4340842d019e1d4c05c40cf830a060c05b80a703d20ba405f851b25221812053c0b705d202fc28d9291014e033c302c33b128d146e30285f707a702d435840cf8bee18244e48753016e02fc3a8842d014e0ba41038011004602e600f80b92522040c24285ab128e0f4450884a50b12146c36440bf816e0ba40c38183017e42e4115839925220f4c4b040a7939202dc17485ff0bee06140c3818303d61a0423380a7017e08ac1cc816c814f27242ff85f7016e06140c181eb0d0210b430280a70d6217dc3048753016e0ba410380110046121405a8aa50d91029e4e485ff0bee02dc0c2818303d61a04216810b05d2081c3028609136e1ac40aa84852522251c92d80cf126e3bec0538f0c939302dc17486050bee061c011818901d6286c65e89b721721d1c6be495b928e175494885af0bc602dc0c280110032060c26e80890e0607b249bc95b019624da1e9ca3b01d60f4c4fb46c98bee18243a980110046040c0c186c9154e3d2c0538f62817f02dc0c3818324ee02fa4ccc9db22ad264e8c39093210125463628950931f0ddc502496f814636ac6584961a522266249ec3a10ad924c62d1896c82ef174c44840b7816e09fc0bb46b3868a54441928a0c82ef02dc13b81770c0a17dc35940b7816e0a0c4b7492ba10204446cb43d78f9a0ef486443d3a3ba28e216cc14307324322105c5a91a2502de0bb86050bfe17dc0c28609019e25bc1ec83d307ae263c4c08931126e1f0c1c383af016e27244b090c9131236b416c823d1286291c5ef40b78f8624c40088183003e050c6c18deb016e24ac66f8993041624f24c7cd0f1a2243224b7c17704ca26044a38937199e455a4aad08b212217444aa816492c30f4c1eb8cb892ab4ea4480417782ee0f4c4a3895512f60cac1328345110242444b083bb196e24da4b0c17707a609944a3895512f60cac1a2888102da42441cf81850032008c4a181210eca04444c4816118260efc7cd8f85126e0d0c11e82c51f5e082437e94bc92ab05dc1e989cb02e905de0bb83d9188e05b2465c5d326d105de465898f12ea311c49582650022007c4f383d707360e5c4a38931016e24f41a288831112207c4568cb1270225544b0817712de17fc2fb80110032008c0818a33139d25be4b7854f079a256a4f3c7cb219237ac465c98f12ea232c4a3827d050624dc49885e912b5232e18b8c47030a00440c481830786338c4f388cb072e0b343a680c112f60c2c1908942931f311c132827f05120a144a3898f19ae0c5c132827f0512311c1428947131e335c00880230312060c67189e7072e0b343a6810499c7251c192893c99af251c49b83a3078a333e4409091196f46144ad4177939605da61ec37d022d30e61c884d298671a1c3854bfd83e2010c0f5400980be022c0044219843202ea5fbc29727e920fe288883e95b71904990414b8b0215fc8c5814b033d2b5e2d9873f0d3a1a443ed87b706b219948ea823a95a319dc9c94ac98b4611e42b942f38f760bcc3e04ac5801e002c0934ac3874a1d2461e856c8fd32ff439f87e895670dec44088832122207c6428131029d2ab61dd8369053229b2176c37705d9))) (q (ReplayFast.packedGroup 6 0x5ec4a7897d12ba130c4bf898b0eee25141d0817b129e257426183df07c2268c2e7848b230e262c41785d510fd26d62e8899292ff1734245c3df07c225fa1a4c349091625da4d8c423084a17bc0058408935b1024425493980f644aa245c48b0baa500c0bd8938934f15742aa8a9e9273253c1d2895d127212ec46549a392ba232c49c448b8916262a457c37713c5122e24588ae92f7028c98149658b4a32ba245c7c5091625ec0bd86a50ba2253c49989a3283a25924d1c3e307c2268c496448b92f6262c0bd894f0916197e25d895c8917197c4528881134e0f0c1ee83e10916026c0b683a70fe616fc49f465f8f8a269c1f183e10cbd269e2d18982933f15542b38aba932f193c900497b92c625d60bd89618aba253a45ac5af0286174c609861f0d2218240dc86d30216033c389849b09063f4c10448af869225da32fc5d110f10d264b0859d12c60d242e888b5115e121432f941d02f6253c4b2c56712f925861ee83490f8a0f841f185d110f222944b08488916b0f8c1f08974915f0d241d288b5152d0d264b08965130625ec4b09291074a0d244c58567132d0d26948839d12c20e940bd83dd07be14dca0e8c130e620d2430f90510c1622bc0dc81ab26e922be1ee83e1141e2ad42ce848918e622ba4cbc39d128e2a4c46589ea92f725844b29291074a05ec5318a5d073a251c4ee88cb149525961ee83e1135925860bd84c98992253a45ac3df07c212fc2e688b52719256e25f84b0926f1f141f183e10b9a2582490c3dd07c227fa465c0cb126d21fe3ff896527f1197e43f817b1196197c49089b512b626e469c86e909bd256e374897a924324844cf83a50b4a23644d3895b132d269e3e28caf141d267e374817b09be34e2490c9c5134e17540bd8a5d06f6267c2aa8ad3157e1ddc2748a25063e24824d3c9970f8a2b724cfc37b1b160cac55f84e91241197e32f85cf02f6292c2ae8a848cbf05ec4cf865f133615744d3465f82f60f741f183e10b4a260c69c84b90cbe3814463499f82f60f741f183e1133e266c4d389b9099216743e288c6933f265c3e2898a932f16941bd83a507c60f8443b88791392222440e9443025e053a465c87f14f6267c4658a6b02f6157452248cb86f6232c2e78a6491970e944d883cb1102424484583a502ca043c4cb9537230e174c90a88cb0f12285a4d8c26b13c209b44e1839b128e2a047e28117142d251e1df85f690ff251c1be817b07ba0f844d8899b133e4f8c264887e936305ec1f183e12832173c5258a6507ba0f8426489fe935b0df42d189ac9007222c40193cd078926b643f93e2916f174c406c5af0bc515e61fc880d0e3e15e462d918a891f22ac24742259292008c4c5417b82f60f7c1f082251a7212e426b895712ba173c45b8939077e4fec2fb86bd073a0e6c258892d126653e445949a5873a17da49bc3df07c2173c8918166844b08944c5490b829205b2112c225126e242c4ae4997901629ba485c17b0b5a178c2e9822512d6255c3578933121625241bc92dd0d4625da485c5d107661f140bd87d302d624b408991cd139225f42d0890a844b05ec2d689970bc6174c112896a9347169476d8cb0844b17441d987c5022608944e485a50b3a24b4a0e8962932f13744b4c95d12ee17441ef83e112d125fe45a932292f717441ef83e1134626b44b4c4bf276e22d636088b4873f0cac01042258aae25f20bdc17b09ae255c0bd84b9130625ec2e7895c82f708940bd8983073e16a42f185d513150e7e3e183e307c225a41cf8a9f1356167c478881d10f2173c545439f8f860f8c1f085cb0226152c55a89a70b4e155c43c89c9155220741d58777073d25a63e185af02d6178c2de85d5156a2b04520859f02260e944e4417b844a05ec089896a82f717441d987dd044a260c3e183e307be4bbc4e4882d1062164c2d385a30b3e230c49285e30afe16040bd8997139e4e24295875d134a25fc4cf8969136226b41fc87430e6619e43f4860b0e1607843df49a58ba24bbc41688c3044a260c3e183b31392169c2d185930bc615fc2c08997139e272c4188925271205ac67a89a5145d273e4d58cf514dd272e1f183df0ed214aa0bdc3df1f4a260c3e185d1076627242c985e30b0215fc9778831124a168c2d38225024a265c4e589ab133e4e241fc819f231626c47db817a9397265c16b92ef106224944c187c30ba20ecc4e485a3044a05ac1d983dd07be41441fc8a6f145e4e244d2c81b14ee26944fe499793061f0c2e883b31392167c4b142258ba6178c2d785930aee28a44c18225132e173c542855f1525265e3e183e307c221e42b9881d1066461c1cf9189132e269c55a87fd02624bba4cbc7c307c60f8443c881d11e2157c4d842258ba6260c3e183e307c208944ad88790ae620744199187073e1df429f810f25de2ad447889b8873f265c4788a1c844b174c4c187c323121f64a048775073e14fc08789c90b9e28c44d18a8514320c7c11249c987c60f842b9883302c927162e78a969243510c4409091074a29348c3810f124228924dbc0ff27c926964ec8cff142d232e5408a6f11964eea4c4c37d288526161958f52930316ac68b497f93724edc4d1497b8f860f741f183e10b46231a4bac5a3283125a64cf9273134d25869b2938c92b7173c2e88a98928f169c2d1899e92870f7c1f084b10d7a) (q (ReplayFast.packedGroup 6 0xf841a7848b07ba05c411284a30b362abc2ac854715a60f7c55f448b82e2089424587c30a9a25ac0b88abf07ba0894251859b07bf12dc45883de8a9b1544112448b844a154425183e107c608942cd85c510ee245c2a6848b0e3e42742b9888b10660f740b88abf0ac20dec1d283c9190a0cac0878c6f15a515860b884a307c20f8c112859b0b8a21dc48b854d09161c7c84e8abf09d2210446a83dd096e2b4c2b08a5d033e15e22a6c4a3044a17142cd83e107c615cc41383dd02e203a445990830aa2159425b8ad28917146425183e107c608942cd85c510ee245c0b89385091629ec1fc929514ba13a42a68abe8917128c1f083e3044a166c2e28877122e4e1442088d502e2122a2bcca7b091726cc54b43dd82e208942e2848b0946166c1f183e115ba0d3e3e18389275505c62bc817109d216cc1a785d7286e0f743ed87370d2625045fc86cc8d270434305853a87bb175c1ab835d0fda50bc323434f82e216cc2bc82250b8a122c3498ad90ac2298c1a780e91b462a04245822512ee235c567434f8946122c46c8a0f070216cc112859b07ba0f8c1f0814f103a207c43c8883069e381469d94490a2250e452046938946122c0b888d9141e0e0427b85790fa60894a618a270d66514452080e907360e946c9826d13a105ee312840482e3128c0a4817b02e2122c1128945129d15e611286e10af208944ab82250aa2530c245822509462b0451b94510d260e6c55b89c70c262a2a2bcc5650449122e11285c30946166c1f183e1285623542ee84b90aca158c245894f14b22a4c4d983cd14ee2b2c2bc86a315a5122e1d9848a926f1df4012448b844a128c2cd83e307c21f142e185630ab6252443b89170916293ca61938514b9122e1f183e1044a128c2e1859b0f8a15444a48877122e4e1424586e129862afa245c4a3044a166c2a8897d104e32fc2ad8969091624fc49b856312aa2a143a38a00927f2adc5038a7115461d1c941448b92d20f8c1f08225094650ac48f85c30fc21d742cd87c50ac625f44138cbf10ee245c374899f0e3e427449f848a92d30f8c1f08225094650ac48f85c30fc21d742cd87c50ac6156c4be8827197e252443b891712d2267c38f909d127e293ca618a5c927f25241f183e1044a128ca15891f0b861f843ae91e9067a24fa4cfc2250946166c2b1897d104e32fc4a487bb0f6e0cf433c89f89293252411284a307c60f84a15897d104e220c1bd83a7079204f48414977894608942cd83dd07c21a944bb498b8722146a4c1c747152925f625182250b360f8c1f087c50b8615ca4bbc9d1014632c4247c48f10450f7e1ef8acc8d672ad456e8acf0d661a7434889638ef21dbc00f48b389460f8c1f088b292bb16cc3ed83590d521a5c16c863d23aa0f5a496c37b0236172c52648cb89de35ca366c7cd0fda1b341ab82a9a53e0aa2251c4a3044907f60ff81fd269d128e251892c918f1d2446588808947128c2ad89628bff06ac32585fe8dc3156c2a88a9e8bff0e740d5841303061a1c2ff40b18c12191c4a083bf0c961b82055c0ab01620062458ca97098a22c446386bd1ada27ba251c95d094650744c148d787ba0f842cb84cb11ae2f924b5c56515a525762b2897c92af154455d494f8ab6159455449458ab6154455a87d9153d250e19289888947128c4a148b1879a22c44a249438aca05ec0ba898b12fa15443ec896a8947154425185c30b321f0c1f183e1076621e442688d3123e20ac2ee87e3133e49a2251c5630ab615942e185990f860f8c1f084a31dfa1772251c963094612e4274895d097a25f44a7897712ae4a0c1fc8cf50e661d0ca108942933f12b4545497b876a25d61c789d692e3304c34880270da62fe24b0c5bb09d21d3407f851692ab29945429283149512de55f87d914790f7e2eb817b158e0f7c1f0940303562a5c4f783a50d7a170406584b72242059a4a2c3df07c2170425849338da606aa465c1af12a9128e262895c85df128c177465f8dae51ea206c2bd0412013c310840c8917294c52286a314b90d2602293ac844b25c40bdc975044a0d242458a3702f61554515448b891605ac4c580231306089432f896a918309e4558465f86aa1d742e587c307c60f7c1f081130a56230442685a71259122e112834902f6122c5158555146d122e32f822502f605ac245465f8cbe232c112817b128a24cc4d38a4e928b08940bd899f14b124cea6189330b4e260a499c7c5044a0f8c1f085d107662134415880b12d5232e2ab822512d5231e1d788ca8cbf0d244a444c9a7da12b49344225869225240b584c90cbe0894463892d07ba0f844ff85a507c60f844c5898312ee1f1435285d112f624ca463d1891289089632f84c9125a169424283dd07c60f8411287c50ba2231a32fc4c902f6197a4a2c17b128a197e32f894e928b25dc47e89450756268a4a1c47d003d24860f783d903d913262e989571e8a05ec264896112c5132625c85d3112224842b384c8924305ec4a744c982d624b44be895d2986173c4a184c9130522ce3fe85a71db513264a688b2844b0d240bd8957125a08942648921130526e67ed8680869305ec1a4894e929b243c40f87fd129a42721a4c567069126ae2e9921493370a44151497f86562622245c9ab0aaa266a1a4c48b069205ec4a789571122174c2aa896a90ff001c2c8448b92ee) (ReplayFast.packedGroup 6 0x20ac78887f907b20a3447941f9811a0994359909103f10a8e19d89a083f333ec0a8d18716a902365db808d164e17d45cb411982e20e242d387fd02a24f8c06c8033101d03361c5829111e60f72046cbb705a6099408c808d167e07e4586837f019a2ec4136854d16d103360468b3f03f22c341bf80cd04ca0f7c5b482a316aa0c6443e81a303660bb40c18a60854706bc151887d064e2eca1efcb3f161a0dfc2a641f9811a2cfc06686a51762216c49f83de811b03340468b0d03f22ec413688b316d107e60468b0d019a0e742e88e31176607e45b4837910a215845aa408d8f9603340a1887b0af22d545b486a517620c7c0464119976e0b4c0668265176a128c58683870ab22cfc08c8bb104da2da41c783b727fe2d549cb943f176504665868559167e0e1c06682650ba20f845b4811917660c9c40b887d035e2d5208cc38704ca0464151c5d107660ce445c82a30d7a0da43f18795124a030c418926887c32cfc0b58baf0b320f8440cc3b712e915660668559176209b45b4884107bd15662e8855916d220645d9881716aa21461488331054520662ac8b69070e0cfc4cd811889472ed45db82d3019a128c59f838310322ec4428885b96d23f14046831916a9214643b816b0b322eba40ccbb5176e0b4c2518b3f0706033440c8b691f8a046240cc85107bd128e2e8857916d2128c5d988171f8a2d5240bc37d0ac34d7c842850e894715e45b4837d019a050c0ce8119822e2d52066c26515e6128c5b48561176a03342b08bb50736046459f84a316d22bcc13286af1716169440b8ba328a21a945d98bb1064e023240bc0f32702256440e83170632205a08cc561176a2bcc2518b6904ca0464066cb0d04da2ec440c83b317ae32c405180cd062e207440bc2a116a9046608c8af28ac32bcc2518b6906f60994359909121160d2c0d78b551ba24e12251caf304ca15845da84a315e62cfc1c0854d876e4ffc1f3854c89472bcc2b08bb507220edc13284a28e973d0c5d74561876e09941c48561167e1acc1738b5523ba2ecc19b82a08d6724349c24561876e09941c584a38ac20f6a169cbb705a61acc4318b6909462ed42e883b3167e0ddc1e5888121161f8c35e87e1212249a40618889115a1d2c5d7885b102e2ecc3b0941b16a9205e3518b8b283a2e8c206827f18ce40741f78b7a8e970ddc42d86a31716165c40b44a3967e2da43a58baf0ba20ecc1bb83cb1102422c3f1909124d2220c4878945094624c45c54945967e2da41bb8b0d27aa2e2c5cb92dd095a2ec426d827f2051218e4318bb6927f0edc2e881fb04f21abc6f28b8b11a62f92431c27d27fe218a458c0f7033d21de1db81fb04f2379491a43e19766233448783e090c72d54092931290a30a042cc83b70ba207ec3538de51716234c40bc9b3172d1ace1698b3f176e0ecc57983810d662da440b8bb510a2216e4318bb090a30ecc3528b0d29d620663518b8a902f169c4b646b395e60b4c59f8bb70d662ed42cd8bb3167e280c45846b3a7a22c3440c85a7076e17441d9828101da477465f916b176620740888de516aa0d6ca2a459b872250fa2a6cbb3272e2d52169cbb70ba20ecc3598143072a21dc5d7854d176a1f2c29b8bb31a7e2d541dd829110f646dc1ba8b0d03ea08040b58b69102e0cac1bc88811106216c9548a4d2116214406186bd021e1f843ae90cb037a06ec06780f505a6062c98c454d8ba20ecc0b58b692a220df408b888111062d54848908b121e0eec14892ef0fc231f4087875d062e166c18a8bb303763d4c5d187f325fa02ac2a648778d662edc2ed8877176a22cc0ba48d793262d52459ce31176634fc458d3ff16a907e60fc8fec90ef21043a58b68908315e45868721121a243c84883dd0eca2d52370ccc71e091ace5db8af302322c341c28f43175e1b845da86b3176221045b48863a1122e5a420c537176623645d18d3f231a2d5440f83dc8d671b845da8119161a0ecc2ac86a30d651b8608c8b0d0dc22da42ac88199762233c486908b276e2e5a2acc38b198e15647f646e18b4e0ecc4b641f9865e07e235fca7d17c91ace5c594eb16d1166e199833d16aa264c5b4457984f2496c2b0c33d0ab30cbc5d981f99a7e2d5208cc1fb1f8a09dc85c8b55013637745da86af171603345b4833b24b503362d283b3142a218ca8a408d845a0e94132826d161a3f140fd8b55011a2cfc85c809b019a2bcc50a82bb17161abc5da40cd84da2c340fd8265045a3f145aa808d167e42e42e880b51716045c8c3837d21222ed446980cd17ca2eba046c5d10f8a0e941bb828f2552510c52686bf0d82220408c909110ea023493440cd8d4a2ec43718b271f8a2d5408b8d3f06ee2ecc29b8b3e811b0234066881903f1122e1cc848b176a1a9449d894718262ec45aa8b2704d60494088831f1ace3e6c41e8f8f167e088c162951a89170e941be848b17661ddc5aa8111063e12dc526448b89162cfc1be83a506563d4ca218ba31106340c487854da7c62e2a2a3c999172d122e1be854717660c9ca218883121e122a2a3c37d0eee2d5418c9443110242448c384b78b9e2e5a251d08b172e4c8c3538bb089171c948cb43e386ae31f21f0cb3f23ba2bcc441945f0aca2da41efc16b175d0f76415891f12024bbc3ae810f00490d3e1439454844b0dec7bd4171844a1714251859b07c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac5a249918ab615945d4497d8ab62e524bbc55b17591f7e19187de92eb0a4418a496b8d5a1a6c00f492b925600624b4c47f017d259e0fd8277045501fe308807e8573000415c495d9d4604ec7b549578aee13c46dc49558cd619d400f494f9f3604d4748494989de14fa4a2c1ad0b2124fe200955c92570bfc965419583f609dc0ca48ff80820822479c109003202a4104471d89de1c7246bc01d09e24d3a0cac399032902be05480ae8eaf1aac3ab48cd852e26ea464c0711f9d22e624186010bf21e3a459c1fb04f608aa458c41d08d922a617f8374913b0c6c544488980ee0062443c6010bf21e3243ecc1303061ed436a870a802f005c0058108825b04b47b045059da23b2c2828eba90ef135c1fc846c90c7432c0de878090b70e6ca2848418376432a06ec0dd04b120663558274815f02bc00c47738d561814a3083d70ee6556240bc76d07ad203e27688b08e2f1c5c07184f48fd31aac34c801e8f2b1b1455e474b864222a2177ca5723a5087e2cc85dd21e64f5210bc217043e0dd20b0c3a5063e04440b0882f105a424442b886f11020bba397c3a512551bde2e692a88dc31cbc47f86e082e71f3c8ae417182e6102a004c17100111b860b888c88db7137454146d7a582048a342d52d24d918f613e8613866a4f641ac88ee8bcf173c2b045d9871a0a1c9ec434f871a0d3a2bcc7c7286115861d5811101de45aa2acc5ab09ae2a0a2a7c46b0c9e34ca2a6c3f90fd1032613c80c88a8f0cec56f44b7863e3532251c29111e5033619780cc89170d047cd4025804a54d41fb43e183061bf41efc77303710f36415882d0ff221bca5942db8b9e0b6a1b5c39b0bed0bb633d889d0f7d0b6e36280cb230a448455e42bb8b8612f411fc479230a032c365937a83f352b48c34173801e13d20afc39303260a444c84151874e09ac8438cd081bb038406e4127874e0de46fd8267210d037603c812681930cf492d408d898a1792013c027175e171401380dd175d009e0af80c9004e0234011848b16d10376064802702be1a6435586af1716304c04686a5176216ec0a1839b0f9a2f9446a88a702a22c9c1df81fb13761c545cb83d7199a18f404d80dd0411057e579815f16d20dec1d2802701920e6c046874b0d4a251c5d88b2704d60f2c0b9888082bf0234064802302dd05460b988d2819312dc5da8027011a057c5d780c9091605ac5b440c995e605445b482bb176208fc59381f9011a0efc9968b970eba009c0fd808d077e0e941c4820712ce059c0b280c3018e032408c88830796099412c87a303462d541768b3f05a7316c85c423f84d6151a0a8caf3004e023411f8b2704f24dbc4158151230e2ecc5aa91dd15622cfa11fc23f15e505463bb815085772bcc04688fd164e08fe5cb820fa30a07e69b7882a82bf057c5da40c580be031408c4173a12246145cb4119903e243c08c415f804e02343e68f4302860e640af8b27077e07ec5cb837502e62da41be81f91762131488241f9877e1b5c13d85e721b61c64328818882e702341df80270732050c3e681fb06ea0a345cb859904f2288c18b817317620f3446988d527b6243c5aa887b28aa2cfc4668bb282e70efc3e683750bce2b540b9871905ee53320afc15f0b32009c5cb91852122234c4d986a71715057e5d88b97013f0ebc26280cb0bb1009e0468b0d004e027c5b483a506f2083c5da839d03f215bc2e28baf1276251c6098b55164e07dc133836b249a026c440820910ea08fc147815f024a2cfc18f82c51f3507e6013820f176a0e7404f8b69161a02340fc8baf1276251c5aa8b2704ce264a107c7c3161a027c5b48379074a009c04681f9175e16bc15d8bb104da1d242b68883110e167c48788fb17461f541078b270baa4fec35e86f70972178a107c1f706d6083c04d87f3167d0aee0fc8baf013e2da4586808d11fa0b4c59341f99e82027e046809f00462ebc013838f0ab63c14a288ba2813f009c0b58baf0b8a027c5d88b0d176a0e1c88284c5172d027e013838f011a2e5c2e7809f176a008c3518c13175e2e2c2cb89b311a642448c28b271fda179c3d88f04813f0234013809f164e23f45d788191e0905ce47e86e1175d027e5868387172e009c8c2882b121e05ac3428bae804f12dc15d8b69074a07e45798b0d011a259c0b98bb104da1d24a75888111062e2c848881f02ce059416d8b27013e2ebc4a393fb072e1b6436d8b3f27022e8c013895d11ad027e0b883a50e92220c40f826d0a9e184c4f6954101b2027c00442db961a05cc5d885e9172d05ce15d8b69161a02345cb82db164e23f40b942db874a099c55c9184857707e45798b0d011a008c5d785c50a9e0aec5d88b97079a235440f82db197e2cfa16dc8d9133a2e8a15dc023175e1a8c5c58b97196243d44d941f995e62c345da81f916d212dc2d383a50ada2ec404682d3164e23f45d782bb1566493215dc5a7074a15b45d8808d05a62c9c36b87c3070a0994359909102ce05940618ad5283607d45aa887505b60aea169c2670a8d07e65798b0d176a169c25b81f929ba2cfa0fccaf319b22e2c04681f905a62ec446789171bba200404d87fd01d20f7c5d791790d7a2e5c867899d09862e8c5198b7a87bf233c48b88ad0b4e0f345cb42d395e602345cb82d3164e23f40b742d387161f0c1c2822d075e07dc8c280cb01a6) (ReplayFast.packedGroup 6 0x60c3bc90e8846b2c342cb82350b2e170c2ee88d321222b2c93442bb8b2e0aea11ac0d30bb62b3c79984e10e0e1bec7888f37166208d44144a17942e2b8a5aacaef19622c2259fcafb01462c5a593c6c116551a3e3478374961b3d0432c85bb1e85026617f809893fb13a44fe492d875624b2564c7c3159126ce2cb89b2954b174c61b4a25897a2a92163c38114490ae616382b8811b17040464af386f24b7256bc3ad15ad0c0e181911495bf027c01349c188b64baa3d1c1fb0f451ebe3d789c0932b0eec4ca4add84f2496a2c7c3bb0b1d20f618c883c8c6b0dec31a4a4d874a293256cc4491fcd2b5e08a8cea805b11240164941928206aa56ac0ed22d5250649986cf12812b4e8c48c40957303640044ab58746099c9264a998cf607aa4e9c37913a52a5e5cd8b230d862e82513c23305e1285e6588afc91ff1b2c59043e5a2da1d1400f41a184364ba2024c1a1009a0124104421b807e23fa059c1eb1fc607c204fc3e50d4e176c7a0809f04f20e341db83e524c607ec059816f0fee02d454c821b04550f967a0809f04f20e349ec809f07ca3d042ed926304f20e341db83db03f6285c35082b51aaa2ad250bca27013e0f9450b8f4104f20e341db83db152e030c3528ad2952f0edc1c691771b2a1af454b86a51571289e04f94651e810f967a0809f04f20e349ec8f41013e0f9406185db24c651941c683b703f61fdc54c89e113762b4a1f2cf41013e176c9318fe51b2a45dc326946504f20e341db83db03f6289c0e189670d0e1b743e685d70fd6278450483e495a7540456383b3141e20a255cd5011572170c50785dd1b6223545ae936f15cd2b3657185f515dd28d658c85f516750a1e91c816e813f3d0404f8287071a2b3456993d914692b4e2eb91750d422aca567cb3101962e82566cf41013e0d0433d84d30f7d28d651a8ac70bea2d4469f8b9c959715944224ac78aca2f2255ecbcb16ba34fc5e34ab997922f2c5a491dd15f52726322853a92a3156c4e4423184622cc2454c55b1649211659680cb17391fb63ec899087d72cb48c28b9c846346145d0409f81a6027a056d4c91151027e2ed816f0bb63d047f283eb013e0e3414193d90fda03544a886af0f0e264407b928301fa0fe4056841d010a11c44228a350a8201e41184a3596362cb469f8b3092a303544f389508fdb175c1dc87ec87d7027c7a0838d05064f643ec8a350d360fac4f382ba813f2ae43578563013d2ae667b8f41071a0a0c55c83db07722af255cccf71e820f4455c8abd81aa254615d8597171a2c844a88b869573175c3f6c7eb0fda1e1492243ebaa1a530ca8042bb957a2ae41f58b9b05762e32560c0af02aa4fd204fcb7f163e2ddc04f8b82957f1e0ca3e4abd96562aee5918c0516612ae65e28ba105b62e4a55bc6190d012ad60c387c711652a5e41c81fb038606c445980af28ea0622059c38d04f207ec05986ad076e45dc6ca8a970c9a51d4343801e9533288c19d838d04f24f641db94c904c22a621f2c33b04f207ec1c68719299251cc4b38a31038602dc1f24ab38d9e191a1f4c6c5191504b60968f9a846308c41f44aaf8676554c85c4aa9990e305c3658c8a95032a042a04aa7a05241cc7d48ed320de40347fa93170c5a08cc64a4aa58b824e0a20cc63f0831191e1dc86469547246c324922092af150429d920909d2255a153c2a72ad92a7e0fd80b303f61ab40d883d728ea02b254cc3b704f207ec1c6829d21aa15e62bc83e4952f36540d880ac952706f40c44a8b8836190c2a04a898bae38ca542c5f321ad2a06277878e94ff064c30190b894f713a453e8a7b011129f602280410a2929ee03680711f6129de0df853c94eb15dc2ba899f26a214f2538c11d17ed29869048a5714c129be0cb81ec94d748ecaa64a6594a614fa531d4b9003d2986a35812094bb1f3c4b54a5988d611cc022953a8ff7398c3fd8e9094a74b7c29d47519cfa04fc3a84a4f8bde3f02525d31b29921ef2523c145226529162c88a418d121ac251fc1931aee42e251eca5724d928ee1a094d294731c2c61986e6946f48446944a35868243a46fb867f1fae189c4b14a3392c61efa518c623045528be38993b2945706ec08f851c944f1624a408374813300640578098944b0a3c07694a4943b11542248e9485db0cfc176494189fa25022e3c4790196171a50dc4e91f6d2866235804508e5285e2eb9402942b1c2c332818894231d1433787c0941f272c25e8a0d8aca2e72505cb93097a2e8249fc74f127d281e274853b00f648524a0c7750f6e19e44a04a058c8a1502500d283191a4aca4a0c4e90bae1dd46378941215e14ea4fec39b0aee13bc3ab87da93f71d643db499ba376266a4fbc9f71759266e4cd8ba893f32bac5bc9381166d27de57d8b4928ba2f2a4f7c37d06f62be24f6c145249d24ae18c8a34815b24ac056801893d709cc57880ed1679279e4f384c5097a2e324f3cb9b09962e1a4f1cb1d230a2d924f0c7cd03f629fa4eec32b29d927465c88a8d169d273e039911290531714414468d8d1a52423efc9d10fbe273c61a49dba88e1fb24e8c7df13a1275608f811d0031274619583251839273e1948c1a939715945c749c9972a17d459249c7951a2d7a4e2cb2f0bea2e7a4e1c5bf1665269e5c484bd1729268e1cc814306ea37540fd86e6933f15dc7fb499b978e)) (q (ReplayFast.packedGroup 6 0xb3a65bc42b0f7d32563b18b5e99271d7c3b48b5a9913153c3db45218a4212c21f4c3e9191132363b8940699170e946a24c87851e0ea4a548fca990b0ebc9c34c81a48a17bc86f4bcda30a20ac40f93a2818b0e948ab8881110642440b380c502c904661d280c78b4e15b202fc0c700be046250ecc81143a2f32640c443089e114474b4c7f9d4210f474d4c73809e1022637cd6b2a75318e03d8122988f49fc6c087589883187ca0886b8987330e409e813f1cc130e67af813b1d1d30de324801e958b2b143ad4c35a9161d922fbc3b30bed30c68c2826b1b1d287e48f882b143d27d65da912a87631d9499989f4847f174411f42438762090a610c4e912951d268c381f910561e743a448cb82262f7a3a4c865058d1ce639c88ca8c47059484888810e910b6634b86a905b115be440856f29e9036619290b70789028619586e28093188c024402181224c72004c5d106f60e9c3e280212552220c3608ccb0ba20dec2d283a7004254fc52689591102028406c90910012059a60ec4bf2739306e30585408f2b032c3ca4819a7a612323b9c3bf0ee615d49fc87eb0db22062469c4e911a5305e1c4872b27ce4e020c0c39b0d32146a0bfc17f030221d25ffc6c11b4117de3618479097e2ffa1cbc3970bed209619c882497ff032c8ce4741897e173c3a04bfb88f61cc408586650a6e0d0414493c10ca228ea3dcc5d10f8a1ee45f94a3f8b52145a3f2c7e51a15180e0c990b9147e32343014bf79b861f5a449c2d911252f960f68971a99e4aea451c73902151b4e451842287bf1b4c1ef48b592e222d24b6c5a312d92f662d280a319624d4c6984bd785b21fba5e7c105044129b623d861f072216b43e583b704f207ec511800313761c5453687f729ad2f36829844b1d41228e4518bb4976f1fdc47948cd83f60eec4664a5b9a0a296a5dac64b223209725d9c4750c8a11b25d8d0371d92121c821496d84ce0e8c4b646358e4a0c9c31a4baf821e1e244d54ba38e3e26da5cbc143073227825c5c77503712dee3be92ef126b043c4d54393872624d2155c61505552da6a9292f102452c365868bcf01e22f6a586c0ed01de30c2569d2a90d822e1a565c0e91305128e19984a2878b0c941bb83c4957b0d6c1ed47e5906224943f24a778e8e1f02515c26b1785289665f8b46941f0cbc7de49e785220cc46c349cb95e232c458549b3966a0ca45b749a78402262a49ac19312cd23be52381088b1f027c1f8c551004d0dce9ea8af885731d8c7da411d833a0dcc30340fb8efa0eec0a183950666163c148916d15a628ac8db801f023a0fc491880fb00320b3410082b891bb1b045ef44b7874a12da04fc5db013e05d246ac379126908d68c68b88813f3d0c1c78235287e027c4e548d38b6650da109c26d04251ee627288788dab0de41bb8afe8d7f06640f9434d8d7a2a22109c37929d60d341094597809a07b2265c4ef19250c1613f86d5250d047e8b09454813f047c11a85db013e05d42eb87d92806159463f421f8fb205d204fc11f0bb605d42e285970bba234c84891870bae08d4a018305013e1afc10f834b098e4624573434ba3122d7204fc09f23122c02182d189141d058e1d38748823f0d2c4f3811f0696058c11a809f0b8a165c2ee88dd111623544878bc514ee2c5c6ce859b16e5058e2ed81750b2e17142ee88d3211642441a59187046a0c149db816316a10c169ff8a0e823f0d2c08f87b882c74ffc11a411f8bb605d41a58f43071e050c11a83b709961f2c46990910b8a461c4d38b5f04fa0cd40d78abf02c61e2c477811d023e0c141ba87810402186400c821b03e123be0d7833504fa0edc46990fb11de50941b480c304b61af45128ba082c706bca02830d021e058c40a49a7a12217148c3908b046a4ffc5ac93b716a1132e2e288d5121e234c845809f14ee269c9db84cb15950d2e1a58f43046a176c4d9817493e354cc5b849b3871e50fa1a5c9b30bb60d2c0ba498b8776470a1a5cf43046a0a0446990910b8a461c55e834b13e22d7a1a5c691046a0a04469909121160d2c4c881b313152af611a88d5121e027c55e93ff14ed26ce2e289b31419138636a84e095a70ccc8814a0f91a642448c38b588f7317145f289b30aca321a3bcc11107562b523a0c26903ee0ebc23c86c527d1084e65880a30425196640f899c8b771d048b6833d021619ec3bc87b8897b0ec43e294da846b08d425e8b20898f16ec32c44bd9e8208d426384bc94170f6478e44c78b26540432c84c7172517063be8b68897b08d47a084c7097a282c3ec89ca898f17d45c344bd8b8a0ebc41485dd0196234c6409091230e2b4a11ac5c113ce2c342e08235098e12f45cf8ba127aa24348c490910f5a2d42263c5c3161a170425e84c7046a3d045cf8b7727aa243450790912116461c4808b510eba2da619b91e8961b170425e809f1611269e5e193d51621170604f8235134e2cbc57e821f0b822c8a4d3c235134e3d043ec809f161a2f2c58b85c5043d2c3604f85970b860ec467386cb15972c2410f8b9e957b2af49ea8b0094ef2f2c9ea8b16934f165c1d78acb105104b60968e908d1f01e409042bb8d1e120a11ac2bb1e8208d4a6194f0846b0aec11a84c7097a1594631466794ee14ea270c6670e150aee7a082bb09c2530c2ad89a689c3283c15dcb0d1e82176c11a82bb02de) (q (ReplayFast.packedGroup 6 0x7a2edcb55170d16662cc85c28b8b16b430245c3877e4cb22ccc81727f5017e02f81648b2b42a4977458f88464dd432287be8acb0e941bd8c3085ff0e6417f80af0455156e0088b29177e20d45cc455194562cba266c40f0a7913062cf856c87e309dca1642e7874e231a143c01117790a066498c9484834ceca98409f80222e945b38bab00462eb2046c12112f900467a180110bb605d414383f1011a2d2404f858f0d4e2bfc1db838f19c60a045a385510b320e1c013855b167a48d42ca82e7166500460088599011a0a1c1f88b4904822d0a008c5db1fa200421bfd3231729023667084cd013e13047a0837f011a0e0c2b28281071e0edc4eb8599013e2d6c173923486ff3d042608ce3013e163c3538b1506fe0a041db808d0f8a0ecc2668b5d06360a3c3d68111105620b45ef87f910de1af40fa935505d516e684889a88b2b422c84885b924d24bbc9f689010186043c35e875d25a2210405f8a71134d133604f8f4127fe0232260c58f0aa2009c56f80110b3202342ad8595098213a42e185e50e4212e4266890d17e6160467a45958b322fec2ee872080233d04046809f00221654a618bc3173e1b045ef811127fe2d722cac56507e2027c2a18bdf02221652008cf410b1e1544013855b132253c40088baa8b2b4ffc5ad45638d822e52260c3f110510c2e8e68b6e811b02342ad83f10b1e2eb42ca854d0ac62e12046c30b0fa61544046430b87e22dcc5e5855b175a530c563426983f60eec0b9818703f60eec0b98a93153d09066028b3a811b0fc40468adf162d027e7a1830b0482027c2b2858f165a15342b18b1e813f09a418582410aa2009c04f85c50a9a13042fa856316ed13061f88bcb174213045c245c58b2a17d4506459587e22b1a185c95107e225da134c58f0d460906143824080230d04008424187e209045988b2b06162b7c57e82690b2a16645918af3163a339c5fe430b87e22cc445482690b2a166440d91cd163a339c596426987e22aea120cccd0bea2cec6668d1b0bea2e6c56f85f50f8a0ebc2e28cd10d86247c4918925124e2f7c42b88311116043c584876512be09a40fb94a916a2278c120828d076a068c19a830a9a3733342fa8b9b11971b0c4654ccd87e22f142a88adf162e17a45d049d593aa14fa4ccc26b1331031608c80c497f7156c58545b784da2c2a262c113004d0fc67a083f1199a2fec7a1838f287e16dc68d84c51419346e2e28d1b0aca2f1a68dc5650bca2c4a2dbcd1b1a410fc62c785b70bae0fc2667c0cb15dd2fee6668ccf1a3615945fd4d218aca2f0268fcaf523ba2f0268dc3b91e860e3c4eb82871a3615945a24d1b87720fc48c485d70fd61d742e2856503f22d6a68bc0cb1675344e57780cb15c525a614483410cf607aa401c3251005153633c84d90a9a0fe4407846b00e202ac8c58969279d325664a8bc899db33b4597466b8cd61efa688cf310a463c92601c06d02452fee5968bc1162617a45ce4a9f84f6436a4c7d40906c2132c1ab87750356306c4cf873d0fb51e563ca9121190915c6005911687530ffc69943199a16046c1bb898f06320a3c1d444b18ae212c2062c26b018923b62e788ec916b1a8c45a42178002085a519c6a517f523d61d28c02919b0e447f6471b828a2332265c76f09950396072871a879b095454f43a987520f3246bc8f5020d1c560a288d68d9b1b343f342ab8f9e1c5201cc039055522b61ad936290532c5c4148b108bbb171448689172122422c456926927da17742568b948023004435486970cd628ca14ec29d0f013426074916a89931324440408d97422f140468bca98070ecc1d78c029a0b028c5804829980a2c22264d09121161322260c599075e032c26088289a032cfc5c94cff8c9e4a92593cfa70a4a418a338ca970d962c9a251c5ef0ce10f8e1f184a2956b424c55a49a7815605720a3c147134d272e4e58b8899e73ea4293907692eb4bc410441bb877606ec4ba4a9d837a25d2143c5db02ea0a7c151828694b7296c6828a9d19e533de7d4852520c92ace12e82590c821daa0ccc1991fa90ade3a782b70f010ba63a782e89503136427080ea94033ea4a68904281bb0da406e497d950214f2151c38b0545170610092ca820313a408042cb8be617bc3cb42878aa20a1a0e0c3f71562070416545b18d7a1f92271c67f03e50a1e143802686e732c41b942879e8222a427188a90b62027c35185db0b8233dc4be82872a3925f69598a0101fe1fb65668afa8b8322a42d88991067a1fb42e094f08fdb53c44bb91e90bea1d745a8811123fd16c604f85db0fb2175c8ba8ab30b622642271c5db02de1fb4271923912ee17d44be44e381aa034c04f85db132203fc95984cd09c63ccc83980cb152d1fb604f85db02de498c2eb87cd0fda13a48a687f301fe12648854cfb8cf61f022d8c5b10e9e100487e80ff02dd199e880866699f30ccca2b4cf7973e17d45e54ced81962e7a337d16d0eea24cc0d586cf07ca007c33787b699d72c0c2f48b6499cf2cbca618b2499c71a8c2c748a996322ff41f885db115205ba66cc13d026e45aa454d2391151335e3be940c999f1f641f84ccd8aa22b7a665c38b067647925fec565165906de3c581b707ed2f462fd933e8a431ffc290471b8e360a72391c72317a104b6731812c83d707ac5fe94d48ce319c46bd4cb98676) (ReplayFast.packedGroup 6 0x232c0b688af178227541ce8a13004e174c4f284b918261cf45b682e30eee251c5ac88e3165522be54f89d51426009c2e988cb16da0b8c2748a99115e2f1254cc39d1426009c4ea88cb16da0b8c4a3893b11a634e45958b590972238e17988e32691284e4658b6d10360b8a465c8cb004e284ca61892f8aae2f02465c9d5126e27540118bc50ba20e4417188cb1782530c5d39381103a42449779187021e2d64a2a83370efa147628e81cd0f7d232e17189d50ba611ec2d6861f00462f141c8832914062d642af8ba709d21cdc349839f00060f646f093ff0ce10e7e514847b0e6e13a42e985ad0f96164424986c90f16214c20d84de85c72d0c1cf8bc105c62f1469f8b5910a2232a471c9d50baa1abc34c8b8d0c12171c5cd42e391c61c7c1cf8bc1168627541718af502d60e545b6832b125e122c5e1874d153d122e1be8989149a122c441492f86560e944ea810f0222044c5ac80270f1224ec4d58bc31ea62e9a171c8e313aa17541cf8bc116864a4c5b6917506aa0b8c3888b2b07ae157c3a78ba691ef155c01348e39686238c54c8b6c91c727545a1872b17860e941cf8bc1168627541be929315ea0cac6c58f5311ee009a395c5ad125d0e7e5a189d50e561ddc199839f178a043c08980270efa440c465cb2b0bea2e6a395cb5911961cac5e28775067e22e43dd867f0e8e2dfc2ae8ba68e57275429b8bc30e5630f45b648cb93aa14dc5e1872b16da0df401385cb02260e7c25b8b58873f1cac5b68333073d1cae4658a99178a0ecc2e8833d13aa238c395893782d62bd2395c9d50a6e2f0c8b580e901de2e9c3a3872a91c704440898b59126e009a465c10f15322f141d985d113aa14dc5e188cb004e04942a58ba702d6260c6848af491972a645e292ef1056207c1d985d113aa14dc5e1816b15ea45ac47880e9174e1d1c9f2439f91962f149779091110220ac48789d5073e2f0429b8a9d1786009c4718af513b2284e2a58ba6873f232c5e292ef212222042e8839f06562bd4526898906f22f0c5888a13153f157c5d34a9d87860a444ea85371786238c1be951115ea276407d8ba7200e167c5fb48cb93aa1ddc1de8bc1072e2f0c54c8b6d06fa0cac4658a4c95330a8c59582e393aa17548ba86bd07720e2c19d83db04ca0a0c58882e3173523de4db8ba691c74a4c5b680cd16b2238c1d985d1105620c44878925213a1f849d3871f0eba2f0419e87ba91c71d945ac48cb8b9e2e6a45cc33f0f7d227629888b90b2120f635e9434900f14dca0e81088fab2c443ea89510a6e2fd440390a310a22faa403c9510a6e2fd44658be68fab009c85187d52a2216e444047d58786401c4288b0087c70ccc148888107c6220a395c2d10f82077c1574659876629522b7c0e50b210bce0888c0f0ade20f2095c27d141a09f40958b2f00460a2413e82f302561cac1328b31164619c40b58ae30faa009c8e689a9165a20ac32c8ce68fab05ac5718023166217441d993b711ee247c25c881f1452267459246f38d2e11ec30f83910826258c51d42f3850609f457e412b84fa0a0c57e8283051209f409587d305e632048bc42f3870e2cc459286710b3e3682095c26504fa0a24141872b07b20bcc0b587d3190245e45968b310ce22b8c823812b0de50bce0b5838705e61c7c3a387d5122e200457193a316310bce1798df7163d1fc62f7925e8e5709f41448b2a8c2b3db47d6812f20890abe157813f027a396a157ce6902763ce2156d48f1bd505fe02481ec828328ac4af8141050e05fc46394c312fa0ab445885d103f21d742ae90e910710ab626382618a96009a0bfc31d1406009c26388b08283257c5158141077224d42e7826102fe36240a0c17f1456257c44e897d0b6a0c6c0888383051e0eac45885d125de07e4471882b105a0044013886510de0bac0d1814101d2425c38f82af03160a241a08a9882830a3c088831b25de20ac4328141055a02040c5898c82ff28ac08889d502fe22c446e8934891715ac9c5417f877228ac4af89350b9e05fc130c8c703f20c743ae8261004d05fe515831b02221f64092848a82cf0c6c147872b21b900ce1c49385196637744868033212205fc0b28ab902cd06462e78164813b10fc017809d0c2a336c3f88807100a44ec37281911932321c91b446788ce01142054a7987761e2c54e4011802229e20d3c011034d2a4e0088c4494e300446244a2b80222d5a506c0111651133e00884ce93ab00445dc49a780222daa26ac01109a915a600885689323004461d497d80222e924bbc01118a5257e0088b4092a30044587493580222e62463c011177522c60088bbe9153004463b4841802231d241cc01116f920a60088c2a902f0ce43df47a78eba170a32fc3b30ba2253448f882b120205943ae893482571e9c3d0812a868f17441d2831f0222045c8c3834725390a661c4838315c909a603d806d08dd06d613b81b504d251ec3fc8399071a05b2134c2770776000c0fd947b0d42061c0b9838d1072177432f8299134605b20dac277102e0e64134881710520eec1cc81fb028605cc13b947b0f460f5c8e981970c3206d2414d4a128f5205e17787a280cb0e9c03242698d42000c13447f983f6525a3e8c78913a91e562e787948f5b1e14708476b87f24acc06d9113227222c2390c1870ed6097a2f2c8310ba248322eec7cf0fa2)))) (q (q (ReplayFast.packedGroup 6 0x28cc0104049817a035c75e402182da05fc3e986e90cca004435285370d46304c0248183283a05ac34887310f6a0f7c01083050366081413f887c840b13743838be480430e740a187cb004105fe3e986e90cca0044352853702fe081460981830e0e1c0c3df8651278108160b687d30dd21994519801082ff1f4c3748665002205fc3518a330cf6225413f87c10e7e05b434887d30dd2199400886a50a6e1f2c0a1839d18260f843988021878200841048fd3040a0902010d5250041199634e8691030a19bc0c18665102d19be3378a3302d91b1e5758b61160a2dd44b78b1e8cdf05d414494c482ff1f4c374817f00221bf4a6281748ab731bc699417f8dfa1a7437c86a50ab633a439886c7146614dc0bf816c8ab7156c1ce839102d9156e33786a30d4a14dca5a8a3302da156c93d951a8cdf1a8c674873f0e622a740854667804e189e26f8d0c835724a41ef85d50eee16bc0c18a83032e1db45c14197a8061f343ba81ab0cde189c37f86cf0e02199c90487b70e2a466c09081ed00f6503c0cb8a628edb0df42d78a8307be1754a018777169a0c7c01386fb03721db40c48b052a0e322a313c7750356150429f86ff0d9e1c0488c92c309de1edc00f862703d926462d78a8309be005c4c88777169a2c7ca058599004e0c7c3568bf1218a322a00bc5af1506050c3bb85d50f9a14dc609941d0e62137c24984a10b22082406f801709ea04844c7499184722e0c4cc8b7692ef043c088851d1699241e1c881a491db4c34aa248a990a6281c92c4595804e165408d8b4c90e30e941be86e9218a0f2a414cb4d0b2b009c1d2800706fa1ba4a9b881b212222041e58265218a438c3038b368a6b11e4476424f8d1227b2009c1d1039e004c2398fc705fa4824127853508ea178c5149148868f2dbc2af8b66849f0bf457a81748027073c0e8824f00250bc62048e29080d004e88c82fd00f2004c7e381a3021e0d1c3ae82f10b2a30fa178c31705e221c441883ab25de05943b0c5cf18c90d1e08783170242038c29d85bd0ba622a44c88a71230e20b443782f105d61d841478829067a0d1c4bb40139f8e0bf433381cf0025199e2eb80790cce038c0904499972a157c5ce42b79712157c5c7424fa23224da009c24f05fa01e47e3833b03a24824889812101c61f341df8db3028a00740ba85d70f5a0efc3e6833f038605b4897872900260e542c880bb056e126450e84750db32de42af8b80849f3f1c58885d705fa0ee448387cd00f20f549fc87eb049e1b64a65860906ea482464d4b1182ea44bc5414b0fa1361894053850708fa1022390c3050e412336466812a95bf17d449a4a158b9e24d215bc73b056d283e1c58a0e92eb31844c148cd8bd224d22ddc0771e01061e35081871429025e04b83748ab70e74a2886a3002e25d225ed0eb058d004611c8175050e2b7c2e888cd002228ac8c3882b0d4a254450684bd12bd00464668adf0fba23644be854b004e16ec008855a919b233457ac33b02812b7e4588ccb028305040b74875918e34fc45841f5875621d40fa93da849b0da41264ac7976a4b0a55dc1110226310a393cbe30e4e2f8244cc5f311312ae685489a88e3b1c74a3c8122955b121c9098fe109a92a7e54f813b0262395254fceb1026a394a54ec67909ba192c3248a5911351b9e34394770dcd26b64d68a999096013c9f24a8f9f1e04c47aa4a138d76041c4f589dd93363dba3edc7db1f2604d474447db826e04fc735475793ba2dbc18f8b5a85571f6c15587569083214ca658fb08ec32104454876113211fd635487f491970cc466e48af8b4e028c45740338712232c01940098dc60022019c5d10f8a16941c48bff00650abe09292f3055d276e089916a93ab3e5409a8e8a926f24dc228844f086e3a7249bcc7f08aa10fc82e40b1a85e02c23a9c753207524be1de8bd691c7148c2928faa91971744a7045198d621d3c3108518915f354c9c24885982a1b0460c485585b631323c0c0cb26f632120fec36f03f91d8e6f5839e8a3b0cdc3be851d29891b7e2e584b6876344e423841ff8baa0d8c0fd81ff13b64cb2171c763063e54dc848933511021b7a121c3a71be508e61718239004e090c40d8b6c848708e401385cb05c627541218bc506aa1d740fc8b590eee24ba121c239004e090c5e182e307660ec467e8af4876305ac4ea423993aa08e45b6893707622d6408883ab04722db41218bc305c627542d380ed108e45ac3ae85d106aa2f12302c4e909e204221d8c23916da27541218bc305c60ec43be833702d61eec5478af4876308e45b682e304862f0c4ea816b1a3d08e64ea85d304862f0c17183a5064a08e45ac85bf195222045d384e917e62f143bb8789178226ac087835084730b8c1218bc3064a04441a88bc1051e0e0c3e181171ef62f14440940b04722caa1a8c7250915090e4658b6d074a0b8c0b68143073a284c01388af178250746098731174e1c7c39e80f111c62f141d88b590efa090c442882d078a49a413286050f02030c5564243919605b44578bc1073a284c01382e316da304c38f941d174e03c44718bc507622d643be873d0e62050c19283a50f96219c1588351051a1e041e28881212221549779269021e030c60d88631656090c5cd48638776218a3c0c7cb0c0a0eec3c081bd293118164ea85ad200e181419c94d291c7) (q (ReplayFast.packedGroup 6 0x1e948228fad06761d6a1d1cb8507460fdc1208b8101ae2074848881f10720b4c57589a90cbe06ac61443a3874631ea1fbcb7905a62bac5c1824121662e021d1c2411702035c40f81ab1859090641c881d21220e8c120436b8506064ca934241903a424401387d904820dac5a64241866e1df43df8241156207341fb42418efa1f6441c80d7103a424461792ef021e26ac2d040d7903a424441c80d70482009c1d1cd0b13522d343bb8b848483035c41c8b81074609040118b850b2a20748459091135231b49db8c5e8747209c48c82d321822baa120c55718e1035e1698aeb1042219c06b8b4d04822e0416388390e3e1c9423d8b8284831f6406b83a31699035e41c85d30b2a0a7c12083370efa1eec3df861b01ae16ac2cd85870b1613a4379949e81af0cdc1da829f05a62bac07685b9066e1df43df82d3039a074c9ec838d01ae02f431a81070c0e3ada31ad11910a516e63be87bf0f76186c55f85b909be28a22dcc2d3014201243ac4241853e0b4c2dc8107107209045c08329066a3d822dcc4e9231220e42e9881d17e62e122cdc3370efa29943df45958b36165447b8b808b2b166c2ca88390eee2e1401385b91039166e2ca859b066e335a303c13f1ca5166e1698aeb0b36209c48c90c1170116862e983370efa14fc10a899f0b161c1a2cdc595120e2e0a2cacb4d1072207443583a306aa1d744f443a3903a42441b5c7650ec2461a16cd473290906ae69f81aa85a708140b58838840b02845b041ab87ba2d32093c4e92541031e389941480bf0e9406388811106424402f40a181422e1494881ab0dd23f444c881ab024e438c5c0832b068a22048488205230a2dda158ca29004d08160938b1e8357049c7e882b1040a06ac4948c0a835706ac5c0832b05b20df41d182d285b32dfc15886a317050ac60d58b810656049c0508b85163e0b641588b3706ee0bcc6458b4d2312009a158cfd103560ac457580a1170a08e45c0836b1706236445a8b790a931524013436b9fa206ac1588aeb05b2049c58f83a316ea2e0419585a31ea62aac5508b791746009a16cc127163e0e8c11c81ab17020cac1338b050d4a2e0c1be82d3a2962dda158c1ab1702049c1bd8b1f16ea0e8c1698b830c6a25b459b82b116090b4e093823902920f0c35286c683574a44102823903563f42158c15f0e962d32093c2b11fa2081447e8127040e0e9411c8ac30ada21c408785950ad6167c4408b79212226ac8c3878916990ac610283bf1fa20f0c5c189a502d908160508b84824f02845c283bf1fa2049c4d287cd074a2c145c1837d040a16fc1e58f7b166e09943038b4c840b2e5c1468fd1077e26945c183a51102220c8488865121e202c6c8802716ea502c3c380b5170203a4195863b16f21fcc59b87250561049e1df8fd10baa2bac1bd812706d60e5c3f58bef17d20e942e784b712ca2d3416c8bec824f2bac1bd8fd111fa049c4418b830b4e2c1411c81fb074a0f2c132820505a62cda102c86d1b1a2e04a058828824f2bac9b78b8280bf173c1d2805f1a3102861028b0516ee049c58f80a117e2166c59b885110a9166e10285a101422fc42cd8fd08b4302845c1415f8662057a102c0a11fa22e0c1be82050b3732a45bc83e1874e16fc440908b064a174440d89010b422932102c0a117060df410383c30ba212dc5a68205163e17d45bb41bd8b3a2062050cfd1014206f45c083c316ea157c2cd8b7881431a8c5bf80a10e021abc1f08b048e032e0c1be85d102a22c7c5bb9323102e24947e288310eca2d32050c0a10dd20e9c5c18b7506fa4f8c498891921c6431444581b507920c7c5a640a19fa206f45c08767169a1c040508b1e8e033f1438047679a7e2e02380c5d1074e0eec42881af10fa1c044409091211651140b2890106d21d9a43ec317064e0b9c5f44855822e2d3240bcbf1214a42223f0c31f14d11db63b6907b0f3e41fa3b6c7a50f3a41f239fcf6f1ee21e6c7b6472d802227ea383c7bb145e1efa380d44328be0de45f4469197d21a945a141838306166c41c86910ba613a45f9881d0e01060e2cd883917061a4432f81828e0323640b58aeb0d3b169465f8b368d232e04337d1cd004d166e5c0859b1a7e2d322cdcb811072166c33388810cde517c5b0466f8cce20745828b3716c2232c07480ff137a2baa102c2d7160a2cdc1028b608ccf17441d9909121164bbc3f095510b43043c2d0459b9072166c41592ef021e247c2e883b3170255443f085a18eba26ac013459b9072207c6588aeb02d62e042cd9091110223545b0459b8b36243c9ea8b828b37207c6588aeb10720e743e592ef021e16d40a189a90eca009c5a685d309d226ac3c582a8840b2d34003887b02864a4c57541bd874e08141bb83250792220484880111016199a024caeb0a6e1cb40838049189e309c62e802307021694635814f0766207452a9091037901265758011009208142cd8c5518962154600459ba7022074848854b037b008c5c2802712ee4bba024c5370092166c60f404995d616842d69381103a424402493a10d561714a308a6d0ee61c7c62b84bd0a9649a49778b4d18a2030c087877b037a306c865466598464e0462e43e195e62dda102c79904090f06a0e816c848305ac3964205966e14dc5c0418382d62baa0bfc5772ac100862e989ae80231f4c37486650022) (ReplayFast.packedGroup 6 0x122226c44d0091112622480488987130c02444bb897601222b3c5670091111e2238048888b1114024445188a201222aac5550091154e2a98048887f10fc024443d887a012221dc43b009110e621c8048886f10dc0244435886a0122219c433009110c62188048885f10bc024445588aa0122229c4530091113e22780488b430ddc40143cd84ee0f321a8c8e30b410936894824c84f709fc390418784f6061a193c32706a107f61b881fc8ccb173c3c045d78bae1f4226cc3a522d503761b080dc89471364251436b86760daa31dc5d3108116ce2228aac864716cc19145ff8a621c5a233c61d08cd151639580528a6f175c3d64397872e014a265c53700a503661bb80d8879b0efc1e640dd902a0372213c5dd0a890ec68ed955705a5087e30e8c72832f17f43ad40b18b52174c4d584e927ca193c28a912b00162c3a00bc7750c76087c5c5940b0cca065c4948559016249fc6c080170eb2109c3db4197843e19942d7940906ae0d84a058b8b0eee175c0cb869128a2304c4c780170bfe132c39e8693081a109c27883b0832f087c2eb86650b5e178c3bb89330db6065a348c21f28162e2c31d87750d22012433f87b70162311a348c21f0bae19942d785e3085a137a338c4df05a519963ec816c8163087ca04836528162e2c2eb8775128216a442984e91b0202c2221c4430091194e2e787788c7718ec02942af855e2752323d21509d2294a31dd40b17161dd421388b88abb157402446358756044431a856b0e9118d625e879d108d05a60b493ec8c131dbc4a446078a4a148c7c645b99f12149c81145b583f60e341db83748b433e8c293906687df0fbc11c42bb857616422cac595196e166c3e0459580da036c09091ed0672515a2c5c0db0cfe162c1a0816b26c229dca1e458b8b1616542cdc47102ea135c1fe459581b610ac03d87bf066e04822c5c7c1066e0cf40b58563820e2b142d48c20898f158c5d6448f80a62d1c5a4865f15c9014631480512232115c02991e10052178a03ec7390fe900a6329807d005111d62e989ec82b7056c05e446fa5c22b92208c9b3064a0cac5a243f7971e0cac5b143ef8ce22a5c3628b3087d32a2ca0f43a3822623721c7c8850d860fa2191c7371a4d0abe09f82ae85d30ba4098813b1cd90ba679d81351cbd0b4e50e847500910ae62d2848f02990abe09b8e6c852b16b402942878002450498684912299093694d92a504b109062088048840b0eec12d825d0402430c126418386b626820bac47302df24dc024414580f63c020a0c46f14be012208fca5b009103261f7804880a705d40b7805301920cbc1da8395023e04ac1ed411f823e009c0a08adf116105068c480c8823f047c2ab88c6823f05bc02980c913b2060a064c0c9028a009a064ca2b019205043ec89a7023e0a1c1be8a15096d06ae42c8d90828b05140c1c54b12f905160b7851f02820324029839501fe1d1c0ba83b9067a049409682d103ae0f6a0a0c175118e050406481450f0a4fac2eb816f00a6050c2af897d0b6a13a4a17864706760ba20a2ca2b00a62a4c092832306763e6a0a0c0c9077228ac3f585d7004e2a4c09282b8819322c40ba811f050e05bc0298a2b0282231c0a2897d0b3e1d94415890f0192236c4a840c980a6050446380c915be28320a2d2392146009a0a0cd3f1455047e515811f02de014c7188874823f05bc0298e31118e05d446c84c70a9225f206bc0951111014e0ba893512be014c463832901ae04ac11680cb01a6282a06bc141066a05bc0a083b51b31014e0298283023e0502029c053028205bc1c7895128aa233411c405382de25ec0a04049840a035c02981450092530c0c1404980a6035c024818385a627e2024cb81028a012435188390046014c59b8b850652280c8e68b4d004e02861cf800307b237aa024c839028a008c02481831072051402481ab08f6014c06b82d315d64c9c33286e90b4a32c465f869080930b4c0508048835720e40a282d301421abc0d58049a98601220d5c1450d5e014c06b82d315d606ac34e86648357051441c86af0046060e5c2818316e905160a28053166d051606b82d315d64e8c5c1405380a6051441c85ad24a61b620a2c05305a62bac06b8b8311e22de205bc7c103b20b32029c0b700a62ac419782910716035c1698aeb0ffa25d40748b81152a283c918873b019a20e45c2917907ae07641258f471e69014e1698aeb01ae014c07487fd016f23645c14053969a0eac41c80b700a6009c6858831124a06ac5c293891701014e05b883927ca1cec3a385a909d214549f285d3145209040a294412366193c7d8920905e222442488909000e45341b2836f1c86098c0294145945216a427485150ba626ac503920902420bc40a28491000e4532120c5d3123622a205bc8390b5217541aa9179035609049f284e90efe1d3c30480b701a650bc7a38d0e84830d541c592270e760a5465c41ab8b521d1c19e8983212e1f0416881df055d035e06b8b37107209040118b85107209042d692531702207c0d542419706209c48c82d315d6427440e90910482009ca7383a301ae30941518c068747207484880271a162d3406b882712320b4c57583a3166e233c4608b0487472074848918518123d1c66442418e3e20e41d1917907ee09045c082d31452462442593e515322d3456d83230222))) (q (ReplayFast.packedGroup 6 0x34042e884b9034616940519269161220ac4178479103e1ffc65f84b515fe1b2c1518afc8347014c0b58aef08f2136c00d8d010766174425c9269105e20b43ff886f096a1b2c57182a327fe11bc57381110636280c14782eb15ee068c4b441f580a6136c0b5801b1a02174414485c703ea333c57182a327fe11bc5738a0303f22bdc3ae8341281907d63e285a501462c240658afd076e0a8c9ff846f16020e0465f831b051e07d440e45c78ba22bb44a482a327fe11bc5a78a030ef22e3c008853597222be40518b148037006c0b0c8fd00a5006e029895f003605ac0b08319002e462445a8b65173a2d443ab8b9f074a3d4c088848b17462e5218cc8290e41099e18f832b16a21ddc5ce416180a6257c00d816b10522d945918b3b02c2009c00b88e282c30c941bb85d51916099c58486a5173e1f0c5558319173a48cc5a8401b92ee0e9400d8d9b230a202c4b7401b92ee257c02988292122220400d8555004e462445a8b1b151a2cba00dd091110225dc4af805309b620a400d8721231222d44e8401b819620b4437882f0ffe25dc029895f02d6175441484b90a6a171c43e86bd0eba009c00d8017116a1d5c3a78b5d0222289c0b0474fa1221d3a4bbc05312be05ac26d88290972278c58e8b63105e1ffc43e802712eb005c2b38b6e92bf257c0b6496f804e462458d487d8b96032c23c887c92bf014c37d917892a32e1c59c8b21179a2e424a4cb8701962c82332c1110cc910ce8229037086640f221ad03d086a40da4a0d3c50d6d019e93680668d0319046c08680926f152c2ab8ba891ff17344df42bb8a164c4204bc0970575181e5c388ff172516e630385b886bb124402791f721610ad61ae835b06ae07b415a81f0926b198c953493380b64c7ca2949298ace21123ecc7d9087e0124828491ba02210c48094907909e268220cc069083121b64368e95087e412a477cb6f165a09ac11c48e38ace2e7202bc0570105236e63991f7119f17bc466c483002a44aa226d0571d46113483748cb919a232c22384451d1923368188e8b089a40fa465ce8708a640ca33ac37719150ea62f786750751231e1bd95029163482c08f48a9915210bc21d8e9891533a7c2239050914f4b349ba87ee8e4f1c9c5ea48a39b7e540a04bc0970b21224e19886ba890717c420084829113222482b84511d31222622180491d4506a63be81a8910b0ccc3a394a2886b10d4748487d848212ca43ac8291aad180e62d860290e31a1c34e48558ae210fc42a486d9d4610d483245c189ae0fe4407846b05a601c404380ab0032462c04a85c090d707ec1dd887b11dd15e613c83b703f60e342bc4859892247da42ace9f08aa41a2330c43f086239fa216c661089210b2427c35724dd21067c78525204920e6307803707e9081619a81af040920a626e80529043038c89c4819877607ec8c148178ba65522406cb270a4e148c7d048039006149c2918eee854b0a947b448039e56149477a47fd826e3aaa3f5c90902591b4691586ff04b913f63e09097043e212a1f2c01111fa319c33c91c509c21b44962921107ca13f4a0a47d99d3210c474f47d19d4a112474c47ad8f5a3c7c2248f268f5b10c421e8f208ae33a9421e8e9e892b4c34858857103d1024e04984948f3b228c2a246cf91261b3c00d47958e321e3206bc5a909d23ec406b8590892b125424147838f063a0c21f901e8f0710dc2288e808f03174c8a6477f808a10242f792c28eeb05fc68e42d982aa0b623b3d1b1099d102e005840a8ec30f243a9c66711011cd639a85250ea51d3e44089888e97073c0e881748e931374686473d82d6014a395c12d07fa0b4a392c5d10ac11b5e2fe952d0dad1c5e8728ae08e031f043df869d0e150bb6663834f05d91bce63391c50d0e1a748f4407d80fa1e0c3fa468b87120e1c570417980a6174c01381790e4a1bcc5b3868b0e2e2ba42a685548d17014c2e9802716ca17545b983a3874608e2290c4d7231512262ab8b6e82f32d8c02985d3004e2d942ea8b730e4a1bcc5b3872b0a4200445b88701166a0e0c0bc84bb135220ac48784890e3e1f5a244c01116e21c0459a80530baa2dcc2e980270de62d9c38b8ae9135220b44378ad7169616142c185750afe144c51f91c511360ffc0ab81850d160bda0bcc7250a4200445b88701166a2d8c3798b670e56014c5b284790ba6009c2ea8b73022612240bc47018de62d9c2bf885d0e022ba2244c90f114e15d42bf8489294e0fb438f85128a432d8c3798b670e56014c5b284790baa2dcc3e285d3004e16f411c86c1097e4edc48f89230a422132395c5a30b4a2dc4a0e8ae88e4b2dbc02985d3004e17548e68b728e431554013471780222dc42d380530baa2dcc1d985d3004e1c0452a8b348e03014c3798b670baa2dcc1d985d3004e16f42ba857f109e03a44ed46f389ee014c2e980270db3152c5b346c7901a014a34ec711186d029e32480a68a93152402991891696242c57488b5134a08e41df8111163a1a745b1879516c91a7602989a5077e2c7445a82390d5e33aa348c691086e10c482a4691a09e110c83045ed8b5217b2058c5d301623ec2330d01908624082216c43d202d020e21680828cbb10b432e44cf885a133a26ac42d09a90fd621683f487e710b41f94569885a15a220bc42d082d10562168414889710b433040498896) (q (ReplayFast.packedGroup 6 0x31404b8aed06f60e940508b3907c60f2c13280f526de047450f8b2081eb025c576837b074a03140678b8f01422ce41f183cb04ca0ccca7b82a10d65033e06283c30f320fdc0b540c5812e2bb40508b3900a62e4c06283bd072e2e44067823911fa2c841078b86819f2e4c06280a116720ef41cb8b91012e2bb408c815f160d03165c9809715da028459c8b4f096a08e40628b8f064224b401380cf17220e5c1df8b210aca2e1a067c09715da0deca218883074a014c7a9894d1711031604b8aed096a08e40508b3912a6014c26580171722009c08c85cb02362c1c062892d09b22c8418b80e91b92166204bc053012e2e3c0678b930eee122c5a740cf81422ce404b8b8f09962e441be8117169e0a4419980cf212231f493483bb1291033e0508b39012e2e3c2658b9106fa045c5a789d91712167c1998291074a0f0c440890d07961f5c38f8851197a542a04bc0a11672050c1958097172634fc5a7816b17221f2c067888128860de458386a510f608e43718b20819f028459c832b012e2e4c0b58b910f9634fc5a78291239a009c2e883950286424484592ef24d24eec9f6810f01861d7435e8739051e051c4c581bb040629e443180f5019e3822147c097172642444a4926882d70e940298f5313121d4c5c4409781422ce4029832b072a16bc0a183a50f9a17542458b4f05220ef449d8b9115563d4c0138b8909d2025a050c0a116c60a3c029816b15da0adc5c482e51726122c5a783bd134a2e445558327175e009a15bc55f051d05ae48580a1851e014c0b58aed0c6a13ac1948b4f1722155c013850f01420a3c3cc82b68a1f014c147816b15da13ac5c883910c6a06945a744eba3ba0a3e2a38b4f051e143c5c8805309d611ec38f8b8f29862e2439e831b26622bb22a3c50f17222e3c27594c31712014c0118b9302d62bb42a59381004e20744ef851c89d72e3c2878b91002208e45b183770a8e13ac5c985d115a513ae5b1850f1722151c5c780530eee005c5a7802709d6509c3d38b208a1f2e3c029857917261ddc00b8b4f004e172c3bc8aed0a1e05ac5b145798706014c2bc8b6319520f845c4457980a615e4013816b15da197ca2e8b888af317441d9805302262b540b58aec8a8f2d8c1fb832509962ce2287caed0917143c5c8837d09161b7c013448b8a1e2e441d083c305ae014c00b8b8f0eae3d4c5c4811109160c9c38f89b71671143e02989a5077e2c842758027116a08e413589490e5d13ae18f95370b96424444089d3160e1a9411c826b132512d6485805311fa05ac0118aed199625421c2c3a50c450dc6375862d09aa22fc32e436f9f4a149c8364369a07a0da409f8e9e86d340f409e81371ece4af47d242efa60249ea175c1a30c320efc86c86810fcd09ee6198700840b01f45818205004e2c4c029827b29de0bbc585832b05d62c5c1d3876085d74624580850f1102424417542ef8abe2c4a13dc07d04f605b2172c75328bd09ee02985ad0f9601f45818205004e174c0a1839d1826187c13d84e911b21cdc349859115fe1b543648bf907c22c5a13dcb130abe2c2a0dbcd0d00a501f6029816b00a6081401382e5162a008c58b8391162609ec69f8b0105de0f6c144807d15fe0da4194876280fb0e44029827b07b60a2411c826500462c5c69f8b01076617440db807d160e26fc584436995c22c2c0778aff020e0ca47b042ef80a60b9458a8b1300462c5c69f833516010b961728b0b1626014c0b5871685cb0814013805305ca2c5c0b5918915c22c044a6882b05d7461c2e78b0885cb014c0b5865f15c109ee1da8b01077234fc58b42058aae2c4a0d1c6191371060e1d58d1481972d440658b1a8207068c02984db003620a425c82e50e7a1bec05e83850206034c0c182eb1d5e181c2b382c7002207dc5e441838206034c02982e509b61cf405e81a3040a0cd40c1813f1d59081608180d300a60b9426d873d017a068c4148335040a060c756813d05de1ff20c1c335020620a40c1420580a60cd408180d305ca136c39e80bd034620a472881838aaa24a466b802682071bec1448205070a014c2f085df05ca136c39e80bd03461bec144882903060204081936304ba0dbc13d41038102533c3fb890902062a7a13dd119076e0a249b1836906b60dc404b8fed03a2047c6a0862109d609ea0c1c3b70df60a2441484b512e24ae49b181cf030512d602982e509b61cf405e81a31cad0e1602982e509b61cf40d18289003620a425c8ab1054602f4069833b05d63ab409f813d0ffa3944177d2bd1d510bae5678949048a1d94415881f16aa08fc50b42e580a60bac1c284db02d60bbc52b84b505ca1c0c2a344b5871a0a2441481fb26c627d451686ff023d0e1626d882902d628f2175c38d00a60a240b582ea8347014c144809b02d6068c1c682eb85d62abc17242eb871a3fb437d857885cb014c35284db003612e42ec82e5058f0b1c5d08b4915f62f2c3298b5e85cb254457642c78ba20914163823f15de2cec3bc8b9e858f2b8c5978779163109165a8823f163507de596823f173907d66828ae68347014c26d816b0036340414481f503462bb4583838524d220ac40f886503ee11bc9d1853508f60e4438f81a5058e2d3a0fbd269105e215c4158b8707661f1455882a3169e2c8430381f7106a0b9412241a383ea014c26d816b0036) (ReplayFast.packedGroup 6 0x42e08587f509bd033e9c2890d212232cc0778b53019b0eac08881650b9e2e52062c0a1018a033401980cf01e7157c5d640cf80a623f4069805311fa332c0a489eb13361aec0838ee9019e18d406540cf8abe2cf2066c053020628a447b40c58142014c019809717922d6c2ea917911fa1af45968b9d08f2031410584bb0cc903160198b9d0bce2ea2050c0a1013e08e401981030ba2014c0628b5b0ac2428c1588ba8818b014c69f90e5239a0ac45a940a1813e08e414480530066052455881030766028450991cd05610286029810305122ac401980970b4a2d1452a8027145251745d4409f81ea025a019c0332986028411c80970b4a014c04f80c5076603d405b8b4701da553452a881d004e42445bd40b7866e0e2c3a38291016e2ac2062c09f066e014c3bb80332986025c2d28bcb0712031401394a3110a1c7c6a58b48818b025c05080332986014c04f877717960cdc2d285cb02261adc5118b31075e358c8b58acb1691027e0298033298616a40508239013e025c2d28b5d01ea2d7c8bc8017018a2a0c0138b330b96358c076954d1636209c2cc831309be2d441ff939b159100ce04f8053012e1694066803316a62ccc1c080f3029e305c40e8b5d2122008c1c88b5f1352009ca1f80531a1a12e41224033866e033405082390292025c4f580cf298a00ca067c0cd00a61ddc04b85a5019e009c2a58bad0cb22cf2067c053012e028411c80cd066e05244f5803304ca1ddc3be851d0f7e043c066814913d6025c2d280cf175a2cf453592ee819f195c0298d0d097211ec39880cd029227ac08380a10472025c067811912aa2e8434c8bd9162d033e0a4805325de20ac417881f11f6204c9c086f508de1b0c5368b188067014c3bb85a502a6033c2a583b3004e00cc2e9877d168e1eec3df954d0c361d6440e89df0c11054e5d68bab01eb0ecc01940cd80a6025c1c5833d099603d43bb9455028e009c066854b1755051e1c59455076a06a40e68cf8819b0ed41c580cd0712099414885a5175a23c441389190fae1c7c9d782cd0316327410b8211162d03d6265809f16a632ec5ae40a1813e014c14480a101ea046c558815281eb028404f80f5028e054e2ae8b52828f02841a78011188202ca07ac0a10022027c33c80f5066e0d3c62087c081eb2d4c599945d16b9028602982890022027c04b85a50b52028407a820b0db620a433c857f0ba630cc01394fd069e2ccc32c8b5e81eb028404f809701661d0c39980f50512040c33d827a81eb1c7c008805302920cdc3d88b3316a22d741aa80ed0976040c0a982c7030e2c02059c34119f5028619e874719f5027e02980a10166027c14480970b4a0eac0818a2902fe009c52a80f516921f9435e889481eb16a4144833d0e8e046ca7f95268167027c05980a1002205245d68bab075604443b285d122d620ac4f5881f05da272a050c05301ea530c2d48239013e025c0a3838b067a1d1c3e087bb0142212c514846309f902863ae8097004e02845e587e50d822e7a0a3c0530b520b5c2d28149075604440a380331692295425e8847004e1c7c3ae90970ac626aa0a3cbcb186a2d1a07ac2390166027c04b85a5175a0eac0198bab0eca132c415944d1679033e5a48c17179502ce07780cf09960cf41c584f7013e0b5c0298149012e0a8c07a82ed13ae02f41b0811b11da03240598eb9167e1c9429a40b3a60202ca08dc289067a284437940b38cf60a2493d80b3131a445ca4991ae81eb027c06784cb0546046c19e838b09ee052404b823901ea0dac14181930e8a2f3c9a5411b96621c9459740f581ea1a7c3928b1481eb1a7c58b40cf813e033c07a814909ee041c139809f05ae014c04b85a50f9616b4008847b0722187c38f873102360edc53680bd10861b240a38cb50a960a7423a8026828f12f4970411b80220fbc0698ee7097a345c58c411989ee35040648f6481eb027c07a83b70232004406a4119813e033e04b85a5019e12f438f8d350ab903d60a484f7020e09cc04f82d700a6025c07a8a610232033c18d83411d6e028c08d8b3f162a17443bc411b871a288c1ed828901a90466092801108f6343430f8119249503d604f805301ea004423d86870c3e1ad408cca6d01a903d60a484f7020e09cc04f80cf06820c6c0888f38819f2d1c3928b48813f005c01383ab013e025c2d28a55101620ac40f8cb119aa2bfa04fc017004e014c3ee83c3012e0314067854b013d033e029833d0716005c01383550eba0282062c33d22f217543a38a490f8219fca3840a1871204541d585cb1a1645ac41580e9121e4f5c38f82cf051a336499a4097812e173c5c3409781422ce4029809716c603145c9802317220d5439e8aed019e0cf43bb801705aa2d3c55d8f9b07563362067c0c517262e3c0678b4f231223da067c053012e2d8c0628b930e7a2bb40118b91171e43945c491871056253447b40c581422ce40628b8f09962e440678b4f012e2d8c02985d10e7a2bb485180270cbe15845c440c5818a2e440678d3f169d033e0508b39012e2d8c39e80cd15d903160508b39012e2d8c39e8aed11b22e2469f8b4f15620f7440f899d05062c1a04bc3c301422ce40678b9109960fdc062809715da028459c80cf1722132c5c7837b00a6510c44088830cce207c11a40cf818a025c57680cf0fc22d3a067c0cf171e))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac0ee80ad05a605d413b81fb07321cf4930822b0002065403981430116273c3fb8109107e035c67f87b68117014c169817504ee0e640fd822b0b5e2a0c3cc8207029208b412e81390dd21a9c51693150bc628a46348027022603fc0d08f8b1de23b04138808b0056029442f41a18896239447486e510c213441388f808283014c0a0867f09ba135c02980ad04ee07b40008a6f032a01d439e83990b5e050c93085df0ff2293c358825d0d121fdc2c881090c0a1424952811e82831cf40398277032a02b41cc81fb24c208ac000946d03ba047c0a084df05621814369414180a6177c4e686d31212265c068c6050a7d02b613b80ac817f01c478040ad80a603440a08073017e01d439e839903f602b44b380b524c24a3c12c8361077e52844e6817f01ce02bc0428720815b03440ca873d028201cc0fd81db03be02b495d91db034102b60ef81db000203440ca873d0282009c03980bf073207ec0a180851e0202b40d0c259077e080c3df92111c4102b60fd82570fee0dd40568a4b041d034602981950e7a05040138073017e01d41cc81fb04ba096c03592bb251e0344896836709ce546c1158a311fa614840ed81df0342177c38586b1149e18049528797258a083e3ef87348343014c947806b01a23f4c95d912d0a4216bc0a191f70b22142c0d0846b09ba293c96282038fbe0a720d0c06b004e23248838cff0c56293c3de86e90fbe044c7cb8f911d7e227c7ca414180a601cc05f85af0ba6050402086050a7a23242f1414184ee014c1cc951b251e1e1c03980bf03f609641b08ac100e202140298775139a137a05fc053073207ec0928821227209dc2e980db0fee546c12e825906ce282203ac05300e60e642d781430f961abc03a81410406174c13b80bf104244e4036859101b6546c8e9917104b902fe02986af040602fc0d08262817f014c10d8085041e558c22d841b017d083e02985d30f9616bc107426393fa3472101c0530e7a0d0c3ef8399128e098a0a0c053028201cc39e807506861f7c3578399128e1f2c2d78143053a174c141819504ee07a410182ab10a613a432182a88557014c1cc91eb044e546a101c0530ba6080c0968fb102110a7601381250f221cd2141c0530ba61f2c2d78143023e10344299563113a005484c414180e61cf403a83430d4a05049248172828301cc39e80750686050432281728283014c0a080730e7a01d43578399128e06541a187df017e098e01381250f22093614081131f3102fe02987cb0b5e174c20e80bf041f1a6438a88f2817f014c2e987cb0b5e050c35584e9064650a42c8801f090202fa0b9c27703e10506039873d00ea0d0c3ef86af0d4a05040b98ab7050505ce0a083430fbe1a9432282828283103407e920a80eb01d40b981a1028105ce02985c50c96507420f8195176e083a0a0c05300ea1714357941d081a1a94322867080eb014c2e285f90d5e507420685af28c21a940398075023e190c4aa810d0c4e0492086c5410e4101d6029810d0b8a01d4107410d843650740358bb680eb014c2d7839900e61abca0e840d043605042e2866d04ee17e431587990d4a1f2c103810d0f7e137c0ed808512ce23cc8e980750ba61c5203ac027024a16e41a88cf1100618447ee88e711ca44ec37280750f92400c2938f828283014c2e2866d2742343452c872080e7014c0fd83bb053a1abc039941d0b8a10340a0821b299e098c320864b023d05060298073053a1714357941d081a1c6c1dd839903f6201c479951b0446096c89488190c82047a039c053053a1c6c1dd814303f626ec1cc81730b5e51ec0ca87a30d5601cc15580530e3606543d1947b0d5e1a3413b8399128e1a943e5814303f60eec0b980d7049a3ee418882c705860e640a18140858f19043f4414180a601ac3e581410bbe4e7c283811e8587014c3528399015e0bfc10481dd03b6050426f859b273d05060a08473241501ce0298073266e23cc305863a853b0a743c381b4823f11c408f42b7807a49d2158c0530b5e050c2498cee853b014c0a181fb07760e640b981b528f606543d182770d4e02d435683d7045604e488e80010c8221ac2e0897110a90a3e43b805281af014c2e980d6851b3e6c292903c8507137c46542458e8e49ca11ac2350cc2405a11ac66100923a02119c77128f9085e31082d284230df41d383c92552220c2b58db68327002c96a407780ee44b20bec7670829023e04a808f21fd03fe0c98c0d00a2399433e8e6f01fe0af472a817d03e20b04161833f1cb639cc28187a5175105f64148e6d04fe1bf473880d30bd6396207fc193181a19f473780511cca18cc0be862907f2236435c8211025a07c407f828902d9084634184f7053e0cc416082c3067e014c73993e50f4a183437087930e1e39d20c9c67d0c5220a414282111ce6064c35393150e161ccc3054211850a399c33e8e6f00a2399437487a5089624d447488eb1cb22184462820700a2399437486a7262a13dc1084193850a399c0c980511cca19f473786e90d4e1a54352931508822f4473a80530f3e26ac49a92a51cb1084613885690466147c2dd8e70841f09dc943420389e234720ddc20506e6025a0d4c455089e3a0a0c5ce8508a2409a0c3c38f155105ae3e88455009241620afc61921b1054e0a98e1f08aa328a0a9c451089e329208cc8a910d9) (q (ReplayFast.packedGroup 6 0xb7e31d8052859f26b402940218042014a166ca4900a50b1e403805285870e7c02941ff83fe014a155c9a500a50aa64f28052853b1664029429b8b86014a143c3df00a50a0e536805284e31b6c02942638ab2014a0dcc1b900a5096e49d805284af251c02942539506014a128c9ab00a5082e1058052849f4fec029424d8e52014a124c77700a5086e1aa8052842b214c029420f9096014a101cd3900a507a69f28052838f11ec02941b39cf2014a0d1d51b00a506564488052817302e402940238046014a0b9c5d300a504a62d4805282431754029410d89b6014a07fc4d700a5039e2f1805281cb178402940df8bbe014a068c5af00a5031e2d58052815f110c81740ad88aa112473f40a5a54a4a6c12e408b9452014a03bc4a90c6e05f203ac3bf034501ce6a1805280a3096412f90d305bd004e0298073036206bc009807500ee23f426991b30116444c27781b3288209dc0ca8d1d014a0bfc0848051109502960298073035e004c03a807711fa134c8d987cf0c02174c35385af0e29022e02987cf0c02174c35383990b5e546c38a80ae80ef01d400986a700e606c40d7819500ee022c0d981888117014c1cc951b015e174c2d786010f9e1c5203bc0530ba6444c068407580a6004c47e8073036606bc39e839900ea01dc45981c70386049401392c50fbe093203bc073002606c439e80af035e04940d9818909e60a6c93080e680eb014c35388fd036606c413b81af032a0e640fd81430f221e5c33d87cf0e324a6c1ba825318ce0224458401380a601cc0d981af073216bc0a1801300ee022c05287970596180403a842712ce00a42ef81c7038a05d203ac05300e606cc0d780770026022c05287970c020b2c03a85c507a5029602983990b5e050c3e685d50ade2782045c49b01150266930812c8117014c2c6858700e606cc03a85c504ee0e640fd89671462071c0e286890d62125c15882d280ef014c0098073036601d42e281b104ee06541cc81fb002e1dbc03b809901160294518896b148102960ca80730362004c03a801700ee026424d808a813306cc0d88399000217744b38a5d0c4204a41b68ac10a72047a045c0530ba60e642d781430b2227b430280af2a3501de02985d3036606c413b8195073207ec2d78143038a259c17f84f1223a126caa387c68027014c03981b300ea17140d88277035e06542d7814300ee174c0458013039e074c0e287bd05fe187c27885dd1489022e02985d30b5e050c3c38a5d2226181410a8590802701d403b801309be014c03981b10b5e19fc04580a5015e026407b9428814b0e644b381c30f7d0266029867f0ba601cc0d985c50b5e050c3db849b018d022e02985d300e606bc1cc845710a60af44ab401380a601d413b80730e7a0e64045867f21da05d4028896709c6498415e80131549022e02980750ba616bc03981b30b8a06c413b8195073207ec516800705a6071c30c82ff049e1ac203bc05300ee01cc0d7812500ea170c0d981b1258a19fc8aa810c80ef014c03b807300ea06cc2e283990b5e050c0e781c303a2259c05a808b0e960b4c01492a10579022e04582bd2536047a045c053016a16bc0a185df254101de0298073035e01d40d985c5036206541cc81fb0286161c2c480e506ea094404c84ed09e601dc0e894150f6d01de02985870afe16bc0a1870680eb01cc0d981b1035e065439e839903f6050c3ef834300ea029404585870b120dd4128809909e2038c279879700ed022e029807300ea06bc39e81950362022c8d987cf0f22174c30085af015a14f488981210f0e1c52056c05300ea01cc0d787910ba61cf41a181950b5e14e42f188c901ad022e02983430fbe022c09291130ba614ec05688c90ff502b645b80528117022c02940a580a601d403981af0e7a0d0c3ef81b3036209dc1cc81fb06c20db40728303014a291c9ef88d713564a6c14e40a580a60e64a8d80af05361e3c045c0770ba614fa03bc24d004d01d60298073035e0e640a189e101ca01d4a8d93fb00a617543e68a0880eb014c03a8143073227841df85d5128e1f3403981b104ee06bc0fd8a4727be02bc3fc916880eb014c0a1839913c2175403981af079a1e1c9ef916880e701cc39e8077068602b43fd8053011601cc39e8077068602b40b98619032a01d4052845d01ae118c09291eb0ba6181429d91f31095029602980730e7a01dc1a180ad0b5e035c2f185d30249022e039873d00ee0d0c05687df01163a4422890428117014c39e80ad00ee01cc3ef8343011609dc0f4814301ae04949be85d3050e10d2045c073015a1cf403b83430ff501de056808b0ff6014c03980df241247ac05285d32226281c3028077011616bc0a18ad112c650bc13b825c81bf022c05680d7929e04fc647407780a602942e9808b015a01cc1cc81fb02861fac4e786092676035c1ba824900ee037c27488d680ef014c2e985af0286347403b859081af02b404583f1000d029603981250e7a009c04580ad0732050c09680a501ae428c4d483b3212222044e18b4a81af2d2440d8b72814b014c2e193df13c1022e02980ad0732022ca8d878701ae03fc05241a18282453c73b4141827604d479f40a584ee029207fc67f0cf6137a06bc0d721da222206bc0530f0e0e64a8d827703f628b433f80a5844e07b2045c73d04ee0e640fd814124c2) (ReplayFast.packedGroup 6 0x21e427d82b880cb0c5c4148179011607d40328bad12560cfc5a4416795d22bec57c8ae7074e0df418f8a870791046e008811b006627ac5728af915ce2bc41c1816682f319e4414802704220cf40bc8195059a1b644f980330d7a107c57d41798422090c16583d102f10cf6068873d02f2039a108c011004e090c165875d105219e494883d5067a20a406880e70b7a00440bf83d50842099443a86bd042210745af442186fa322a19ec31704f609949fb831f16bd090e33c87bf062e226c38f81f510520044092833d08420e9401385c907aa0df41218cf3079213245a844219052009c2108179031d108633c801110521cf44f986bd083e18e43f28b5c883f1f94573433d83ea004419e802717962d7c5b98d0b0e7a20ac8888afa867b0f0c44d871f105205fc008816d004e2f2c5af912f0b960df48c380e710561604487841e83eb20a40bf801103ea034439e842501ce009c2c085bd02f20f541be833d16be461c415890f083a1d7444d871f083f1f5c2d1859f012e33d45d6441d83f2152c5a4885d17590cf60fa873d1052034407381790022109401383d506fa0e942de824316a2044c6ba88a30bea0c5c132833d1635090e3b4824287ab2f2c8518b5c83eb07d433c8011105205b435389f30066046c35e8afb15f22b9c57287650fca20ac013890f0116324457841f587aa10740088829004e025c29a816d011607d42d1868b0066046c5728af113d6059a20ec3d50cf220a420e4243863e090a20ec16d012e34044f985b103e90f560bb84a302da0f46144837307a20f544eb42e182623e5a133c267083e4142133c431083908de21082a504ce080c11b8aef05c21a941c885db103a424497781a524050b860508b9e846f099c57780970ba2080c5b284d7173a00445cf8a73123e20ac44193ed27764bbc9348905118e1af43ae82e1046e09945a888251645135e04b8aef16ca1e642d283b3195e137426b8b3a84cf12e4068842504cd13761d98b65173e2e741be832b1ea6510c5ca84db86462202133c73d16ca009c1339537106224949de8b9c84cf080c0088027135220ac48780971b222e7a101c26701ea12e426d82031741136e133809701ea12e41d984db15de16940db80270a9629545ca88d91675136e13380f5052a12e426991cd173a507426cc54b1729135e1d3832b12f223842d28027172a25643a680e903d112fe011816c84cf12fc04b40f5812e12fc25c84d704722e7c577826701ea0f5c5d0803302422e7487282cd1729135e11c8097097e2e7c133873d07ad099e2d1837d1b220e9448c893111161bbc4c48da104ce2e82269c425004d12fe25f823889874fdc0bc42e796ca0b9c5844487888e1114752447f9d32114c82c447d9f5211147d64421854a2e82080c641247d03e616980ff02d50066107873b09d204a47db80f9127e04040b980ff021a29ec1e9811f003221fc2108455009237d2210cca50892327a00cc47d08fe007c210801886bb00cc689422b86ba2f22000c38d04f207ec1158001076e34bc56e442582e6039a211cc63024a0a5c9f8435d95ee02845e3421f86ba087a202c487012d0b3e0b9860908fa19dc00f41ad936205cc21182ed001a002c89581ad0bde101428382ce8847236c8b9440b884a108c2f7840a897b0d043df44bb86ce1b7225ac6410c32491403a911c892f13a4a91409d9efe3e947c28e771ace02747d9448b8916114421f906489173a7c21b8ea285d34c0417444818bfa068223dc431206911d62f78677156d11c68b388548883190455b440784ea06e21efc5f90bde24bc889436783720a6c93f432d963a2cbc59283a513090b4637586f120350a9e803828b085902b6056901900923a12039c2a500e61554013819382e6063e89780e682a7054c0c9913482a701544d8800709d205cc09481530b22233c2048c7300160d9a02ad167080a063c20385ef00aa05d2152c4bb012d01ce1e18555004e05cc153811907e2079c0ef81e5011e3fd421a80e70aee0a540688a7500e628f403692bd0f5e022416882a523421a4400792b1107621cc8a9920907b60b5c1c6832d08de0f7a21ac17308690a9e0b982a702ea063c21ac12914f50a9e0459166807f046415381d30cf6031c07381730e0a1be49478027007e097421884430aa6211479242a7818e129c2c080e6807f04640139051018e039c2c08313007e022403684370a4a3e7203ac121053a01d2152c2a705490fde7b081311f350fc61fb844f07e10fde1fb8437088641321fbc3f720a5107e2249068883b10f482c43f7886241721f8c43d0892412a1f2c9c517950d9e094836702a600344a243e38b9e23741c28b7287c3130c11c43df9da21ea476343d7812e08e425f8b64824f05cc09343d382e62adc0af89c8879b187c87c43af89d20d521cfcab702be2812093c129024d023e04780af886e02ba047d031086240e2029c08f00a5046e08d805285cb0b94029426784ce014a1cbd56300a50e563ba8052871f1b3c02943818e92014a1b9c6f300a50db668e805286d7148402943678bda014a1aacec500a50d463c08052869f205c029433d87ca014a014c02900a50c9e2c58052816302c402943238cce014a190c3e100a505de0bb805286371654029431390d2014a181ca3f00a50bfe9cf805285e32604029417f82fe014a176c2f100a5))) (q (ReplayFast.packedGroup 6 0x3f7401788e51efe1b940ea87c91f1d05060aa802901ce0bc40948104809b39dc22a8e770c6603fc22b8f9f006200b47d9804781ae0b1416c400d88ba3eb406f845f08ae3e7c0d0862f0eba39dc018802d1f66011c7c2929b133e14fc06b800d058a1812023ce770062183c3cf8156801b0ae422e8fad08ae3e7c22f8e7701fe035c0a08d651ad200340058047009a3b0c7bf941705be0b2c7da42df8a664422165c60f006218bc3cf8fdd11ce44ec9a18f8f0392055c7c242b9857227047cf84491fb23eb215ccd651ad239dc02484551f3e3eb410f81a0852701ec8f6428789221c4c31285910a0e05c213dc287087a09ea143cca5087e383213dc4551941097e3438102847705543424237801e0fc2118c027048201ba116d237244a1062110c10f17bd07de07f81f6843b08e42638bdf17590846009816c840321143af8ace83fb031c07341f7818e1092029c0532129071e00789f283531e1c0b6418b8352062a08cc46d023103b6144833b14fe0a241c583db06c2088491881df23ce27ca039c07300dd024e09080d1001e293c35b92410d0e49140ff8399172e28c4049801324c2146414940a3829202f400784b90066025c10285a51962028c41188ab091a11dc35b81290f96071c46c8cdf01be1644274850b004e3af42ab80ed168906c6302836c82ef0c9433a41578c66016c7ee810da4ae020a081c61f0d3903de0af8441037102c63228ab6811b1c9c3aa872317a501be03787990aae02340948498811b003c2694055801e039c0ca812902a601548ed83f080df003c5ce806500de052404680b12aae4b344f9816c81632e740378149011a023c33d800f02ea02c409480f7080205b4144834104f50236032800f02e6022c00b817700aa08dc04681f50206054c96193510bde22e43964103801e44d47ec92df05d10236032800f011901be007806f01a2039c1088b9d00ca155207bc00f02fe019453e920a8197147c032808f081619ec058c00f00ca0d240ba408f80ca003c1d8808d8cf60fc2037c16d0e7a2bba033c4dd1741012e318865d11ca1b9464c9237045a0b5c551401581ae15742aa8567002a01140258721086a426c3e08ba88097119c21a8026802b00542248431009604c41708fd91f25012e00a8431089240f4038927b1fb23d7200ac5551f2204c47ab804124f64aec038806f1e26023c219902f1ffe003c0f2863f12361f2442488a1083212bc25a847a80230d8c55e400f8206005400780111052012c0b5882922321c24368404b90521f6200ac015009e012a00ac10d105200544d8800f25aa2152025c015001e120200ac10d10520054176804b021a20a400a82ed02da050c00781a3049a08241af81ad08e213a40f480b1042a48241a791f0802b037c0b680d1028620a4086801102ae4b6c8b98c73245a13a407b80150b2220a400340158bde163424188cd24e200541008fb105be454c1ba400f80ce20a43908011105209fc4b88ac7060a05840658089001e02340d789cc80cf0044414897100ce0224065c1b11399019e008882912e209fc18c8a510016482453a816d00ce0d5c1ad86fb04bd006e00b87208023043404b8103003607f40658011162e08c455a8b308023043404b8103003607f406588f5047620a425c81f700220f9410e809712da0a1a008c10d012e040c00d81fd019607dc4148011125107de08680970206006c0fe84b9057249a4008909103ee081444088d483fb09c45b940cb819608ec1cc86a50036043404b80d101a620a425c82b904622f2c5d08b31105e424441985cf08f22b243ff888109ca12cc43e840f004e05cc14281fd145a0b2c4bf8bc8859719ec3d642b9a4d24244440882b121e006c086809709720f9466089890b461d7418b832b1c7e07dc38f87ba819708ec352801b020623d40868097105212e45678ced0ba209c41be84b701960a1c11f84dd057227641908d16857315745ca42878ba233b41be84b701960a1c42282b90aba2c9215cc9d906422c62143c32b065a136c1e4427189722c7411f8b64843b087457e4243a89e081211dc10302d9087611f8b0882a70b4c0a98174842305cc01341f58bf624e430441cbaaae1f6207cc3d301f102360b9808c837f021c2cb407f90520484073807f225d05363d28f6e80ff332c39e8121041627ac090820b0e7a041c032821b00460f344ee4065905219e40328121002e0a1c13882cd1ad64524699406580ca01fc1448337238a187c1b9407f80ca053403f8339238901fe41482cd02da153403289d90116009c1d480650cf2004441483390f7e09ec3ae877b0a9e099413f82851ad60ff4069940f037e1cac22d81cb00fd06fe3ae842b037e05d403fc21d0dce07d403f84c319d907d6567807f82f207d409e8f171e123c6403f8f1483eb3b8c7728edd00fe3b820bccee7027a3c6a0b3c3b30bca26a20a6c0650cf20ce43df877b238a08ec33c8829225e10942ad411b8052441c03d831480cb05e40bb8829011610942c980d10236025c0fa801102ce053403280ef16ce2eac3f08bac829b37745ae4065905205e4212859303ea00440bb80d1012e022c08d8167029a20740328bcb17562e7c3e285cd08f221e427c82b880cb20a40bc84250b2607d4008817701a2025c045811b02ce053440e87c30c721c7c8e2806516e62d9c5b285cd08f2) (q (ReplayFast.packedGroup 6 0x1c493d803b025e011c2229037257e078438582d10471011e01a802b07e201c493d8615257e078483c870b20561bbc11c403b9eca11147b640358056270401a800d072a131201cc027006f044c006403597ba00ae01580318916222402d803120de1144752403188aa113c751402f9956115471b402b805605ac00681a1009e04d46628570805700ac20787d90342013c85883970e4100ae006802f0056002c89b402b801e00ac3ec80b1039605cc0d080d70f6614fc19f86048057003c01580b1073e057c1b7802680570034015802f826a3a7a015d2d521621244003955702e6191c1a88059026632aa006cd691aca00ac7d4800f001a03fc0178fad00623e94322913701623f64aab800b1cee05cc167914d009242c47cf403180563ea400680ff006210fc73b4031805e3eb40158fa9001a03fc24281e503be074c7c78f7f1f0a10c47cf9305008a3b0c95d80351ded00be0158fa9001a03fc224843d08aa3e7c7d289c11ced00360158fa90072003473b84651f3e00c47d6845f1f4a18c40178f3f111a43dc473918f001a39dc0188fad00563ea401c84651f3e04f47cd888d111e467c22f8fa50c62155c20b8069039e3e12017c00d1cee01040178f7f007200ac7d4845f1f4a11947cf80311f5a00dc3d5855f1f36073c0f08f851f1e01a456c4037807a18c4307918f19a6239c14f90f7036209841fa402f80623eb401c802b1f52003473b845f1f4a18c42328f9f005e3ecc0ed8f9b0f5604f479f82c9038a463c7c282d911ce23940348ec321ee467c41c854b082d00be0068e7700623eb401c802b1f52117c7d2863108ca3e7c3d2802f256e3cfa017c0311f5a1e9401c802b1f52003473b845f1f4a18c42328f9f038a075c0168f851f1e00dc44b804c801b02040d080311f5a00ac7d48081001a3e9402e811f00720ff47d9803b1efe00bc0868902807700c47d6802b1f520204006811f07fa3ecc7d2890300623eb40158fa90102003408f81b31f4a35946b488e50dca04fc7cd81d503863e3c7c280df28a6325c8fb8faf0d1a3bda01cc0311f5a112421e84551f3e3e943bf8e76806300ac7d4800f006211a426f40318062078c06b403180563ea400784df1f1e00e47d78e7700563ea42318f9f0062035c0e889331f0900e673b802b1f52118c7cf803108ba3e9406b813f03ba336c7da81d104be0272015c03b0406014c33e84b900723e7c029817f1f5a00ac7d2836d00ae1ba403f806f095212ac7d78ef701a609547c280270096148c7da402b9f5a015c02980391f3e116c73b803b0972068402783fd008e3ecc761860d0f4a00ac0ab8f850052039c105914880af00ec101405380a600ec01c8f9f1aca35a460881ad1cee10ec7d2403b8076015c21b8fa480af015c01d80391f3e12e402dd1352aae002c04590b080af00ec029c0391f3e3eb422984391cee4bac7d2403b890a00e47cf81f705e204840298fad00ae39dc1178fa50c6200ec77b802701a6148c7da805b09523ebc12582551f1e3e14378804b8c921a1c053911d1f660194306804a80b733045d0403b80c600ea02bc48503ee0bc40298fad024212e4040817525363e1402d80571d8600ac041880510121b9445e84d1099e135436286e902723eba02bc081008e04ec79f405380723e7c1fc848508ce116473b8fa500ba014c03b8fae80a700e47cf82f1024207dc22c8fa5004e148c7da83f900a619fc7dc405380ca24da01cc44300a639dc02b81f7090a00e41f684b905e204645d9812100522a6c0808f851dee3ebc11e84ad1646185c05281d91efd014e02b848500720fb423082f11f4a0484080805303be3ebc77b8f7f095218dc0318ca72452105202bc203007219f422140399f5a018405e8f8f080a3b0c01c86e90dd6088c02b8fae80c302540308038812b12e423e83ed0626160417840619f5a1bc47c786eb1f5e1ba425c847d0446015c24281f7012a54b41238f011f9a3e147d28ef70c7e018401d40959f5a1ba43758faf0de23e3c1118057097211f40fb83ed012a1fc4699409589723eb437486eb1f5e1bc47c7822300ae121434386a91826040c7da862f048e4c247c28ef700c200ec7d2864b0976182a01dc4ab02f900e625c847d07da025401d823900de4c2477b84ad1f5e1bf401c403b812a3eb430784b908fa121426a88bb21ee0fcc01d8f3f03ee12147d680e51dee069c7d280bf06e23eba072c2390d4e066a04ac4b908fa3eb473b8095006212148ca8fe109a902f67d68443012a12e413286f1017a3b0c01cc3ed08d601c47d682390e16192c78084250042022c068815b04be041411381891f663cfc7bf870d0f4a13fc01c40bd8de216ca04ace77088e0fb425c82d302322ecc04a842501ce048410192a500de040477b84ad1f5d02562028ec3088e0344094815b040e089c7bf82b70a02041479f4057928202f2026cec323b23bda006ce7702763cfc73b8455001a3ed432784571f3e011c761802b1aca35a406b80df01ca01347c28633005a3ecc38886c90a660aec2c8404d801a3ed422b8f9f01fe00ac6b28d692536070c29981c91efe505c7c7809526863bdc41b8056808f05040268f85253639dc22a80ff08ae00347da852d008e03940aa85130209050632b82d31cee3ea422981411f0a12943198e7708a647641fe80d71dee3ecc3d2860d02ae) (ReplayFast.packedGroup 6 0x12c06f802b02e6009c0b681e1010a19f40b981210e163c04406879105f6192401a405982da16042bf804b01be33d4101802b003a07840e78173004e40a42ab88ef022600340928a4305f201b442780808097037c00e817323b6009c0f391c9014d007600e8068806b04840b9878d0c0201da00ec0df02e617f4521801d024a0be417a830100b200d417e802b02324b5430e8173004e04840f1867d0406012c688825d040241da01ac173024a0be417a8301003a00d402cc1730c8a046a01ac28f01be00c200ec173003a01641fc93450069007602c81730afe007418191ed00f600d202cc1730aea15fc28a8293023d0076288801d006b037c0ba401d82e617f43128409024a0c0417a82f90056318c0a2811b08ae00740b6895d04061c2c19880bd04122f42015c173012a00d402c81730056476c117845f0a9e1efa015c0350056016465b87c1025a144406f82d2806b00ac02c81730b0215d42bf86451fb2555c22c910700ca1174289807b0f6a0264157918b040500ae02c8173005600d405786451fb21ed422c910700f60292057c059005616142c185810aea02bc16f842b0f6201c406b40af8f7e05cc04ac0af00d305cc01c403582e600bc2c7402b80b205cc0159557013900ae02c809502e6009c06580df006a191422c910700f602943d9806902e6009c2c08575094e00aa052c173004e032c06f85810aea026415784a7040500d602c8173004e1f043db8035006d025606f817323b63f641178c8880b3037c04a8173004e029c04a8173004e0164006852506dd016604a800d026e016204ac16d01be029405881730cfe17f423580bf012a54ea05fc0a5016205cc33f812506721f0204ac173012a0294058867f08d60fec092833902e63c0c3df9211030a02fc34b8758817f0af41264095814a02c40b981250bfa02fc04a867f02e9025607f80952a761edc18087c0817f029405880df08d902ee0b98b68816305cc2fe91c90162037c08c40b1a162426c04e40a581be0294a0e8173024a17f42c2857f00ca02c47818c030cfe0ce40cf8355003a03841ff87bf060e061405f81a31baa02ea05fc3990d6d02f62c28583043102c60b98125191a50742bf885d0aea02c428b80df08e62a443fd40b182e6049419c867f063502be19c8124814f05d40168cf6814b05cc8e48030813b00bc3e0409588c6459a048c1250071020e0888b5a8103034452185fd024647b417e8259003a05740fd80ba80ef1e549bb81030f9e304c4d18e3a80d703440a18899084d01a693081a080c700bc8b3817b0f81017600791e70df2085a01ecb2504d62d9a017c03d005e0174030c267031a005202ec02f007a2152017c02f268a0052017c1730682063c0b981f5067e0d0401e802f086a4d4496187b70bde1d643e580151dda003c26f80c702e614bc2498590805f00f400784df02e6031c0738007002a05ac2978491005e164202bc4df02a500f601e817306823bb430c866d0bba0ce43da818f00ae087c0f490b12412005202bc1e700ad00f619c803c80af005496f87d880830a543e58173040e015c02e842503ee12e457d81431826187c35a86890b2227b427284e9175a0e741e1855f00c2026c0d18ba11792025c11c8d9d0b9e0b1c23c859d07c6220443c8041026a32b2030cba1012e08e46ce84790379017602b83c302da016e1ce8c1300b642ac96d81a280b705cc14a80e7073a1f2c26f80150562128429781a3257a1f6202bc00f036d014e23c895a809f0244114404d82260e12025c0d521aa0eec5594047892e0db2021c44d090e11fa01ec125002900d629c9266805b003409b800d005a0e5401a8043005a00f40168015001a073c01388410a4a04542ab86f12012198c9024043805a00340f08137072a00f61468026806b41a42928026805b00342628021801a005422f846108b6022c0fb842501a200d40168799052a008420d81370262157c3d28043007a0f340a6403d820e04145d8937f007a03d483a404397b636bc641403d80fe07840ed82bf066230cc51c8967150a1ae201ad06f20b2013c08284051da900b600a845f084a03440fb808b08361184006802d20de013c1018105026e01fc0328ed5208a0f3c0f081db057e010a016c01508be10940688295004207dc045841b0a3e116c2308015001a04dc098803507ee3dac7b281cf03b6080c7a88f4f00ca0f34319803d005a3dba01ac107020a00d482b90371d9a080c0f081db057e0cfc1e7807f0087259c51c40358c1e00d47ee844b0c661ba407a9043039e403201ac8e711d643dc462856909fe00d483a90430f624dfa01ac20324260194764937f1dad00ae1018cf2802b011c02180350056003400a81e103b6012c5478267144201c4936804f009a04c475e404f82623db2026c04d262e44ec473804f0892416a027c62d0dda159c32d404d88923fa2025c0411192099a024c00d026e0fda023c02b03ce005600681370029010e01a802b001a010c0f281df03a6079c023927b00e201ac0258049015d012e93d806b00e2419482b8ff52052403479988df040e083411d8ed28093012482890051e460b742558113045901262178368808f00ac02181e7006a00345008fd9015e04bc7b3842f1ec9010e015803507e201c4044927b24da010c0238a01257e07840e78aa6808f00d4006802b07e2)))) (q (q (ReplayFast.packedGroup 6 0xcd4558944f27b23eec35d81eb0dae0d6418480790c9a1c74075803b0066003400f8125289e0cd4018867d05122ac40f5830927b2082c014803f0d76071c326807906b21c74075807f045500fe00f8031070205b4144839127b2049201dc00d0062082c33e8029079e27ac39f4039806219f40df8108806f00c433e81f1056a0b0419d8f74803f007c01c4033801a00c4105867d00523b6476a87a10f363b244498ed6804300c433e800f08d62864028401f806207dc1c08037003e17cc01082850d710086006800f006205fc29f801f0e3210942be857b072a106c1c081f70cfa01fc0478e3b0b6a063a00fc0370062003c1ca841b03ee0e0433e801f0066018c350802100b900de006800f006219f40348289031d00c60068195001e0294018808b006600dc2148091066a0ed421192f8806f003c03940318096029439e803117562bc405080c5009e2eb2019c289014900c601880370066003c01f8072806300cc33492c3001e00c201bc4f7006600dc8b3403389ee010c1a4806f006613dc02182ef00760a9404c800d001e0aa4038804309ee00a400794f325860fc2038c03b01de03c40198043147a01bc15284f705de00a40078071050a1a946728b0d011a032482a407189ee003c037803b054a00cc0218a3d05de1414237854501da05b201dc03309ee010c177823700e20224961864b0d4600a4a79803b04e606640f08062807700ec04cc00f1ed5010e27b8043261a026488c8921014b00cc0b64043801e010a04cc00f02dd02563b58124811f003c51c401980320eba043c27f1501020600784e080eb058403a40778df212d2034c00f18650196094943680c7003c38540558ce611d2028c1292291013e006807f23120e3c33980548097003400782a880930ecc1d28b72805300340ca8028808f06d41024037801a0652019c00d01a2003c0734029801a003c032802f059a19ec00a80630f7e4a5c13340259a0e3642008c341001a1cf4012801100660494904802905e24b9c00682f1059a04a400382ad0ff6216450d875a8053003400882cd001e009401981250052137a019c00d00220b3400a8039072e117c06b4029864e0ebc23287fa80230094014806500661efc9088047006e0edc13e82a300220f9c51b82d5121217c40284037801a00a4178873d06ba00cc3df8047006e00a4032802505aa244406a83ef02f1011e024803780661efc3e08029004a1cf4083930105920a8c8f181ef010e0c9c39e80390042011a019c67f00531cf40149301004a444c00a4029804a005497387fa804b0034012877d0f7e43a4323800d004a1df43df90e9028e19dc3dd8029039a53143ac81f5297100a600680250efa1efc87481470cee28ec3dd83b504661d6408582a8804b00e40148065148609240168a43004e035439e83ef004900a68e48028805b09f40d7890680531fec2fe873d032e02dc0604025801a009428f80370bfa0494060833702f230e48e4802905e20d72014d43f04fa22b2012c00d0a3e0b341a080370252049405b81971872300c8e48465093d00761788014801b05cc013800d003a009401681a506b20a245588335076a003c0b981210e7a00a40198613061e4bdc94d8651147219f40e982310fb500ce2ba857f129624da014c01d001e009401681a507220a245588335024200a40258bd1147219f42aa4029804a0074144800f02e60484027928502061c2a012c01d0512003c0b988950166023c33d84bd0c4221c2006c037003a1cf401481730afe17f4092800d00d2155c57b854b0766059c5d4875d004a1d6c5a28a550b4a025c0cf8554801b043c00e873d047200a44d4882b1062243c4928033001a4edc9c28aee806705cc00e8125066e152c00e94c307221cf411c80290242131c57881670aaa00cc3ae866b0825003600e873d02422be4019854b0aaa003410e4069805204848e6854280b323745ce400d803a15fc0cf83270019013e0b98121110d00ae2a58bac805304840b9801d004e00ac5e485550a962eb4014873d15f500a6090801d29862f2c2bf80330712169c014824524e6209c5a4871f1232529a015c17311ed009600e8173004a0a441c5832f038100a607f814a803b01a40148059009e0ecc00e802b02e6009c0908113101620c44928081024a1e443ab82811f3101a603b8069009d02062de941b1c2e012a03bc173004e044c02c804f003a330477b8f1d00ee04f479682931dd500a60408029009e00ac0b98085804e428c5ad4029809e05cc01380291571020602781730cdd01a60158173004e47344224029809e00740158173004e04843ae875f00d200a4188810f18c60a5c18683bb030e21140b4406980d2043c0278bdf009e05cc013875f005604842a1407782e6148c0134069809e05cc013875f0eba016400e802b0242501406a8187108a01a42948f2880d3048406a8187108a3bca02cc173148600e2027c121005605cc01385571791012e0d7827f077605cca02830d1486205201ac26923d900b60b98090803b00740158173126e009a00ec04b003a0164042867d01be05cc2ba857f286e00b4781819f02da05cc78181e10aea1c2c01a820902ba0e648f3403582e6049417a82f90b0a160c0ac80bb0102013a016c04b003a02142c0816d005a203c055836a805b007402c804b0cfa037c016801d00b2) (q (ReplayFast.packedGroup 6 0xe4002829b001e401c1458234800b003c00687cd018e1874858951700ea05c400590070516001498587828073003c1b34037801a003c00a83c3000e007401693450062007c3e680c702ea09ec08f84910b22038c1b384f4803f00343e680c70bfe007c007815f0cee190c124802f053a401c1458495046900c6007802d268a001c018818d04ce057c1248972806300b49a28007006e00c40c68266806f09249734031801e001c220850d12e500b6007801d000e00541e18239002e0814136802d006201b40448045006e03dc0078015003a001c1e1829b054d00de0078239002a00740038017040a09b41e1815f0f1210b43ab81e1086500c6007800d002a0f0c003801d0472005c102826d005a1f34063803102be14c400fc01f02e900c60078007002e00c42208854806300343f38006805b003c00687cd018e10ac03d92df0a5e44ac92c853715121fbc145836525da062c2c8849101590076003802d003a00a600c842b00f649640dc401d805a001c3e680c70052094c00b801d006200340638267013a09ec143401d80520074016803704ce195404e4037800e00b4018c6770d3601dc2034029801a003c016800705d600b442a8029003a00b41a44029805a099a00ec01d005a00a4003807703710076014802d003a00bc3df401d801a00541e18007005a00a40188027006e215445383bd077e007401c909111021d5c1a24039804e154c1f54037a3b600aa018c00d042a4854503912b24b20f7c0d44029801e00b400380290062057c02a869b04e900a60169375085600a2018c02d0057018442a401d801e00541e1855311dd001e00380308033003400e4007802a0f0c02480191742173c015800f047200540038d03162e173c1e183e3009a00da015c00f002a08e45a4802b04da09ac58b803580262cc2015c015078a05dc4408027212200d40b24019801e001c00a8239003200ac1bc8af306422cea015c00f0056004c1f7803f064a28d2015c6d506422bfa00cc00f002a340c00c820524721f5200cc00f047209b40b18af3110226d41918b5113b22e72003c0150786001c00c816c800f003c00a80070daa08e401c802b1612348c57f402b801e08e400a803902c62bcc44090912116045c93492ef12024fbc9f68b510186043c3ae883d164500660078007007200541e18019200e0a2c06983ef01aa3c3c01584cb29de33b400783a7047242245ca84c1161100ae0078239040a2bcc24c4019801e001c11c8015007200ac1e1801901fe00ec102826d06f2422402d80668077132c07d94ef0076003c11c86c115e61bdc18f8b00803300340fe4007802a0f0c0b68015005a001c02081fb003200e40a183990d5e004c4c5800f0472010c2ae84c6808717445ef92a902220df45ae40418032003c01c83ef002a174484792a906fa1abc676403f801e08e42e886e325520ddc58c4019801e00e400c83ef026e2f7a00cc015078600640b6403b801e08e45ca8b9f16a22c242cf893c80732eb401580150786012401c8b172522003c11c8015029213040208bca80731abc5d6803915f600545e589f71742003c4c382391332017c598898904ee0c5c30140398d5e2f2c00780b5002a08e46548b4907262cc44cc8ba08057009c01584d9001e0e8c0134031a5220052015c02b004d00b600682f08033004c05a8392802b003400a82f10e4100560fb800f003200b40188b73047200545b24031803246240138019005a0924244402d806246240138557001e0044018944f040a0cd48c48239173a17a4596802d148618f2018c01100622e740078239002200c45e486c127da249441883b31016237401bc027006b043c0144031806e23da00cc031006a0064048803783ee159a00fc11f04f64c2a00cc011179200340088b5b01060bc400680110e7a2bdc10d875d00462f1c2d383ab108e2d148ba86bd173a173c0c88561105e20b45d487ff1186007c013808b093a006201ac03116e600d45b78263003500d647b800d00622dcc3e68017006a03fc7768b6f0abe2d9c1fc9283012a09448a683e90e221b2201ac03112ea2dca00ac015021e2372018c00f00622d2c5b285cd075a08e436092f50fc500c60078239002200c4019c08300b100c6018810f1a7e0082018c091005307dc00a4021801e08e446e8b50803f003c1f08241096214aa007c00d006600841518037006209fc040867d00d2007c03f8029001e05b40c9824d024a126c035899480430034018801f041619f403f8029001e00d401c816d024a07dc1c084250d76008429c876d045500e601a816d006606bc018827f0cfa0cd4a2781ea806b003401b8033006209fc00f820b0cfa00a400780d1006a004c21286bb024a17f452181af29aa213c06e81ed23f2068c036871d010e2da201bc00d006609fc00f80310416036c01b8039035e1a3a01bc00d003e036c018820b245e00cc13f80810cfa018c00783930f3a00dc198812503ee109402e80d1287900de006801f01b600cc13f8031041619f401b80c1287a1afa01bc00d0062082c00f922f006609fc33e800f01a210947819535006e07ca01ac00d001e00c40688425003e082c33e86a50d4610341ce8b69006a068a019c00d001e1b1c0b680310cfa01fc007828900661094010841b011d00ce0068031051219f40e3803f003e082c01481250bfa) (ReplayFast.packedGroup 6 0x340038005052a15245b38015004e0084274816d278a210c3664015802a001c5b2800715d2003c003854916ce236459a8005012e08e45ec831d160602e45a54015800e15245b388d9166a0aac1de831d16950026003801100122dca005cbd916c90026124801c800f0f0c00380090782003c00480070996002c11c8b3d002a2eb41d385bf1102422c1bf4015801e001c00484cb00162cf419283770472005c01380150b6e322a00ac00f0012001c0058005012e08e43b9801a8013003c00a8019179208e401285d115ee0dec0a88b2d000a025c10982051f8a003c1e18015004a001404b801904722bdc5e487570011009600c80151792002c5d48007005e2d144b089e701090066007801500162ea400383c311b22d1400c839d04ae096c59688ef05e62d6a00cc015006e2e72005c00f000e00541e18239004a002c5ce8ba10ba2132c59d837702a22c8c108800f047200545ce80070ba2132c59d837702a22c8c1e18b09070a480c19c82e68017003c01280050406005404b82392522002c00c800f001a009400282032522002c2e780070286025c23c83c3009216743e582950472132c609871f0e62210c364859109ca00ac58b8b4904da03c406c85a106a615ca015c7c526ca4c8a005c00f000a001c0a483c30092005404b823900162f2416d84cb0069002e0078007002a001404b82392646249c44585bf0056132c11f800a8057003c11c803111ba3f1404140258056009401c4037800e005401b4039897e001a01bc02900620e6c12b4025800e00541ce8257004a00c60078005012e08e416d8b2c805700540128b9c8053003c002809704722bdc5ec820480332f249fe8204800f0f0c4858019001e001c014837d0472001404b8d91121a424448c888b005600547bd8c5900622d6c5968d9d008d00c60078239000a025c6c889191116243484885a3078631640188037049201242df856d00162bfa01bc005012e364448c888b06fa3dec4a18b32806348e4a9b80268057003c00a83c304722ea457883a52a6e540c2df8f7b004e00f459e80fb16a500a60038015178e2eac0148b5d04922f2c0158af913b22d1c017c377064100ae0078015178e00a45ae824917960e9c0038bab000a025c11c896504262d1c58a874705220ccc65e4029802a2f1c0038bab000a025c1d0802913de2be42d28965044a2d1c44088830e8e424440f814f01d207a468580268053044400a8bc705ae00745e5831f000e2eac2e890a3149a009c1bb9239168d007600b8090800f003c00a8239000a025c0039199104e24646c88bc7103e220c1bd8213044a2c545ae8249036a2f2c2a891ca800f001c00cc00f0472001404b8af91b22246444589ef1b3a3dec62c8ae115ce06d45714007803a0064014800f0472001404b8d91121a422c9918919111642441be859d123a045ca8195371202262413280270eba0c5c00382a1164500a600780190472050c00a8005012e2f1c5cf83e527fa237458a8111002606745ae401d80520e9400e4029802a2f1c012c01704c1007600780150786001404b823906fa364448c888b003a092426083cb040a00bc477401d801e08e400280971b222464445837d01a20f0c1e583c9151a316413287571636094c00b8093049d00660078005012e08e45e58d911232222c00c801d04da09ac58b8b31036a271a00ec0051262025a00cc3c3009100560028097003a0064012800f0052007400282390f32025c2af8bad002a08149fe8b94802b003c014801d0abe2eb4002832b0472025c00a800915e100560078029003a157c5d6801516a61f2c195823902861b8c592887b002500660078029003a005400282390f320f0c04b826504da081400180190f96157c5a9803d175a21ec1d38b3d002625945784019801e1e6411c826d040a00a400e832b07860064018802b00923d4a018c005012e007400c8d911232222c1be8029002a0cac5338b5e80530074002832b012e00a400c837d18f23642017c005036900ae0078005047206d401e4029801e007400a800504721e6404b855f16a602e412d8205073a084c5784025804a006200ec8f7001a005400284e9005200b429d878b0f0a2d7c00e83c31dda00aa016c00f0836191421a805680530f0c77680288057003c00281268053003c00281270786007e00687cb09d204a4776816d0b220e74344851a803b003c00280150656025c11c800905ca2b9c4b08b32802b0f0c1718027002a007400f82d7065600340078021073613a414a879911b20bfc355816d0686004c39b869307de411a010c00d073613a414a818111a617ec3498bf8803f0034007800505c6009c00e84e9002a1f2c14a92910286164434480650d690076007855f07420cac11c8799003a08141e388812122033200ec00f002a0e6c2af8005012e08e469f8bad04ae006e59282db172900560028097002a06ac00cc55f175500561e1816d001e001417180270286049a005cae500262c62003c00f001a17443e28005012e08e40108b51021e11e499193670a7d001600682f1000e006c002800b0e42003c274843501f1002e00681fd002a0f0c776800d000a100400387cd10b2002c00c8029005500660078015003a0f0c00380f700ea00bc803828b0ea1002e002840323360062002c019003a001c00a83c3005a4d14018801f006e))) (q (ReplayFast.packedGroup 5 0x25c11c84790d824edc110891f124621343ff84e5099a014a004c00f001a000c00087c5000e001404b823900122d9c2ce85d116ca11e49db88dd123e043c0888113109a2d2c01384e527610026007800d059a000c00087dd000e001404b823900122dc42d18b650d8201245ef82711b4223fc0888383070e09945a58b35023a2c0a004c00f0006001c00280970472507442d8ae900162c0a001c00f001a001404b873d00121694001801100021f7411c8013045634fc8e68b5d004e2e7c1f2847917b21ee403e881d11822892009c00f001200140088001012e08e400980151a7e2d442fb8bd916360a0c03e4015801e00040198238802700440098015050600c45ce401580522e72009c00f001200140088001012e08e48e68027036e513c03e80a317b21262004c01115ee000469f8ae727fe2b32001c00f000a000404b8239013e168c00182991b421b045774003801e08e40008011000a1f743e9822b013e34fc57383dd103e243c0dd88c10fd900060078017002a004c0008bcb00122f24002873d0aae009c00c8b490652006c5d682c30116000c40883d91986513c680401b802a00242af8bc88033003c009801500121cf457d8005012e005c11c8ab1289e04ac34f807c802f00540098001179600245e48b5f0e7a2bec31a8b4911b203ca000c009002a2f2400280130fa6005c5af801915f64e14067890d212237748ee809101363404247818300022b3a00cc73d0025005e009873d001e001404b80151742002411c801315f622bc1214015801e004c01180050d6e00340078015002645d435e873d00460ee4002809704720e341018b9f15de0e249c288f9122e099440083db27460cec59d4015801e004c00a800f002e004c01180050012006c9a380188037003c009821b0eba1cf43e68009168a00c401485cf03f20e3413c81ff1446000c17b8b5a8033086c39e8023003203a400d8af9168e155c31a834b004d006e3ae8cb315ca173c0fc855715ce1e24013401983d223da00bc0130e7a008c0048a13001e004c00ac3b9000a025c11c838b002a0f6c16d812a802b0cec009c009000e2dcc00380130912009a009c00f000a025c0038b6f002a2dc45b2847907ae004c57489ff19660fb400380e9075e03bc5b34013800e0d1c0078005012e001c5b7801516e2168c11c8b6509d2173c00b80fd0026026c0548d310bae2294a7a8b4a8027003c0038005012e08e43f9801305b62c7200bc00f000e13a4002809716de00545b885a304722d9458189f1070e1d04489891510ce22ac6988c1d01360fb43f9820f06aa2cd4208871f01d20acc9cc826f16960d344684015801e) (q (ReplayFast.packedGroup 1 0x2c11085a3072e2dc4016801e801300240018001000e0c2c013400d800a025c2ce800700060024000830b004e2d94005c00f001a00042e887c5000a) (ReplayFast.packedGroup 0 0x3000e2d940078007000608e40008005001a2d9c00480970d82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39511 : (runProg 6 (evenMask 217) (s39511,get4 s39511 0) p39511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s39511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R (R Z7587 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R Z4439 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,Z5532,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6564,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z141,Z3614,Z141,Z141⟩,⟨Z1236,Z4619,Z1236,Z1236⟩,⟨(R u109 Z1917 109),(R Z5795 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2675,Z6820,Z2675,Z2675⟩⟩,⟨⟨Z505,Z3854,Z505,Z505⟩,⟨Z1396,(R (R Z4801 u8 8) u72 72),Z1396,Z1396⟩,⟨(R u44 Z2151 44),Z6148,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2876,Z7089,Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4042 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z4865 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z6394,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3038,Z7320,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,Z7654,(R u65 Z30 65)⟩,⟨Z1135,Z4502,Z1135,Z1135⟩,⟨Z1811,Z5605,Z1811,Z1811⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6614,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z265,Z3649,Z265,Z265⟩,⟨Z1309,Z4656,Z1309,Z1309⟩,⟨(R u118 Z1966 118),Z5994,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2773 118),Z6857,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3883,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1420,(R (R Z4817 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u44 Z2191 44),Z6190,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2949,Z7131,Z2949,Z2949⟩⟩,⟨⟨Z934,Z4156,Z934,Z934⟩,⟨(R u29 Z1554 29),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z6436,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3061,Z7362,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7708,(R u65 Z63 65)⟩,⟨Z1170,Z4551,Z1170,Z1170⟩,⟨Z1828,(R Z5672 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6696,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3718,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1347,Z4691,Z1347,Z1347⟩,⟨Z2035,Z6054,Z2035,Z2035⟩,⟨Z2795,Z6926,Z2795,Z2795⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4000 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u84 Z1457 84),(R (R Z4833 u8 8) u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2239 u108 108),Z6242,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2985,Z7202,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z1016 84),Z4332,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1604 u79 79),(R (R Z4898 u8 8) u72 72),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 Z2384 45),Z6472,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7497,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,Z7773,(R u1 Z100 1)⟩,⟨Z1199,Z4586,Z1199,Z1199⟩,⟨Z1854,(R Z5764 u103 103),Z1854,Z1854⟩,⟨(R Z2653 u20 20),Z6760,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u65 Z446 65),Z3771,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R (R Z4753 u8 8) u72 72),Z1370,Z1370⟩,⟨(R (R Z2080 u72 72) u103 103),Z6102,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),Z7044,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4022 u8 8) u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2259 44),Z6286,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3006,(R (R Z7247 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1032 84),Z4387,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5176,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2476 80),Z6518,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3234 u64 64),Z7522,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R (R Z7604 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1096,Z4458,Z1096,Z1096⟩,⟨Z1761,Z5545,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6570,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3618,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1245 84),(R Z4626 u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z1945 u54 54),(R Z5836 u103 103),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6830,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z509 u76 76),Z3866,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1406,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1406,Z1406⟩,⟨Z2171,Z6160,Z2171,Z2171⟩,⟨Z2885,Z7096,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4046 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z4869 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),Z6404,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z7334,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R (R Z7666 u64 64) u128 128),Z35⟩,⟨(R u118 Z1141 118),Z4514,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1815,Z5611,Z1815,Z1815⟩,⟨(R u113 Z2558 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z3674,Z281,Z281⟩,⟨Z1323,Z4663,Z1323,Z1323⟩,⟨Z1983,Z6018,Z1983,Z1983⟩,⟨(R u118 Z2777 118),Z6884,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3927,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1429 12),(R (R Z4821 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2209,Z6200,Z2209,Z2209⟩,⟨Z2964,Z7141,Z2964,Z2964⟩⟩,⟨⟨(R Z958 u20 20),Z4164,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z4886 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6444,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u44 Z3068 44),(R (R Z7376 u64 64) u128 128),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R (R Z7731 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1182,(R Z4558 u103 103),Z1182,Z1182⟩,⟨(R u44 Z1832 44),Z5701,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2612 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3735,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1353,Z4706,Z1353,Z1353⟩,⟨Z2042,Z6066,Z2042,Z2042⟩,⟨Z2802,(R (R Z6991 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z671,(R (R Z4007 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1470 29),(R (R Z4837 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2245 44),Z6250,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2989,Z7209,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1020 84),Z4350,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4902 u8 8) u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),Z6486,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7501,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R (R Z7786 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1205,Z4594,Z1205,Z1205⟩,⟨Z1863,Z5772,Z1863,Z1863⟩,⟨(R u84 Z2661 84),Z6768,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z459,Z3795,Z459,Z459⟩,⟨Z1380,(R (R Z4757 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z6118,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z7050,Z2840,Z2840⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4026 u8 8) u72 72),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1493 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2263 44),(R (R Z6292 u64 64) u128 128),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3018,Z7269,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1036 84),Z4410,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5433,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),Z6528,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3259 u128 128),(R (R Z7530 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,Z7633,(R u65 Z22 65)⟩,⟨(R Z1118 u54 54),Z4470,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1770,Z5555,Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z6586,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R Z4638 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,Z5939,Z1951,Z1951⟩,⟨(R u118 Z2762 118),(R (R Z6838 u64 64) u128 128),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3875,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1410,(R (R Z4809 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2182,(R (R Z6168 u64 64) u128 128),Z2182,Z2182⟩,⟨(R u113 Z2921 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z907 u20 20),Z4134,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1530 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2328 109),Z6412,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3048,Z7343,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,Z7689,(R u1 Z39 1)⟩,⟨Z1154,(R Z4523 u103 103),Z1154,Z1154⟩,⟨(R u44 Z1820 44),Z5618,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2578 49),Z6662,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z291,Z3680,Z291,Z291⟩,⟨Z1330,Z4668,Z1330,Z1330⟩,⟨Z1998,Z6030,Z1998,Z1998⟩,⟨(R u118 Z2781 118),Z6901,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z3990 u8 8) u72 72),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u84 Z1441 84),(R (R Z4825 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2231,Z6220,Z2231,Z2231⟩,⟨Z2973,Z7150,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z968 84),Z4179,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1568 29),(R (R Z4890 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z6452,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3082,Z7395,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,(R (R Z7740 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1191,Z4564,Z1191,Z1191⟩,⟨(R u44 Z1836 44),Z5711,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2616 113),Z6713,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3756,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1357,Z4722,Z1357,Z1357⟩,⟨(R Z2053 u8 8),Z6078,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2817,Z7013,Z2817,Z2817⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4012 u8 8) u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6258,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2993,(R (R Z7226 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1024 84),Z4367,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u80 Z1638 80),Z5120,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6494,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7510,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,Z7813,(R u65 Z118 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4607,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z1868 u108 108),Z5777,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2666,Z6775,Z2666,Z2666⟩⟩,⟨⟨(R u12 Z475 12),Z3803,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1384,(R (R Z4761 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z6126,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2859,Z7062,Z2859,Z2859⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4031 u8 8) u72 72),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1497 93),(R (R Z4857 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z6360,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3029,(R (R Z7292 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1040 84),Z4418,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1734,Z5471,Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z7537,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,Z7646,(R u65 Z26 65)⟩,⟨Z1124,(R Z4483 u103 103),Z1124,Z1124⟩,⟨Z1791,Z5585,Z1791,Z1791⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6596,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R u93 Z1293 93),(R Z4647 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,Z5974,Z1957,Z1957⟩,⟨(R u118 Z2769 118),(R (R Z6847 u64 64) u128 128),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u15 Z529 15),Z3879,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1414,(R (R Z4813 u8 8) u72 72),Z1414,Z1414⟩,⟨(R Z2186 u108 108),Z6182,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2934 113),Z7122,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z923 84),Z4146,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1534 93),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z6420,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3052,Z7351,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,Z7697,(R u1 Z43 1)⟩,⟨Z1160,Z4542,Z1160,Z1160⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨(R u49 Z2588 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3689,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1341,Z4682,Z1341,Z1341⟩,⟨Z2030,Z6038,Z2030,Z2030⟩,⟨(R u118 Z2785 118),Z6907,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z3995 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u84 Z1448 84),(R (R Z4829 u8 8) u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2235,Z6228,Z2235,Z2235⟩,⟨Z2979,Z7177,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z972 84),Z4187,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1583 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2364 109),Z6460,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3100 u128 128),Z7490,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R (R Z7758 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1195,Z4579,Z1195,Z1195⟩,⟨Z1847,Z5751,Z1847,Z1847⟩,⟨Z2649,Z6732,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,Z4727,Z1362,Z1362⟩,⟨Z2068,Z6092,Z2068,Z2068⟩,⟨Z2828,(R (R Z7036 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4016 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1485 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2254 44),Z6272,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2997,Z7239,Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1028 84),Z4381,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u80 Z1649 80),Z5150,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6502,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R (R Z3182 u54 54) u64 64),Z7516,(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R (R Z7839 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1229,Z4612,Z1229,Z1229⟩,⟨(R u45 Z1873 45),Z5785,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2671,(R (R Z6805 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z495,Z3827,Z495,Z495⟩,⟨Z1392,(R (R Z4766 u8 8) u72 72),Z1392,Z1392⟩,⟨(R u44 Z2138 44),Z6134,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u118 Z2867 118),Z7082,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z830,(R (R Z4036 u8 8) u72 72),Z830,Z830⟩,⟨(R u29 Z1502 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z6378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3033,Z7311,Z3033,Z3033⟩⟩,⟨⟨Z1065,Z4431,Z1065,Z1065⟩,⟨Z1749,Z5522,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6556,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R (R Z7556 u64 64) u128 128),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,Z7595,(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),Z4442,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,Z5541,Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3615,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1238 84),Z4620,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1920 u103 103),Z5800,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2681,Z6821,Z2681,Z2681⟩⟩,⟨⟨(R Z506 u76 76),Z3855,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1400,(R (R Z4802 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u44 Z2152 44),Z6154,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u118 Z2878 118),Z7092,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4043 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3041,Z7322,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,Z7658,(R u65 Z31 65)⟩,⟨(R u118 Z1137 118),Z4506,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1812 u103 103),Z5608,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6616,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z267,Z3651,Z267,Z267⟩,⟨Z1316,Z4659,Z1316,Z1316⟩,⟨(R u118 Z1967 118),Z5998,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2774 118),(R (R Z6862 u64 64) u128 128),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3884,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1423 12),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 Z2197 44),Z6192,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2958,(R (R Z7136 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z936,(R Z4159 u103 103),Z936,Z936⟩,⟨(R u29 Z1555 29),(R (R Z4883 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z6438,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u44 Z3062 44),Z7364,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R (R Z7711 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1172,Z4553,Z1172,Z1172⟩,⟨(R u44 Z1829 44),Z5674,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2603 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨Z1348,Z4698,Z1348,Z1348⟩,⟨Z2036,Z6058,Z2036,Z2036⟩,⟨Z2796,(R (R Z6931 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4002 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1462 u76 76),(R (R Z4834 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2240 u108 108),Z6244,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2986,Z7203,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z1017 84),Z4335,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1606,(R (R Z4899 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u45 Z2385 45),Z6478,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7498,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3550,Z7774,(R u1 Z101 1)⟩,⟨Z1200,Z4587,Z1200,Z1200⟩,⟨Z1856,(R Z5765 u103 103),Z1856,Z1856⟩,⟨(R Z2654 u20 20),(R (R Z6763 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,(R (R Z4754 u8 8) u72 72),Z1374,Z1374⟩,⟨(R (R Z2081 u72 72) u103 103),Z6106,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),Z7045,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4023 u8 8) u72 72),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6288,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3009,Z7254,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4392 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5190,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6520,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3235 u64 64),Z7525,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7608,(R u65 Z19 65)⟩,⟨Z1101,Z4462,Z1101,Z1101⟩,⟨Z1762,Z5547,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z6572,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1251 u72 72),(R Z4627 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1946,Z5870,Z1946,Z1946⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6831,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z510,Z3868,Z510,Z510⟩,⟨Z1407,(R (R Z4806 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2172,Z6162,Z2172,Z2172⟩,⟨(R Z2891 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z883,(R (R Z4047 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1527 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),Z6406,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,Z7337,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R (R Z7677 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1142,Z4515,Z1142,Z1142⟩,⟨(R Z1817 u103 103),Z5612,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,(R (R Z6628 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z282,Z3675,Z282,Z282⟩,⟨Z1327,Z4664,Z1327,Z1327⟩,⟨Z1984,(R (R Z6026 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u118 Z2778 118),Z6885,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z3978 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u12 Z1432 12),(R (R Z4822 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2215,Z6202,Z2215,Z2215⟩,⟨Z2965,Z7143,Z2965,Z2965⟩⟩,⟨⟨(R Z959 u20 20),Z4167,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z4887 u8 8) u72 72),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2357 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u44 Z3072 44),Z7386,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z7733,(R u65 Z68 65)⟩,⟨Z1184,(R Z4559 u103 103),Z1184,Z1184⟩,⟨(R u44 Z1833 44),Z5708,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2613 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3738,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1354,Z4711,Z1354,Z1354⟩,⟨Z2044,Z6068,Z2044,Z2044⟩,⟨Z2807,Z6993,Z2807,Z2807⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4008 u8 8) u72 72),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6252,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2990,Z7212,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1021 84),Z4358,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z4903 u8 8) u72 72),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6488,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7502,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R (R Z7795 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1210,Z4595,Z1210,Z1210⟩,⟨(R Z1865 u108 108),Z5773,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2662,Z6770,Z2662,Z2662⟩⟩,⟨⟨Z466,Z3797,Z466,Z466⟩,⟨Z1381,(R (R Z4758 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u109 Z2115 109),Z6120,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,(R (R Z7052 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4027 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1494 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3023,(R (R Z7271 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1037 84),Z4411,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5452,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3260 u128 128),Z7533,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z7634,(R u65 Z23 65)⟩,⟨(R Z1119 u54 54),Z4474,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1786,(R Z5560 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R Z4639 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u118 Z1953 118),Z5954,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2763 118),Z6839,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3876,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1411,(R (R Z4810 u8 8) u72 72),Z1411,Z1411⟩,⟨(R Z2183 u108 108),Z6170,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2927 113),Z7118,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z920 84),Z4138,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1531 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6414,Z2329,Z2329⟩,⟨Z3049,Z7344,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z7691,(R u1 Z40 1)⟩,⟨Z1155,(R Z4524 u103 103),Z1155,Z1155⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6666,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z3682,Z292,Z292⟩,⟨Z1333,Z4670,Z1333,Z1333⟩,⟨Z1999,Z6032,Z1999,Z1999⟩,⟨(R u118 Z2782 118),Z6903,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z3991 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1443,(R (R Z4826 u8 8) u72 72),Z1443,Z1443⟩,⟨Z2232,Z6222,Z2232,Z2232⟩,⟨Z2975,(R (R Z7151 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u84 Z969 84),Z4180,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z4891 u8 8) u72 72),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2361 109),Z6454,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3087,(R (R Z7396 u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z87,Z3531,Z7742,Z87⟩,⟨Z1192,Z4575,Z1192,Z1192⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6714,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3758,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1358,Z4723,Z1358,Z1358⟩,⟨(R Z2055 u8 8),Z6086,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2818,(R (R Z7015 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z696 u13 13),(R (R Z4013 u8 8) u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1479 29),(R (R Z4842 u8 8) u72 72),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u44 Z2250 44),Z6260,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2994,Z7227,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1025 84),Z4368,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u80 Z1640 80),Z5124,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2409 109),Z6496,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3158,(R (R Z7511 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R (R Z7814 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4608,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z1869 u108 108),Z5778,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2667 84),Z6776,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,⟨Z1385,(R (R Z4762 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u109 Z2128 109),Z6128,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2862 u54 54) u64 64),Z7064,(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z4032 u8 8) u72 72),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1498 93),(R (R Z4858 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6362,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3030,Z7307,Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1041 84),Z4420,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1735,(R Z5484 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6538,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R (R Z7538 u64 64) u128 128),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,Z7648,(R u65 Z27 65)⟩,⟨(R u118 Z1128 118),Z4486,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1799,Z5587,Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨(R u93 Z1299 93),(R Z4648 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u118 Z1960 118),Z5978,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2770 118),Z6848,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u15 Z531 15),Z3880,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u12 Z1416 12),(R (R Z4814 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2187,Z6184,Z2187,Z2187⟩,⟨(R u113 Z2939 113),Z7124,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4151,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1535 93),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z6426,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3054,(R (R Z7352 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,Z7703,(R u1 Z44 1)⟩,⟨Z1165,Z4546,Z1165,Z1165⟩,⟨Z1825,Z5667,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6690,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3690,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1343,Z4683,Z1343,Z1343⟩,⟨Z2031,Z6040,Z2031,Z2031⟩,⟨(R u118 Z2786 118),Z6909,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z3996 u8 8) u72 72),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u84 Z1450 84),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2236 u108 108),(R (R Z6231 u64 64) u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2982,Z7180,Z2982,Z2982⟩⟩,⟨⟨Z979,Z4314,Z979,Z979⟩,⟨(R u93 Z1590 93),(R (R Z4895 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2365 109),Z6462,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7491,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,(R (R Z7765 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1196,Z4580,Z1196,Z1196⟩,⟨Z1848,Z5752,Z1848,Z1848⟩,⟨(R Z2650 u20 20),Z6748,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,Z4730,Z1363,Z1363⟩,⟨Z2070,Z6094,Z2070,Z2070⟩,⟨Z2831,Z7039,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1486 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6278,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2998,Z7240,Z2998,Z2998⟩⟩,⟨⟨(R u84 Z1029 84),Z4382,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1654 u128 128),Z5158,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2435,Z6504,Z2435,Z2435⟩,⟨(R Z3207 u128 128),Z7519,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R (R Z7841 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1231,Z4615,Z1231,Z1231⟩,⟨(R u45 Z1879 45),Z5788,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2672 84),(R (R Z6817 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z502,Z3829,Z502,Z502⟩,⟨Z1393,(R (R Z4767 u8 8) u72 72),Z1393,Z1393⟩,⟨Z2144,Z6136,Z2144,Z2144⟩,⟨(R u118 Z2869 118),Z7083,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4038 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),Z6386,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3034,Z7314,Z3034,Z3034⟩⟩,⟨⟨(R u93 Z1070 93),Z4434,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1750,Z5526,Z1750,Z1750⟩,⟨(R u113 Z2512 113),Z6558,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,Z7567,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,(R (R Z7596 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1091,Z4450,Z1091,Z1091⟩,⟨Z1759,Z5542,Z1759,Z1759⟩,⟨(R u113 Z2517 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3616,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1240 84),(R Z4623 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1924,Z5811,Z1924,Z1924⟩,⟨(R Z2705 u54 54),Z6823,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R Z507 u76 76),Z3860,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1402,(R (R Z4803 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨(R u118 Z2879 118),Z7093,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4044 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z4867 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3042,(R (R Z7331 u64 64) u128 128),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R (R Z7659 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u118 Z1139 118),Z4507,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1813 u103 103),(R Z5609 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),Z6620,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3671,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1321,Z4660,Z1321,Z1321⟩,⟨(R u118 Z1969 118),Z6006,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2775 118),(R (R Z6873 u64 64) u128 128),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3885,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u12 Z1425 12),(R (R Z4819 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 Z2198 44),Z6194,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2959,Z7137,Z2959,Z2959⟩⟩,⟨⟨Z953,Z4162,Z953,Z953⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z4884 u8 8) u72 72),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2338 45),Z6440,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u44 Z3066 44),(R (R Z7369 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R (R Z7722 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1174,Z4555,Z1174,Z1174⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3729,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1349,Z4702,Z1349,Z1349⟩,⟨Z2038,Z6062,Z2038,Z2038⟩,⟨Z2797,Z6946,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4003 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z4835 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z6246,Z2241,Z2241⟩,⟨Z2987,Z7204,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1018 84),Z4342,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1627 u16 16),(R (R Z4900 u8 8) u72 72),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6480,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7499,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R (R Z7775 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1201,(R Z4591 u103 103),Z1201,Z1201⟩,⟨Z1857,(R Z5767 u103 103),Z1857,Z1857⟩,⟨Z2659,Z6766,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z452 65),Z3793,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R (R Z4755 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2083,Z6108,Z2083,Z2083⟩,⟨(R Z2838 u103 103),Z7047,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4024 u8 8) u72 72),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z6290 u64 64) u128 128),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3012,(R (R Z7256 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨(R u84 Z1034 84),Z4394,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5421,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z6522,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3237,Z7528,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R (R Z7611 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1107,Z4466,Z1107,Z1107⟩,⟨Z1763,Z5548,Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6578,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R Z4628 u103 103),Z1254,Z1254⟩,⟨(R Z1948 u54 54),Z5899,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3873,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1408,(R (R Z4807 u8 8) u72 72),Z1408,Z1408⟩,⟨Z2179,Z6164,Z2179,Z2179⟩,⟨Z2893,Z7108,Z2893,Z2893⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4048 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1528 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z6408,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3046,Z7341,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R (R Z7684 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1148,Z4516,Z1148,Z1148⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6658,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z283,Z3677,Z283,Z283⟩,⟨Z1328,Z4666,Z1328,Z1328⟩,⟨Z1987,(R (R Z6027 u64 64) u128 128),Z1987,Z1987⟩,⟨(R u118 Z2779 118),Z6890,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z3979 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1435 u20 20),(R (R Z4823 u8 8) u72 72),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2229,Z6210,Z2229,Z2229⟩,⟨Z2967,(R (R Z7144 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R Z960 u20 20),Z4175,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3074 u64 64),(R (R Z7387 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,Z7735,(R u65 Z69 65)⟩,⟨Z1186,(R Z4560 u103 103),Z1186,Z1186⟩,⟨Z1834,(R Z5709 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3739,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1355,Z4715,Z1355,Z1355⟩,⟨Z2047,Z6070,Z2047,Z2047⟩,⟨Z2810,(R (R Z7000 u64 64) u128 128),Z2810,Z2810⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4010 u8 8) u72 72),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2247 44),Z6254,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2991,Z7213,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1022 84),Z4362,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5117,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2396 45),(R (R Z6490 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7503,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R (R Z7796 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1216,Z4596,Z1216,Z1216⟩,⟨(R Z1866 u108 108),Z5775,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u84 Z2663 84),Z6771,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u12 Z471 12),Z3799,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1382,(R (R Z4759 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u109 Z2116 109),Z6122,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2847,Z7054,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4028 u8 8) u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1495 93),(R (R Z4855 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),Z6354,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3026,(R (R Z7282 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1038 84),Z4414,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1712,Z5464,Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3261 u128 128),Z7535,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R (R Z7642 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1121 u54 54),Z4478,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1788,(R Z5563 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2531 49),Z6592,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R Z4640 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R u118 Z2764 118),Z6840,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u12 Z522 12),Z3877,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1412,(R (R Z4811 u8 8) u72 72),Z1412,Z1412⟩,⟨(R Z2184 u108 108),Z6178,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2928 113),Z7119,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z921 84),Z4142,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1532 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6416,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3050,Z7345,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,Z7693,(R u1 Z41 1)⟩,⟨Z1157,Z4530,Z1157,Z1157⟩,⟨Z1822,Z5660,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6668,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z293,Z3684,Z293,Z293⟩,⟨Z1335,Z4671,Z1335,Z1335⟩,⟨Z2001,Z6034,Z2001,Z2001⟩,⟨(R u118 Z2783 118),Z6905,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z3992 u8 8) u72 72),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u84 Z1444 84),(R (R Z4827 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2233,Z6224,Z2233,Z2233⟩,⟨Z2976,(R (R Z7162 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u84 Z970 84),Z4183,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1580 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z6456,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3093,(R (R Z7397 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z7745,Z88⟩,⟨Z1193,Z4576,Z1193,Z1193⟩,⟨(R u44 Z1838 44),Z5713,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2626,Z6715,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3759,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1359,Z4724,Z1359,Z1359⟩,⟨(R Z2056 u8 8),Z6088,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2820,(R (R Z7026 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4014 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4843 u8 8) u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6262,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2995,(R (R Z7237 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u84 Z1026 84),Z4370,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u80 Z1644 80),Z5125,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2411 109),Z6498,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3180 u54 54) u64 64),Z7512,(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R (R Z7816 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4610,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z1870 u108 108),Z5780,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2668,Z6777,Z2668,Z2668⟩⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,⟨Z1389,(R (R Z4764 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2133,Z6130,Z2133,Z2133⟩,⟨(R Z2863 u54 54),Z7066,(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4034 u8 8) u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1499 93),(R (R Z4859 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6366,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3031,Z7308,Z3031,Z3031⟩⟩,⟨⟨Z1042,Z4422,Z1042,Z1042⟩,⟨Z1736,Z5497,Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6546,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,(R (R Z7545 u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R (R Z7651 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u118 Z1131 118),Z4487,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1800,Z5595,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,Z3644,Z255,Z255⟩,⟨Z1304,Z4650,Z1304,Z1304⟩,⟨(R u118 Z1962 118),Z5986,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2771 118),Z6850,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z554,Z3881,Z554,Z554⟩,⟨Z1417,(R (R Z4815 u8 8) u72 72),Z1417,Z1417⟩,⟨(R Z2188 u108 108),Z6186,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2942,(R (R Z7127 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z927,Z4152,Z927,Z927⟩,⟨(R u93 Z1536 93),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),Z6428,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u44 Z3055 44),Z7354,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R (R Z7704 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1167,Z4547,Z1167,Z1167⟩,⟨(R u44 Z1826 44),Z5670,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2590 49),Z6692,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3691,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1344,Z4684,Z1344,Z1344⟩,⟨Z2032,Z6046,Z2032,Z2032⟩,⟨Z2787,(R (R Z6916 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z3998 u8 8) u72 72),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1452,(R (R Z4831 u8 8) u72 72),Z1452,Z1452⟩,⟨(R Z2237 u108 108),(R (R Z6232 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2983,Z7185,Z2983,Z2983⟩⟩,⟨⟨Z980,Z4318,Z980,Z980⟩,⟨(R u93 Z1592 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2382,Z6464,Z2382,Z2382⟩,⟨(R Z3102 u108 108),Z7492,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,Z7770,(R u1 Z92 1)⟩,⟨Z1197,Z4583,Z1197,Z1197⟩,⟨Z1850,Z5754,Z1850,Z1850⟩,⟨(R Z2651 u20 20),Z6752,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z4731,Z1368,Z1368⟩,⟨Z2073,Z6096,Z2073,Z2073⟩,⟨(R Z2834 u103 103),Z7040,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z722,(R (R (R Z4019 u8 8) u72 72) u103 103),Z722,Z722⟩,⟨(R u93 Z1487 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6280,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2999,Z7242,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1030 84),Z4383,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5168 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6510,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3211,Z7520,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R (R Z7842 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u84 Z1232 84),Z4616,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z1905 109),(R Z5792 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2673 84),Z6818,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z503,Z3830,Z503,Z503⟩,⟨Z1394,(R (R Z4799 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u44 Z2147 44),Z6138,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u118 Z2870 118),Z7085,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4039 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6390,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3035,Z7318,Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1076 93),Z4435,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,Z5527,Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z6560,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,(R (R Z7577 u64 64) u128 128),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z7599,(R u1 Z11 1)⟩,⟨Z1095,Z4455,Z1095,Z1095⟩,⟨Z1760,(R Z5543 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2518 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3617,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1242,(R Z4624 u103 103),Z1242,Z1242⟩,⟨Z1937,(R Z5832 u103 103),Z1937,Z1937⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6829,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z508 u76 76),Z3861,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1405,(R (R Z4804 u8 8) u72 72),Z1405,Z1405⟩,⟨Z2170,Z6158,Z2170,Z2170⟩,⟨(R u118 Z2882 118),(R (R Z7094 u64 64) u128 128),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4045 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z6402,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,Z7332,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z7661,(R u65 Z34 65)⟩,⟨(R u118 Z1140 118),Z4510,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1814 u103 103),Z5610,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z6624,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3672,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1322,Z4662,Z1322,Z1322⟩,⟨Z1972,Z6014,Z1972,Z1972⟩,⟨(R u118 Z2776 118),(R (R Z6882 u64 64) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z562 u76 76),Z3886,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1426,(R (R Z4820 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u44 Z2199 44),Z6198,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2962,Z7139,Z2962,Z2962⟩⟩,⟨⟨(R Z957 u20 20),Z4163,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1557 29),(R (R Z4885 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2339 45),Z6442,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3067,Z7375,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R (R Z7729 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1181,Z4556,Z1181,Z1181⟩,⟨Z1831,Z5695,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6704,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3733,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1350,Z4703,Z1350,Z1350⟩,⟨Z2041,Z6064,Z2041,Z2041⟩,⟨Z2801,Z6984,Z2801,Z2801⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4006 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2243 44),Z6248,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2988,Z7206,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z1019 84),Z4347,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1628 u64 64),(R (R Z4901 u8 8) u72 72),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2393 45),Z6484,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7500 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,Z7785,(R u1 Z103 1)⟩,⟨Z1203,(R Z4592 u103 103),Z1203,Z1203⟩,⟨Z1860,Z5768,Z1860,Z1860⟩,⟨Z2660,Z6767,Z2660,Z2660⟩⟩,⟨⟨Z455,Z3794,Z455,Z455⟩,⟨Z1376,(R (R Z4756 u8 8) u72 72),Z1376,Z1376⟩,⟨(R u45 Z2084 45),Z6114,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2839 u103 103),Z7049,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4025 u8 8) u72 72),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z6291 u64 64) u128 128),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3017,(R (R Z7264 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R u84 Z1035 84),Z4402,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5429,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2491 49),Z6524,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3258 u128 128),Z7529,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R (R Z7629 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1117 u54 54),Z4467,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1765,Z5550,Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6580,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z4636 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1949 u54 54),Z5907,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u113 Z2726 113),Z6835,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨Z1409,(R (R Z4808 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2180,(R (R Z6166 u64 64) u128 128),Z2180,Z2180⟩,⟨(R u49 Z2895 49),Z7114,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z906 u20 20),Z4130,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),(R (R Z4873 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),Z6410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3047,(R (R Z7342 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,Z7688,(R u1 Z38 1)⟩,⟨Z1149,Z4519,Z1149,Z1149⟩,⟨Z1819,Z5616,Z1819,Z1819⟩,⟨(R u49 Z2577 49),Z6660,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z290,Z3679,Z290,Z290⟩,⟨Z1329,Z4667,Z1329,Z1329⟩,⟨Z1996,(R (R Z6028 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u118 Z2780 118),Z6897,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z3980 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1440,(R (R Z4824 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2230,Z6218,Z2230,Z2230⟩,⟨Z2970,Z7148,Z2970,Z2970⟩⟩,⟨⟨(R u84 Z967 84),Z4178,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z4889 u8 8) u72 72),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2359 109),Z6450,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3080,(R (R Z7394 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,Z7738,(R u65 Z70 65)⟩,⟨Z1187,Z4563,Z1187,Z1187⟩,⟨(R u44 Z1835 44),Z5710,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2615 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3741,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1356,Z4719,Z1356,Z1356⟩,⟨(R Z2052 u8 8),Z6072,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2815,(R (R Z7008 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4011 u8 8) u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1476 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2248 44),Z6256,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2992,(R (R Z7214 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1023 84),Z4366,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5118,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R (R Z6492 u64 64) u128 128),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7509,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R (R Z7807 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4599,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1867,Z5776,Z1867,Z1867⟩,⟨Z2665,Z6773,Z2665,Z2665⟩⟩,⟨⟨(R u12 Z472 12),Z3800,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1383,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z6124,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2850,Z7059,Z2850,Z2850⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4030 u8 8) u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1496 93),(R (R Z4856 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2304 45),Z6358,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3028,(R (R Z7291 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1039 84),Z4415,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1723,(R Z5465 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z7536,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z7643,(R u65 Z25 65)⟩,⟨Z1122,Z4479,Z1122,Z1122⟩,⟨Z1789,Z5581,Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z6594,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),(R Z4643 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u118 Z1956 118),Z5962,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2768 118),Z6842,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u15 Z524 15),Z3878,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1413,(R (R Z4812 u8 8) u72 72),Z1413,Z1413⟩,⟨(R Z2185 u108 108),Z6180,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2933 113),Z7120,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z922 84),Z4143,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1533 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6418,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,Z7347,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R (R Z7696 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1158,Z4531,Z1158,Z1158⟩,⟨(R u44 Z1823 44),(R Z5664 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2587 49),(R (R Z6670 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3688,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1337,Z4679,Z1337,Z1337⟩,⟨Z2003,Z6035,Z2003,Z2003⟩,⟨(R u118 Z2784 118),Z6906,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z3994 u8 8) u72 72),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1446,(R (R Z4828 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2234,Z6226,Z2234,Z2234⟩,⟨Z2978,(R (R Z7169 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z971 84),Z4186,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1581 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z6458,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7489,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R (R Z7747 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1194,Z4578,Z1194,Z1194⟩,⟨Z1845,Z5716,Z1845,Z1845⟩,⟨Z2628,(R (R Z6730 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3761,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1360,Z4726,Z1360,Z1360⟩,⟨Z2067,Z6090,Z2067,Z2067⟩,⟨Z2822,(R (R Z7035 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4015 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1484 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6270,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2996,Z7238,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z1027 84),Z4374,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u80 Z1646 80),Z5148,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2420 109),Z6500,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3181 u64 64),Z7513,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R (R Z7817 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u84 Z1228 84),Z4611,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨(R u84 Z2669 84),(R (R Z6778 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z492,Z3826,Z492,Z492⟩,⟨Z1390,(R (R Z4765 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2136,Z6132,Z2136,Z2136⟩,⟨(R (R Z2864 u54 54) u64 64),(R (R Z7067 u64 64) u128 128),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4035 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z6368,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3032,Z7310,Z3032,Z3032⟩⟩,⟨⟨(R u29 Z1044 29),Z4426,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z5507,Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6554,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,Z7555,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,Z7652,(R u65 Z29 65)⟩,⟨Z1132,Z4494,Z1132,Z1132⟩,⟨Z1801,Z5598,Z1801,Z1801⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6606,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z264,Z3645,Z264,Z264⟩,⟨Z1307,Z4651,Z1307,Z1307⟩,⟨Z1963,Z5990,Z1963,Z1963⟩,⟨(R u118 Z2772 118),(R (R Z6855 u64 64) u128 128),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z558,Z3882,Z558,Z558⟩,⟨(R u12 Z1419 12),(R (R Z4816 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2189,Z6188,Z2189,Z2189⟩,⟨Z2946,Z7128,Z2946,Z2946⟩⟩,⟨⟨Z929,Z4155,Z929,Z929⟩,⟨Z1553,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z6434,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u44 Z3060 44),(R (R Z7361 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,Z7706,(R u65 Z62 65)⟩,⟨Z1169,Z4550,Z1169,Z1169⟩,⟨(R u44 Z1827 44),Z5671,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2591 49),Z6694,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z298,Z3694,Z298,Z298⟩,⟨Z1345,Z4687,Z1345,Z1345⟩,⟨Z2033,Z6050,Z2033,Z2033⟩,⟨Z2789,Z6921,Z2789,Z2789⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z3999 u8 8) u72 72),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u84 Z1454 84),(R (R Z4832 u8 8) u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2238 u108 108),Z6238,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2984,(R (R Z7187 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z988,Z4322,Z988,Z988⟩,⟨(R u93 Z1594 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2383 45),Z6470,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7495,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,Z7772,(R u1 Z99 1)⟩,⟨Z1198,Z4584,Z1198,Z1198⟩,⟨Z1851,(R Z5762 u103 103),Z1851,Z1851⟩,⟨(R Z2652 u20 20),Z6756,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z4732,Z1369,Z1369⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6098 u64 64) u128 128),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2835,Z7042,Z2835,Z2835⟩⟩,⟨⟨(R u15 Z742 15),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R u93 Z1488 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6282,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3005,Z7244,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1031 84),Z4386,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5175,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2470 80),Z6512,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3233 u64 64),(R (R Z7521 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R (R Z7852 u64 64) u128 128),Z139⟩,⟨(R u84 Z1234 84),Z4618,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z1906 109),(R Z5793 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2674 84),Z6819,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z504,Z3847,Z504,Z504⟩,⟨Z1395,(R (R Z4800 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u44 Z2150 44),Z6146,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2872,Z7086,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4040 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6392,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3037,(R (R Z7319 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1077 93),Z4436,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,Z5528,Z1752,Z1752⟩,⟨(R u113 Z2514 113),Z6562,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,Z7578,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39511 ok39511)
