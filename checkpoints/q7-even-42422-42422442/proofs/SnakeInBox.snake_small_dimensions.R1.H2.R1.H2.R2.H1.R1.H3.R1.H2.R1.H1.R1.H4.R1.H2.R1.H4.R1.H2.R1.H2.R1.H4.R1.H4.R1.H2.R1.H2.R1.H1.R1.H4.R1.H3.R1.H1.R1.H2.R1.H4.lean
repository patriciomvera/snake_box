import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s32092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 1044953867785797680) (lf 57349)) (node (lf 1286173) (lf 100065222246416) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 10403037198) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 1152996279987863560) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 4899086345) (lf 3162467) (lf 4899086345) (lf 4899086345)) (node (lf 7046897701) (lf 7895918118056491204636) (lf 7046897701) (lf 7046897701)) (node (lf 14295801989) (lf 12349300792) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 1062927584633159694) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206245908614) (lf 1143997876692082712) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071961176664227982) (lf 9371756731943835041836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13624713357) (lf 138003205521456) (lf 13624713357) (lf 13624713357)) (node (lf 2007157) (lf 140748495257636) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957683957892) (lf 12886237248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 117660629778496) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713690646) (lf 1071984265065775208) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1720445434923499582) (lf 9445480653445977653284) (lf 1720445434923499582) (lf 1720445434923499582)))) (node (node (node (lf 1597579) (lf 3473719) (lf 9445777902016500924472) (lf 1597579)) (node (lf 999903581552459926) (lf 7895909108658213191704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 1130531059349127182) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 9076689871766028861448) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 7379508363183486566428) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 16510050422) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 828743699055116308) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 878301993499017246) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12148170899) (lf 7896026214343152943150) (lf 12148170899) (lf 12148170899)) (node (lf 183625824469006) (lf 936849887965347896) (lf 183625824469006) (lf 183625824469006)) (node (lf 65428660084791) (lf 15972810800) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118208171548823) (lf 1008923977362178134) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 139652339056726) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 8559928836122088685576) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067201) (lf 8560181053094384680996) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 8560262136579375169606) (lf 13221568645)) (node (lf 125905692565637) (lf 7379481339386699038744) (lf 125905692565637) (lf 125905692565637)) (node (lf 70922862534705) (lf 936833944576983060) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315693637) (lf 101164465455116) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3539327) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915460010125) (lf 7084324430306089467934) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852041) (lf 1107975678689460260) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718443) (lf 140747555733526) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161191059) (lf 864785697394393132) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 8265006135112823734324) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206673) (lf 1071964473856475204) (lf 15101206673) (lf 15101206673)) (node (lf 140204310323383) (lf 135253084520516) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026205551422750854) (lf 7084234350616960499728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 1130504670667014152) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368585) (lf 90169080578056) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 9445561719338782097446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 8265006119719660945432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 891797948437413910) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 118756785979406) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973575) (lf 13087408144) (lf 1140973575) (lf 1140973575)) (node (lf 91276186993368266130636814) (lf 7379562407478526738462) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502109321) (lf 1130533259983028262) (lf 119310502109321) (lf 119310502109321)) (node (lf 17248886993) (lf 7674674279463350894614) (lf 17248886993) (lf 17248886993))) (node (node (lf 117108525670547) (lf 963869287243235380) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 7896107283534492270646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 972891879123910736) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443449529) (lf 135255500439656) (lf 16443449529) (lf 16443449529))) (node (node (lf 119307280507017) (lf 7379472327789397770256) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056381) (lf 1153006725885853704) (lf 2056381) (lf 2056381)) (node (lf 1126021966727823514) (lf 7969732104954111623176) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3375385) (lf 1044936275599491120) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 1153040260453302320) (lf 77978150488493595035746308)) (node (lf 103364630364308) (lf 8265042144118633463824) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953559213) (lf 85221681004558) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564909264) (lf 7969822176946659196936) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110510650499207) (lf 3178857) (lf 110510650499207) (lf 110510650499207)) (node (lf 7046832137) (lf 6641602571436743295004) (lf 7046832137) (lf 7046832137)) (node (lf 98531217821732469624815622) (lf 13288824902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 82473304375316) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175854093) (lf 954848888547205148) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 105564659515436) (lf 26941189365777) (lf 26941189365777)) (node (lf 15906414733) (lf 138004547862576) (lf 15906414733) (lf 15906414733)) (node (lf 1675403389523623988) (lf 118758396592166) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 30238650343447) (lf 954873085252239432) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 7896161336625625464904) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1130537662727225452) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099734106302) (lf 1044925280483147812) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 872488965) (lf 3391803) (lf 9076689904751377694788) (lf 872488965)) (node (lf 319523) (lf 7379409281792660979736) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 1130538755930636302) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 9076734907762302648328) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3277175) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 9371756723147742019612) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874311) (lf 747687708499165220) (lf 57729796874311) (lf 57729796874311)) (node (lf 200118431989804) (lf 7674737328758622568468) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 114908697043081) (lf 900827138461597726) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308920467) (lf 8265006131814288850990) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 1071957876786708536) (lf 6510223433) (lf 6510223433)) (node (lf 17114783987) (lf 107764488110136) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615985488019) (lf 1144031961552699459) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 1130484879457419272) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 666607514862911496) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 8781695104366632828964) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 9445777915210640457808) (lf 11074183301)) (node (lf 1026915284114751620) (lf 7084360455804573614104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806492703664705601584) (lf 1071941933398343700) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906709733) (lf 747674507178983436) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 878288798419763216) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 6715398556030482104350) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614661) (lf 828753601303609382) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718383) (lf 7969732112650693017622) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 8265042163909842763828) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 1130517868967493702) (lf 16309215443) (lf 16309215443)) (node (lf 16577896633) (lf 127556637229126) (lf 16577896633) (lf 16577896633))) (node (node (lf 48929945346069) (lf 6346382602065745772560) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992472) (lf 1130512367248523272) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101272217) (lf 107761266884616) (lf 15101272217) (lf 15101272217)) (node (lf 3326217) (lf 7969930279830390702118) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 11208302727) (lf 11208302727)) (node (lf 2617548809) (lf 109961363914776) (lf 2617548809) (lf 2617548809)) (node (lf 1728707) (lf 1044920335768289302) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 738668407435853838) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154370575) (lf 819744752580083736) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122137102) (lf 9371846796239801221150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 1107976778201088038) (lf 128107132035209) (lf 128107132035209)) (node (lf 140753462198480) (lf 7969885235038023893014) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117108525703317) (lf 864791194952532022) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772796967) (lf 117659958689846) (lf 31339772796967) (lf 31339772796967)) (node (lf 972894631594852500) (lf 1071971070926241872) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 15638143161) (lf 135255903092846) (lf 15638143161) (lf 15638143161))) (node (node (lf 119309428007061) (lf 7084333429808762830864) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056383) (lf 747682759690207244) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 747672308155727880) (lf 15101321431) (lf 15101321431)) (node (lf 3490073) (lf 891820483057057840) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1153056753127964720) (lf 1335429)) (node (lf 1288063580368977934) (lf 117657408552976) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12684992669) (lf 882790748645785614) (lf 12684992669) (lf 12684992669)) (node (lf 140752589619408) (lf 7674728314962298044424) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 110511187370117) (lf 3244397) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 94568469331996) (lf 1400875) (lf 1400875)) (node (lf 127008023044231) (lf 14496784472) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908965) (lf 107762072190996) (lf 1908965) (lf 1908965))) (node (node (lf 44533509398543) (lf 13087506460) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477613) (lf 116559775957036) (lf 4362477613) (lf 4362477613)) (node (lf 129755929673868) (lf 138005084799024) (lf 129755929673868) (lf 129755929673868)) (node (lf 16443547861) (lf 135251071254566) (lf 16443547861) (lf 16443547861))) (node (node (lf 30238650327047) (lf 13423370312) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968320663) (lf 123158724870216) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 6789032397843495747592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105473) (lf 1153011673150652452) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 9076734940747651481668) (lf 2483134469)) (node (lf 1466531) (lf 6715389545532692463640) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 747682760227078164) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 9445705818034183798792) (lf 1925315) (lf 1925315))) (node (node (lf 24740152582155) (lf 3219847) (lf 24740152582155) (lf 24740152582155)) (node (lf 59926403915789) (lf 7822320292945868685340) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 1130504672546062372) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 101165136543766) (lf 15906726061) (lf 15906726061))) (node (node (lf 114358941237388) (lf 1008895937332641822) (lf 114358941237388) (lf 114358941237388)) (node (lf 29140480991253) (lf 116559910174766) (lf 29140480991253) (lf 29140480991253)) (node (lf 1513262256791027728) (lf 891820488761327684) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114783959) (lf 127555697705016) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171532423) (lf 15033172035) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 16845438984) (lf 3825639449) (lf 3825639449)) (node (lf 119311441764553) (lf 82472499068936) (lf 119311441764553) (lf 119311441764553)) (node (lf 3219847) (lf 891803990382477350) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 3691372583) (lf 7084369463003828371480) (lf 3691372583) (lf 3691372583)) (node (lf 106115624304824) (lf 738675561106538518) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 82472901722126) (lf 16443613413) (lf 16443613413))) (node (node (lf 11611021453) (lf 864780748316999696) (lf 11611021453) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 95668115193886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 891803996086911014) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960233) (lf 7969741119849947774998) (lf 16040960233) (lf 16040960233))) (node (node (lf 29138736029701) (lf 1008901984982138926) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702591025301) (lf 9371900851529957670964) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1130531063107223622) (lf 1744981) (lf 1744981)) (node (lf 16577798361) (lf 118761215164496) (lf 16577798361) (lf 16577798361))) (node (node (lf 48929945329673) (lf 6346391609265000529936) (lf 48929945329673) (lf 48929945329673)) (node (lf 516147) (lf 1044920334828765192) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 127552476479496) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 9445705834526858215462) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 7046832167) (lf 9371900836136794882072) (lf 7046832167) (lf 7046832167)) (node (lf 11953940559313576148996) (lf 1130537656955863062) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 747675606690611214) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 900827138058944536) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 9371954882630858309662) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560226109437932765320) (lf 138001057775664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986913395) (lf 101166076067876) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 12214362166) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258007) (lf 139650191573046) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 1153059507275825232) (lf 1761367) (lf 1761367)) (node (lf 1108019664322756792) (lf 140753998184566) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 972878684850667668) (lf 95667175669776) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1400987) (lf 1130512367516958732) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 8560036922513145774088) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 1153029265336860720) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 7674737348549831868472) (lf 1335431)) (node (lf 1288063580368977934) (lf 6641530511643681980440) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592303) (lf 1130517865209397262) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 9445615746041636225032) (lf 942183) (lf 942183))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 95667980976156) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 15838961772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 6125057704176870785044) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 783713201077731358) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 7449747471) (lf 882806692436803640) (lf 7449747471) (lf 7449747471)) (node (lf 1103514964915290292) (lf 13288128560) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615582834835) (lf 1008922877850550356) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 123159530176596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 78074452492296) (lf 1777753) (lf 1777753)) (node (lf 2105599) (lf 7305793448880598712356) (lf 2105599) (lf 2105599)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 7969930297422576746566) (lf 4630814725)) (node (lf 55528894341157) (lf 94568200896536) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 1130504671472320532) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 9445831918823750402056) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887652997286160605188) (lf 3408255) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 90673421238059478307602444) (lf 117658213859356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57730333745221) (lf 972867689868099620) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 129752439291926) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1144001175226966046) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 139649654702126) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206673) (lf 972885282054144068) (lf 15101206673) (lf 15101206673)) (node (lf 16577650871) (lf 114362363281476) (lf 16577650871) (lf 16577650871))) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 1130494775062216712) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 7305586267904576503816) (lf 14564384969) (lf 14564384969)) (node (lf 3318163) (lf 1107976775717486630) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 4764803079) (lf 4764803079)) (node (lf 127005338427527) (lf 100065759117336) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922744) (lf 137998776008726) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 9529851918) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611119757) (lf 963877532305375248) (lf 11611119757) (lf 11611119757)) (node (lf 61026184060967) (lf 7084369466302363254814) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147913) (lf 972868789379727398) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927441) (lf 1044917583901753366) (lf 16040927441) (lf 16040927441))) (node (node (lf 86321931657363) (lf 819754099167117364) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 139650057355316) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 1098987171132375110) (lf 5704818709) (lf 5704818709)) (node (lf 17248985305) (lf 140751448047696) (lf 17248985305) (lf 17248985305))) (node (node (lf 10330573028832560971784) (lf 86871082516496) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564861) (lf 1130534357481406472) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 882806686598234160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825606693) (lf 6346391615862070296604) (lf 3825606693) (lf 3825606693)) (node (lf 15369576645) (lf 11141341222) (lf 15369576645) (lf 15369576645)) (node (lf 16577847527) (lf 828740400520232974) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 963877532842246168) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 95669054717996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1925323) (lf 138001997414448) (lf 1925323) (lf 1925323)) (node (lf 16577880275) (lf 127554355527716) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 954868679756505152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 7896161332227578953792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1130537661385048152) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 7969741127546529169444) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 98965710602256) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 1071941932861472780) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 891787497708060680) (lf 6510288977) (lf 6510288977)) (node (lf 3473695) (lf 1153030364848504880) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 548871) (lf 3326247) (lf 1071975465952673840) (lf 548871)) (node (lf 1279055281468375052) (lf 8265006115321614434320) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094074909) (lf 738675560569667598) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 7231952413996934955016) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 4899151881) (lf 3195235) (lf 4899151881) (lf 4899151881)) (node (lf 7046733833) (lf 86871887822876) (lf 7046733833) (lf 7046733833)) (node (lf 8412670170696942895236) (lf 16845832248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 1152999578522746894) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206178758790) (lf 711654507528044572) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 7084369473998944649260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906513093) (lf 127553751547952) (lf 15906513093) (lf 15906513093)) (node (lf 1675403390463279188) (lf 11140464678) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7822230220957885309060) (lf 12885450816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015777091751) (lf 123158187999296) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 1130537662458789992) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720445434923434046) (lf 828752495148138532) (lf 1720445434923434046) (lf 1720445434923434046)))) (node (node (node (lf 1335443) (lf 3506487) (lf 7674737355146901635140) (lf 1335443)) (node (lf 999903581552459918) (lf 85772107743256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 1071941932995690510) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 9445624753240890982408) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3342709) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 7822230220953321111580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 16846340214) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 972858889278455828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605734408) (lf 864780749256523806) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308936883) (lf 8264961095818015064110) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754050555918) (lf 1130517868027969592) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 69826975031351) (lf 16375513136) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615582834823) (lf 14362632278) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 139653010145376) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 9445372551661757775880) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304358772929) (lf 9445624768634053771300) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 9445705852119044259910) (lf 10000375941)) (node (lf 125906229436549) (lf 95667712540696) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 1130522263658627092) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 114358605185036) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246859) (lf 3211649) (lf 10537246859) (lf 10537246859)) (node (lf 130304812884133) (lf 8264916051025648255006) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 1153011674963247140) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 6125057705276382412822) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 963864889196724268) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 105565196386356) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 1130537660042870852) (lf 14430150867) (lf 14430150867)) (node (lf 140204310192311) (lf 140750642741316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 7379382255796850196496) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 882790748243132424) (lf 12953526453) (lf 12953526453)) (node (lf 119311307448473) (lf 91268592222216) (lf 119311307448473) (lf 119311307448473)) (node (lf 3383707) (lf 7969876236634862157862) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 1130512368188047382) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 130851414065166) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603766799) (lf 1143993478645571600) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 105563719991326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 1071947981182058534) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153052362330144976) (lf 7305793441184017317910) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 117110136283283) (lf 12080930868) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1130522267685158992) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248887001) (lf 140753058660456) (lf 17248887001) (lf 17248887001))) (node (node (lf 119309428007063) (lf 8264916043329066860560) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564851) (lf 698136016963354636) (lf 1564851) (lf 1564851)) (node (lf 794709) (lf 8560027915313891016712) (lf 794709) (lf 794709)) (node (lf 3408153) (lf 1098979471933243440) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1153049056546455600) (lf 1106053)) (node (lf 103364630364300) (lf 109960827043856) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953559197) (lf 137998239137806) (lf 12953559197) (lf 12953559197)) (node (lf 123709958062288) (lf 8560117987306438590472) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110511187370119) (lf 3211625) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046897673) (lf 6715389547731715719196) (lf 7046897673) (lf 7046897673)) (node (lf 127008023060679) (lf 16845946950) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908967) (lf 7674521155976508391444) (lf 1908967) (lf 1908967))) (node (node (lf 44531361898509) (lf 963856087936163868) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477615) (lf 109962706092076) (lf 4362477615) (lf 4362477615)) (node (lf 129756332376260) (lf 130852286480432) (lf 129756332376260) (lf 129756332376260)) (node (lf 16443662549) (lf 127554489745446) (lf 16443662549) (lf 16443662549))) (node (node (lf 47830836387863) (lf 963880284506996808) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 116561655005256) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1099009161364930670) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099733975230) (lf 1071946878650023972) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 9445624786226239815748) (lf 2483101701)) (node (lf 1351843) (lf 86871619387416) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 10403086356) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 9445669789237164769288) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3342711) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 100066027552796) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 90170355744804) (lf 44535120453641) (lf 44535120453641)) (node (lf 200118431940652) (lf 8560181044298291658772) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 79724123619464) (lf 954849988058832926) (lf 79724123619464) (lf 79724123619464)) (node (lf 8929043885775664726162) (lf 105564793733166) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 1130534360702631992) (lf 5436416017) (lf 5436416017)) (node (lf 16577880279) (lf 108863999754296) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532435) (lf 1144031966183538774) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 698140414741495816) (lf 3825655833) (lf 3825655833)) (node (lf 53332287234073) (lf 7305577260705321746440) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 9445777891021384646692) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 7379508360984463310872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806492703664705568816) (lf 1130537656821645332) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443580645) (lf 828739301008605196) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731940485) (lf 774708755769425936) (lf 9731940485) (lf 9731940485)) (node (lf 1062952877763674276) (lf 7084333437505344225310) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 1130504672680280102) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773485231) (lf 8560027923010472411158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29138736029715) (lf 1144008874291871788) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 109963242962996) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 972886381565771846) (lf 14430134419) (lf 14430134419)) (node (lf 17249001705) (lf 130855172161606) (lf 17249001705) (lf 17249001705))) (node (node (lf 31337759301641) (lf 6420169578360718196752) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 936833943771676680) (lf 516157) (lf 516157)) (node (lf 14564270233) (lf 108860778528776) (lf 14564270233) (lf 14564270233)) (node (lf 3195149) (lf 9445669805729839185958) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3211609) (lf 13355786375) (lf 13355786375)) (node (lf 7046750245) (lf 9371846792941266337816) (lf 7046750245) (lf 7046750245)) (node (lf 1613893) (lf 1130531059885998102) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 6789140487533087719438) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365067) (lf 878301993096364056) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 116558836432926) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 1130538757541249062) (lf 128107668906121) (lf 128107668906121)) (node (lf 140753462165712) (lf 9445669796933746163734) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 99516071190661) (lf 954863182198366262) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 9371909859828724056118) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070630109332) (lf 1130534362313244752) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153056760913527000) (lf 140753461313646) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 119309428007049) (lf 7379481334988652527632) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466539) (lf 85221546786828) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 6789149491433807593480) (lf 17114603743) (lf 17114603743)) (node (lf 3522841) (lf 936856480001851440) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 7305793459875714990136) (lf 1597573)) (node (lf 157232243326990) (lf 123154966773776) (lf 157232243326990) (lf 157232243326990)) (node (lf 864795044384964764) (lf 891797947900542990) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843877) (lf 7969876220142187741192) (lf 843877) (lf 843877))) (node (node (lf 110511187435657) (lf 3260781) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485291) (lf 9371720694350722990108) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789314) (lf 16846094424) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241481) (lf 118757188632596) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 1144000075715338268) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 117659287601196) (lf 3288702993) (lf 3288702993)) (node (lf 129756332327052) (lf 135250333057072) (lf 129756332327052) (lf 129756332327052)) (node (lf 16443547829) (lf 140748629475366) (lf 16443547829) (lf 16443547829))) (node (node (lf 47832447049751) (lf 1144024264971190339) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 9371954905720602493000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 7969624018563054534664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 70927023611969) (lf 7969822192339821985828) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 9445669822222513602628) (lf 4630618117)) (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 85222083657748) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 9445777875628221857800) (lf 1990819) (lf 1990819))) (node (node (lf 24740152582149) (lf 3416479) (lf 24740152582149) (lf 24740152582149)) (node (lf 90671650296583557193433100) (lf 7896107269240841109532) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852101) (lf 882795697320525860) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941733) (lf 108861718052886) (lf 1941733) (lf 1941733))) (node (node (lf 114358941237384) (lf 10940039198) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712329) (lf 1130512371275055172) (lf 1712329) (lf 1712329)) (node (lf 17114783927) (lf 135252279214136) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543129) (lf 738675560167014408) (lf 4362543129) (lf 4362543129)) (node (lf 14564384981) (lf 675614714117668872) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 972868784883105830) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 7379517368183718068248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 747682760361295894) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 6789077437138304417806) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 900827137522073616) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763625100) (lf 9371729702649489375262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912455614601) (lf 1130512369261789222) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248936173) (lf 828744798566744086) (lf 17248936173) (lf 17248936173))) (node (node (lf 46732801155093) (lf 11678277678) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 1130533262130511942) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577798329) (lf 127557308317776) (lf 16577798329) (lf 16577798329))) (node (node (lf 10330428896601853558792) (lf 6420178585559972954128) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516139) (lf 1130531058946473992) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 134149546344456) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 9445777892120896274470) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 3825524745) (lf 117657945423896) (lf 3825524745) (lf 3825524745)) (node (lf 97926681115941660810297348) (lf 1130538756467507222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 7969741115451901263886) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 954852741401444376) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458746023) (lf 139648580960286) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262138234951729288) (lf 107762541953072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577896691) (lf 108862657576996) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670533) (lf 1144014369366499382) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633159703) (lf 7822320312737077985344) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 1044953871208480856) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153056760108089528) (lf 747687701318516772) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 7969822186296669536392) (lf 9371729694952907980816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056363) (lf 936833944040112140) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 9445480638052814864392) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 936857579513495600) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 7969930289725995352120) (lf 1597575)) (node (lf 122606218043535) (lf 6715317487938654404632) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 972862741193359374) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 7674737322161552801800) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803497552822404) (lf 3195253) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234443) (lf 9371729701549977747484) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 15973179502) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 738671705970737172) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035244958226898321416) (lf 878297595452440606) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3691421747) (lf 8264952088618760306734) (lf 3691421747) (lf 3691421747)) (node (lf 7449665551) (lf 1130511270958104632) (lf 7449665551) (lf 7449665551)) (node (lf 2023543) (lf 13959299120) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 14228414548) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 139652204838996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 6124958618387998687240) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067233) (lf 7969876235535350530084) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 8560226107782356140102) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 9371720692151699734552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 1130511268542185492) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 78074720927756) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720907) (lf 3441023) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119232770189) (lf 123155772080156) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 1044925283906158628) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735147) (lf 130851950936086) (lf 8523735147) (lf 8523735147))) (node (node (lf 1234013787166769171) (lf 783720904101576748) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 93089501971846011145191444) (lf 7084369478396991160372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712273) (lf 1130522266879852612) (lf 1712273) (lf 1712273)) (node (lf 140204310421719) (lf 118760409858116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7896026205551489900690) (lf 5829855753602429288464) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 85221278351368) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564384921) (lf 7674521149379438624776) (lf 14564384921) (lf 14564384921)) (node (lf 3350935) (lf 1153012772662280230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3457359) (lf 1543626759) (lf 1543626759)) (node (lf 819750800901554310) (lf 7379562404179991855128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441906360) (lf 828747553654112278) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 101164599672846) (lf 15369543845) (lf 15369543845))) (node (node (lf 6346382602072256233604) (lf 9663963152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060943) (lf 7379517371482252951582) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 1130522264866586662) (lf 128107132035269) (lf 128107132035269)) (node (lf 17248936145) (lf 1107967979624464406) (lf 17248936145) (lf 17248936145))) (node (node (lf 99516071190675) (lf 864790095440904244) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7379562420672666271798) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1130537660177088582) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985273) (lf 127557845188696) (lf 17248985273) (lf 17248985273))) (node (node (lf 84122774184073) (lf 9371657637358869921808) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548467) (lf 1130537656016338952) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 738665108900970504) (lf 1728667) (lf 1728667)) (node (lf 3326229) (lf 891813885987192880) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 3288637449) (lf 6420178592157042720796) (lf 3288637449) (lf 3288637449)) (node (lf 13490495621) (lf 16845684774) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 936826793187737614) (lf 16040911047) (lf 16040911047))) (node (node (lf 711647915559436422) (lf 10939990040) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1071961176664260774) (lf 6715425585324827770924) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1663115) (lf 114359611818032) (lf 1663115) (lf 1663115)) (node (lf 16577880243) (lf 129753378816036) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822122132367603810436) (lf 954870336271843392) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104703966975552176150) (lf 8265096213702441074752) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1540295949653041222) (lf 1153040262265569368) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 2056427) (lf 8560036937906308562980) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 7084369458605781860368) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 698139315632504846) (lf 4362575925) (lf 4362575925)) (node (lf 8657838161) (lf 936823494652854280) (lf 8657838161) (lf 8657838161)) (node (lf 3490079) (lf 972891874627551280) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155659) (lf 3408169) (lf 1098997064119550000) (lf 155659)) (node (lf 103914386137229) (lf 105562780467216) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 747682759824424974) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490641) (lf 7305739390291907379208) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 79791760533807327459983364) (lf 3309923) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825606665) (lf 9371657643955939688476) (lf 3825606665) (lf 3825606665)) (node (lf 1630279) (lf 13154607172) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 7969930266636251168782) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 100067101294636) (lf 3288719405) (lf 3288719405)) (node (lf 14027366541) (lf 138004279394352) (lf 14027366541) (lf 14027366541)) (node (lf 1675403390463148084) (lf 101166210285606) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 9371954901322555981888) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 1130538761970434152) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640382) (lf 891802890870849572) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597587) (lf 3522871) (lf 7969885260326791331908) (lf 1597587)) (node (lf 8191210140077751713934) (lf 6420178589958019465240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 1130534357884059662) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 7969930263337716285448) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3211639) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 8264952078723155656732) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 17181139072) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1153002877057630228) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 878307491057238046) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 100067235512366) (lf 12282388627) (lf 12282388627)) (node (lf 183625824387086) (lf 1130522266074546232) (lf 183625824387086) (lf 183625824387086)) (node (lf 13798732086116386390102) (lf 16509747248) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118207768879239) (lf 14362001475) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 1130480481410842632) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 81372987424776) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105569) (lf 8560262117887677497380) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 8560262142076933308496) (lf 11074117765)) (node (lf 810742502000967812) (lf 9371729699350954491928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 96718788228421268288241712) (lf 1044920335634071572) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564517) (lf 135249326424076) (lf 7852564517) (lf 7852564517))) (node (node (lf 11610988683) (lf 878285499884830736) (lf 11610988683) (lf 11610988683)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745161) (lf 91269867372582) (lf 57730333745161) (lf 57730333745161)) (node (lf 17114718439) (lf 738672805482364950) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 11544059948) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 7822320306140008218676) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 1130538759554515012) (lf 16309199059) (lf 16309199059)) (node (lf 9372058511608756486326) (lf 114362497499206) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13745439023113) (lf 7822104113566684741648) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 1130511267736879112) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 9127198728) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 9445615762534310641702) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 9597689991) (lf 9597689991)) (node (lf 3288653861) (lf 9371810764144247308312) (lf 3288653861) (lf 3288653861)) (node (lf 1630403) (lf 936833944711200790) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 135249460641806) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080514063) (lf 711652308504789016) (lf 2080514063) (lf 2080514063)) (node (lf 91277957880799342247591950) (lf 7896107270340352737310) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107668971721) (lf 1130534359494672422) (lf 128107668971721) (lf 128107668971721)) (node (lf 140753462198504) (lf 7674728322658879438870) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 86321931657349) (lf 12080144436) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 9371846809433940754486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 1044949473161969744) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248886969) (lf 135255768875116) (lf 17248886969) (lf 17248886969))) (node (node (lf 101715094446217) (lf 94567664025616) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 10403020812) (lf 1564843) (lf 1564843)) (node (lf 794653) (lf 9002749773083725561864) (lf 794653) (lf 794653)) (node (lf 3424537) (lf 1107986671322202160) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 1153052355081388080) (lf 1138821)) (node (lf 846763051944411276) (lf 9371846788543219826704) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058221) (lf 828747553117241358) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 9445561702846107680776) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 84122371432581) (lf 3309929) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920724719606016802824) (lf 7379472334386467536924) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 118210990497927) (lf 13959913552) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257865) (lf 9932505108) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175854089) (lf 10940022812) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 7896161321232462676012) (lf 3288719377) (lf 3288719377)) (node (lf 114362766885004) (lf 138004682096688) (lf 114362766885004) (lf 114362766885004)) (node (lf 16443662517) (lf 130853024677926) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447000599) (lf 13423108168) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 8265105225299742343240) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 76974940848136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099197104318) (lf 1098968476816900132) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 7969930296323065118788) (lf 4630585349)) (node (lf 1368227) (lf 6420241640352802766872) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 16845537300) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 8560262102494514708488) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 8265006121918684200988) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 137999715532836) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941739) (lf 8560226080294565445652) (lf 1941739) (lf 1941739))) (node (node (lf 936828446616682632) (lf 963857187447791646) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482805) (lf 109962840309806) (lf 1482805) (lf 1482805)) (node (lf 6510223377) (lf 1130537659237564472) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 114361557975096) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145171) (lf 15033172003) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 1130485978969063432) (lf 4362543157) (lf 4362543157)) (node (lf 12691760790363645214744) (lf 7674512142180183867400) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3187075) (lf 9445831934216913190948) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 8264952076524132401176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806492703664571351088) (lf 10403102742) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638241477) (lf 972854491231944716) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 783715955024183312) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 7379481342685233922078) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 882796796832153638) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452463) (lf 747680004737122326) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 878307492130979886) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 9371846808334429126708) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1130522267014070342) (lf 16309182611) (lf 16309182611)) (node (lf 17249001689) (lf 135253218738246) (lf 17249001689) (lf 17249001689))) (node (node (lf 48929945346057) (lf 7084252365015470014480) (lf 48929945346057) (lf 48929945346057)) (node (lf 499763) (lf 972862740790706184) (lf 499763) (lf 499763)) (node (lf 8265118743802991411352) (lf 114358336749576) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3244301) (lf 8560262118987189125158) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3277145) (lf 10134610055) (lf 10134610055)) (node (lf 3825606695) (lf 7896161310237346398232) (lf 3825606695) (lf 3825606695)) (node (lf 11953940565910847266882) (lf 1071941933532561430) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986798631) (lf 7305649321597894688782) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 864780748853870616) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 117658348077086) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 1153012774474874918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140753327947984) (lf 91270471270436) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 117108257235077) (lf 963877534855512118) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 123157516910646) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 1107999867945271376) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153056760913526968) (lf 135256305746036) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 828746454143238280) (lf 7822203192758487072784) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466523) (lf 882790748511567884) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 7231871349203642138632) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 972885277557686320) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 7674728341350577111096) (lf 1138823)) (node (lf 157234323775510) (lf 139647641436176) (lf 157234323775510) (lf 157234323775510)) (node (lf 1564735) (lf 1130512367651176462) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 8560172030501967134728) (lf 876645) (lf 876645))) (node (node (lf 684626317392527492) (lf 3309933) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3020251147) (lf 6715398554930970476572) (lf 3020251147) (lf 3020251147)) (node (lf 963880284776317062) (lf 15570526312) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908937) (lf 134150351650836) (lf 1908937) (lf 1908937))) (node (node (lf 44531361882121) (lf 774708756708950046) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605713) (lf 123156845821996) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747527) (lf 140747891277872) (lf 7449747527) (lf 7449747527)) (node (lf 16443416757) (lf 12348489776) (lf 16443416757) (lf 16443416757))) (node (node (lf 84023517546404981246148614) (lf 963886874261880899) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 8559919828922833928200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 211114890608736) (lf 8560118002699601379364) (lf 211114890608736) (lf 211114890608736)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 8560262135479863541828) (lf 2483200005)) (node (lf 3557138469) (lf 7895981166252251250712) (lf 3557138469) (lf 3557138469)) (node (lf 12819292319) (lf 137998641790996) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 9445795890026731372552) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307651620) (lf 109961632350236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 891802896575283236) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 118757322850326) (lf 15906676909) (lf 15906676909))) (node (node (lf 114358941221000) (lf 10603749406) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325255864357) (lf 123156980039726) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027399313) (lf 936856485035114564) (lf 14027399313) (lf 14027399313)) (node (lf 16577781975) (lf 140749837434936) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145159) (lf 17046986878) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 1130493675550572552) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764505) (lf 6789077433839769534472) (lf 119311441764505) (lf 119311441764505)) (node (lf 3285391) (lf 1044926379994775590) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 7822239225953552613400) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 1130494776001740822) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901))) (node (node (lf 10537246853) (lf 954842291477438480) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 8264952079822667284510) (lf 1433647) (lf 1433647)) (node (lf 128107668906183) (lf 936839992360697894) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960209) (lf 891795194289455126) (lf 16040960209) (lf 16040960209))) (node (node (lf 46732801187861) (lf 11677491246) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 123157382692916) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972254741) (lf 1071965573368102982) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577667257) (lf 130855843250256) (lf 16577667257) (lf 16577667257))) (node (node (lf 10330573028832560988180) (lf 7084261372214724771856) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 417835) (lf 1130533257969762312) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 135249057988616) (lf 1826971) (lf 1826971)) (node (lf 3522835) (lf 9445804913718660546598) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 7046897703) (lf 123155503644696) (lf 7046897703) (lf 7046897703)) (node (lf 11953940565910645915652) (lf 11007123492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 8560036925811680657422) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 954846689523949592) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 7084333445201925619756) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 138001863180336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443662547) (lf 114360215797796) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136348821) (lf 900825489529700416) (lf 117110136348821) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 109964048269376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 1130531064315183192) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153055660596461752) (lf 6789149506826970382372) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 972878684850667656) (lf 6715425569931664982032) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056347) (lf 1130531059214909452) (lf 2056347) (lf 2056347)) (node (lf 1144037465621446814) (lf 828737101985349640) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3408159) (lf 972886377069330480) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 8560226100085774745656) (lf 1204363)) (node (lf 855771350710796430) (lf 7084252369413516525592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 1130522263255973902) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 7969885227341442498568) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609030) (lf 3228021) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772000427) (lf 6715425576528734748700) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 16846274670) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 6789140490831622602772) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 810734798842003486) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3557187603) (lf 98967723868206) (lf 3557187603) (lf 3557187603)) (node (lf 183625824469062) (lf 891813891691561016) (lf 183625824469062) (lf 183625824469062)) (node (lf 69826975260759) (lf 14496235568) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 87421443301511) (lf 14227767363) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 123159664394326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 639585917098639368) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249067201) (lf 9445615761434799013924) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 9076734941847163109446) (lf 10000343173)) (node (lf 99517413499013) (lf 6715398552731947221016) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 891797948303196180) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 7969633027961332547596) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3473791) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 139648446742556) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 1062939682415673380) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735143) (lf 134150485868566) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 8264961099116549947444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 1044942876092203076) (lf 15101206729) (lf 15101206729)) (node (lf 140204310421687) (lf 127556503011396) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026202252887867526) (lf 6346364587667236257808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 137997836484616) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 7969669054559328321544) (lf 15101272277) (lf 15101272277)) (node (lf 3449251) (lf 7231952430489609371686) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981531652258) (lf 7822284261949826400280) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1597507) (lf 1130504671606538262) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 108861181181966) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 8264961087021922041886) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455598217) (lf 1044926383417786406) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248919785) (lf 1153003976569258006) (lf 17248919785) (lf 17248919785))) (node (node (lf 117108257235091) (lf 954862087988478004) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 8265006136212335362102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 1107994370387132486) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443580633) (lf 135254426697816) (lf 16443580633) (lf 16443580633))) (node (node (lf 101715094462613) (lf 6420241635954756255760) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548459) (lf 1107970729612066824) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 6789140484234552836104) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 936849882931986480) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1677860873) (lf 3514795) (lf 1677860873) (lf 1677860873)) (node (lf 7046832165) (lf 6641539521041959993372) (lf 7046832165) (lf 7046832165)) (node (lf 117111478853765) (lf 1269808) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 972855590743572494) (lf 16040911015) (lf 16040911015))) (node (node (lf 783705509597364358) (lf 10201096216) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1071952929991475342) (lf 7822230229749414133804) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027415749) (lf 138002668585008) (lf 14027415749) (lf 14027415749)) (node (lf 16309182643) (lf 134151425392676) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957885309074) (lf 963875884313002048) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407757334) (lf 116561118134336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1540279456911376406) (lf 1153059507812696152) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 2089087) (lf 8781397866791225835556) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 7379517363785671557136) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 698140415144149006) (lf 4362575917) (lf 4362575917)) (node (lf 70925010280529) (lf 972852292208689160) (lf 70925010280529) (lf 70925010280529)) (node (lf 3522847) (lf 1044949469739221040) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286739) (lf 3457321) (lf 1108004263508508720) (lf 286739)) (node (lf 86321998758028) (lf 7822320286348798918672) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953559221) (lf 1130494775464869902) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 7674674271766769500168) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046897713) (lf 6420241642551826022428) (lf 7046897713) (lf 7046897713)) (node (lf 5839069255) (lf 16845930564) (lf 5839069255) (lf 5839069255)) (node (lf 1908841) (lf 9445669792535699652622) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 900827138327379996) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513037) (lf 129752774836272) (lf 15906513037) (lf 15906513037)) (node (lf 13724904574675183108148) (lf 114360350015526) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830433718291) (lf 1144019866924638272) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107859607) (lf 139650862661696) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1130534364192292972) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881521099734106334) (lf 972867685371478052) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8560181070686570725444) (lf 7158066364012550996100)) (node (lf 303139) (lf 7084261376612771282968) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 1107970730014720014) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 8560226073697495678984) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 98966515908636) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852103) (lf 17181925504) (lf 48933703852103) (lf 48933703852103)) (node (lf 1639370194860933164) (lf 7674674278363839266836) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114908697059465) (lf 900806791725080606) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953267) (lf 9371765740242601426990) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 1130531062167699512) (lf 1712209) (lf 1712209)) (node (lf 13798700558169410289718) (lf 17180917808) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782161559) (lf 14362894422) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 1130481580922486792) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 6051198663690790535176) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105537) (lf 9445705833427346587684) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 9445705857616602398800) (lf 13221601413)) (node (lf 1026919682631049378) (lf 6715425574329711493144) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11806492703664705601592) (lf 1130531059751780372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 738667307924226060) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720901) (lf 734173610343907344) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304812884109) (lf 9371720695450234617886) (lf 130304812884109) (lf 130304812884109)) (node (lf 99135164195684672269221896) (lf 137999849750566) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911023) (lf 6789140491931134230550) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 11543273516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 7896107282434980642868) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916691) (lf 936857584546742342) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 118760544075846) (lf 16577896681) (lf 16577896681))) (node (node (lf 31337759301653) (lf 83572547584016) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 891797947497889800) (lf 12953526425) (lf 12953526425)) (node (lf 15101272265) (lf 101164197019656) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 9445624769733565399078) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 3825524773) (lf 7822320290746845429784) (lf 3825524773) (lf 3825524773)) (node (lf 1663171) (lf 1130522263792844822) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 140747018862606) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 878288798956634136) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 109961766567966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013001) (lf 1130537658029604902) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857723298000) (lf 7674737329858134196246) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 99516339658901) (lf 13087703092) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109380) (lf 1130531063778312272) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248755897) (lf 140753327095916) (lf 17248755897) (lf 17248755897))) (node (node (lf 119307280490633) (lf 6715398548333900709904) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564827) (lf 738675560435449868) (lf 1564827) (lf 1564827)) (node (lf 696349) (lf 9445471630853560107016) (lf 696349) (lf 696349)) (node (lf 3473689) (lf 1153022668266995760) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1153055653616320560) (lf 1204357)) (node (lf 1302559) (lf 116557896908816) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 1130504671069667342) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668560) (lf 7305793433487435923464) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920940896786848186376) (lf 7895981168451274506268) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 127007083520135) (lf 16846028880) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257865) (lf 101165002326036) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898505) (lf 10469531676) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622097) (lf 8265096202707324796972) (lf 35737416622097) (lf 35737416622097)) (node (lf 129756332376204) (lf 134150821412912) (lf 129756332376204) (lf 129756332376204)) (node (lf 134706483601589) (lf 134151559610406) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650327059) (lf 13422362691) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418967) (lf 117661166649416) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 6124949611188743929864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9408965512754617893054) (lf 1107975676205858852) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8560226106682844512324) (lf 1409392645)) (node (lf 1400995) (lf 6641602569237720039448) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 738675560972320788) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 9002983960264349253640) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 105563585773596) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 828752501791981604) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 10066722838) (lf 15906726061) (lf 15906726061))) (node (node (lf 936828446616682632) (lf 963877533244899358) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579221) (lf 9371846805035894243374) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750363153) (lf 1107986673805738040) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783975) (lf 118759604551736) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615985488007) (lf 15033720928) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 10402988040) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210304249880) (lf 8559955857719852957704) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 828753594659766310) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 141300197728441) (lf 16845553686) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 7674674273965792755724) (lf 15638241445) (lf 15638241445))) (node (node (lf 10537279629) (lf 878297594512916496) (lf 10537279629) (lf 10537279629)) (node (lf 1062952877763674252) (lf 8264925058224903012382) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311039013063) (lf 1130511269750145062) (lf 119311039013063) (lf 119311039013063)) (node (lf 1144045712696983726) (lf 6789149499130388987926) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190542357) (lf 954858784151855150) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 116560312827956) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 1044943975603830854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001657) (lf 140750776959046) (lf 17249001657) (lf 17249001657))) (node (node (lf 31337759285257) (lf 85771570872336) (lf 31337759285257) (lf 31337759285257)) (node (lf 499755) (lf 1130522262853320712) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 118756383326216) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 8781623047872106397734) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3342681) (lf 11208351879) (lf 11208351879)) (node (lf 3288653833) (lf 116558433779736) (lf 3288653833) (lf 3288653833)) (node (lf 11953868501719538221060) (lf 1130534358420930582) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6912794663) (lf 7969732108252646506510) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 878307490654584856) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 123155906297886) (lf 131403384971407) (lf 131403384971407)) (node (lf 7969930299079227113608) (lf 101165472088112) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990771) (lf 11006246948) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 12215148598) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 9371954895824997842998) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098997070629994644) (lf 1153035864219058256) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1153056760913395896) (lf 140753863966836) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 972861642219094152) (lf 8264925050528321617936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056371) (lf 891797947766325260) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 7969741112153366380552) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 1044942872669356080) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 7969876246530466807864) (lf 1204359)) (node (lf 157234323775502) (lf 5829873772398985314328) (lf 157234323775502) (lf 157234323775502)) (node (lf 4362592311) (lf 936833944174329870) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 9076680864566774104072) (lf 942181) (lf 942181))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181017131) (lf 7895990175650529263644) (lf 7181017131) (lf 7181017131)) (node (lf 1035937878814244998) (lf 16846225512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 135249863294996) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 783715955963707422) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 9371954890327439704108) (lf 4362477585) (lf 4362477585)) (node (lf 5436399631) (lf 140754333728816) (lf 5436399631) (lf 5436399631)) (node (lf 134705544077493) (lf 13153894448) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 87421443301523) (lf 963886881576763476) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 117661971955796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 9445363544462503018504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1729453183866765376) (lf 9445561718239270469668) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 9445705851019532632132) (lf 4630683653)) (node (lf 29140078338053) (lf 8264916047727113371672) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325175) (lf 828747553519894548) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 9445804897225986129928) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421184014633310388236) (lf 116558702215196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120437257) (lf 1130512369127571492) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 127553416003606) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 9371954891426951331886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843409) (lf 1130517868833275972) (lf 1843409) (lf 1843409)) (node (lf 16577781943) (lf 108864805060676) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 747682759421771784) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272279) (lf 7231799291609604079624) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 1098969576328527910) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 8264961083723387158552) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922748) (lf 85222217875478) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 91268994875406) (lf 16443547845) (lf 16443547845))) (node (node (lf 11610988677) (lf 963849490866397200) (lf 11610988677) (lf 11610988677)) (node (lf 26941189316623) (lf 98966650126366) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502125705) (lf 1130517866820010022) (lf 119310502125705) (lf 119310502125705)) (node (lf 17248936169) (lf 972859988790083606) (lf 17248936169) (lf 17248936169))) (node (node (lf 83418980840614172431630340) (lf 13087653934) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 9371954894725486215220) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610133) (lf 1130534361642156102) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248985321) (lf 135253889826896) (lf 17248985321) (lf 17248985321))) (node (node (lf 10330573028832560988168) (lf 7379409277394614468624) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1414164371881738282) (lf 1071941932593037320) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728715) (lf 140746616209416) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 9445831935316424818726) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 7046750217) (lf 139648178307096) (lf 7046750217) (lf 7046750217)) (node (lf 14295834821) (lf 16845668388) (lf 14295834821) (lf 14295834821)) (node (lf 15638257831) (lf 9445480641351349747726) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 954870333587488792) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 8264925065921484406828) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262142083443753096) (lf 108862053597232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443662515) (lf 118758262374436) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 900827140743299136) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 9371846814931498893376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 1130533263338471512) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089211) (lf 7305658340891777351716) (lf 2089211) (lf 2089211))) (node (node (lf 972878684850651272) (lf 7379508356586416799760) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227824150015983770) (lf 1062934733606715404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 882780298319101960) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 1044943972181000240) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 8560262128882793775160) (lf 1335435)) (node (lf 999886538786652302) (lf 7379400274593406222360) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 1044920335231418382) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 8560181037701221892104) (lf 1925349) (lf 1925349))) (node (node (lf 900803498022609028) (lf 3277173) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11745452171) (lf 7084360458003596869660) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 16846323828) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 9445480644649884631060) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750796) (lf 819741998096760862) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282405043) (lf 7084369475098456277038) (lf 12282405043) (lf 12282405043)) (node (lf 183623811121166) (lf 1130512370469748792) (lf 183623811121166) (lf 183623811121166)) (node (lf 69826975260727) (lf 15570108464) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615985504407) (lf 14228676692) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 9371954913417183887446) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 7969633025762309292040) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249067233) (lf 7969885242734605287460) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 9445669823322025230406) (lf 11074084997)) (node (lf 125906229502117) (lf 7084333434206809341976) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1130512368053829652) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 9395634188) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731940491) (lf 3506559) (lf 9731940491) (lf 9731940491)) (node (lf 130303739125901) (lf 6420241643651337650206) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333810761) (lf 1071946881670430756) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523735087) (lf 135249997512726) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 819749701120606252) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 100067638165556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027399313) (lf 1130531062973005892) (lf 14027399313) (lf 14027399313)) (node (lf 140204310323415) (lf 134153572876356) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7896026205551489900678) (lf 6420151563962208682000) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 828747552714588168) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493337) (lf 8559964864919107715080) (lf 123709622493337) (lf 123709622493337)) (node (lf 3482023) (lf 8560118003799113007142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 2617434119) (lf 2617434119)) (node (lf 1035923583015338118) (lf 7896071238244798824472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 1130511268676403222) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 114358739402766) (lf 1892455) (lf 1892455))) (node (node (lf 1140973579) (lf 9664225296) (lf 1140973579) (lf 1140973579)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906181) (lf 1130531060959739942) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709713) (lf 7305739397988488773654) (lf 15906709713) (lf 15906709713))) (node (node (lf 99516339626131) (lf 954862082686738484) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 105565330604086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 1130538759688732742) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443580601) (lf 140751984918616) (lf 16443580601) (lf 16443580601))) (node (node (lf 101715094462601) (lf 7084324422609508073488) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548443) (lf 1130538755527983112) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 7305649318299359805448) (lf 1663131) (lf 1663131)) (node (lf 3326231) (lf 972878680487821360) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825508361) (lf 6715326497336932417564) (lf 3825508361) (lf 3825508361)) (node (lf 15369674949) (lf 2056240) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 1044913185855242254) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908618) (lf 13087473688) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1071961176664260750) (lf 98967589650476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906463941) (lf 118757658394672) (lf 15906463941) (lf 15906463941)) (node (lf 9224480056519836713138) (lf 135250937036836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 1008911880586788928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957927) (lf 8265105220901695832128) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540295949653041174) (lf 1130533264412213352) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 70927023792239) (lf 9002758795676143108132) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1269899) (lf 8264961079325340647440) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 1130485979371716622) (lf 4362575901) (lf 4362575901)) (node (lf 1585337444088873040) (lf 1044909887320358920) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3309861) (lf 1153035862406725680) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p32092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x466e1c38866a333029c2f0519380e2126a8b8c68122e122ae0f29192914b200c30d8831110d220e33a849788ca01ac24b40078cd21a6439388a5115622c441888830fbe186c0038194911f22c444751978c86156c383517f855e19048bf519583ce464e01e809aa2cf19348b351918f3e17ac30751678aca459a413c8b7104e0f5a8c7c4310f42115a8c6c1390392462e2aa803702ad46260f3803d012d461e232867509b2125a8c2c22d10cd460e39c8398a303076c04d48af807a0252437c1390aaa06542d687df106221ba241c46309051f7601b8555027211cc0ca8841115e1f721a5c34b06860fda8bfc6990d4d45f6315862d004d140628085e0a2f71ca431a517980b245928bbc831115545d61168260a2e71c0c3dcc7b9109145c61c48260a2df117c0168472a1bf077486f516788c6459a8b6c2a107ed45ae016910ea2cf012c8b351698cee43b28b3c4df09054596230866b0ae612228b1c43d22c317cc110515f9086213a429c853111b2234344515d8ba2142a446c8711119443e22f86430aa611ca2cac465099a443a2c9c5930b9e1652864c0772191456e2a18590a2b3155423951578cae158c888488188c622028aac66b0af212221cdc1e100ce026a1ccc39907c60e6a8a9c00f001606da8a8c00b0371124e2328492a29f13ac04e436580e2125a1b0c36507b60d82433c07710cd45360d085f10b21452e0b4856a8e4b186c3928883116222928a4cb43037f0fec1fe8afe837706fc00b81baa28f1ccc8745145a28a451c77c827f1e61451e141828b1de145166e88dc7050237028a1cda51ba60ce46e0514184560114122513f87620e8c1d68a50a27b04f40bc51358a7a171c89a5079803a030c83c513b85260b9a126c65b049915862b085e084c710d421c8262a27310cc1c95137827a06e289ac7a50c2141c683882e6a26704f40bf51318f4e027a897c0a301f944b684983f70df60caa895c3e508ad20be46083d7107e20ba894c5f10b19449e1bc91259176207e456881e841707e410551238a8a1bfa890c84f113722c444d511f814603ea88ec22f0536009a88dc42d08a1446600c8634a22f11840318488913f225c44f5115845a19f431a4583828a160c2a751138cfa01a412f484d909a22bc3e2511188c61384887c04109051be631a87790df21782886c4190889442e1ff844688e3117c2385109915e2132883d10722123c2c1328ef8a21309f41388eeca20f3bbc78f826b1e0544162ef850ca207019c04b46f58ef21bd42f05101a202045c0848e5ea20338ec0888e42a1ff04f40bd50fd8be610f43c65073886a41ca87dc4770a191d0e3bb85ef0e861e2a87cc4210312085287bc42501d2085a87ac6950a661bb2879c4310eee1ca43ce878aa1e321ec43e883a844307ec11050d78bd61ddc3d187b188621e3222dc57f03071ef43fb417d82fa003c0c14459845600fc32c834f0495027e22d83d908b1027604f800b01391ebe00487b10f5d1f963bb87290f16173c37f4003915a1f92000c0030002435a877c43b0f1d43b6116838704c143ae1df8772a1d310dc3c450e78abe1782872c32707ed438e38a8770a1c30c7c1ca486d809605fa3dac7b510da16b286fc13d03791e3e3bb878ea1bb118c115804d004d0d562a185e0868f0d1c1aa83f68997132c86c47d791621f5a3dcc7b91141308e6128c230bc1436e4388848a1b319d486947db8aaa299a3ddc7bb0fb502b60ff80aca1af16b48528472a1ab225c436449588ca1252869c465092d434633d868305f5432623290c8a17f179458a47f3a17e1fca867c6b905fd433628f906f8f7e1fe242dd06f10b5432e3bb82630cfa1a043c750c98d06125a863c68104c143161168262a18704f40db50c18822082242cc859217f22dc43950bd82e60584013416d82ba05b401350bb85320bfa24dc465093542e62328683093542de116868304c542d62058456a167150c2b650b1908a1f3645387cca15307e485450af916e2162856c157108e1f6644b87d89123229c44848439162210a433c68304c1218645b88608f7f1efc42d480b9166202a431c87d10cd1ef63de8862a157219c43e8822a153102c10550a788124242852c843116221aa3c4c7770f11428e0fd81ff01f5428611a8b4aa13f0a6417d509d82ee12042b7509b8782416a84cc3cd06f1425e1ce83eb0605425606a820aa12708bc11883f6a1230a64167508f80ca026400680faa0eb105c83a508d8f7e1f4408f508b906a1fbe45987eea1130ff4585422381ee088a843c835102f22cc40b508588ce11a42f0508388ca19ec03a8496a1030c7c83e507f87fe2ad283ec299081a0fda83dc40f02ce112a3e1c7c310c215fa83cc20b040e103c0bf507785ce0f541bc507586360de2839c1fb033e0882440c657090504060718e5881ff03fc00a8100907b230422287c18f8220f240ac7c110291eb63d688810c3541c68358782a0df226445e506d85ce41ae45e881191322042406c8b7101941a609e8026a0cf07ec11150658a8615aa831c83320c322dc3f9505f917e1fee43e87fa916b22dc45a505d87b60e5282dc40708a1416620682caa0af112482ac8b5116e20ca829c1f901b21136208820a841307e40b48208889707e410443cb889a0f2c225505188360852827c4f90a1541361d484170895412e35183f10bc1) (ReplayFast.packedGroup 6 0x1e9c94248a7878e229a945c5410c214a260b7835ea50f01bc0135285878e027a941c7a708ad495609881350592019492a52818d6e0344167527f81d2086293ed06f0a4149ee21583bd08a120be391831b105d49e621583bd08a9496621c9258a4ef10a43c09275a0be085a939c67f092516068558580a4e31afc3c1526f8326121c866821890b71e0c42d8520a4db0fac165526b88621e8c22b52698f524992933c175089549961e1809ea4c717a42db860c905f20bc3c25261885a115a92fc7230f0149763d4925b8b7a183292cc0f31151495e12782fa902b205442e5255807e026a431c863117d494e32c8246a4a30334105505b88560ed482d524f877a027a926c0490489492e0c2871b072d49263278246a48f091c122861d0016097a922c07509290eee21583bb08a9490e3e887f8a483076c89b49bb937e03a44dd523f8c9e48f601f8248a37313648dc506980da41a209fc13f065548ee0389080a39f156c8e7489780de225a91cc40b08a148de0228248a46b20cc22452278cb6489a911c049244548ce2f89066a463196c02691f4a1db01cc876522f80920d4c1228411227948b6024865906b2092a915c6a1054548a609e834d02fd489e0268482a44b01348fb52238c9e48861a6824a899701dc265521f80ea436290bc675242d48763238470a43713e43515219863e0e5a90bc4d106c94856341825e909b213404242c186920b02909c06901354846275803f0735483e32c824aa41b0c7c2198396a417187486952098c3a0922903c40d212148160688512a407066c0a3520180ce077c04d51ff807e01a48fb51fd8c9e09228fdd08121b21b9a8fcc55508e50b061608244a3ef19dc32791f5a2ea097c12582f3049147ce32d824aa3e3196c12451ef8d3a15d43dac7b510a1469e09c80a1005e469a8f6c06703be02528d3c461234e1a728f5c03f048947a603584d90131479e0359186a3a301042718098a367103c225519d8d6e1b9a72ac13d236644da44bc2f5112d22ce21a83968d3b01848ce42bf91663952052c2bf0d3a0292229c42b08a542e6340825ea1630c9c8914fa9854218d2459d1d11165029605282a291673bcc459806921713e862178456916722cc72a4f8b8e2a159a459d1d111653df63b38f909eef19040508033055e02dc858847091673bd44598f7700d63df2459c8b323ce3bd47d0806b0a323ea424d82710cf63e2a7d2c2711f49479e26c8ef2a3cb10dc1fb51e387ba082a8f0c6390d110e061c081bca3bf0d442b351dd91161a228edc42d08a9476633d849aa3af10f48eac5f320cd3df628c849b0cf63df27d4c519093619ec7d451d382c6051a8e8c5171de9473e321847295cb2b6c572818916c12b6e0c6818b15b547367c385771f1d472e2e8860ea393102c22551c7885e08728e2c321028d470e0348098a3830c940a3489991323e547ba82711f0546fe2b485d70a1922ce4598e54a37b0efc1cc48b3a37622cc77a51bb80d612528dcc06b10f945562f98224a19713ec0564cb7996a32dc2f050978866425a83ac75d0ad93e867d08f7704e23e12825c833088d3e7e33d84989f33417422948b78eea1bcc3b948b38a2e3bca1abc3570acd22c62198394915b02ec01348a98bda419a453c7a9013d226644c8f8904da3dea44cc275050e3dca44bc67d04bd221e4438f9f093e3e6a443c4b3094e3e62004c7d900112216341849890fb19d424c47dd83921f72437c1c910dd21ee11690ca90e31dec825485f88c2455211dc227047511b622f846c88df117c237447588be11d241fc3a120e9094e11482528913118424442238872088a09dc83f0275209641f88248ffb20fc3fe47eb907e1faa3e9c83f0fa520c643e887a8fd321f43f447c990621f223dbc8710f6d1f3e43887ce90af226442b48079132201a3e8c8990fa1206645688188f6722cc3d9481b916e206a416c897115120ae453885e8f9722c43e5461b910e186a414c8850c350f5e41683d68fab20ac1eb47b390520f5a09dc7d5027500263d980088f6f1edc004514f83d6453a8bcc4af22f10d96232836484c708b4131424d84560932891c7792245160e23485828f631ddc3d8444d83f211320a3c1fd028d1bfe3bc86fe854708bc15147878eee1e1a3c5c7770f151e363bb878c84bf08b412f425d845a0972103c1f9040d08360fc820c849708ac12542478456091a124c22b0491096e116825a8d471dec351449988ca1262195c2310655153e234854e848b08ac122421f83f6087a112c1fb044908760fd821ca18f01cc863516980e645a23a1c4370e8543f63bb90fca16f01dc85b51b787d60f941ca51b5832e009a8d9c0eb004d4566379874485a718f44249158859b0b341ee82d2a14b133486945afa21e42942d751b180d6126a8acc03722b146be0bc801d01b5444e03590818cf6434a179c43321010986034822d222619f417682f304c146b60349170900720c440151ab89f6143a130c26106ff0dfc1fb419586e60652446c04109c20e6a424c88d109145de0de801d01f91f7e2f790ee832b065439391770fbd46a604a800d01f9431e1168391218d469e3d7884ea34b08b41c4868104b945c61169170a2b3117c31e9158a347422c221519d88c246728d0c0772171467e0a085e088e7117c239519b845a466a8cec5750911219e116838910cd)) (q (ReplayFast.packedGroup 6 0x32fa02bcc7d26d64d6c9b88bd11806016402b805519a231848b48ca9850a3472601cc7d055600a49b58bf326b64dc45e8808504de0a146018cd1196a34748b4922318c2071461e4c0398fa09bc15581fd03fe145428b8cbb21ba32a465f935705ea300a65dd36b2209312665f8d29244631225e8cbd10bbe07f40ff827b19764374286455980aa071404287c7108615642375371a6b6325434a90d8a6df1d4c2c8536d8c920fb42ed869b0c6a1d7c3a986fe97f31b445fc536ba6b62f0c64a4bed99c6334428d8c04805b00a40168beca6d315543da5367990a1294644536584f60a14657536387720d7a9b0d361095e129469c53619a6212ec6a5402b805600a45f3535fa21215c4244535b98fa0a245d74bf38232044c5f9448980b212229a3c1fd03f201240bd4cf38d36445247bc26b195523ce2cc81fd0bb607fc67991df186615a42aa81c911ee23cc01351df83fa07e42ed817b23be05e2426c85f038a21328bec23d0591341e67f846519ee118c67985d50bb61d7c3a98d0f0ace344c2c685530ae6265a5f1c1fd03fe45f251aca3519ed2f0e36f82ac946b33ec28b8c08855b31f41568c988993028408480b6855b0ab42648baf0bbe341a264cbe517860ab451a8be309924d1c1448c1f26920bd41378cdca68f0a249a38d3d009a4d6613d8cbaa68f044c2528f76899313241448d4e8993177c33d90d3099214425f1c5df0a1d28d613d8a3500f62f8c5db4a35850a2f0c33882af055a0f7c1f882cf04be28d43619346946b19c48ba83df07e20b3c2ea85db195e45a48b88c5119821da465c85910aee07341df8a34a68f004c1ef83ed0092193c9249115268e1c341af534787da176c8b8935a9787177c15685d50bb621c41f883e7268e0bec5e1827b05120a149ac8510a6bb225486d8470a6b74d0c37f53598022004c1f685db009a32ec9ae8cae97870fc41f3934705f617542ef85db10e20ab4008801307da4d649ad846b178609f413c8bd1177e4d7633b864d22e218d43af86fea6b7177c288535987e20ab41f3934705fe326c9ac808f024e1b9c86c8c8d0a2a32229acc1ff03f60fc41f3934701f60bfa5e1cbc3009a01045d94bc3978600fc659534797c64d1c63a535797662edc144825f0cee32ea9a3d34717c62edc13d827d04be19dc5e853478bbe0ab4683c0410a2132f60818c2297ef19dc12f4be38bbe07fc0fe90dd0a210ab61ef83f1059e4d446838be307be0fc416785df03fa0f9c0ff851108c6009c11682fb26924d549a38cbd055a2fda65ec2ab055e32f29aad35505b60b5c67153558bbe17542ed8c0505b2308a9a4c1ff03f6040a683cbe307be0fc416785df03fa0f9c0ff81fb1a0e2fac6858cab056214442318027045a0bec662934705be040c6044be38bbe07f40ff934917c632ac287851108c6009c1168cc504d61b64681535384d22eea5f1c3df07e20b3c9a842ad97d22f8c5f382d7055a4d1a9a8c1fd03fe4d429a4c5df269214429a8c2490456188c013534f8836111a9a6d34b09c62ede9a6826504f62eda9a6cca904de2eca9a5d34b04fa09c4654534b9976099466e5349a692177c287934b04fa099436c8cdca69707fc0fe90dd18e94d262ef81fd03fe08b401384630a214d1e0fe81ff127a24ec01347b58ae61ed48b253458d0601dc9185343869e091a9a0c6ad0d6618d2328c6530ca2159a99fc5f10e7206cc2c8533d882e0dd4223933b903e20da34fc77b0d3e178299cc0ab014617841f0820aa66f14cc23d84f6a66b06ac0d88026a667150c2d88568a6630a7c17f532f862601f409153238526039c991532d886a17c40d98220a65710d40cf821ca65317c40d0821ea64f147c432c7bf10c94c962f881a104414c8e1849071884e1afc8385321886a06bc10e531f81ca14b410b87f38fe617fa3e9c5ff023e1f4c43f531d8d1a122c276531b81aa083215cc5d70ba2164215bc2b9079e0ada98cc5b526114c5e8178e27094a40ea98ac49f096e3812989c0af01ba04c2988c5b7255d4c3e2de8610a61b10ec180c7310bde1e2a17ec30107ca0bf2985c169040d4bb620792ec8f3f1e7c983c6c9260d4c260b48568a60f10ec3c6530581d24c0e35f82e6a603033c10352ff8f4a1832836c6bf20da1e1297ec68104b94bee0ac92f98a96051a97bc31907ed4bd61e392daa5d310a439192e8a5e701bc12d52f188521e0a977c5eb0c194bb60b3820ca5d71954124481585ce205429052e983261e1482f8218a19f037486752e7a5be0b9a972c3c308a94b8e32a8246a5c31ccc3c552df8ff6204a96ec25105c1464629b9190a5b7102c22a52d9819e42a2967c527259d4b5e2f5879b0c190a9e1ea82a706794b563cc92d38d92451a968c5c90c214b3e2f4860ea59b1e6c2f592cb8a82183a964c25522714b1e35a92c58d5e18d2961c41d0f014b061d6910ca57f16f495752bb8f4e4992431c8630afd032606492baa57b172495752bb817a009a95cc31f06bd4ade3df8520a56b174428752b38ca6120a958c5d70a1d4abe3d2928aa55b05bc2b552ab903e1fda954c67d04b94a9e364843b05f64a9603782fea4a3104492852a38a8e051a950c2691f694a7e12a80f105f14a761e38450a537033410682cf0592059494cc65504954a5e0b3835ea52b102493052938a86163a948c25106ed4a3e066820ca51b) (ReplayFast.packedGroup 6 0x3214650806126d121be116848903be07ac0f281fd03fe12740488be3004e45d42328367189a32246158061190a32442ba886e8c2719dc2efc3bf22e900ae01681df03d617542ed85df00564dbc8dc402b8f96177c232802b0c25177e3e585df2146049401445df805a2ddc0ef85d50bb607ac2c783f107ce0fb43a9839d0da20be42ef47cb805a077c0f5806500d201ac5bb85d50bb6163c1f883e707da21543a98303073a177e2ef8bed0f96304c6ae8d551a960b7c1b9857716411f2e1f385d50f1e326c28d8c1b184e15d41b98b210d7e2daa2efcbfd0f963182016c02d0bbe0194034806b00ce314c62b8bfd18c209c447945df805a07f40fd80290076026c5f1846f11ee31340dc81b70716177a47bc61321da314462b827d18d111be162846e91e731a442a87cb8a3631b22efc5d50bb61364275858c8ab3171c305402d805a002c01d802888e307f40ff8558805b177c53687cb005a0194034806b0c2611c43b481850baa176c2c791df1846099415f447190aa01ac03288f6805b1f2c2ef8a6d030a17542ed809b012a00b409284710c261364275858f23be308c15f826511e633fa238cbe3030a0fc40fe85d507ce176c0ff822d22e2097c01382ff08ca165c15f8a3504fa1b4423847cb8bbe29b44df809b091208b43e549bf830a17542ed806500d201ac30988550ea6165c15f88f704ca33545e38c0491ef33ec5e38c088c274d2c30947cb89c64d34309cd0311ee33122efca6d0caa11641258249069a0b1401480690bbe2ddc2ed84e325661da42b545df858a00a4032806b07ce0fc403482f90f960d3422c81f90bb615b46178c3110aa2fac9aa8089139627b44df85df0c2530c6014806916ed30be014806500d628d25f5c3f107be495404e4a6d94da04a401480690dbe2dda536c503030a17542ed809d012a127427384e909a6014403280690b1e477c2b48c23185e195412482c517d634f46228d4f14da35ca5f5c2290cce09c46048beb19fe33dc8d38c32985f176c2b485d5030a163c6178c31186e29b465c826b1ae530de6a7826b196930c6659826b1a7930be622826b185d308e2ed85690baa06142c78cd919a233346188a6d8aea15540e48a6c982f1da41af4c11825200ec04c4c0383fa07fc1168077004d2fee2e084f4805707f40ff802a89ab45a433b85d50bb601dc8b890d3093613542c84bf9869a15aa5f9cd1504de33b25f7cd0b04de338a5f4d0f717cf418c22345df978e177a5f2c07724292f4641a8442978f146428b8d548bbf177c2ea85db182e308c28a8c1288e3307c2388d6496ef31f464a827118f12d965b28cc5051233725b2c26f04ee340a597cb2f16ee0c2c662825116c92f0e1428cc890ab006400d867126d900260048156909b1cc42c647cb805231f45f28109022630040328bae8f8b1f2c3e284a30972352a3e5cd311a7a12b469c47c5909a353a2acc6230c4a009a014c7c518fa00a4115822d269500a60148855007e1f2c2ac8c7c90ab1f2c0148c7d03fa07fc013828704fa09c45e180950c4621525e1c7cb18fa07fc0fe80270c4600b4014853f04e209f4143809b10ab2f8c63a8c791902092c1db9174909b12846b947cb992a1f165e1802c8c2715440a793471881156613e8c7488e3145c6a7402d805200b42ef822d09121432237c03f26a10ab639c83968173053c615405798ea09e4640402d80ae00b463e82ad017231f423783e707e20be423883df005a0b2401485590c5a24ec1558cb5214a44122acc029220a12260fe81ff08c60104013446f805a11bc63e447180ae323428b8c0088df2fa41328be680af0fc401682ad18fa0f9c9a4805705f502e69aa80578da24d2a016c1ff03fa4374882402b845600fc013402987e20f9c0ff81fb26d64dc40148d4700ae35a401582fb0206146c60b402ba6d600a45e593711a8e00ac63e8bf326b62f4402c81fd03fe09ec1428ef51a424374911916922e234d46208c651ada1294426402b83fa07fc01590dd005900a60149371178e015c28a8bd680af31f4156935b26d61b445e8402998fa4dc42ef81fd0baa176c0ff8029095612dc69890dd04f632da014cc7d26d64d6c9b88bd100522fbc156851517f100a663e827b18fa4dac9ad937117a20ab42ef85d50bb600a465b8515180500a663e936b17e64d6c9b88bd100ae07fc0fe90dd1a6200a4137828519a234748b4922318c2156461e4057a6d607fc0fe90dd00ae00a463e8bf326b62f4402c8471109e215442187cb0f92132405c808504de0a140e18515091211bc2a8814f268e184a244cd4109123042309cc491862225c5fd4471a6d6015c63e8bf326b62f44156828508e1122644b8ccc88e311c424485150a2e1b442ef83f10baa0f9c2ed81ff03f60bec65e448983fe07f486e802922d21b4424485151892156463644898a2a3502238c059005209bc6648caf0f8e021423888450f9a1f12238c1c303fe07f486e8d1903f611c423786130aa212249a38571186e06e40e28c5a995f1f2c3e2c4c9181a225c28a8d2880af00a463e936b055a4d6c9b88bd10c920a9415580570f8e1f144219109197632bc36881ff03fa43749a88049197e145468e8d31187a4d0c8e78d58997f35046248d29239e4d0c6c54caf8bbe17542ed8cb7195e01645db916922e2314442f8cc099770a1463e4c038da2))) (q (q (ReplayFast.packedGroup 6 0x36861f583dd06b9367607a80269b37056c0134d8b86461bfa162c2c5182536061ae835f1ae701241244d6d874e3c526b4c7e910753596191870d0fc91f7e39887de9ac30c840134d5d8e261db26acc40d20fa424c19186349aab1a4c3764741a1ee1094973473d8e821cf26a7c15f004d352e66c800b0082126c27a4d4785f634a417f4d419ea63bd41358f069a7b424c7d483f69a6b106c20b8adc9a630c3c18a8af69a5f01148fe4d1d88323472694c06f22e934868808e3f1e36042c72c4d1d882e2c8a68cc1151c7d34563bb85f3087a419c6779093004202a431a8d1386460fda687c46308ca13b2685c0e3042d341e14e86349a0703fc6814cc3881a330a681ce5919ff039c0728ace99f708fc1664cf797ce43e2677c22120ce01b407e4ceda0c6110a674c5f3087a2ddc11090670e6201b48bb4ce3803a06f266ecdc519aa3c0a66cc4f7236213b266ac06904b533461ea82e2999b11dc2854cc981ca085a662c4770b8615ba661c2cb19830d041fb4cbf82ea083265ec40d01b208341a682cc997743bc65cc6cd0c691cf639e8634996f0a7490d4cb58f82111a659c5c3261132be20d82169957104406c82ce9953038c0c4821099331b2c90d4c958f821122640c43507ed31e607382e698eb103c9334c6d83260852634c16f0add31961d48f1498b717040ba8c5a98c30ecc78a4c5b88ee15ba62bc3b30795314e31a8c5104ae0e52628c72d0e6e18d2624c80d106522ce18f88b2988b30f43724c41881a08fc14c82ca987b1b0c3638634986f10849374157806a055a42ac4e910a9184e25d8612986707e499c42a788020a9a618c00d20f12fb638a8bec84c701dc1314c2f8a864c62615c1091eed309e2079296806300c490e4c23806e47e21c0c1430701307e211925e96d717145b548f780d623da60dc4bb22d5304e01b91ce981b019c92042c1808a0b0242fc06110bd30260fc9094844707ec1114c0588160822601c46518052ff602691f0910b01dc442424d809a09325f9c42f26492fbe225820b014642f25f6c31f02ea4d8a5f5c4290f012f8e396873726812f862f584370f152f7629b860897af0ff418a8442979b418445a821506de1e025e5c0cd25d91ec63d087b0978f033c9854bc3886a0c7c0cf83b7177f1ccc1cb4bbb8d922ede3cc90fc88b7116c10a402f842e490c0904009814200bc0044bb3831608525d5c5a30bfd2e7e84c8442971b17b43d5860e96ef17cc21e878a96d7173c5b2c71525592cbe0cf8435072529b617d82ff01464a1a51ac40d24da0d724f6c3e507b21adc16749cb88761b243c449bf8e5e45ea27fc43d0be643f43c586c522f50f4621e915486d3105c183829308860f5c1b482e086fb13fc2f0437b86fa0f441bd4213a19a084a131c683093617c4131822093574c9c2be41578aae0ce40ab48f789a63042479c65505860922437c4e3110511ce01c864708e5215629d91c28fb7019c09e81db03791f2e034868124611f163e287cb051209dc73847cb9cfe09bc73a47c59b3636741388da08f7339a473882691b39176e0fe81ff0bb51c9623b84f68d2f01b40e0468f8d1e352c6a384b31a611a3e3478d39094e34d2347c4a1093e3582334cc8519221284644464980364462309c1d10fb5176e1158045004d0fb664c8227844e00ac5b283ed005a00a403b822700560fb4016802916ca01bc2ed8289183e353c28d85171b021b546b245db844e00ac5b283ed005a00a40378cf71812146c28b8d0b0daa33ea1f6c3ed1a060a0c65543ed85124d62015c02b175d089e368802b175e0fb41138d0b050a34a2113c02b044e00b45d783ed0052184c03b864900de146c2ed4649995233da2edcc0d050a30221f6c7530bb6089c016802900161924125802b175e0fb4689828504de34bc67488550cee0ee434b45db8056089c0168baf005201cc03a806d0c2621545f785db0a3633dc1378cd08bb730241378c0489ab0ee41e281ba87db13541f683e70cee0e742ea86710f1e089c324802d0052002c125802b175e19dc309834f244619c45f783f107ce0bec33a85db0ed21a3c3b283c30ad64acc5f993610efe2cba26ac227005a00a400591fd0c92092c00d822b07da176c334834f09a91a5e1f883e700de0bfc12e46698c92089c01680290016092c00d802b175e08ac1f883e707da176c1cb861300de097417f869b0c6a1c3437f46138c262f0c662461384de09cc67744d58dfe4b12016c0450059089e0158489044e2eec5d98279177e45a40158279177e1d945f08bab0baa0f9c2ed87690ea616445e68bdd0f1615dc36f86d1179618245eb85fd0efe2e7a113c02b091217542ed822719564d948b48c510eca1da43a98591197233042bb8cb91986175436f86951dea182426085fd1719089e13f827b19de1a5c26a8765044d13561f883e7234a4a948b8422787ce175434b878d1a2a342c8b48c57044e19dc116864907da176c68984d50ebe19a43bf8cf70b2e343c37f84610af21bc432286128d2f19dc116936d0ed2341a309c72513561a5c31a4489976e33149a98caa88df010c09642c58f72465a02bc1db012900b632a82c5049100ae0168c7900d200ac63e802908de015a016c02b190209b463e402b8baa176c01681c303ca07ac0ef87cb005608b48b884890b22184c43788850f8a31346448c911856) (ReplayFast.packedGroup 6 0x4e9c01e820ca753173c1104f219e06396416f8f20a25f44bc10e53a7807602529d2d3a317820a1c5e953a3977a33c41458d04a74333c4663827317791f9e3e887e6a73f1a04037825ea73b019404a800d01f14e6e032912ea733454c0338094a72f1e7422a53958852307c0c9934aa7274e4c13a82731ba14e4e785828b1b850d161a283f6a35301948d4506b884e41aa9c8cfc11be609fc7c0506b8d7e340c8358784a71f0c7c3998394a707019c0de42d185a22e0c1e19382a6fb0a6417c909f01ba1ae49be8216946b08fc51a538da5524bf43c4538b885e11429c4c069217145ae2f9916aa70f0bfc17c867d270b01a48ba538385a22e0c3d382d12703027c5c14e4d9c9a37f40838e7ca6ff00f41b0537da0be4bc29bdc81b0fc147c621d91f0a6f31ccc5bb5377a2a647b29bac43920f9310635a8c4085a3414c168536f8b3e15fa681c6bf1a054d0e39c81b3072d4c9e0c48378a16f061411050a3a5fa42dc12d80730b25345629581209a07039c17442d1862e0b42661c31f26320bcc3bc90a298fb105c1d4844685a3041415b82d1053231fc63e932714ea2db41d48f150d6e01f49038cc31b8a035c21c91ed15de062475742d19a2a0ee468a839f1a06107415b840d14ea26bc4d98abb166a2db41ff8443106620e4830881b0fa2201c65486b726b201f4146823326e62e742f8934307ca0b4405780c501ae046c99a936ea6e70634391837aa6e306c410f46ab82921aaa9b7c0dd043d4d0e40d880d20ce088406e818505c248761ea83749a2b0adc6308a7498cb31945b64d03a43a1e445d18d03264e4d0a681c791020a34546814a5787660e9c52b521da43a42545d1487b8be610f443d4ca994ea2cd45778ca916d94d961d48b6ca6b7225c1ca5359a6b22db290ec10517461e6490e87991a2941de2f990fd16ee088483386b90e36061406e9076a43b041407f8cff1ccd468e12782fca1df1c6c5f546ab815e080a354d1a30405185635586150d51428e18f82f308661dec62942b7a0f60ada783c715198b33145cc4d6d8d5a486a662c5e715750ade15b8abb198a4d9455d4cc5878a179c5cc87150b8a43ba65dcbfd06c1300638a816f06c10ade15b8c01062e4c9a600c317078a35b45b64b6b8cf21d1215bc40d078a2aec15b831f26ca30041af42b795764d945b68b35061e2aec1ff82b7083a4da455d8839100e2db459a830f078a179c5cc8715198a2dac0408b9098031c549b14b6b86c208cc9ac83a705190ade78383c526b604145d1843b16d60c7c90e873315760e5c1ff81a3033e2bbc20d8cc901ca0c5c3fa82b705e6428c6004b6ba0f62db420b8f0717462aec1ff936f162a0c5415b87f519922c3e5dd8aee856f2c5405a89b3135e0f143f7880b161e179c5cc871516d617142b7856b06c2196c2a28233056e0acc3528291193226fc65d536f9e0e2e8c9a18799174547c636686cb1ab13c1e1e28f07063e2e8c59a84370e660c3c20c8397072a067c1278aef01c648543fc9061102220cc17082e9079e1ae42248791228d3c1e8f88f0717454db641983a717ad4a5e057820c9e0f2cd4187810523be2bbc0718b6d1a3a0e9c78351f19a3a0f145d18b6d15762cd494b936d0f222cd41878ba3074e47c29b6cb15052602d418783ff078a112441a85e70fde202c5cc8b0f05661c549a4529795764d9494b5369874e110a94bc799078a4a5c4d989af09fe4da29b5c6b705994da659a830f248513fe87e86c109fd4d960b793638bce2e6290ec1f926b60bcc1db921ca55b03948464f07966a4d64783883308860f3c95682e0961f05240b782030bce02d4587536187ca0b429adc777174547c68f890fd0d7231e658a8c7918922f5a8f8c10523e131e659a8c7916294d661288b34a3bf10f42f991dea6af019403681ee996b32d446053558b764d4e8c28592a6a320cc8308cc88a0f141c372534d883633229a5d05f0429492e5f5924b04294d261198360a68f08c46b05343853210ec36489cb1a8e1a0484f53398d9243f2867d2f1219e085a993cc7f18fa0bca98dc77b053a0fda98cc40d047e1c4c1ae51b5833a46d2984c06501314b9e06c820ca58b121c7a252ad90261fec87b52a58f32399a8eac43d01ba475294bc23f250f1c4c1b0526f8f32451a846d08d0ff149b60cb92a2a4cf14ac243851ea48733fc921525f8326110c8318214a39f206c4068251074e473a92ac0810a5600ba921c10523f1452e2da8543229549060fe832120f9367607b8d9ca46305c498d521d863e309e2078167184e0d6c32c8249008a083290ac0e3084a085a8fcc0ff1cb147c607f8cff1cb5477e8d292eca39f4a441ea82e0a2ab14cc8ce4d15a1fa10f42f991551a2946c623b9332a34f1bc416251a5a0ce028c6774d158d8a1b04206843d0be607ec8338cef1a2a028c8cbc40d0d6a08fc168517b80e6097a8bbc5f320e545ae1fb9155a0ce02a4677511982be05c40134d5d886e0c7c34a87991aca451c3998d5d0ee61d0c36086c516ee0e541cb85cb0c92445401281b8a20b418c224510188ee144a877c36117fa15ba84cd063042d42563cc89cb0e5e1b248a3843b0532351a83cc41908362b3a7d4c4fb19dd21ee43d806f23a93dde4198f07a0c243da63cc29318f139d612883a71f5d33a65bb873319d111e623c8cd89a7b0fac1ee83f11a79)) (q (ReplayFast.packedGroup 6 0x10743c1454d8a9a1bfa893c42327ee1c8c0c69126a8cf390479681171e2951963a69464a67b0c6c99e51598ee645643ba54658eb21bfa743ce871ffe0434715533d87424cf2a31d061116a433aa30c3a506751c962e08724a10f0c6c1d09086a8bf0e845b6545d8c3e1b3aa2dc5bb0e721dca94ec42f253951660be814f1d1d515e07e8224a8ab0634a205453864a0e5aa28c5b322b5513e217944d8812115aa19d433106520fe391883ea8971c6c41f4b6f882e10745b7544983160752a23c6750c694f661ed8396903310d49ec47d590321f52198c33105653e66215879d0e663e62a22c7a1013d510e3cc9378a35f010c8d740a985de02a2a20c4230e46449c60f539fa656067c9cf8b2ea87f10a4664543d84aa0be2a1dc2cb008a50e6327824aa86f0c9ca1ac70b224550ce83082aca84b02d4a125431807e092a174d061116a34741f590ce85cb0ba41e982e497cb1ce40d3918317ca4ef2880c533220150bea0385d721f5197623f865ca85b20fca15d33b088550a63888774a84f105c2235425846a392c8a08f82a19f10a48674c6d884231b2a11c6730e89508602691f2a557064c1bc92ab0429421e22190870679507e40c87f6a83b507459e83ad16b950761d183a71681506e0078017012950663888634a8230b3c165920f808a483a9eac8710c9132e6022804306b51c262e890668e0b043c6e24405880a20ca30bc7090c2e1c1215ac3fd05691b2e3658cb8a757002c0bd5365a1fe4fe2632c35f00920d725e6c2ff05f601bc88f42d18852085215bc42917990ab62148216842308441568bbb27562e8c5c182b726ca0b4458a8315055a08440828c65081e0f046e24c6598ca0ee45b682d1162a0ff41cf8315083a110c41c87d1106a1fbc41988b527aa2aeca08936304061e1438a81490e4641945ce53e3890205dc2b453ab878631921e0c43907814a5e28885d70ad9319610882ad18ca0c7c0d7941917060adc53a82d1020a4d941d98dc7274e0254720803d27aa103c94b4c65a8322e0c15b8a7505a22c5418a8c64a6ef172c27b43c1a75603dc033821c855b0f045c18aef08360b4458a831507fa0ab41cf92c9a6a2110a156c211259210cc18f83c117060adc53a8aef08360b4458a82ad10660ecc5eb42ad9706106c8308bb3042a0ab45ce52c987822e0c15b8a7515de106c1688b15062a0ff45b683a927c5416e9fc803f06b50f0682d8aef05a22db4a0c83c114ea4b249bb42ad830a0ab29f1c44327c620ca9bbc105031201f475793771b89295e52b8b5d07562982a0cc211080e446aa0bc3ab1d6150562e78224a82709d46f954118246146408d540f853e030c865540d882e110aa05c6b901ba0bf2a04c0030fed501e23b8568a5930c4c58a41af835e4b22a02c4871fe5500e0b8940184860d823c1ccb50f054ffe117822d05f54ff62078cbf02ea34c29fdd2ab06e949d6978842924e94fe61ad93eb04914fde3918784a7eb0c7c389870d18a545b63bd916ca7e7150c2d884770acd4f8e83093e2a7e322d49f886b925e14fc62109061116a085c1b880dd104e0a4417f53ef835e06a401353ed99ba01cc17c53e3884233221b8c42317d60dc410a4d138ef2344a9e7c043008a0d8266ec2ff05f219f48ba421184220ee466e53819ba2370c1358dc0a5c310f48d2522b801603f2054c0a92455337616893cf25c233749b2c07d14e933769ac8cdca6874e9c01d801501b548c62079230a5c30f14108524b87fa1122921c7f7000607526a7cc75081e07e483d8c091862353a108d2430f3208426a7cd4f2365490e108879105a22cd458a9323174548de21a9342a2d71c549f14d31a7d648dc1ad4d1d8852418445a924a98f310dc9704211813e4e0415b8d3105a220241088105248643f435c916b1a3a29d49b28c78a2d707e42078777087a0c7c8b553eb86b619641af5243813e0b444049242a7bb10d41ca4d3197462cd421382d1013e20249ee8b8314ea1afc1d98c7899030c7c64048099a62202459453e98b3e116a9f1c17520c94d261ae86551b013c1e3fb800303a533fe45f8784995300f40bd4809861e0c245834405916a2faa108cabb1e0e0b4458a93d527c634c459a8293080a203483082b708324d245d18cff05ce0b8435c824f176e2bbc6548211086e20229a4c2d1162a0a4c202880d260520260c293b6880b10143f6880904064d2415950658b6641929a4c14926914f9e0328094a7cb17c411253e3a2622e0a9f0d0af0a414f7e35c926e99ff03748eb8cfea7bb0adc5c153db85264c0e21380e726054f662f881b304494f5e2dd87729f6b0a047da539fa73e0e5a9cbc431272d4f5658a80b5157537c66f58dd9050237c29e9c6c50f1135b63608d6ca7a317642b45393a726371c78282771e614f3e186831315ed4a862f99084a117422c2234de99bd23e249508dfe9bd337a413b82831ee54f36032806905f14f2e0d192c8a7930c5c1868b28a78f38047dd82691f214ec62068341276137a66ed826b1bd111562178454a78b174406080ac9bdb09b46f653c38a921cac3868d8aa69710a49a592f0a78338cc13e8de6a77f43b4694821ca77b16ec2c953bb8946386a9bec42926f94ee66f98e0104e238ca9dbc31f07254ed670080651d054ece18682511bd14ec615e83f6a75f063475f53ad844201b483353ab812a) (q (ReplayFast.packedGroup 6 0x3bd2a8bc8850e7246122d7c5530b5d4eae00b93aaaa2b45743044f9d9f4612847ce551386365152a19d43307954a2618f83b72511544621c85f323ae08840cb8d9caa1f16842ff550d87421112a85c43b0f114e3e11a8ef4a53719d424952718d1a1704276526d81d249f27f7cfef097a12c47f44e55848a091c005861d22e935761dc938e99330ee46ae4c5b8e2a316a618c1f918610866210821888ab102c22a4bed82ba49b2409c2a119311536213927087e3103c5f64329865215321efc3f107da1a941ef82ce86d3204c1b44a6da7fe29b2417c423105d2dce208929a94bb01b472a47dd88be1f721b1c40f22324d1c1b145a78b4e2dcc2d48a5a8b4f16ac2d38a5ca9bb37bca6e54e388ca08b4a7154ef9c2612d471654e78bca2442a60d4c1171e166c5c554c18b42169c5cb54aba406262c2cd89888933172c2dd849898030f1460052038b42169c4cb4fbd82b6480a6f6cded1f7a09bc7014ded850a37b2885cfeb1bf612947f94e858aca142a726c41b176538f620d910a802b005400580da9c771a0c31a4d999662166c5994d8da95636346cc81131c75367e7428ffa9b2739346c98d9f022638f2891d4e729811c1638291231b32046472f54b9a9723a1408c8d9e9fdf3fbc2528ff69c1338248008dfd05163f7a742d4b91d0940968128e1329de38b26ffcdff1bee128c6fc55098c3a12626c9c109021a364aa83c5d70ad554161f183d906b907de0b381f6a9e308aca7855038b9613d2a80cde9069234145de93a584ee331a9d1d3a5274553fe2f289cea9fb179455a54fb87d60c7c6a34321801e0c840b193f8997f103c65f4f1f9b8a3c7c1418eeea3a7151c8e954f98106075aa7bc07f03ad53d66e28f1f04ee3c0a387c3230e1d40b625e902c990307ec64054f382f60d82a60d4c113854e969d282850512349a812d025206a129482054f1845e0b2aa77c4a31c39409625884bd204953b67ef8dfd04fe3e1aa75c5e3133d53a69138512a9cf16ac2d389c4a9cb103c88c820ca407152c90154e38d064d0280fd2f321724862704ce09050a0a1c7164e099c120a2480f464b8c96193c1ae54e18c9a120aa6fc5e316f9533e831924a94bf297c52e85a316f1297e2d4859b14bd36466c88a6f0b462e5a6c8c5a90b3629ca08bcd911bea045c7034d19a99e3462a6ecf871f6609a46fe54db881e4d1c1af835d045644626f7d4db1bde09946f054db84f609bc7bc54d99b9a3d4c1418ef4a9af032c01351d38642474a91ec6552479480e1909202a9ab2ff42b651238e0a04340888dcc8e1f1c3c89154d397fa15a41ac8566a9a317942f18ab6a3cb0f643c74d9b8086366a84cd039208a12c47124e43807a366c04d4d8d821a04246c64df187fe0ff454841079be2426472181071b994266085810f1b193e560358f7b807e02626f8ce5f1c7604546cc47059cb21c1478d4cc1883642621a4c3491981378e3bb831f23c927564ea8f7b1bc609ac1418df09ef7275414582751be1378e6ee82771ee927564ea8de304ce09fc6f84de39f7e09a470549d59f2a3dec1398de293a327444ea54cfa99e390c0898dcca99f045c08c8d8ca99b0fac1ee83629a333c6c68c8dc4a99701b403793b6a993099c7774af587fa25124eec9dd15e9531e20781f91ac3424c6b083f69e1b0b6c16b8f0ca97304340888e2493ab2b04565830913a92bd6a5c8af5062627a24eec31713b9274e4e98317298d274e4e9830b13a9531e1868aca957f033c10549d1a98e2afc18789d0a98f0c1c18a89d2a98b2f9c10b5291883e4a42a61c8310bfd2776185831113b953062d48a06a97f0ff44f254bd8b5601fc29784c6a9770c3c18a8a2c99c7005467154b9861a0c144ef50cf916a418414c8433219d08660c98218a8331c2ca0c4af1883a106c57854b784a23b32a5ac42517650b8e182829305c552365fe92e32282144aa0fc31b029a507ca5a82692919507e18d8403029a43e4a0f833aa96b10a40c493fb21f151ee380947aa9670c6ca3e54b1a6a22f5aa57d141249a0832993c421264d1a5e19583f681f303e434b512d815244b2a2fd45f16a952b6069816504190e3e21e9379060206f2195c38f065550b620b942ca95738fc6e281071cb148ae006922aa953003400580faa94f506c9c154a5807e025207cc01d002e03e2955c231004600640dc839c8df710841d1831b25550cae0a186fb0655528e18d93f788424aaa892c4230e464fdc8929290a943096c66a807303d952160b29484907b20f460f549f8e2a4a22a4ec1932881526e01d81eca5cf1044973549984ee3eeaa4bc42327ed5256071802e9a17109c68554938be2456a174c43305d1524692992e3228209349269296a91f005c0bf548d88460624783cf070429522e11a8eeea9130fec19f548780920b22a42c0d5040d21c634f8870a9031caca4054838e561cd496354818e6a4d0237cc67f0df13ea62e88fa8a8bb1874a2e53278fee207c993547f8fea51f614984010f653e862058fa099571adc655532786360e94993547b82920cfa1bbc31b082e509c99d8376a8f30e84676542d874250b232ec7110cb951de00f801901f151d600e801701f9013e240804ea8a31cc4a285473874a0de2a38c79d24f11bf637e854b065551be3c89294a8db10a49a8546b885233daa34c32707290cf618d833c8f07) (ReplayFast.packedGroup 6 0x359a004c49d007e026404d83f30bba0f841f7800900ba04dc5d38b27284104de2ee83f3093a00fc04c800900ba007404d805107c20fbc11588a5232a07ac09b80c91a62091209bc03f093a026c02885dd07e60264004805d114a07ac1cd83e9015a03b435d901f026e321c24f8c8a826f33f4691826d19ad017660881270159002601f849d0136070c04c805107e60f841f483ef0bb208ac01381370c362e9c60881270d760cb4721814703be066482d8cdd059e528428180091a0234941368cda801334dc6698bf1182a34cc61f822900ba117c2aa80089a6f12846678cf504da346a5d3c49d007e026c02885d9114a50845b29226914b22945d38d4d093e358a5d3c4b309423522452cd331a6e129c69d46bb87e60f84122824b0caa0b3a30dc39b232a051a028c051190e127435d861b1f2a0fcc1f088a4964f455c40148a5a5022ff235dc0511fa21aec69f871d9fa208ac32d8e3b0df3337c1378d048d77014424e828904ee1aec8648cce8d7708ac32d8e3b198d186e1158051178a196c248ce3b17723f449058bd280a311943bd83f30bba1de41fa85d307d21ddc1f7822b08be474431e84bd0c3638ec37c86350cbe19ec821805100ea01c40358491175a0e741818ba717722f7c5ec837305be08a45908b2704a61aec38e88a4a087474425e822b0c3638ec24e84b9096a410c907cbb9241709c45de50438456119471d83f30bba0fbc2ec803f1f2a0924821839b232a051c01380c9015a049c67e827119ad410e680827119b5200e8ca81eb06bd186e8e884b9097a12742c2c6590caa187431e845f07d20fbc1b2920b00a201d403b806b175a2ee45e78bd517b62e9c333904317b21a6416f861b17be1d541c985848c3708a437883730c36200c12951f188ca0fcc2ee83e1045623dc04d80ad059e009c7de8244a3a33f4464b518184520cb404d81c308be0fcc2ee83ef0bb2049c0948c2117ea02b402e80271c8604dc0a38c4700120e6c2aa8d749fa308ac3278fd08b0b1de43bb867f0b0938ee3bd877908ca38ea878c049245142e62518c12a01b0fcc1f0900ca0871dec1f983e90eee19ec91d82f90d9d40362828fd58a060b3a7e8c77b0ef21194a2345858b0a1d127e5c4b1097a34ca7e2c3730af23f127e3cd25095a347a7e2c2d91641161e2c392449f47128c6454f9d9f3a12a425a8d329f3b35242518d369ef73dec25184ad1a753dee6a684b91a6538e62dc858c9c6f076c899463f8ef61de411584630cb618d2236c63f0aa611b271ac6650cce334a6f9cd511a7e12945e94ded8c7a18ec6a14de780d23dea6cbc8530d3935f63c992c29ae31e9c1e191da8e4f15cc33587269adf4e0414182771dd911be01e846e99ff109c87b86bf0ff633fa683d0f1284d224e29d886b8d6e1ba242ac77723e11f2e0c490f9074a490a11dc0350c8a08ea377c34f241d125e8f785750c3216b4383889b10d50abe033803d23010a8624e86910ce61d443a582af0026002c008849700821bbca8b825f22ea1a9c62886df0db20a8490d46ef8e964d74157849700821d4c026858a8d4f1a9c37790430956411a377c4af098240fa353ce311c56129c711458ba72209cc1338de68b1335c481f902b0966410a24bc2af093a4d743a8874b092e00fc2c495171ade09e42c54589855e125c24e803f0ea2002c9ae874b0b1221546b7458ba0123fe42508ff08b1319cc86944978ce61274157800b0ea21d2c3e586a721a61bba157c6910ce612743a58751092e16243a3935d055e1d4c35386ef2a2e162c6f68ff08b1712ec2c58fd08ddf40ac25d90428d4f4d743a58e231c0243241368df28b131d2c3a886730e8e1a449ae8497055e16247189043099609cc7e8458b84de40222c4c49d0d221d2c3a886730e8e4d7424b82af0d4e13042c48503207e3ffc265826f1f9516269ae874b0dde1b6427e8589050a3fe22c4c6910ce649cc86c872b0b12162c9ea46ef850a3ffa353c74b1c461d2c2658df326ba09b470042af893a1f2c23184830aa235f425384af1c7238ac28285030db2365c71a8e011c6e0abc31f86990d4e224c44f82791bce08aca1c8249065a103438382cf0dde341a6bece31050a40223e5c7cb1c62129481b47cb894212bc70c44978ea21d2c3e584971ebe35ee2508f429ae335c481b849f208d35c624284a72a4535be7ce8fa690ab099c13c8fc51f65125e339849d0e96125c7a747cb893a4d743a584630f9635c46b78855247e35f413c8d7a90ab14ec34886730e961adc28786e9059a13e411588549adf1d2c8f491c31f8e4d743a58d6e9ae31f2c24e8d709af721bc7fc4d718a0a1a44231867326ba1d2c6bd80d11ae248fc6be82791cef099c7dd4d7d90de3e8a6bdd1e923863f1c6b7c26d1ff11f2e3a5875126ba1f2c6b790089ae308b4034938521721cb45f18c3d0dd135be6bd8d7d04da09e47e891ff1f4d21564df9439240e1b3a3e5c49d094e21543a58d6f1ae24d747ea8ef50f9639dc7e54fd584f23ffa73bc26d1ffd215603d935d0e96215436c853b23a24c248068fd50a3639da806c26d276a146c806552980ca025aa93c1cd0aea16b288bc66f222d4d763a587531e6900ce019935d22fd549680c84a12029548e81984a1207d54867f185531fb13f167e384a11f89547e11a83b11f0554762eb8566aa37173c30455198bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x9c46884637800218da393c009109e210c6118c4b03c618de31b8d2c83c722941a681e30caa017492640019bda199402880091b2e0004393827584ea332c1438cc684eb09d41388cf08e4f1c9c62a827118b11c9e01f806703be47b429f809a800301446f686650b3217642b3800900d2214c000869d10a220b456485530aae351461d86f10e4e0d9c1b793851a3618744524ac98aea174c24285990bb2163401f800923de2eb45c440018ba6121402885990bb2159c6f688530b1a01a401f800907e60fa45648b2118e6317c2b98553171200045d6c1c3174f14fc04a40018ae600043da4b2180d247b41c3812719ba3352564c0510b3237b4429846b0ee1214e3328051001246b486388530d3a31741438c5890a71994004885280a301445d88a0799060a1c63f4637850e3442028c05119461d5431b466b89ce017404e463788d612146ba86651aea18dc5fa8d3b0012176401f84590ace35e43358c4311560d340f2948e8cd718f460c46379a7635d431e80090bb214fc27984590ace35e40f18c191885078e01f834d03ca506c0bf405188d612145d381e300a235d459084f280a3078c5d3866b08d600243b084e7140e01445e98bdb0c7a1a2444588891086442485c885f17522eb445281e921e2154460b4051974e078c503866b08d6002402888a503d218dc64b8ac911162224421910922de217c2a890f1189d01465d381e3140e1d84235800917f2360c62386430de201425fcc7610cd618f4564888b108600241448bf9182634425fcc2891869281e273846b1a7e227e5e2828919e9078e5d38bf9190e1d842358bff03c6227c2a890f1140e327a564c0090d11281e2ad8c2c913f227c31e846b17fe078c56487610cd600242ec8c17114a15b45038bdb175230664248c12940f45bc503935f1081305e004861d21da303c5ed827719cd303e31e86f10d12222c44d8702913f11ac5ff81e315921d846c18bd30c861bc46078847113e305c3814a0794ce173403e8541140d305e2a8855b21e2311a607c6430012304c8b78c470aa243c25ffcc97001219ac31e86891112442442f8c4e97f311ac6ba8ba716422fd65e782891a012e9e5d38c9297e300cc5fa4ba7974e2ec62358c96974f2e9c31e866b08d6002434488892212217c9d18ac9189d2e9e2358b279a7e346c1438cf4964300fc69d863d0cd600242ec84590ace35e4344888b1112210c88490b910be310c633834d1c6d2b2601f84e707352296024922088d71a54345864f00121dec3bc822b132218d202ec3f307c211aa028cc130ab645ca004c05d114a508424e9227001201440f3916719162ec42578c92914b002402886bb99162ec42528c868c371774286802d0a15079e1f083ef0bb21c5460b856a80bb017464b41379f962f242518bc480bb01440048c8b09622ec2004c051093a0fcc1f0803f001204dca1c82452842092c32a805d1aa23e747bd81e7013a11ae09482ce83cf01a466981eb04ea347a02ec137284200fca1c800900d2014424e805d0d7604a404e8c87094612846828d7503d6186a02ecf9d00b904de004806500a204dc00d877b0ef208ac0f38f9d08d6352460a8d510c9e2b2431a446b8012014409b81e71f3a006c3bd87790456017432782db8d1618d20f3c137093a0f841f78bfd244e2e9c04e816f114a079c67e84a71a0207ac59041e7801201a409b846b093a2ff431f8ba7013a22940f3922700ca019c59382da83cf335c2538cdb03d6079a16dc49d013a0fa41f982f907de2ffc60c84a70952307464b81eb0ea216d4338839305b52c9e452849d026e2ff431f8ba7013a11ac28b851b1ad619c464b8275164d229624e8051001204dc5fe863f174e02740328d49182a22946a88ac98ce22b225d3c3f307c24a02564c5191aad140e28a8c24826f014424e83f307c204dc04e81291916140c2518c871faa2ff2401d00d17f9140e028800900ca01a40338137093a02740948c8b07d20fcc17c801b0ef61de41f085d30bb208ac5648c6b18b248fc32782cf0c6a140c339867118be165c25088030ed2319a564cc8b0ef61de41158ac919be301c32786350ce2146c6724ac999160fa41f982f90ef61de42e983ef0bb208ac5648c211816193c31a86730ce20e742cb8c291f8a3092564cc8b0ef61de41158c970c9e18d4338851b193904de1f4800900ca174c033822500d2006c028877b07e61de41f7822b010e04dc60a8cd318c622946a8864f0c6a0be467c867305ae0e746af837313ce039456448a5801201440348cd304ea347c0f588a4826f00240348137095a128c593839f04ea079e1f083ef19b6333c0f38b20964f0f841f788a503d6079c68d8b21a2ae0d7a452c051093a17647bd8fc7244e11645fc413780120fa403285d300ce01a402883f30bb20be409b8c970ce619c42cb83c51006343428d8c0a90070fa41f7839d05b631bc28d8bfe85b70b6c603826d181d0b6e4018ccb19d633942bc836f05b62c82401c51b04da34aa30dccdf04da349a09bc3e907e60024032806905f2021c00d877b0ef208ac31a864f047e341484d89dc801300fc028849d07e60f8404d800908c6188c124824b026e3044167861b1ef61b7c6ba8d51094234fa30dc49d01360f841f788030eba325c7d18463190d04de24e83e107de22947ce88030eba354402ecd3f093e) (ReplayFast.packedGroup 6 0x3d0a31ec46508c614cc27746398a66343a31bc5d70a1511d62ad8474870747fc36f82cc86ff0e0c1bf412982524e9a30dc069115518662ad8c13066e42b2309c1df2705165677b8f1d04f6373a2c2c40b24c115562f6860c8a073fbc6ff44f388162fba169c2d31eb63d442548f46899f398472f85fd1ccd12462488eb30aee3d32248c5750ae63afa236c46d1d22154c74a446d8aae155479f434f8a2e3992140c27d05010b4e1698f53095a3d12169c4bf094e3d22140c27505023f7213ad01d04f23ff2114c93101d225420f5c04d0002300c9a24009a8421c54913400180020024647400190060002004c00128422ff402683e107de149c114800904ea13848ab856506be07ac04d809d00ca0344098427585a6000431f834f08da1a0413a446d869e00241698687099e0002235c48b0b190d3e00482290002196c2ec830388b211b20f3c3b921c50026169868700022ff432d84630ef61de49138009222a4552004c001244e0b4c3438bfd22aa000432d82292222079c5fe80090d6e35da004c0010cb608a42ca863f0cf20b4c0f3865f17fa0024181845904e90c0e18186b71b110c0e31d86890d6e22246a98ce11eca4424031916485bf018c378916522421c1a169c22903ce00045fe82d309c60b7a169c229000250845fe922706060fcc1f0834f02de0b4a1a7c3e107de1c541af43038002489c114865b17fa0fcc1f085d908b222942b581eb05a74a0404e4229800208a416983030e3a000431f8d510cee33e41378cd286070b4c114861300025084169822b0cb638ec343846a85a70004114865b045612445e44229800218fc32d84630ef61de41148677222a00045fe8527233908a6000863f0452079c5fe82d30ce20b7e35b8d7e85a7079c0008bfd0a2a1adc6c342298d0e0004a10846b241d079e29380010c7e1a9416981e705be0c0c5e482d303ce0b7c5e98bbd04520b4c16f80010cb6118c3bd8779222a13ca16fc1e700022ff435283f307c20b3c31f861905be19f41a78d5119f209c4669434f85be00045fe86a507e60f8416785850c7e19f40f38517069d0b7e0008bfd0d4a0fcc1f082cf05be140c2c2c0012842013423183ef0bb208ac2c242df80022ff435283f307c20b3c30c82df1aad18660008bfd099a03447ca42df8d4a00045fe83f307c20b3c00082df099a5084026846307de17641158519182a161603281250146447c04a90dd236a366c0a342df80022ff40688f9505bd079e0008bfd0d4a0fcc1f082cf05a618fca108fd10ce21614271922701a202740b781e68a07145c2814585979213ce28a8bd8899f438ca10446d914a15aa235c07b07e60fd41f493a305125402169c6a50a4e000431f82d31fa20c0e33d86e685a70b4c18143898a2a3432181cc9d0a2a322a169c0010c7e19f433884cf0df1000600085270c3508a61388bb883c707ac04d405d80ba11b203bc15908950176421888b23c100060008009191e0b4c35281e300ee01746a88d3f17a6190463f88f717e2161202ecfd1179213a491f86d900ba0b7c6ab407783c6323c169800100121dec3bc85d9045601dc6998d5108be1904327838924460c0c61f856d1ab6304c2ad88410452267c31a42298cbe19c433986771aae357c66986990de208a43d643898002347c000828519f101de64781e31fa2341403d93a304de01dc66f41e38712323c23581e280af019c02b41e38d0e00040f18c8b0b0a4e8a0f1c1e30b0a2ef403b84f28b0b134c8898c9c83c70b4c31c800100122f240f1884311161a243318e35235a357a235c0010c26323c2358077099f0a249d2446b80f618da1c4c38918fd0c0e3bc8659245a11aa16fc03f0d7200241f985d307d2379c984809919a63054181806705be27ac11280e515990e2664782d30d4a18641c4803f00d6134c7ca812700ba47c4a848248871316141448bc480ef174c2ec8683230a01dc8cd838921a6126c26785908b0b323c30c866105a618e400480330c6e0a245d286ef17b62124330800918262ea445285850aa6303c5ef827110ce2ee22c2cbcf099e161231bc687274518660008c8a83c7000469982d30d4a00242ec84591ab6304c61f81e303ca0d342b3866b24990b4e000800905a634cc6a9865519f21b7c6a88619179200fc125832d050e347c22c834d1ab60b1461f46198dbe3544309c28919f10b4e11584651fa20b4c69f8d7f0caa38ec6828cdf04de2f4c01f806b09a63e548c0824a85a708ac3098e3b0caa432426982d28c2731fc279c27118f511ae3b08664858b18f460982c5108618648ee434f9842302c1388c068003000430d41f38d2a13b2028c6951a1d0006028859908d612140048779000213cc31b8d3f17a601643938659245a4f4462387190c2607442aa834f03e61ed46938d8504e6431c66f472788d618dc69f800117a601440048d830aa6306c4208847221243548bc95271b0a31ac86386f88c6f000444f846b00a216640008779274618dc32c922d0ccb0d3c9e887188c6f01442cc85d90ace11ac000848509e6002431b8bdb0512344231bc55317150b4e5ea82891a1100062358001245a116464b863705a630e41438c348c6f11ac0008459164d0b4e004846b00a2325c33282d2800311ac64b80510b3217642b3803f00120fcc1f486651bda00046a187270d3a31c431b8b2119ce)) (q (ReplayFast.packedGroup 6 0x24dc1c18025003606e401080fb099e168c29988f0899f3ad4730818b01ca231222ec38317b21e6400d8021180e03ec267805108ba234a331c5bb0cc524f63cc8ba4925308d415f48ef88762662334c3112495190e29f809302650ed69b38bae83e70ed429d81f2850310f418041f3930a1e842188301076a2fe41408bf10c56188c00d80130c860ef41e19175049607cc3b48d4083e7004c311824b0c56006c8ba81f3013652ac6f78ffa8c8751144c24281930a1e8494289850cd226143d08025086242d4311801308c611a40bc824b050241d449442818c56006c3d088ef004a10c418081b917b6190a13ac28104e923be0fd8bb8876b2fc431586230036004c01088e1110e03ec477894d127a097c48d830d01ce39ec738825112420ed41258e690f7209ac04c84e91cfd253600d802101f6039400d893d0f4210c4a2689251cb124f63d084310d92272c4cc82fd22e20f749cb492586260c3449e48ef910e008400d80fb11c224945f888ef129a1b24315801b05fa49bc8ba48ef81ca0c34212802f00f601f404088ef12ee18f42e185e312f5301e3cc8025003600842f98bbb087a0e3ca2b48878042221a601c1530f952ffe7d6900f04ca3f5a5fcc3c728892fd6205918e97e32f645efc52d11c12f6e21b83bd0e664f6493c4bd9959a539a5eac7530dd919a620387a108624b921dac3b50cd12f4e2129494979f00048fa4bc9886a067c90c4bc58e2a17146344bbf819a42425dcc77725412ec60b485c51251221e2f98886975b10642214ba9846a0c447c14ba5860210f42328025003611a43cc87430bde1cc40db8596964f0c1c590c2930e8303a43a04acd88ce118c29d8ac9819e14324f5c07d1b81268634a809a8fab1f5419d49998d920bfa4abc5890379254620383c3271524c6067820c9253118c234856888a70ed42294907887a4c9247bc31f086e2efa44fc4a51ba122267c68f7f04de3792443cbbb10cf10f46774853861a255a428c31f076a10ac1c9484d885e4b92424c6950dd9001e2328f4f000e128c7b1482d830a1c6c2c948038f224a123dac4371ab91eb6a75846308d23e2a37cc38313211bbe3d283830c2214f44c8468f81ca3942332c27d04ca3f32321d175220d0e0e1c18643093a1e9c942801b0026026a2c4c42f24650e0e4c285890f220e0c34784a70cca1be400386ee8df30e0c34784ad0cca162423186e11e791a3e231866508ca3cda332c5890f220e0c25084b9096611940038f488b130e0c2c486f90cca1a3a38ecf2908823c5a37cc71d0df1199624e8643003622ac009920101320e0c23284630ebe1d4c2a0856f0b26199238ec4b9094211947a446f988ca118c79e84ad1e6d1a3e347838308ca3d3c2318d7a8d1f0e0c232868f1e56118c2508f288d1f1104231868f09423c5a347c4651e3116261c1858908ca12842598f448b131194231858907061bbc34780130036190c24e838308ca118c90088ab0ebe1d4c2c9856f0c221992347c68f08823fa42538fea8ddf119423186ef204e12fc81146ef895a129c817468f88ca118ca9284a72025177e21c932487071be431180130bbe092c00d8643093a026c38e83c50dde092400080990d1e304409386d900520e0c3d6826d1e5d1eb67e7851b1ce51a3e24e80130036190c04d85df0dde188c125862b078a1eb424f800108ca118c347901b23ea09b47e447ad8c46004c31580010036118c69c901723ea09b47e1471d88c63cec37c84a31eb51be62328f468ddf119423186ef0df23fd2377c0130036190c24e809908ca118c7fa86ef024e1b6473e851b2005177e23285df1e8d1be680084a31fd9177e2ef84630e3a1bbe7fd849f1fd9177e37786f90dbe177a393c409231d1be62318f5b09463cea377c4630df21bbc7ad46f98df21b642efc0130036190c24e809b0c56119423185df093e221c3938265077e45d47e145df8c56006c77a826504f23f242ef901a8df3118c37c871d0dd21d94393849f1dea09e480d47279f3609e480b471d893a004c00d86430a76026237cc0130036127432180990a761b9a377c4a304fa3e6a344c189031a24ba334c407272d199690189a10b3a2662331c5ef0cc9190e23186430cc612bc2508dc88cc7190c331846508c612ec79b466388ca372a321c46508c63cec7a384a51b9d18fe68385fe8c0b10e483345598a2a3da222ec0e512510e6e0fc89070a7a17542ac42d388ca118c1cd845d05a619a4644849f0c0d11762328c8b0946127c0038c9685a711741cd846708d2181416986030bc10b4e23286ef000e0b4a302c46708d218142f0445d873611947a786890942181c7af439b8c7e11942318c871e863cdc64284a70cc63cea003c465000e3d143708f4e800f1be424e845d0036004c25284a10e3a3d647af8dd705421d743b48f711ede3cd432186f10db21b7c04c809b07363dac7b3812703863b04733805b06de15e4003471d8df212843b186e11ea11be62318f430dc23ce2377c4b3093e3d1a34cc46508c61a6479b84a91e791a6624f84b51e911a2623284631e86127c7a74679897a4eea335c4071ae1181e3038c8d191e198c7ac41f388ca118c29f81f28ccb1194234884c8c7f199431f84630c0a321c64290848ccb118c79c46638c06421232fc40708ad196620e84468c0f181c65286070c02329c842463f88c6) (q (ReplayFast.packedGroup 6 0xe2600385d90ba616448dc83ef07d20e5c11080010ef60fcc3bc86d70dc21a443458d47270a18d4324801f02060afc2ed838919f1180603491948bb709e41328cca8b7f51f441a446f98fe11bc64b827d000231da237c765194d0e261c48cfc88d30ebc46241ff800e10cc14c831f05e649040ff83df1972009ca65943c88cb01345fe920723e50ed600380bf29ad0e6e00380c711590e0e7588dc7038a3a3a169c00708de009c05d81788173297c05c4029800e176c01441f3801e454207dc6f328d102e65bd8b7f0b3e2982028d4f500a237441378f0a80a30a241388dc2805b153482f90f6804b0edc906401b862e0f2a009c3152495001e0038013003626cc2df86ee8037539c00d801380262efa010c0f32655006e5d88006802725dc003c02d00a2001c48d89b2800f1bbc169801b0026001c2e985c7012e0ed44c84007804a1bbc169801b004218042f680fb000d009637780510f220b4c842860f03f2262c5dc83b50b8e00944c4839b017223c2028c05113661bbc303838300a226cc37785c703e50e0e02889b305a6234a0f9c52b132101460f980510b321eb20f9c8ff03e60e0c028859908ca11a42d189671372269c1fd83af083a111c41988b50d3235f449b871b225101460168985125e0b4c470841d0c56252418a924b107620c42ff85270a5e0144a75462b862e179448888ff18ae20ec418862b0bfd20b645a854c8e3b03cc21c90ba88c70fec2314699a0c222d4828882d1af9118e1d7844688bb17c430242d3959a244416985e513650e0e016898485a700b44c2885307061274169885b0c021a643b484650036004c231809b0e3a117425b849f1b95216e16987912595214e42989b30dde171c4c848539322539c29a88f88cb30ffc32c400790a6001c42d47f38ba6183a1c0c0dd070119062148bb30b461fca318c8730bfd18ae29388d88c4710b484f43819e1a3c82016d28d0026188c89883c30496006c5ec80950c560e0420487a724f2190486286310d2a00b46f44bd98f4e001c344863187021e9c00d862b081249e432090c50c46004c04f83c30496264431891068d77033416446898a7e1a22320d295070319041c086bb177f53ac4d946318ed20e0a2fac4291765119e2d5931e88a301f4189802e87031e9c205846721524b640fc8451210a4a3435d89b30c62006c01081f30a66498415185f5081607e421785f108aa44bc1c083f68beb17d44c885b30705262e00d801309ce025a44cc899131609e413e82651f7d262e4c582671f69267e3d386950ee524963d384548f1310c43c4446788ce001c34a87a70dd5216e4cf8f550a36397a429c007133e145428b8e628d131a54375446788ce190635d94e71365119e4c88383081623e423386890c822382344c01b177d190635d89b30a5e1e441c1846508c61a243b4910b23b62492233c99108ce118c28588f908160e0c35d89b30036112c8c4852908ca118c34486dd10a500ce32080328df31e9c7d04639884e1afc073885a88a311441c189910df2114431c46f98d2a114437c4bbfa312112a228c3e107d211443b384568d771ea435d4ba58952130c70746bb8a6e1aea4cfc00708ca3d1472e85191e951aee003899f0ddd0ed623284630d760ed484240258dde009400985c90b7a05ea4cfc6eb12f71da404f41378f4a183a003c00713661bbc2db85c70f4a25ec2328025003623fc4c889a7026e17b449b81b9174904de4c880071366267c0fc90850c1e001c4d984650036004c23186d90a82025c09b499f800e26cc4888bb90bce267a5dcc5bd0ddd2e960c584871d652b2600082c893331d4437649979eea3e0c1378ddc93173ebc1358fe092f7001c4d989778b921bba469c6ef05a6171c469496d88161e44930494d8f4e1612028c9910b82014249ecced1c99246e0f9891a925f07cc4dc4853a06640fc2528e2a88a7101c22944cf9f223eac1388f80805b214c4704007a9ce07cc003891b0f2218c431585850d9d001e5f8846708c6133c003850b0a1a1b4c7ff904904fa00b477a400797e21b6c29980071321248606e92748c0b03cc302491b93721e4c4c248f988ce118c56448eb883211221dac46508c60ed209bc1371be5239e00083f307c20b2a46cc46708c6036428648c981e6475a462ce4d20c64d3a34cc69908ca118c79c8f4509463d4a003c463000e3d0a443c411177d18f6218863c8d1311942318689262e128c331c4b11c2118f63ce92f488bb11942318f451e7212946e641f383e62f6422e8663110e231446c892f0a5a039431e85c50bc6265a31ec41b0706262c464863c910f2f6444348c588ba2f640f9801b004203ec49b88c508ca121c72e80e511c12316462841b13222f7c470863d01ca232603d8317005d23162e589908d13119423190230cf240ea267c46708c61b64368850a88bb2f640f980250036008449e8c07037203ec22e84cf118a232447386891236039c467c30f1cb11a263cc86c91396451c3aa892107521a2475848c5980e008400d80fb127a00940dc8465119e062c0c988c511d603943998e5d0af23992467c4651d66394428d80e501d23aec36488ce899f2f646038021003603ec0f9893d004a06e447c88d9125e14b4072841b1ca2085c34487f912da1efc93786b90a41117649e838308ba133c299898a899f24f45ec8c0708ba) (ReplayFast.packedGroup 6 0x39241338e4a99cb0c5c189894099c34854071908c97cb0efc5f24c678876319a66fd2ab077e0e5264ec79916ed2cbe1168231077e2cba0dcc1b90b6e31ac0dc4c9b8366524a645c5e90032008c6458609836e18242c94c6b8bd24bfa4a2c22f0462326c64e83f68c67121c7794625a16e07520dcd19103710e4e0c68eae837306e41c983b311f50e4e1c9890c8c170e9c4b741b9921a06e41c9c22b012e30042f3899a8373025c316822d0c6608c43128745077231c41ec8393004600640dc809718e210344a2890d012e31c42068011003e337c3058c6a99bf02d430588dc8c4b025c01180190c4a06f44b789a3136a23ec39193ae8c4b08b41dc862507311e7e2f5879e99b720cc83088b5199d182e2f68011004608ac29c8c4b0c161d9c2de875929e5335e116822b18ba441c3b28f2699a70c1c221444f83f6113a667c2ad28164bc2661c22d045e10e46614ccb8f2626d2663c0b50405113e3bb843d21250dce3bf82e686df4aec227436d998e0dbc1b68ed286df0dcc1b78fae998f3f941b78eda991b08b41158f911cee3f9a4d0c6bf01d24ba2227c44f085a10ac2178415128a258c499896f12a60a4c200831b0f661fd487c928d11f525762998ccc889f32344ae91312506113c66386a513422e9c37649a1803200444d04ba7802200645d3809a998f44c4941844f25092ffe116822b17fd25763d3895d250532b66568dda92bb102c203895d250a258c486814d11f525760088023250a05e44a2822d0456258c11a8e9b1d3209bc6d3488992ba2222661c0f305f132e67d28f78899f08b411584ce99631d2c1ca4cad84e63dca64fcdf504d23eba646c22b045a441c0088019191a327c7818c5d04d20f1c34a809b1b89327e11680110032099413c827b1b863c141e389a0991b08ac1169107002200647768efb1dde09bc36e8dc10d2a4a1404d4c85845a08ac7878f2304ca3bf24c6c53b0269089e1178231081253c411383f692bb3c3c1348dd28c4b08b400c8023046206e49ee81bc812f025c46e8625257e32144cd4625991a004401192af0b7a05fc9804097a26a18940088c8d192616f4241802302fe18cc38c81050032025c4c6895d00fe23ea4aec22b1b9236948a18dd30ab62572649c7a5192532366468791192f1724649c5370c2132363d28c8c991f35bc9c08f0b04d23be2646c22d04563c0478982651e4d22c611682311161322639193f68c1332243044c8b8f360a02644c62d003214f48694c878e46316219fc701067d32162f3890c9833062c60c4c838762507a63fc3a3075a25a263bc1a723052f463d98bd098e717bca284c718022008c118822b06ba0d6c38a817a98df3cbc79a85fd1e59245e07380e5122d31ae06d8e4098c7434c2c94c5d98ba318a634c41b29610406184810098cf1b2417d4c63845a08ac62fcef11e0a099478a4c5d845a08aca648f0298b30c6ca394c558742528a3c7c6c90f1d314e6298dbb1dc2073c7454c5398a636b40e58ea698a7071c0e28e0698a30bfc48d82f8941308445044c4f85fe4ffc4c54be797ce0852625c5ed2595311e20d830f220a4852291c52b090e148a622ccc90a5a4ab2621c5a1187f14bc2ff4c3d887203cc10e4c3b827a112a433c5f310cd30e639786cd2a15307621c8c1c986b1e6c2e492ee985b03ac003473fa0ce4eb44b3401d803a005c5da473b8e7e1cec31a4c298f26118a612c4870af91e8e2f587a308621e2a611c1d91ad2111a416c82d106530862f78786983b17b445480070441306620d8c17a486085260ac4871dd1303e93690f692c3062c9f442c3857a0b0c1fb436f86de0dac7dc436d9db60db47664943928608d44b040918122022c0134c0b8e72069c9de4c078146010c0034bf9a0ce2fc61ec820a97df189c1dc831f0c52187447f4be397fa48f42894be197fa4a5a5efc73317c12f6603884948deb1bd487387189783144c1268ef4977f1ccc8754bbd8332068c1da4007800e41a2279c00709e52ee60039510976b001ca6d4363800e0d8a5d8c007268d2dfe00394e4959b001c6b04a6d800e531a52fc007223129760039418940f001c9f749bf800e46d24dcc007290126ce0039482934f001c9fa46cb800e1b2a4c8c0071a9d262e0038d9c90ab001c42a4989800e35624c2c0071a7913fe00384fe92ef001c661473d800e1cf24b3c00717dd25260038a6c926f001c4df492f800e2f8a48dc00719e5244600392c691ff001c62948f9800e30f2478c007188923860038c5091b3001c99a416d800e05b2469c007268122b600390bc8193001c064485b800e2972429c00722391eb600391148c6b001c31a4027800e009a379c5ef0e621e1a377c127261118ae03590a488df0ee487043ef809247da16dc2db08de281a1c4c3a1284d0b6e64b8ca707121d8c653846f07de1d5c2ec82db0c9a159c2ed8d011a22181c5de8cf50aa612ec5a245db800218ac5e0827917690b6e00082db045a1bbc2ed862b17691bbe11693a085b7001c3bc877b05b518ae000827b050a32c21f7c00107c20fbc2ee4389992e11bc653800107c20fbc1c485dd8eae0d721c4cca7192e0e243b180670eae0f842ec85dd0c9a0104241862b0ad517762ee86dd0dc2142a1c4cca708de1bbc3a583888ddf1d8c6534649875251aa315c1db227a2afc04b4607800233c465683351a21)))) (q (q (ReplayFast.packedGroup 6 0xac40268f41006e30ac26484a10f9e3d743ff875d04763db2030c05b1c8a01347a08ca1196e3bfc323806900723a5c44b8f251ed201847ab92170dbe3d347b2803322fe128444a8f5d21b61d7423a8f6c80c314540f1405b809a3d046508cb71dfe191c0348bf70cee4e14219836700723a5c01d813d00b6225c1758125129247a48e180951e9a127427581991eba3afc03081da827b13a4608405b9cca00ec0348f57027a016c0f1d1871e99016e75f805b009a3d046508cb71dfe191c33b938506ce01a401c8e97090a127c0ed8f5d09d6078c31541db89221f7209ecca1196e3bfc8b4855e807319dc116804d1942328c181857104fe00e46ea860100d24e1401e91b91eba2fdc2198491027a076c02b8c0d071a009c42d9067053e173c2e883f7015a0814169835721fd00e601c827f860616b46ea827f09ca134431d8f5c87df3444732427f8b5a37541818571194222147a6886f1eba09fc77f83ef00de34ec732427f84fe350a437c5ad1baa0c0c2b888850c7712448b484e08b5b0c0c2b8860109d246e47ae82af09210c0e31d83030b5a3754274861a8b5b01347a091691d7e0d3c42390d50ed21d7c7ae8f6d097607342a985ac869f01347a087690ebe3d7460d8f6c86073d5c31d80391baa186c26c8f4d06060d3a2d7c75f1ed900e631d92231dfe3d5c0268f41096e00e48b48ebf0eca1da47b8875f1eba17f47b681cd0b5d18ee31584e11ba918ae6508cb71dfe157e79982791e49156613e8f2489c33ccc1428f2489bb0a2479244db9a8a3bfa265cd451e2101360268f2483d74324788404d89963d840f58e6510de18ac7a6804d09ba3d5c1388f110607225c2ac404d89960c0c0f58e6510de019426d8eff009a132c7b084e1092f0a1c6a7430390de136c77f865b009a489c24b830321c6092a24bc4db1dfe489c2a8862b1e9a132c7b08f5d095a07ac732886f00ca196c026855f1eda18ec3b892010496026c75f832d0386125a315c86f09963d843158683112121be4378dd483d707ac77f84db899609f47b041eb8cb60134650886f1baa227403481eb09b62f3a44ec4cb1ec222461388f1090df132c1448f6089b73d3433e8d1089973c9426d8f4d10de37542658d4c89b7136c73288911a763d5a448c4db069d185e30b86151122227269dc6d91a23146c7b444db89b601940378dd509bf3c441378f2489b7136c77f804d1a763d7426f8f2519423444788826d04de35426a9c26d1e6535466ea8d4f83c63cca69dcf2509b63bfc69d8dd5194234446a6c26f1e2134ee2cc804d09c6026c3279309244e0f144378f4d1a763da436b87150edd136e7928d4d1eae136c13d8dd500821bba6a6cd451e223c9413d8dd510de225c2ac8f4c9a9309ec6ea4d3f9a7e3cca6a2c2651e49350e3b48f329a7f1da47ae4d3d8eba3db269dc5150a363d5c0938e649a731cb419383968d5717442e790fb0d56501a69bc69128512fc60fc85ef0a861404617455d97e2087227ec48309fa15742f04d33801e002c0de485f90be457c6094d3183fa03241ef4d2d8f26298a695c2cd1a4f5084289427584ea3bd2692c6c5228d348e3cc85c524de0efc39986c10d8a29743b7437787f60dda684c3fb1a11269e1dc89a69a0f107c6834b7397962dca161c001058511a61fd846887df00041f7484d880e213268fc1fb26e92f6e3ce8bda88eb00dc23a4679896a19e268dc3a52a25176e2ed93a09a2300049124d0f800247da63bc3bf18ed015e01e80568f1f10ec3c7401d801e0072300c4eb0c0123de1dc88f684770ce411d43f387ca0fca65bc00123fd2f7e3cd8bde8c9f193ca1846b18d6232da269c4d32225343620f907686d320ec1b448ff886623fa1bbc3a106ed342620b9086934f10cc4d34d078616473a682c3e329f5340e1fd942c99f30fec99e4ce180024ec266fc4271a0525de1dc89769987109c8364b658b8a2d921a4c0010691329e1e2949e992b0efca2d4985877a3e621f9c3f3130913fe3cc84fe98f714a4638c5ab0bfd1cee2f7873b0f1530b629485fe95eb0c9c37f49b58836004a4a5c4310f3a0c024a2d161185a475a48ad1a52615217614c8caa8a431064290881510ba0f3c64a490d879e2052465cc0117fa2f12369c231045a337a311c7ab1f410e06068936a85af232c3118945081253c4117822b059224340668953045a2454217947705ae1b4c1c08cf885af3c4c16b8e66921b2434204928d078631c2486c953121a258c204822d0022008c94687a711f605e493c814d12de094474f49458c4624ee4c0830b12a5245635283ed212608b463d8ca705b21b4c4a24623922a2604465822d0c46338449d88e6927f09f4780493b8da6329a48ac9151195248621d83f6922b0c5c46e822f04561aec48a83ff12192456661893318ce24544da46bb88221aea48ac22d0456248466d83d9073e09b413c94f111321b747c048cb845a0dbc4a08ce50616232c49d8cc318ce24544a58af51242336c21983a7127d336e66d934e924308b411782fb05f21ae44904d0183263b0267ec31b293933e673182d91cad133e11684cf19ea3eec135900a99eb099413e8fd299e708b4115899704ca09ec6f54227844e0dba678c41b28f231b2675c3a106365222633c22d045e319a670c42d044d31fe1878ce092b331fc4ad83a712b1339e116822b1c8e) (ReplayFast.packedGroup 6 0x43f421e83010d2a1b640bd860b00ba0abc8b14195845a08ac7c28fb104ce3f6a0bdc62d0032126c4bf897512fa14a4a024157806a04dc116822b1132004401185ed02ae496c0bd82ab0aa905e61d588ec82af09844c04137806a08b4115813702ae04e48b18061012e17b41e285550c1e1da45d38de8827308b411593c7027207941e44157845a08c41dc9379086a025c1ce80610ea6133a09bc035045a004400c8023045607741c7815707720e141c581b302f2025c0308d171f22133c9e39011026e1da48dc8943201215cc7fc41578046006401a81dd071e437c1e48139032a018209cc351065a0e7c116801904563e447dd84cf278e4d745ff86450ed222ac27184d92022402424e8ff11ff2154c16f4035845a0064011822b006a04e40ab8061047606dc1ec8301038206f45bb822903be1d4c6f44229845a08ac44c874706c225647c183391d4106de11d8c67045a0064011822b003e113c0db81c10de616ec081830312b20b4c44c8e790db231bc11442d38032007c081822d0456077c6f487b90db204cc1694303846208ac1e2835a82af04e400c8023012e055c1e283b9036e06f40cac5b70aa9055e04b8139045a00640118231045622641ad836107b21d743a3839517ba17b42f481c0827308ac1169107045a04e43b4875106ad04e6116822b02723a8c7c38fb31dae09a41338dfd1fbe055c3af849d09c613648028fed1fea217c3a9900682733a3411583031d8a0cdc09c875f1f1904e60e481390ea608ac1168f7300be47347c7866d0de2065219bc22b1f060dac1b08f8d066e258a181c30306d60ce61158361069e0ce44b1436b845a1d1c1abc39906da25ba1a7c22d1f6e099c7f14303845a08ac181834f06ae1d7c4444357867223ec1e28962869f07240e88db286071a540abc0110032026c3af83c512c60ce46424035845a004400c822b1d4a3e442678c8d278e00d43af87530ed22ffc80890090672155c32286f10e0e228c45087bb21b60c0c04d920103863b7409c815686071274271910f1fe10bc636f82ca85a7245c46380e911990b0629a8134847710dc11d42bd82ce4fe2158c0610ed21842155c0110032007c04b875d0ed22ed2143c40f157d09fe87c90632099098604b907b037108ee3a1873326f21b4a102c3fb19e107ae1f385d50f19078e2c58fc11f2e09a470641db8b8e184209ec3a7076623a209bc1f90822424a030c061135d04a60c98e50821b062c34740b78bda021629b813680c3332c4c0405d845a08ac4cb8cf3193d015652e805480b72ff4024856e80b301443b28f271bae09bc7894055915a4192029c7931429013695492fd0f0d00de375869b0dd900ce3d29262806308f45d840059e4a00147b0804d1e8200c425e8dd509463d3403584b91eba127402a4031806600c46ea4033800a13747b04031800a3d8402c80311eca00dc788806900663da40028f611942328c32a803f247a3c941258bcf11e60af414386831e663d34670837f0a3633541788e6480673c940028f611942328c144827104fa0a1c6ea8f111dfe3ccc01f88f304c100c60028f61009a3d04792828904e209f41438dd51e223bfc79980311c8a30ac0198e65112e3da2018c4591eda01a402980051ec201347a08ca119460b041308f690cc2016c7a684d70061016e0028f610cc2014c0268f410a2a3d5c27381291eba070c0ef855323de3afa029c0051ec2014c26e8dd480a700147b0805300b3156477f405380a600dc7888069000a3d84026803f1e4a0a1c24b8f331eba1164900861b092215bc23685931711015613e8497007e3bfa029c03703d500e619292f8806f00147b082711e4900c602e8f5c800b00c478884db000a3d743b480531baa00147ae92111d7e015474b8139009a3d0401b80391e66071c30c8d3c80ab00c4788922300a900160298dd523ce3d34327832d247e0a9401f803900623c440268f4100b213a47ab805b2446116474b8f6d006e304c4208845108e44243e6882b0fb2445c28b84911cca47b409281051c8a02dc002918b0b4614c202dcf3300623c441368f2480b316640188f1100a637548f38f4d0cde193c1968039009a3d0402c80671d7e12442c9869d109e1f5c8c68e9724463ccc1cc836b16c101660298dd50c9e00fc0188f1101360f1402acd531e4900e60298dd5009a3d0424e80391eba12844418f4c807312740298dd500723bfc01f80551e9a01ac33a8499013501560298dd500723bfc01f849d009a3d0424f8f570db21bbc1f740538062137a01cc4cb00633c9401c8eff0062352201cc039006237546508f25022604347228e65008a01bc687403980b600c46ea804d1e8200e474b80371e4a0154732805300b2212c3e48085050a12ec69f405980c23c9202ac05500b600c46ea804d1e8200e474b8037242e3d342528059010a1f1c4218061806237541a782851e6501560188dd51eae018402a84e080c33d5c6ea81191e4901560188dd522d23afc02a804d1e8212dc02d80391d2e00dc04287c71086304c2d7405b8062375401c8e97039e071479991691d7d00c60268f4100723a5c01b8ca1196e3bfc02d8e4500c2399409e8f251cca39147ab804d1e820aac26481310f9a09e44228f330062453c2598f5c827b01347a080370dbe3d941588f25099204f43e78f4d112a134c8bf8f68827b)) (q (ReplayFast.packedGroup 6 0x179c27484d1099614dc4878b8d20a64b642c28935128e237c4aa842901ca0c2435f8293102913463d484e8899711d42f384e9226a243c4c790a9019e14ac46f449d8d721c6c24e447589a2132c4bc85bd0996134423a92d7130d132e23a899d136e17ac92e449d88c21474432857a88eb13a426587a908ea17b4311925b121111d627384cb0f5244d42308475124e24ac4818c750816301448e927911ca247c2d2818d0846321c855857c88eb229c26587a9093a11d4987890888eb139c272818b08521ea4205861124f216642de847512d621a43de8723104a22ec3c28c870d7e257c335894e89cb1ea498788f4893b149c214849d09c9139e3d484cb09be242c4ca86230b7a24b430884290a4e127494588d6899713a426587a90b7a496c2f689350c22149c273842901a5053e3d2814e89bf16dc26f44eb8a320ab226fc4df09d313444c144e78c2213962a088de89c313e401144df8f5217a430644dd8eee2fc498544db81d600d498044d980c2007c26ac4810ad1134605b8c930b6e324c2cc85c909a11136023888085a715dc5f540d3893a24d2060c411089a030422580d305a50d968a6858f0e6a0d9224ec0e50939134e20c841b1231134647e89a5126a060e23a81831c99133e18f92368997179c4ce44c99272188c48944a18bda183a24ec461219a085a24cc09303dd125e27d8060891308d4146447588c2062c2be44738be24a4a236c0e70a5a148222cd3e11065113e3328cb886b70c3459542bb997e05d420793fd05760d6a1f7c21114250f9e3f38122876b107414983fd17a10e6e8108e3304e63f4a1c7c29907b60c941659091008a007a1c6c41f04a20c34170438b87f605348458202812311dc2e18169196605e48df85470a8a017406180910d1a13da1c2c6950a6613da1bfc07110f90dbe15891e301590db62f6836b846208821b1c6b7214d0d5e5048b48869f03cc17e41558f3a1e220a7c5c90aa90496092814f143e0554533414f829a054c55841259542292c0a78b4480ab04949d340118022015219cc0111a610cde008873a866b004469143038022251216fc011180d0246008809085af00445de42d380223072161c01117dd0af6008873e83ff00440ff42b180220e6a157c0110769001e008800685570044279427980222ee2136c01106c5099e0088b7e84c3004452f423b80222972118c011140d08be00889be845b00444dc422b802226ca114c011134d089e00886ca83cb00444c841df8022262a0eec01109fd06e60088976836f004439e41958022259a0bdc011126d05b6008892e82af0044488413d802223fa09cc01111f1032600888f0812f0044470406380222362030c01102d9017600888d2806b0044456402780220322011c0110c69007e008802680330b0c124401182ae008c116822b11321b5c030801f004608b4117823100320bec1ca803500221e9c09e4019812e00d462e4011845a08ac44c80230eae1d8c030801f0022006402e8fdf1f063ebc7f2809b09c61364a90849d1fb20654239806322be459204bc22d0456226401187572a0a0184458842d012d0186116822b11321d2c011403580461e4416b893b054a0dba00fc15700461e4400f813918b9007e116822b02ae22640118035003e05ec1b7401f80c200d400f822d0456055c44c8023045e256c95e875712fe06dc04989750dba1b841658941046a14a477a41b7845a08ac244805d0bb622248498959066a10cc49d8cac80c300d4116822b02ae226401182310bb900d61ec83e1044e260200fc22d0456055c44c80230462007c03088d1006a0f64208840f128233944ad82351f0632c44ac4035803e055c0088231006a0af4116822b02ae2264011801f00c2234401a894119ca1b840fc895b0eae181c11a90931f063dcc4ac8273165e31dc2198ddb28ee0afa0bdc6dd29e1007e0ab801f00461e4415282d719ad007e008801f06de250406d88d1120a0c4c05a8ce682f325742eb940682af008c116822b0eca441a09cc31105ad04de35f8b20812f256462f4023804601861b78409006b1adca784023845a08ac011803500c2025c13682791f01025e116822b1f2e09947e0406180c208b411580351132008c09b809711da1a540ab897500ba020c13682791bb1025e011803500c24af409b822f0456234467280970d6e416209bc22d0456110462f406180462604188830b05ae01844a94035930200d4011822d04560c5c18882d700c2025c0dc813711ba15041589106826f00441178019003e1ddc21d8a6c80c3319c03040359276008e62e817b006a08b400c822b004608ec3988137036e37a445581e50b720f241a8876a826f1cc411d80970b6e0f1464540238046317401a83bf078a04e404b80608047317401a822d003208ac0118de9099e22ac89a8060804731740bd8137006a08b400c802304561d4c3b4869511564f1c03080970bd20ee4304413d827a05e44b4417b9346317409b81dd012e135401a83b9078a0e7c0a4817b037205d449988fb1336167c60c417b8c5a006424d822d0456248c4b481931d8a3b3476a826b02f61a5476c41dd98ba08b41159107036f04dc01a822d003208ac00f869511564f1c030893318ce040c3dc80e912a505ee4ba848712f9055e008801901364af404c4137806a08b41158137191a22640ab80610476) (q (ReplayFast.packedGroup 6 0x93c5a9807d0766122233bc67717011a0e1ff9053157119de5768a11166619d6071830f23f104060808b9c871b0c2409b4101871a0402337c31329150e364a6866c82030e345fa80ff0cde1c9c50886750202179454b46758bca2a3a337c5e515010e365398ba115da2ccc0168a1115da2ccc68587f7103e1fe440884290cda1e4404f839f071919b62f28ab88ccb1adc87a46618a5a196e071842500fa0c34017438d95da102c93d8b690312284459980e304a248741c6436da5e6096c03991c6814722d487740438416112c021843506da028c454464f8872067c1df8d3904ae0e5c323c157071d18ee205926a8c6b0174376462d860e04da315d0f701d21afc93e4623a64e43e230dc5bd25fd182e29b8b8c8287050c3054619883a0ff42a6830720ad18363d08fa08c1701cc0de460988360c1ca6790f68c0f03a4300c0ff1ccd0dc62149061116a0dc4413405b848a494c02d45eb853210cc179937d1a26239c12b81568bd352bc77745dd8f5616122edc161280d17561578481237d16be2a480228487090c94345ad8f4e513a2cec18518e5162e38a93f28adf1db43488af50045149611d876d0d2250dc011452182f61e2a268c5c5078a2f1460087150cb61dbc0bd86c10d622ff2053c0a70bca134227fc7350e56008a275c3bd22610eee1ff819317cd029e1dd80a713610b7e21785f105be1622272d4850186034c11784fe89a70ebc63444c78462087223ec5f100c6089222fc6950ee608b487a418388ee0e12053c90f014e1482069c0c301aa007a053c183014e26dc06988fd180a260c2698091134a16844c740d38b461492053c18318ea259405389350852117c47e80d3041642a41ec83dd13061e4c231802d1066518c4aa40d3926a10a406980cf11bd117e053893508522f1c22f40a7814e26942d185a111fa02444c740a78b32029c4c785ab11fa08241ec9324860710f418140918a660242239d301019e52140ac84e487c3059c7de92ed0562069404381ee857b0af4994816502b214c2053c5f118ea150c0fc847320ca112c2b482070e220f641f0847d0dea0884053806288e717c42a1816102e611846198063003e123423944618be2150c0fc821f20ce2fe403183e923310cce208928e857b4c941ec844a8307060c4d2890f066615bc26882bd126a10a496c845f81a6237a15ec5f1057a1482199c3330ade1344487898311fa10743c985e3133a117c0a4817502c205cc4b283fb18520ebc419883710761e0c83088b5000620c46be81d50bfe1c6c0c284eb126a1184a49852f0b62263a230c8df126a17c4298821e88bf117c23091b1131e14a42ff887310f242bc42b851f297a131c06e88df00f6033c29d812e86670ccc3c8858b250a260a199c33309a1163e214931e8b1715bc26887930667243c0c189a50b1614842da914b185e31d48608e931ebe09344b28ef70eb60ccc797458b82d2148216fc2df044115ee8d290a88adf060c4db85258a4a26944a589828a4b2694269c7310bde11843cc93070de62ddc4aa84d30d7224d4074852520de085a2afc731193915662a581ab02be47122aac6c50de5060e0c1890e899306640d182b08307060c1dd84c9178e14844d844e584160f64298821d17f20674272822e8a6303bc2984553a65611d4298c0eb003d13260c184c9041e14c460284d111be260c20d80d38a5a034a264c531180a134449a88df13060824a42930b07b6030c5f6822f22c613cc29689b7099218e44aa451782d20824a4285168a631344290c5e31339146e18a841b26a2492a28bd30b07b6030c5f6822f003e0f642e284ffa6ae0872279c43903be08720c1c18311f90dbe23a8435043a419c0d485d105620dbc274447581de4c82155c40b24f5060e48784d1030611d41558983133a062c0c284f3126a458c26444f3831624d40c684f3030a146c10e897109b6237c28b84fe8a37063421a89708a2f1e644db841d08c620ec418852d0bfd13fe22f846126f226dc20e84631072215ca5e898f08ee170481b44c98f2626da155c40b0896132496c82aa8993102c021820a855706140c58517031a0aac8e389348557118406e84ff0556235429684c90bfd13fe0c2801700e201bc27f817f10a225aa27fc45f08c213fa28bc7910a3513fe79b85651e8d060e0c1890f09fe1e4428b851b9f4224d228bc4ff08ea134448781830f2211842be8869104a260c3c9899d126a26dc63a85f318f22ddc4b2944b12e113fe268890f08c215f43de88770bfe13fc4c192d90a3513fe26884610afa1ef443b85ff08ea243c0c184ff133a24d428b851b8a5a237a28bc4db23ad13fe23a899d08c215f448788690f8226dc20e846309e731d44b2418388c215f443487eb0ffa060c4878215082a260c8e4814903aa0e7c91c44e9806a081a273c42910d21ff45d944e58ba20dba26dc0ef09b50af6205842f0579137e11887da89a30eec4d844cb8f26111a264c8590a3d1276128837a88eb0eec2f189b0877713a426f84d109ca139c1dd89a9121613cc3d1843109fd0eee23a84e709ca134426584e9226a118424e8993122613242058abf11c6039461b89ab12e6062c1dd8900893b11d4265849d09d113fe3aa92da88eb13942688475226a1664279859d25de264a279c4e509a2137c97789a889cf179c23a449da1ae12743d144e588ea) (ReplayFast.packedGroup 6 0x16cc2f881fb0ad210e483387c90b1a1a7c3eb45698b66150c2f881fb05b61a7c2f084fb19de0f641f287d72926018c24080d7290e15a23ebc5b30e6a1f5a42bc48101ae144a428cb9b0bce2af2427d05329a10d960d085f106c9212e7ff8e83021e3802423c25106ed211606b8d2a9087210c42284a3113d21167a484bd1b95210e79b8f3d09623722420c77705322482415c3ad074e27d2414cc0b219231da15bc41d10e621fc15b87c10995133e1dc84ce902b0eb422347ff938e16a4507423f847e36848cb4079813a01e23fec5e3141d1fae36786e48fcf107461447df89f600d21b1c36307350d7e3ac876706bd0d1600083448cc74c5c33c866320451f768238e2b039a3baa120c24105991f6638c868b0ed51a7e34f86b08faf150c11d84ff0f9f11fc2b345d98bb238e416d47cd8766006a3e4d0c92476427a012c1a700490e261fd8388833706940cd47c7890a164a31fc3a107f618fa3ddc5e3169d1e2e8268b3e8deb0f949d688528d5317c421c9067044206ac0ef469b84a20dd22eec54316c913be36487de8337066c00f448d891a13ba2edc19b02b207c2029c053140905ee00b800b02fd05560bd86c502a9125e09c86e886630ebc0a686a882f31ae4590414382860be200ad10112ba05e400a8496847305eca85423790160fec20c8293066251f2053c2370472029a272c5470bb50b9e1dc920c84e701f41d881d683b7076c94682730bba284213cc439053210443db807709e6077c11793c520cd09ce0ed8279114e09e41398b1303b628445c084e515da0b9c5d0869b157202d42e4943f01ca1fe437a87d10a56179c08d8b8f172e01ec0c1469b88362c4c83d8b53287e418441983ad17ad139613c814f03b50b9e0ed8c3504f3076c9468b9d04e62c4c0ed8a11170209e45d08793083a492c419906105ce13946648aec89cb179455c84390bc613945cb42e797022e843c99323166509e650882731626076c173866d04f22bb420d851b0f22272c3998b69199241849b64279a90a09e2173c66d04e62c4c5998293083228443c58aed01c648543fc9061102220cc1738bd70d7249bc1d38b6884e7076c94687c703b628445c087bb174210741398b33029e2bb429b86b70d361e44376869501ca49545c74273974210740a78aed01c6342c3fc90610fa22044419905315720ffc22185370d6e172497f92b5015e337c139811a8f771eec3e3cb9d20a619b23c5c1db087a17cc8ef91630f324de43c58b53030a2da438d8d028f7730d40ed47b989e6173c0ac91c08f6f1044a5644e58b8a08240b4930b07b62fb427247af878e24923cbc40b0f0f0f1c88d40a78f0e029a30ac6c908760a645e692068c17272c364872f0e520174409817b0c031a4437243638516504a0edca110202076c1b185dd862e2e021b1ca73061a2ccc3cf8ba10a6e17743d5860b15722bb4a1f87f50fde19ac1b18b53162605342018cc683b728440808a730c0218545c0879f0a6e2e8420e879715da1a6c3c880e519921fe43e8878903b62e3a34dc79f174210749a8844924960ffc589885d15711856508810114e618043cf860b17422bb4072943f0ff21f443c48b8f0bba2ae43d586950b8e1a6c2f38b968c032ccc53981011422180420c879715da038c30a87af1742342c3fc90610fa220444198cff26061e2438d83cf171e110c2e38695073e1dca3d7d19102011e5e08086150a6e128230ac7a5020118065998a7314222e043d78aed01c618043c886151742342c3fc87d1026e1e245898665171d18565c08601166628443d78aed01c604042fb877d21ae1ae43cb80ff11862c844478b130c2a1adc740460182021ebc5998a1115da038c3d586008f5f182c080479d813a27523c6c77921c91e2603f8d14814f029c4144787814e1eda3c2c0a70f5d1d1e14d82308e7f0dfc375473d881249ea1b1c66b08121adc14c836328761bb239dc53d10911c1e21c81fb0d6e103414c8c41240e344c47380d70272490462746f5a11a0ab2021c40f008504060808b9c8de311dc2e08384803b48c4207831f07724ae40d7801d04c21bbe0ef940e8d1f03649b5410182022844336868f170229cc3778ba10de21bbc5d0846d17762cca236c30f08da1ae45db46f18be62e04539879121fa2ddc98386b90e662ccc5b48419061e14b407383a908b2243422146ef8dbe2ccc29686ef10ba2c4a377c41d0f260c549258833107220ec2f190af0fa220c45cb85ff0b3216ac5c785330d2a11dc66c84ed09ee1214247807b0a3e048c06e80af281e00d48df46df8f2618e2347c68f17391b4e18d92908d97170434d469da4920c4ca8f469b8a6611dc37586c719b11a3e08085e50df22ae231cc52d0c711a0e1848293084e1afc33bc52d01ce2052080c101173912269a8846283d70ea467b41018202284433b8aed170212243bb841b14e607ac28d8b13053223bc06e821720c220cc231868316a6111c206839f075207fc5b441eb8d9210ec3bb841b0f2207ac4e5871b24de33245b487f720c20ea40c48623103e20cc1bc8b5317ae0c6483e8b1289132bb40808a110cee2e845c0879314e6122458986830532106c3248b690866518c18b923489132e043c9841b14e60ff418a864924962da4419883920c222d440382d1055a35f497885e50bc6061406e871b0d722ae45cb909718ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247e2758aaa923b168ca244919a7da30f248bc0f309d630f493083dd27d923d62e786fe87eb344c09c43958ee60e5c1ca868b22f506d60dc83f511e906b639c843303f2103c1dc82c3063e4f0c17381b522da008c0d6822927d6500c00f835d053e0d12489c41b03d5244641990612699243e20d83fd03d5243603e83ab03ad242e11a83131f2124164828b18921302046ed49058f262c22481c8b520c20b44667818526a51a36363868c920301ec09748ff84b20bf2125c4110532033437e404983f2104414c80cd03721aec37e820d0092092a0b9c17302c200a607680f1003d0006000802891fb10cc0fc841105320334443878d0dfa314247dc157110d00e62199061116a518c66783dd053e095401a8039041923e6571879315e523d61dc81fe91e7179455542e3883e094417148f1860a522a470c5b911c123b62d48c0291d71794541449d87561272474c4272965238639c88e091cb52bc88348e3860a3c9a470c3bd133d1f4e07387d291bf2e542d58a7691bb153450a47358d6a33ea093c12700a11c5e33e917a8d3f1c5c0bb94008d1b1a343754627884e2892022c0450e69132e20e84ca877710841dd438b875e0e2a00cc65500310d4e2aa869e868b0d4c1a245d98ba617620aac62702a919963d3866489a31e6426842bb87d60aea469c42311a522a61fd88a891b300dc0ed45558f32155202ac06500a90b0e21982c291af10f4686436987fa0da246ac41b17cd234e0c68c86919b10e462741ff881a07fa458c419083a106c56947c587521f12455c79911561bca456c3af07f6334a455c5550d821a7a452c3af07f61e0a01cc0390561227e43f888b8f822122425c7990e8521261858c568fff1064183924a8f8b0ffca1346d58a7e2122358c0630441118601e812c843f17c423080c717f105c62f8855902e2031c05d853100c6087a0b8c5f10ab205c42988bf882e3103c0b8820c8d1f4f0c389802288d737c4454914882131e14445403788d600dc452929480530a64014403788d64a3423592bb0daa2294358846b0812252c2d9927902121a5434780368e6b27cc07489da82131ac42d9846b114a0424204868f013a164c4e385ab14151b56452944f08d51ac635888a5250a11aa358c46b257611ac452944d085610bc08487ff13b227e450789c718062802323c64713e50bc61788050864f0c9c011404d8bde1d0c026468f8b6649e4851428385063e42323d0f713b5164e78e8f0904de373a2a4c28904de3f4a281c28904f63eaa087ce7d021e37f2227ce87109604640888da280530954227802907ed113e19382570c8d0bc6a52910684570fac0a38852824b019c0359292807306b401c410988d6229494a822b114a11ac4bd822b0b7216ec2d988a50d1e11ac4a584090e7a027c1e188d30c52187408492a90d61042630e8629013a22b4358867b0fd601f4a10824b024a140c91580d702121f12092c17d024a2cb41868da882130424458426b889e3e1c7d9826b200108ae23588a505e2027a022c0e501ce2b4a01bc45707ca011439a848b0ed6164c342941127321b5401b404584561b9416782cb0d9e011444f42f1914a199423583c7078622942049279013a2354348868b0ea6152422b88ab01fe0f94a1c82f10e09152620481fb0be210bc2a488cd0b2123561e184091296234c39a876b0d6e44aca0848d38d6e1b94367861f053a0b3c16580d7049508ae357822b04761daa468cf5b1e1209c478e439b9f76402c1358f9086c713fc11d876e84ef0e6c1b18e0d04ee3f02466d21f0b19231e0e58da4914b1e9c23547eb80fa4e0201bc69517f6122c37580370d9d1a3e23587a7013e11ac3d3894b252a1adc9738cab0d1e229414e92230c3a1faa458cd9504e2363a456ca690102290c9d98a588dfb0b3c32a82c8836b09540da91828a93152437e931b004522ae005915318c522a62018aae88d711ac8298878913b039c17244b9898a12e4708446b88d61e4c44e88a3a0a621ba44ac41b1129228618b8442913f187c125489d88d61e442aa86f30d82414ca68869f84761a7a44ac30f1129116622c8442912b33b490a489181fe397c447c0e501ce2b2a42cc4ed008213d2358c6b70d621b943458022909f1bac374868b02ad1eb63d691b68f9f1c4c348877488d7414c23594fe8cff0a746b646738cfe19cc27a45618e2e1f3a03ac5430b1a01d48ad446b909e150c2358715278616cc2b08c4102721adc2b386b1240e008c282868b0dcd1586427846b0e2a158482985dd27e61794a7e8a831532288c297865a8d3f16cc39887990ed61a544324561909e11ac2f881fb0b661c542a193f30ad6159c84e82db0ac21a7c42c47d7862e1122235d05329fe1794829846b155d15a618788ea88d715a4829888308d617941fd94d115064fcc62387110e162a6434a813922a911ae2b490530be207ec2dc94d10a864fcc34f87d708d608ea444c5e5154d220e2f29053154d22062a185b3267d21f62948a0a90bf14a44fb4569a0a653fc296884f0b66414c2b4886510f221bc20e885f0bca53f45418aa70b5650fc07283fb14461fe483087bf1066147c26584850742302c55548798bca2aba437c5e5157921962d985430bde1cc463987991842420c2c6485f862e3c7242dc5910b1a0694840485989f6018c3e4c5b30fae524a2b4c84f0a86) (ReplayFast.packedGroup 6 0x2af22f0c5e51521153e080828705cb17945488619157902ae8b1819723ae241c2f9877703f6145c43380ab0bc2153c11fc62103b90406080823f05ca2c7246ec5e51531203e2f18b3085cb179483d8a98847f08fc17289f88cef1cb4a1b42e5861e19dc5db94430f321ae45bb871b167e039c1d3825112fa0b941e6899d101d19de4a185fb8f262d6211fc5fb020219dc1e2907b047e10fc02988d9083228544e783ff11ba35f446087c112d5237638d872317922802412c3c50b8a1c5465392890ede1dd41919422847f17cc1e281dd0e264b8411f46778cee27e433b8101087e2094029889f89a21ff2412c10120f6040441284d129a12096412830713c9209620c94bf089220cc45a88dc8cef17ec1878419104a1e4c57f8b5905262edc35c8676904b10fc8a4830f083204042b48833101a22244a1843d0be62edc8eb91a50d72037498585e322762bf22fdc1010bf61e2e26886dfa0f653422fdc1010dbe41ec437446d8bba53421f3c71520c9040608083e70f2624cc53b43e7938e290c236863914ed04061f3810113f253fc1f887fc820304041f3457fa1ea1732080d44302021e4c5ac8793288617942f18abd07e22e6a080d4430202250c58e41018bee133c080857f1246291c2f185e5165a2cc462d8a988aff227c54743e787ce10fc4f88a010afe24cc029457f8afe24cc50a457f92ce236430c89e487cf0f9c2bf879312662ce22bfc3e7163a2c9449185f7148e2cb42bf8b390abe2a3c080457f92ce178c0ed858b16610f9e20c830f0f161e443c983e70bee2cfc5ac855f16ee040438d85a30afd0f9e52f893307cd15fe1d4818d0afe21a43e08825173d0f9e2d18793061e2dc41d4818d0bca17ec2f18abd173629b465f807f29ee02bc1f34a5f8f26076c2af85e5157a45ac49dc5e317351e2e187893b14be21fc3e0878a94bf24ec52f8a8f8a5a2eaa52fc1db0abe250e31c8b5892770c3c49d889f0b46178c52385e514be41344a1883694db2e545cd8c5b1579297e5558b6318b62d9a49dc30f03b623642af8a5f10fe1f04826893a94bf291c31c8b950bc6162c5cd4a5d830a53da523c5ab187d289629d80d10d6e349c1c0493d883624f250fd0631c9902a60fd8777087a43f45bb91d70152458a50dc53b0265282629d80cf0261281e02e84e093ef109493f49f58a7e4dda4f9c53f2a051f5618d841f0fa9275621787a7122d26fe16b815d055d26e629d948c848f091ca2e89b7a5c6492437249a7934e3e0c34391eb248e4e4a4d2d141134926c677a92e3178108660c993fb043106660cc9452843f136c10f436b886a0daa270c5130a1e11fc2704697896626c225cc3db028d0706007800b03810a8e151841307ed02a60548696896712cc25c84ba896712cc25f84c11c2907367498e89039a36924d9ce27213212b470d49b1a9de3892047cac3046a2b52044c08f0112007a19bc3e5053a0cda115c2cd059e08f41f2829b045e088410e85cf01de056c11549afa0b607b2417c401052620ba32cc3ad17510cbe3fa832f28f90576192815d254510162028658935314ec4d449ab890e3f6a4d4c43508ea08744d481308f8705343e181d48fc3109c98244c7886a131a3e1c7c30fc126a60d482ae934f3f849248f82934b09349718510846f1fbc11b820293474b7c89d436586ca4ca24cfc3eb064631424cec81f252120be35f882e92bb257487b490385322dca41ec41d1079028e051890293370eb478a41f7810e007a0b5c0930b9607da0adc15b02d6007a4cbc7ab24c5265607380e51449189e21486269327285c0c98a1a93230a4c183907091af4434419880d1036235a4c7c3dd1875262e3488138930f1b244e5872f1a8d1ac62f886b0930b1afc18d9124930717b492e4981862e4da24bfc3a7075a291a4a0c94118d917ae20685ea92fb341c419897892f71a4435a86ec92f31064185936892df25bc2494977863632224bac72318a90dc6a1982dd06e116fe20c83a1063616fc4ad43b5860e0e8418d83b492e743dc1d0895c92e332d4961451d860e0812242c4850a3912ee81790450976389a4b7cbd90cf6432417e496b861611224b4ca7314ee4e5452c4921a812248224ec3a9061650ac24e45258f3214924b3c5a310c7307c0c68862921b4dec4864965853e007a4b1c3af07f6110a4afc3a912b52576831895b87fa10646694717a28e1ed438b88f692b310249cb49558bca29fa4a9c48716b5253e0c6818b15b1251e18d869a8a4b0c7c21b873324de32641dc89cb0d821b1429285cd072925163c8867c86df0634391936e832b11d41b780eb032a13a401a83db018e0ac411892a284ab095489b4747860a0634762435d881a07ec21a83b9063e4ae4632835d26364c641a280970e8d250e001892092831fec45f949692771ffc582493996261ffc59943d18be61e3c36480f3069e0e441e84937881a320249ac41908c51856477861492671e645dd8ce8925f223c07f92a4925b1d547af492b84f63e9a33ec9850e6649bc5ed867d139645ea493c7a1249d1a6e20f869a91df1ddc21d92410532103447792a701da0ce4013917d159906de14e81b6924b1e6463c48b19162118a459c40d05322b2468f47478e8e22ca491c87f0f821f3215ac3fb062208d415a83d50675194632883f28d370eac34d4921831a2432431c72310c5)) (q (ReplayFast.packedGroup 6 0x503c23e46e98c4218743a2468f932a26ea33fc52d138d185ea6a83608b13173c0bb84810ad90e4e95d83928aa32b7c4b38af2872704941b681010bee0e4c2a885890f2628ac53b830314b231b483088330afe31d451183ff12f116261c981250b1215fc30b8a77272a29641f888668c2f040409283930b1217dc18187990ae206ec6808a588b130e4c0808a2a8aff178c537455194c60e4e092857106da04042c4879113f61e4c2bf855118ea1c5433f82a50d6e0e4c0c5861703761c5c43746179d7a185c75c43938bee15c447c8303061606ec1c98ade8cff04041b681250b1227ec2bf8c75083219fc5d9906110661a3c48283b312b51a3e092836d08322ecc83088330bee0c0c2f286e88cff15fc2fb85a30ae223e4562830303762b7c0c683a91d6a256c2e0883715ce000ca7c457f8f2610643c885a30ae217dc33f818b17664184419868f0dea214435b8303037615fc75a46f590a20c0c37485e716ce257c58846e99522257c555468f8cfe1e4c2d191b3029230641d485f70bc62e6c1818b668cff168c2fb88f915d60c0c56f818d075219fc2f38a828cff46cc8298149158a07546b4895a8c6b1ae44a0458b8eda1dbc34a85cc8b1327ec20c838d176641844198848871b0f9c63a88ea856306ec4a78ec083db0c14a5b4167a0c227da063c38d152102ee7de816725da02ec06382b10336021c0f64521811a07da092d2bb02490d6637486eb066f1a2c02e42e580ba413a092c36d0bee16240928b8105ca1e4c5d090f720c220cc336907b20a629cc1818b1312be2da2172c1db170214ec01690f7174241843cc883312721adc068858b0e6a19fc95a8520853b178c5cb41258b120db4092829d0c6a1e4c3c8886f06b20cdc2d982e48c6b0a7443c4337881a236494080d10e6a0cda2d6c293060a4b7214ed16b053a277c3c9879112760b9637986b9164e079e2f18b10824b18d423686350b5a0db4080868f0e2a16cc0f3909d028a0494172468fa9a218d68b5858906da18d434746c5805a29da14ed16b053a2362347c5e3005a2e6a31ad16b0f320d6437985b90d72178c6078529171516b64ef887885c70b8c624895a8b170f941ec928111b11626080858915d90b0629d80d10582250a2c4c1010b1245ac4754125881a236435b928101a2214c29d92b5024a04d22c4c10107cd0d669e187990e62155437986c10d1e008c348876a853b033c20789310a761adc940873512860b3414e8cbd0b721a541ac84ff0ee10f9e2f18aea83cf17bc3988c730b16150c2d983e700ea163486190d903cd0b0604982c089930c7c207816725da13244d745258d2a27ca1f0c5bb07c10db61b68b1c8823224c595436d91ba31d440743038f321d0c29241e1911e27a2080c1e10202254458e410183c2040459541e183c2162454f82478f4217cc5bb809f0a761ec436287a121e61d4c31a423f8a760c0a0f0c58903c22a7c11f8791289e091c04f84eb15fe0db4182853b220e3c6c3b485fd1e3908fe54f85ad153e07843d384eb047e238c580423f8a9a1afc45e881115fe0b8c59f4161832a136c0b0821d270604b209fc1fb0f6e104403b907325c21bd410683f7047e04fa2c4c58903c2040450e85890f5e2a7e0f081011685287694685e5153d2866899817b225d255e2dc8858913348aca9444df89be4e6c8e3487b890e40e2309c89923d64e4a2c4c10103c22d0c2d6810103c22d0c43d83bd06da16242f2861312ae09146474957801e002c9158957238d184e3d3869524921da47d094dd143216ac5504589a352506c8e385890c2521ee0f0810122622d0a037c06f2641218e3a894350b99217e296885e88bf16e422f41e190c628741e28bc303ba1e6443d86910f9e458c0f09392943b218c2a78a1c8d272ec49fc44798d2611e254bc5331aa929b606e847c943b24cc431c863020217944a8907b155d218e08085e510c625441438aae90c7179408088630f22213408089fb8bca2ac455749dfa2d6537a431c95110c6287453289c120a64c8c519486392a229b45518863006e133c31c89df13f61afc2a688bd10220b8a431c1db0b4618e40f2886313f610d41dc8a969563178c63a8b7c954718e44e647d38a5a1f4a54bd4cb26410b7e8e482df041529c660f8a5094db25445c3499d80fe14bc091435d8e2a0d72115c5a30b3629c2080c10104562c72181c0cf26020c0c4b5c03d02690406115810112d6267421f847314bf1e64517ca250153104c054498da2c6475c075822f011a065c21e85f3275a0abc4c6499d845617ec1158101144a26722eac0ef01d62fb403085d50a6126765ac861915fd25ae4b5854f020125ae11585fb0bca08ac0808b590c32153446087c1133a10fc2f1896b154e414c0ca914918fa2bea4ceca1920a628ba4b5caa320a62bf24a1c0d10d6e53a41c0415b887a17cc0ad422b820208ac2f28287153105168e98163028a15aa451c47f0a15224e3c98b3891170c1c89d422b8202153c11542438a5242620add1d722c64eb4075815b045e07741e2824290cf179451146cf8352474a2a7c53b03ba1e6434886b30dd908ae080854f04561e4420686b70a764a0444986ed053a1a2c367422b8a9e040443380d1081a1adc11548678a9e219c451429b8536432a433c54f020217949288a230a9a222c460454f8a9e1e4c08085e5050e) (ReplayFast.packedGroup 6 0x1d9c3b4828302ea533400c86e505da06c2141c0db1e4e3d8c194893e84ef12040bb90b304ed001e1968393003619ac5dd8715087207ec00380f318ea06ac29d82ef055e0aec11285cf050615842b394d308ee368417f93870d7204e419194351a260fe416282eb0dae4d7415088ff08fa0eac2d18b6085d70bac29488ff14b61e0c53542eb9c12168c2d585e515650b1613a86d726ba0a843ee88fe85070cb41c985f70036001c07984390e2a0bbc15782bb23a61ec43b882250b9e14ec0d585c1058a1acc975805d133e3684a328863270e0a0a162c5d122ba3a1465d42bb865a0e4c00d800708721c5407982ef055e06ac9f683dd0c960c843d8938300e64e4a003c7150872001c18f82c30d9e0aec0ef90670b9e13cc21c8231053e13ec99882f90d860e4457a856f00ba04f436d88a2857712040bb82c50ada09862a2805c800f1c5421c800702ea48c415d826106c24fb45fe82f0800f1c5421c834d000e474c110858909e5001e21c8d3319c60bac06d83eb07ba36849fc934917fa001c3848510869b16cc37a86a886932ff42b28360868f11dc29a84ec86830d041a6801917fa18dc2b6432986820d3400c8be085f712040bb8d3305e350542b642af81e60c7c36781af055e007a177c48102ee1a7c4b282c50ada151462841ab8b661bd40d542eb8a06077c2a381630c2d0b162408177279e4a5a142c74f17a909f62e6876a84ef10e4699821c84d746849c9422b8652125a00dc01b050e5342111c4ab2081078e389870d0eb61d7c09c86ea828703cc50d410f87d60f746d0892b26922ff438e401b821e0ee400d832d07261c1c0a1809d092e4f0c11182f08287006c2fb8dd703c608ac2f8814303b508ae19683930036043c21c9067044209f48b4805883c73c9c34a82891ec5050e2e682771ebd043e00d832d07261c1c0a1840f048602742fb810f065a0e4c383801b0286103c12185cd2462098400e81db177610e40f191850456113c35382c48487125c87a870d06464d22115c5f70a66173417387cf0d161b646828d4707e61c346c04143821e006c19683930e0e10e479a8f27050a375c04e934305e214cc24b8be31a721c3402b8360821f006c22f809d1e6a3c9c1428dd68037050c207832d07261c1c00d86910d161d9436b87571a0a360200dc32d0726050c00e8559246208ac1cf87670eb61d3c175801b1b220cb41c9801d0ab2076c3838bbb02be0b6c4b7826b021e090c162426ba462103c38387b705de1acc373415f89ea13dc8c28bfd29b9006e19683930ab2076c2998277065a0e4c2ac853312de149c00e81db2462103c383866b177617fc439887710fe22d400187c100360b148128bfd0a0a120c135815f0c3a34a2162c9fd1386259c506415f841a21440a48848803748c4196801b02be238c282807d03b240947168e2f058a384a175c439013a529c04a93e70a6608943b8806905fa173c23c8d8b0271043ea5c810f1b3d057e207820d1b26057c0ef422b865a0e4c0a1801d0ab2076c918870704c2088c9c9918504560d1a173c5f705d508ae2fb85330b9a09dc17d4223881e0f020a1c32d07261c1c0a1831f0772088c348874b0dae1b74370875705ce192c0d4921b119a04f49e792b115e9088e19683930286133c18f83b9035e0b0c24d870703b6088c11583478bee45145fe84f105d7173413b8e088447076c299822304ef168c429422b813a025442c8759118d088e2fb827682870cb41c987070872050c34587650dae1d5c3258d4682870cb41c9870704460bc40ed8bbb065a0e4c21c805105d6050c3b3874f277e001430e82490b2a08ac2cd85a30e4629520a1c051028645149048d2885d701448c2843903f6002c6999175043a088430e868105d6174c0028491068e1d9c1a4859485e310e404e941b2686529c299822109e617443b642778a66173413b4223865a0e4c2f882230872088435493c30e8a0bc48c29175218e176430e8843013a14cc4ab4843865a0e4c21c85f10442088c17890c7000a419c17586a90e0e19ac0fd868d068e1d9c1a485950b4e448c18b8f1e868f0cb48a28bfd1ae6210c1a38939132a25446d24995850a0a2479847458d221a2c36b83f31a8d1a362dc933685df10e40fd80f501ee0bbc566401d863e10e40fd840f003a45b4114427d81ee3c9c21c81fb1ec60bc413e82eb06923c022a4c75d06c1140e21c93ed0439050e21c9067043a17c49f683dd028511f6346900885070a0c28193c08507402c1418e0083634ee42a49499201506ae079843927ca06c40d5847d055f0abc3a246938dd236041f5832316d60bfa130c40f01ea03dc13086928c970fac1ee864a92cb0fac1ee8c648c97192c6c0495f918e02524a8cdd11ba60b146e449399e463c5c8d38e8c918f52949bf4383870624e40e388c692733adc1458db0925731949b248ff94a60e9c52d48e394e22992429c59b0b42299a428cd930bc62712424c877000607540ec818d010627f23dbc0f501ee0924136471da2ba08921fac43903f60a64620840d07ea1c72346c92b1c61125e299868d00ba2a5c24b47b192ca33723b8c6c711fd0bee37086db1c120bf4034809484ef14cc370809d1c11078e13b91fd03c5089e1f58323044e0bea0a1cd3326ca0fac0a1476d808214323a2c29f21951bd62a193e28ab310e42ac923103be))) (q (q (ReplayFast.packedGroup 6 0x145c2f28a91251a060c2968183035e222443782af0bca013c557841d0516004c55588331076067c21a83bf116a20c469c8d7d0bfe1c6c2d085730aee0e6455a8533002a538c773419d940a0a2c5004183809e53fa00ac5c30029026641d85a129850186110821d0b9e03dc07a806109b207bca03800f0131013e4c6804e82bb4ca407780eb00c206842da84990575008601083bf03e9013e0d782af009e0672046c5c50126060a027d073265611d40cf85d101d626fc0ae89a5003e0184046804e833b11cc15785c5033a040415f928d0a760b9c1678b8717020b145af42cf859e2e845b483b516250b9e992932907c61752167c86f0516186458242c5905e2c2215fc5c5033a11cc46e42bb8a860d920cec605187a02b42e7819d032e1362157c2c529a20abc2f1917705762cc458884010c1a0afa162c5e3035e2d3a15fcb1116fa2d9c1d083070f32235a15dcbbb055d02ae239807701550abe49d82af057618e440742bb80ee5342157c2af0ff905960cf83bf05760594a4d820680ef521403b81970dde08ba03bc43909e608840ac80770b9e12e215dd073033e1ee2157c47329a10a865dd8100853f1f1c28f41f5886a07d2145cc1f20aa0e22142c08d0a610a0e18383a1107909f629689ce83eb067c0fa939f011a0c942a9427791d22d7a136c235150d09861f986a284b3011c95a416b878a05aa12ad28d01ad09263cc930684870edc264423d906619a2114d0c90d31009639c8024844f273420d86688437064c46a41eb8a5a27620f2c5630691078e61e819d032e00840798439011a1ec20d7c0d720f6035c46594d081af077c0d7832d01ae0e4a0efc1df000e06bc196839328de425400e41df835e0cb41c981b5000e06bc1968393212a00dc0ef4007835e0cb41c980d7036a001a06bc40d05324a02003c1af000e00dc0dd81e3000e06bc46c80d70f220cb41c990950d6e43d447c8019013a062c0418db083c7035c3c881af065a4a541c940d7835e0cb41c981e311de23642d180370eee103400380d7063e0bcc6528c9111ee1ed412a835e81af0cb41c981af03c623bc8298007035e00dc0dd88d90b460cb41c981e30eee10ec920840d0532079406b89490d9a23ac0c58c4d1d823ad468988550eb21d9c0ab8a3483cb10ec206829907be0b3c37e82c91082344c0ab8ce1133e089c11e834527ce0964687838283c706bc206832d07260a64003866b250221740da88d9006e168c0dd81e3031621e47608eb50ece0ecc75841e3835e0cb41c98299081a4a0446c81b5000e15420efc00712d228aa09ec139063e0ee4161813d036301741f9921a835f06bc0d88c7510cd06c60d7857e821f043c78e405980b22df20d7c1af0f220cb41c981df18ea06c40f187931275078e19683930cd62ac20efc32d072619ac0d7879102c606c621d86c913963594397805d1026180411c41af8362077c2f280db065a0e4c2fb81e303ca31d42f18b9b060606ba0f2c41b1be207ac55592d51579078e0ef81b101b60cb41c981e318ea178c0d78b11035a0ff45cb83b31189078e20d85e51be219245558433063e0ee468e83b32095077e06d8ab101b621e20d8c007036231d41f341b1800e23aa0d7c5e329be2c444878b668357168c49090f8815b0a7c07684fb017e02b20bbc53521f505d655c8c6d1555043e78488d10b26099491f8ef6812f0bd41769387026501ce7ed8df905163fda003c32d07261c1c003401996ea1e4c5ca4007800e00641968393177619ac2f28c75028900661968393000e1e4400c845d050e14ec07984390bee025c1dc89190bee1e4407982870a76117404b83b902ea2eec61e8d3321fe01cca66409782ea2eec21c810f05fe1b0c0bb858b02da025c34886ec82ef337400593ab00e60d820bac7130e1a04e41ac4019865a0e4c00c80f703ca001c06d893302c717940a2cabd0f262aba06dc32d0cd60e4a02cc793173500766968a768033001c3c8832d072610e432f85f7003a0ee400c840f0ab248c4a078bbb120a014c189805900e609b43b883c11b8a3bbc9df82691e0501ce8fe82490caa1ba454b827c80b3103c389870d06a2078c3af81390a0e083200cc0070f220cb41c984390cbe475c10e906700a617c400c401d800e1e441968393087217dc02c840f003a15640ed8bbb00e61a4c12185cd0edd01ce3c887130e1a125c09c82ff07e61a2c04e82e680b3001c3c8832d072610e432f91d7043a419c02985f103b6006418f81af0352006c4af892b1b1a1c141ee93cf129214cc36c82e680370b0c389870d04520fcc02e8139243500666998ce301b634846c685332205001e19683930e0e0cb41c9801b0e2a10e40fd80070772006407981ab0a760bec1a0807323a608943d885cf0ba61dc40a2856b00b215841a1834b07e650d43a78753050a1bac28482ed025e0afc67a839a828b1d9c3aa87690dda1c3c02e407383f610e438a83b901e606ac17d853b06824fb4a6687db143501662b3951d04c2142a00cc0070772006c19683930e2a10e40fd801900b2077c9f391d30a8e058c0a286f1043615b43b3876905b611fc27e837d0dd901662408177216615b469993a880330cb41c98439043a0cb41c9801b0e2a001c1dc8277087247b400c81450f6201cc02c4019865a0e4c00d8715000e0ee413b91ed08724fb414f83eb03f6) (ReplayFast.packedGroup 6 0x2406b853b14720bd411a85f913610bd615a8311046a0bae32c8f7d1f0d0ba60048a2b0d8a290a151c00910cd09ae671832b0545034629d80d1047e09ac0c1c0f314110346004857101a223240798c3d1352060a068c0d10012035c52f40d1801229dc06881a98012298a068c0d103521864110c009148506a60048a3881a3002406b853b0ae2034435b884502624ad44f68531044206a40c1c18503050b9e4c28a30832320b40c842c1819e14ec5048065026909ae00490532602033c53b8a3914c6290c1358991032a03746188461098d0a160048a2a84d709ac53b418394b229dc531818314e50a0e07791c700ce04ca135ca3914b2298c1fe8282848310cc5b340938576024c06886b70d2a149409786e700e247642b881251449068606886b7144a143c2eb8b648303024c34a826b0a49009e2dd83652652009c2a58284804f16ec1b29325265217c40ae81a10bae152c1ec83e501de06040139486834306840f741dd8e6216ec42d86f2832f0edc0ff419187f60c2c960416f8126064429f86d50a1204d2075c1dd23ae458c07780eb0d6a065c1178027048100260148009012614fc0688134801300a435b8381056a0b04068853b240a143c004816f0b8a541a16fc6b707020ad4068920685a7168417542d18d2a1a3210cc42104310b3e20d844281230fec04842bf883e16b215dc53b12850ade2cc84b2856b28944dc42439796090a154c40b05bd055630e8154853f0db458d40078386001a14dc32d072504961968124818b031414d4297820a224214ac5b306c509261ee9462831f14b40c7422786263bba109c235169d00a69468028833b2adc2cd8ab8823b04745a941918d2a27d20afc0930a7e057a095c401046a04aa08ec59b169d02661d682b48123105ca86404f812614fc34a89f3232604b2017c23515ad00a60178099044e00a426e94de8053089c02780990052076c14a8a04809f00bc04c8029009e21cc830809115c6281490a85ef04922caa048c02903b621cc8308091013200bc5029215023a4b54595411d98da2d7a048c09905a500be04c8b09009e02640148227035e28140ce8ae3052e0a7c0488b870a5a10a42ff8b4316ea10040728191287e20a40c287f90ff62d7c10987d1063612bc1eb811d055200ba14fc09929bd0a5e01481db044e02640278029140a067414ac52d0bfe537c2d0809116e90676502887320c22e1ca1f8ae2832310a4072852d19924c7c93b87f90b321c6c3df829e831f14cc77a40a78a5e543c0ed4099813206bc0df82bb08362bfc05388331029029e83080a70132013c9a68ac4814f026401489e48133026428d8099035e00a405389f9031e076c398879909de30844f886b9164d063e1fe87fd066a086c50040a7813200a411381af033a076c15b87fd02d246c48a588290e02106c1fe88db13f228041c4831b074220cc41a882711aa1e0c45a8817052a0a5c0c781910d7a35f419e871f014d0ade0148a14833b02640148227035e28543fe8091056e0c1c43e89f9033a27c450583bf05d2168431842b78836492c419883b20c222d441882d110fa17fa04cc02905ea14b40d7804f044e00a456b80990f320adc37986c106a60f9a15bc1db07ce024419a8ae715be168431f4099835e013c113802905ea2b5c18a809903b60f9c0b4809120ca20a415b4099862a0ff402783e715e6024420e8ae701321122095c3a3067900a60958b09044e04ac0278abf07ba4c040ac9485019e06bc29d81f7137200a45718b43165600b411a82cf170d08f6a3e831b16bd021e55f83dd26020564a4280cf0052021a095c227178e0afc0f3841b157e0f749808159290a033c29d81f701ba08f2043d0cb003e021c09542bf809e2b140278227157e0f749808159290a033c0d7853b03ee26e406e8029057e2b5c11a82cf8f323c020fbd0cb03ee04b215fcaf313222b42113c5e5044e2aba0afc6950b9638241df815e8577013c56242b7846a2b7c3808d08844f179415b80dd035e0aec173841b042e4184419822713922a241fd87d6844f26d411342bb856e037415f841b042e418441983031be2112417f82cf05760c1c54842cf835e0b3c544430381ba106c10b9061106606bc1818a8915260fec1d684ca8607106c11ec21720c208f217fc7990a761b244e5872906b10bee27781da85eb013c4ec42b790f217942f082e70a360adc4e742f1863651fa15bc5e5155e534415b808d0a76179455a85c510ca1e6417885a10cd90bc6823852929f90ade2f282f1056e2af40168a9885e30adc2f2804f14f229ec30c8a84856f179432182b685df14a496242b7a9a206bc173853b0b8a11ac15b82ef157220a455e8aa715560e241d08833045308a466d42ef8b422ad215bc2ef0cda2af44148aab056e30b4a7e42ef8ae225bca7e82eb8a5221ea173c04f11d50b4e0278ae285a30b4c168421b8742086a167c7ff06d90b1638d824f06ed0afe0278a8285770e243cc8a9925a62aaa157c437073907f611a89b0830306040fe919e809f0054157804f0b8a0f1c15f404f802a10f42f9804f055e0aec48a804f002a06bc20982bb055e0b3ca3a82c519390b3e8eb8014858b10f43bb81fb066a44b45db42bf83ba1e6469b42bb977600561578015009e076c0fac1a103f6150c2f887c90d5a13e4438418386360e84a204015855e)) (q (ReplayFast.packedGroup 6 0x28ac52c8a4f074625dc53b4175809e021c0ba83bd042a1794081825d134e0ec4553425d95320c145484215810e4a340f6817508560ef4027825d24f60f6c2b882b5042a17f42d082750d2a29a210aca2b149e1e4453b8627148628e411a8305134e3e1c132818503e644f410a832f1d3509961cb816d133105d612e81ed010e4a34027857103760ad413288eb0316168c0ba88f30316168c87c842107561fdc60b8003103e075c041827106da09449b98aa9169a179c2e08b5084e30eac0c5894712ee053454d426594b228ac52783a312ee0864522425d83da021c946879109d60a0c080809f04b60ad412e85a3021d09761cf82af021e08d4a8c41ed8bca07b2087c10f0ed2441a0f6c2ff144a07b210cc31b01d2094410c41ed810e13ac02781ed0bfa14ec16941ed82aa4a342b8825d048e0ad40dd8a23057e062c0f6827107623b3c76982651d8d07b654e8a8903da0db2138c18b02ea1da4138826d058208d43fb8a8b103e251a138cec51d8609c476542bf94f229f453f8a7b057e1d1a169c2b502063bd2160c26d296a0afe11a8a78855f28b41738a3a84f712549228071043909de2fd8b4284bf28945a18217920a0ad40d182350a5200642fe85cb1ded068e29d82b5271d021e043804f02c5021e043804f0346035c43c841b05fe289410b8e4d20c220cc2f28a99154e22b45484217855e4f7c0ac41a3810e013c3c882ff053617945178a828343040456b415f87ba351a07dd2b71041021e29d804f0f220bfc0d08087077e10dc19a926f124a1ccc69286c10b9e17442b7815f03460b5c287805d04be03ea0afd2191a721c6402e865722b9021e043841b012637c417f821720c220cc13b808d02be15c42cd8d9912f22d9a13bc41b042e1fdc3de82770bca53f45558193184909de2b885a12982134415f408785fe021c47541a1809e21e2049c2ff0a760684049421798da085c0748b2482072a4411a8aa6810f0404075832d0151013e02780870ae2040c14d92d90a76289400e890504ee17ec0df8893075e0c1c49e88f902c202e213bc103009e021c96c829b1686289448282b511e22caa0fbcb8704ee2caa0baced71d92099413d8ed119aa36f2081c04f251a2f1c05cc5e300b1013e11f8087009e040c05c415994862c9c51c40b9809e08fc29d80cf010e15c43c885f703ee02e43c88087009e0a6c512823f0a76033c0ba8158855f29645218a4f0a3a28e20acc29b0ae217dc2e68159055e0b4c15fcb6316162d2c28e8b2c855f0b4c57340b9810e013c11f80b902070abc29d80cf186204c41608102855f1a5429d80cf0de211dc2e090fb068e01ac3ef91be8173013c11f853b019e021c2b887910bee02e40fbd26f124a1ccc69282a30ba24ad42e6850d0da20174959876b0dee002c0f9825f055d02e629d80cf0f2202e40bacabf07b60f641ee83211ada08ec3f28a0682b3124c93986290c3a1f6205cc5710bee013c2e68bf5017208fc0dd8087053614ec3c88abf26020f640bd8321093605d41698adb1d69013e11f853b019e2fd404385710f222f1ca429251157e4c041ed83d907ba05640fb80dd05ea0c84027919329be0ca420d82170ff220441778b6316160afc596432985de2b9a190c72f27a50bd61df926f0e664d6a178c52903f90bae2e7856e847b08d431941758ae217dc2e680b91456294452d81931829021e17f81750f221614043801c82eb05d411e82e98f221614162c007168508f60ba85a303061e442c288f9170e062c2fa87f700060ec448e81d702a601ec0418b7d0de22dd20bac0070bf6060c3c88585075e0fec00388f9127a2894188890481a308f4068812d02ea001c56b85e5154e2fd45a18e4d20c220cc17f8a2506da1ffc57f423d81a204b4003823d25b22d0c068812d02ea001c2d18ad716b2062c726934b0fee41843de88730afa14545d5423d81a204b4003888882eb04b408082df035e060c4444161957e0f6498080cf02c104b619680d10a7604b40ba80cf17ea08fc17f8a25058a2cac5718b09084a43dca6f87f5054608f2162c46915a22b141f385bf05462b7a0bac571025a0cb406882c50bca2a0c2348aaf0f420bfc33e8a2515322aac0ba8a91084a0bc2162c12d048e04b42f2832d155e0b1454c9443144a2aac2df8a90858b17cc36483d10f1e0d3c1628aaa825b034417a92d9025a060c17482f5025a060c42e92d9065a03442d1853b05d62b8c584818b0bea0ad49a587f7046a1ef477a85150af90bae06882f5025a060c42e832d0b4611a456282b5005e0c44175412d85ea4b64068812d05d204b417a92d906422cac0168ae28643034409683af07f611a43c186bf15a104b617a92d9019e03442d1853b26022afc0a483f906422e1c59c83af0832308c2f1807b1736136c096432185ea4b6406885a30a76259c1818b5f032a537a181cabf07f24c040a49053019e0ebc20e8c2300f604b426d880f0c32079a17ac0d10bca0bd45578abd12ce247a17ac0d10bca15c41d783fb08d22af454187e70f0620ec35c94d110622eac29486bf29fa2a6434a85c1069e46841a342e9970e11a457940d181a2002496c886681a3002406b8a4f0012034453142a38f3249bc49287331a4a1b0495a823b21620172068c2a305fe034400480d7144a28ac521860914710a8e0048a6301a20a8c174885d019e) (q (ReplayFast.packedGroup 6 0x43639983bd08622f6c93c917b20b901e60268155086201e4364815f231d01e6013804d1296076c03c81c1037606ac01380ff03da043409441ed81c639440c585e5132506ae02680270382252c0d581da838301341e38239009a256401380ff1296076c03c81ed01ca07042f28a9483830cb40c985e504da0e8c7358e53038209120f6c5e503d908e603c88ea835708f45684079809a102c218879102aa08e4a38807913961b2498391db0e521d4c37285cf130e1d543284079809a18f44a5840b047251c40dd802703b601e412e8ad1025206ac592412981fe1a3c0948a3c84bb08f490a87f7000609742d1818b04e5097606d852d14620c245e9807b01021bc4529423d94562b7c2d180c586360634486869a80f3009c02680ff0472252c218863d02aa1e4439e81bb271a031433292e7006a124c03c4239809a252c01381db081618f43c8927907ce178c2bf821983562d9a087c3fb0431013602680271266043a043c1db1656298c5af80e7083e14b40c68086821f009c0878a05021e009c026879104724c344e592d503b606ec38d823d049b298c3118b5e847b0cb45158ad9129e0e941e48eb08473043c11c926f0d7214b45958c0f15c508e601380ff021e223c026852d052e2b8c5318b5f04e206242998e5110ca06ea087c027009a1e4411c89c713b208f44f8930d13964b540ed871b021d08f61d7895d13ca414ca7f4239804e08f496a80ff04720c5c72c423d804e01343c8823d212a4c344e581db0e36093462a8a5909a62c12126ca2b15be2b140c683151a0508f6013804d01fe08e411e824d006e219472c89d129760c54144424d804e013411c81db037639444678a4303162b4211ec52d047214cc72f423981ce03945684219875e22520fbc3fb075a22820bec73127ad043e013810f18aa2762026c0270f2205f401b84ef0e6216ec02681dd0f220cb40fb41dd8de61b042aa85ef0d2a1a442d781dc83ef1dac929910682fb1e440be833525aa49bc9bc86b929be009c3fe83fb075a0c5c0fb8ad1083614b4072845883ef22541f3417d843221e40be821911e61e445bb871b267222a401381f713e247544be41f7875a0c5c0928833103607dc46e4219804e076c1968791015605f410c909513961b249838c390e361ca42e8805d134a013c34886e30a6649cc01382390df6043c581895316b6039411a80811cda423c6ef423995c208f45604219815605f401381db16be2cac06d8ae282fb009c0ed87910c16009c0be89d315a22b7c1d689d9024a1064128831b106642bc40d81f706ea15e429680e70a3d085e0fb8251061a2084408889c83ef0e8c369417d865a009c0be89f1140220ac10c417d82fa0c5c10241a3a4de1b0469283bf0e6610dc96a8bbf072a1a4419341a187f60eb45d6417d87f62c940b7c3ad112904961fd940c821f009c5004097a2824934103404f9872098411c4027804e4a3406b804f25b22222027c5e5004e4a3406b804f056a289429d92d91446040c1d88ef50bfa025c1de8f930b6605f474e8153156d025e013928d0a76035c15a92d90f2228940818ef50bfa027c7778ef7021e09743b4842d012e1baa027c04f004e4b64336409383364bec00f40278126013c0d08125004e035c512890504ee068c15a8311046a17f42948f870b720062092c04f012606840138793024a2d641f0846c824b024c1968a25042d009e43c80270126013c5c0812505d209dc1f0801c824b024c0278b81065a289448282b5034608d42fe8529003216e477b40599f0e09347f64027812605bc3c98b3903ee05bc20c8093009e04941328027144a17ec00e8905075e0c1c4b18833106e4184001805921ee23e202cc5f1043e4c0455f805902920f642d4862482df2cac049804f024a09945128905060a05bc99688f9026e2e1a0b7c16f03ef024c0b1416f8126013c0928027144a007413b8b5f120a05bc47c90f903ee1fd20b7c265004e033c29d821f040e30c455f83d912d61ac2013c09304be1e4c59c8791009e0494132816f0506009c12f8be5012609dc454879316e20a0447c4283a4a205be12f809304ca2f940b742819eee25e20b7c793009e049413b889316e216fc4824027a64a0fa40b7802684bf024c027812504bd0996027809303432e043c98ba081270bfc02781250f22024c1b681a116a61bcc51286b916862c9c57f40938126013c092879104ca0a0442586f3144a1ae4360835304ea0a0c0ac8289164e2c944768b3085132c444768b048507013c0928a2514562b145688adf075e0b8a13acae304e32d7c5be88ed14c50996049804f024a29cc5c083af16662894589895b1066418487b85e515da08fc55c4093809e0494132836d0f2206845a984250de61ae45a180e921ee1fe4408809311162bfa132c2710f22099437986c106a65342132c275131a013c5768b330126099213ac271009e1e445c086f30d820d4c55785e716f909c60278791178e2afc1ec830105390996589830704ca2da40bc926e84cb25cc5894215885a245a0f6ca8301f72aac06dc3a30431021e07d8c58809f021c94680db144a14ec2f2804e82eb1a54365404f810e1e4492781ed009e021c0ba89d51506062c2d1928d0ae206ec55590f90fee000c15a81031d8a3b241d58ec703ae1da41448eca83db021c3c8924f010e4a340f6817513aa) (ReplayFast.packedGroup 6 0x1e645db892516ee1ae438d8086818b10f42f9832d0eee00640148279027d009e00f8027018a1e6496a89cb0e360322013c01f0032009c01440c9849a2b8a063c0ff1cce07840748ae2818b007c05cca05003224ba044c01920a600a203cc02914c501ce05780d5018629b408f404d82ee13ec02640538032178c575891316cd013e2948b2d21ee2b9a026d1b10b6211dc2728089091a00d2022c33302e623f2013d4df218221e200fcbf5004e091c013801f1265009e4a58019004e03443364027803e252c0aa87a10032076c022810d01fe06ec7338ec10d1e062c0c68954803f006439380288033014c00c801f04ee009c0ef804d11f2040403b8162803f007c0268019004e2b5c0ef84d107cd01360268027009e076c029801904ee009c0ef85dd0171013e2b8802700a60064026827703be1e442f28145081e209436f404d804e01343c581de809b013400c80270f22013c0ed88d909de1bcc1b686b900e62bfa027c04d0a5a00643dd804d0032013c84a836d242a1fe43df80e30d6e01e463f80af2202499c5a5407980a600645a1404f8ae200643c880c506da272c364930725aa30e438d87290ba201740278691134a197408e8079167d031602692150ff6038c029801916862bfc03983690d7249bc59f404d804e013444f81de80e70c24094405384aa006403980530df22222039c0190f2201cc1b685e50b0a2a9a039c0191006293c026865b0a5a0132029c01915ad013600c802713f101160aa84310d924b540af9260803f00643c8933902010076069820a8033013400e80190171007600f842d00320cb40138791251a00740fc840b1f4249e4029807303b62364a5780c50d2a16e429984970dd61de4395876b0dee0fdc1768044818b0cb420594af004e027406385e303ce084c4f54073803e007442e8791251a00747d0840b24f20064029832d295e01cc2f1821907cd014e013823d04be27644768a00808b14b46a0401da9a20066062804d01920074022816f0032009c029807f003e2174482832d013a08d407dc0971b810326022801f10ba013406289050b8a009c029832d00b619ba063c027013a28e4534823506262422062c01f12da0112039c571037628e45158a59046a0c4c0c98ec4808b0134022843f02c50116022887928de007a022c879003e0cb40138791008a076c03985e5139e288c2d980c50206016c04e807d1bc2376c2d583131519031624b870b27e501ce01381db003e1e442da842d0f0e0f1c22f83dd105201cc348868b052a1b0c6a340738eea1dcc45b8711045a0322022d28d0ae2007c3c8804504c217940ba80271446168c5488571003e0cb44b78ab5090e031455583bd0d3a01ca062c3a511a6063441187e929ed01ce1de809d062601ca022c5e503ad007e00f90530189007e022804d082201140268905018a03ec0638419003e0c24022804d003a0ebc4b1810f107220dc47c87d1000602e400e816f003214bc03f85ab29ee26740908185015e03742ae416f8d2a14cc37884770b821394276806b01a643ec3ef942e81f7013402280c501f623e428b80b881f7031c00f840102dd031e0d58045009a2e1a062c04d02c60116063804515f20314205801f065a009ca57823501f60aa48e487af2152302452180c300fa137c6e040fb818e0114568832d018a102ca57801f004e08d407d818f148503ee00f8313018a1e4497a90a9082a02bc62240c7a0a60312022c0c50f223e8419680c5081652bc00f8027018e076c4018045147219845624045803e200c02280fb004e08d40c7c07d1b82063c04e4045803e200c0268027046a07b403e8dc1013a4e7429985b91dea01142fe8e6e818f007c3c880c7250a06ac51c81d5158906ae341801e81f7007c18481371455031e3c8928503da013400f85a303562bca062c5e51532031c01380c503b6179446c801f009a2fcc511832d004e040c1d8830d00fa06cc5558251051a03ec40241b397e606cc40c83bd11c2460c44c92471bb907b60268a76818b179454c88030bca288c2d1801f03da1cf40628aaa83db179400f81d70d062a420ebc04d1579031e00f8027018e075c46c88dd065a17945118a8302060c3432d8527291a3bba0ebc8dd003e17945118a8303ab168c0d5c18b242a502413940c7804e031c0ed88d911ba2f9400f804d0bca2a0c55592150fea03ee55e88e91521031e46e85e51506031c39e80fa818f007c02685e51506031c55e401f809a08e401380530f22007c132823d0356098415482ab08aa076c8e48a01073e05240c6894726f6075200fc04d0472009c4ec81ed0fee000c1308265047a1094013804d00a606ac136852704ba007c0ed88e114020e940c488ed03ae097c03d86f0803f009c02686950356014c205857103160a0c0a48153041a097c06a80c30b82139423b801f19b2123c93842838762305a0d5c0270b3216ac2d485a30356097c0ed853327e611dc98e82718e160b9411d426d8c562852132c04d004e200c0294261804e53fa12fc027141d097629481aa847b009c4e34239804e27c20f6c02713b2191c15681c181d227c20d5c027141504a690a80e3084a268a03cc4210326116a026c079009a009c06dd28d126501e6094804d08621e4403c918f07ba261a03cc027009a252c0ed807913b227c406d8a0080f301e4094c9450099))))) (q (q (q (ReplayFast.packedGroup 6 0x41400c8a39002620cc41d9061116a20c4961867f0112007c01e80190e3604142ff857f0b3202940ed943f193628aa052c089003e0064621813e80f302241558a6280a7217400a403d81120322000c29908661e3409c829908661e3484f82570002055c165401f8032043400480d7019e005400f853b10ba05bc5278a3905e229a200fc019021a00242bf4015802a237400f8053007a006496c840b239242a41548c090186137c03c87a700fa375a03cc05325b2007c15481db0202006401e80791a36005415589e680a7005446e803d0386007c03c80a5025a014c29d8129023904b600c803d003e04043f3883b10620054523811d02de2cb208ec015101d02e600c80290012236201ec03d0bca005454c40a5802a2caa01ec089007901e600a80b880a700544f8403d9486005600c80530c72014c00f8101065a006400a94ff01a228942a688b90bca178433688e9265a2aaa00ac015007a007c21781c300a6109c080832d03f60064154905325b2102c8548a11025a15ec7d485a30ba6153445c88bf106217fc293887d13ca3334a3e80a525ed00f600a8053003e040400c803d023a21e201ec0150386007c01e8079002a014c00f81010032153446087c10fce281201ec0150386014c00f810100321ff4068853b157e4c0461883d90bc605140aa88c10f821f9c5bc85a70d6200f41684145803e0054029810100320c0ca6f401580a6006431c8015028a219a0aac0190a99051600c800929fd05060cf91bc802b014c00c8639002904fe0b78a688253087c0b04015803e1be4029801f003204a400a800920a6298c30c8a38802b236400a412980320344086c089138d00560088019002a26f430c89c080a70044029801f021a04a443781050022006415490532152076c05785a316320c243e9412d885e102c85491c918122862094c01110de0314086801100a6070c00f810100322e1c49a811f907620c40b780c6821b004443780c500a6070c00f808700f3087c29d816080a7014c00f80110032414c00a8a76809f00445c3401f809e2b4400f804f11d5007e00f801900120a6c0278ad7021a01e40278019003e047496c8ae2823b1afc452410d809e007c00c828480f3029c027c5e500f22a6400f8079021a203c1b680190022043c599804d023a22c4419883b20c220c4596804f18e1047696c8b2a821f0064068410d80f20064110801e80f3179400c802d00f2040e0088abc80f30064016801f25b2109400c8009053600445c38a7700f22d62064c01114ed01360678535009901e61fd83af17d1007e00f8ad1003201e431c801f014f0044579407993b2007e00f88dd0032007c0168053802221ba00fc07900a6007c4f880a7085205bc00c8a4308ce2cb2053c0b900a701e400c805311b200a4053921520c221cc0b7802d018f004400c852d11be17fa029c0790032014c90a906110e6310c016801102de2e52029d05300f205bc04380c710fa014a063c0190052271a05cc0111671029e053808680f3203c05c8079018b004449d40b9810e27c4053c0190059021e0088a1480f3006431c40538032190200fc0190189004600882a1003e06bc02986b70c29014e029838d003d014e00c801f01ae0024008836d0f32181a013c7990e2d007e00882a100222b5c0438019004e03440048011003e28948a48a4f16a6244c4258b3e804f004456b8087004e01e417d8011003227e484a841b15fe293c50f8012804f004400f801906da021c0299149004e15a44199061242a2b5a043c011003e2d0a03cc0190052014e0088882804f00444fc401d87b60072008c7990032009c04383af00220bfc27789cb03b63cd42d1892c8023009c3cc81c300220cb400f877700a607ec21e8bb70abe510c4998b7722c61b04512826a80a7021c008801f004e22a42f280791572212c4558052810f1e6400c80270386007c04382ff09de2eec96a82b103b5021e01381c3003e021c064855f109622ac13a40878f32006401381c3003e24cc0634079803211a45414027804e006403c855f126604b45394079804e1e64a218bbb16ee01e438d8011003217945558847153101e600c8bbb28861e645bb871b003e2edc35c8009140a2cac10b8b5e804f009c00c8079001204b417f8799065a289405340798022219c3cc80190052425407f8e6700f227640738ad080f300643cc8029212a03fc73380e50381009e00f80190352007c05c801f0032425403c401182060064043812d047e14ec067802707f6043400882a315da244c5b4410d87f60a744258052820700640438799065a289417f812d047e002401380a79456056453986b90de5021e04380a6818b430401440a7818a009c00c90530052040c5628a2b13b20c541d783cb02de20ec4328ae71062029a081c0190052040c51c851b138d040e1fd83af08d223542ce81da818b0cb400c80c50bde1cc401b80290f321bcc18083d91812112c0bd913302fe05042c885970b724202062c79903b6009c00c9053005200642fb8d911ebe17342998f590cfe11a40f54027804e0314008855f0205004639885ef03f21ddc2a183550b66163427c84fb00ea004401a867b23ca24c2081c0c50032009c004801f109609d2064c019003e04b45c040c5803e009c00c80d11701021e0628932804f009c2af801f004e03142f98a051776) (ReplayFast.packedGroup 6 0x288c2d185a90b56076c55b8ab508ee4fcc388870b0a6604e498e81b10475007e2f28011017216842cc801f003200a401b8007156a11dc37886950a66022c8ce91d909d9007e00c8029006e001c0ce40118bca00bc01e801f003200440038015007200d40268967009e1174541404f800e00544ea8a80809b001c00a89d514fd00e6008801f007a00bc00c8009000e0054454804d0072259c1d2804f00a610e407993e5030a21e43c18cf90d72468a029c0071505013e0038ab8809b001c555403d803e00640088007005e179401e94d11556259c3e590f91572052483091b110e630b455a403d8bca00640048039800e288a00fc4eb003d00d600c8009000e005450b80d108ba288200fc01f006a16cc0088007002a0b7c78e80390622178201ac035000e19b201ac10f00231794017801f006a004400380191446273c555896711b2076c5488401009a001c2d983a50636108c00c887310ea21dc83088b5102e000c87c878100a62a0c38d8ab514ba524a008c5e50022013c00c802908124a7401e404f802202e40038019155e0a2c555403589d600d201ec0070032273c2c78a82806b179401a802f000e006401e88670fce20ec418804d84fa17fa01ec007155d00d600f8035077e171401c83ad062e3f7a01cc00710f100d600394fe805f1794008401f800e5342008c103000f007c003802f006a013c00885a30b562d4c0268b4a802300d400a8183005e007c0038ad7003e00d496c8007005e414c8a48011007a00643248b3f002a007c027803500320344008802f000e2d4c0268039169621cc616403d806a4b6401e4035805e007c003804f00c6016c00f8007009e00bc00c803502de217c49185fe80b7016c37c803c80b7007c003802f15ae013c017801f000e016c031c5ab02de2d2a02dc0110852032401a4011805e007c003801116b1013e017801f000e1eea01ec02f058a007a01ac01f005e001c4fc402f805e14b4039402f803200bc034801f0fce20cc45a92c30e3620ec4188015007a013c0c1805b175617fc0ed85990a8617c48ad807500c600d426a4073805e007c03487e7107620c400a803d0306016c00c816f10fa31c450540698022007c00a803d0306016c42e802f075e070c00c8b19142a0c5408f83ca807b007c02d8069005e01cc3f3883b10620064068803d15da013463d8ae680e700f405340698032007c01780690fce20ec4188073148e016c01e816f15cd01ce01e89d880d3016c00a8011003e217401e802f075e006456389db062a0f2c41d8831148e05bc574405b803e005402d818300d2076c00c802f10ba03143f3883b10621ff452385e310721f4421c800716222e2c18a852d0a6601cc0fe4069805e007c00a805b030603143f3883b1062006454787fc80b700f41f3404f81ea503a01ec02f07f6007c1d780150032106c9a794c510660374a07803d009e033c29d812f00b6336c034803512620f64124405b807a004400f804f003200bc1d783fb269e20ec41881c300b6013446f8011003217fc2948b9480b7004400f8019005e11a45d0404f807a005400f8019005e0fec1d7934f106611a40ed804f02de16cc114404f8032004400f802f007a0ebc1fd934f107620c40e1816f018e285201ec015003e217400c802f075e0fec2f1841b298a03744898469000e013c067853b025e031466d805b048200f202dc53b161a0ad4494404f805e006400f83af07f64d3c4199061269a1ff201ec019005e007c1d783fb0836531406e80cf269e20cc45a92c30e3620ec4188837000623540c2801528c60f744988149007a166434c82b9219214d409784cd0a1900f600c85ff03b2149c480402f809e005400f885d000e021c02d803d055200ba01ec05b009e007c96c803d0032076c68d80790df22b7a017cac5081652bc017822680b7021c00f801510ba00f421480a500b616ac0b780891615032600c931e814b00f42148087003e005442e80790512022629680e508a1021e02792d9010e1be44ec4087809e007c00a885d25b22794200842d007a0064214807914020e9418d90f903121fd43fb934b0f66207c35c829124ae0dd203cc2ab009d016e00c858e80a746c4a3d93f2809f00f400f81f90032537c0b782db16ea16ac0278b810a8616cc29485ff10e621dc830800300a62814a1f8ae30be24cfc1aa8b5f09f20e9452e87c880a7006400f94df02de2dd42d585290bfe014c439404f803e537c0b78b75002a21745848007038600640688a0500fe013a029c8b520c2005400f885d161200f40038019019e14ec0c18ae3055a4bc428c81fc809f524404e82350626376a01ec03d009e14b400882ab16e2014c37c8af280a70c6c00f83a5020a004400c90f911da1fd48308b9b102e21cc52385ff172a168c23b88d903b64ccc58c93f30292100419f403d8022021c96c8b86803f022406b8a4f0112007c082867f0032014c01e8079011229641c48833116a4b0c38d801f020a0a2c46c8a39062a20ec41888390fa241840ed81f9002a17fc2bf859902de0b6ca1f8a2b087217c4039835500ea13ec27440538112007c0828a630cfe022400f810500f202940ed82a9145600542168a59007a035c00c8053147210049f888730bfe1e9c2bf859900b6242a052c08914b200f400c93950df228aa03cc05300f200f420e8089003e)) (q (ReplayFast.packedGroup 6 0xc5c1d783fb01c220d441c88371016205c3e8880700060a3c146809902360acc06f83d307aa075c19d815502a2017a04cc07d0062007411a83af062e134c04780e11072201c146828f106e000c41a8817101614ac05880b50166055402fc667009a08d41d783fb02d205bc08f81530676074c04c831d00be04248f040e1862e00c40a5801c814300c400e84d3011e08d4152807d062e0ebc21f932f024202bc05080b301ba039c07089b102b204ec403883902971f344b18791083a4ce4044413b80fa070c00e828f051a1a1c333824f02760f24309413b820a05a41b3881904a614cc0ed8801009a1e1424385a5063a052c0c3857d027621a2104c01525aa022420e8031006a0072100c031003a00541df8317133507f63cc80888193405480c84a51c0d031e0fe80c9084e031a0fec41d083203120b1c29f061e040a0a2c17d028a0c2c0b141f18da64cec0d041ef875a04320f6c1eb095238b20f5c1e103ce12fc2538e1e83cf130c260822283c326cc84c84c5095e40ea0efc4d7237507764bf913f149107461ec9360839b07743318679174907260e681c9038a074475a41c99b9e07246d841dd8cc6077425b849f1c3d077670a84ab204d075e1ff833083ab105c4c041c1883a25c20d9c59f036506fe3d4884c83670ebc0a98c18836314dc37641af8f5649820d5c31b029a51820d4c40f1261069e0aa83ff082e497c04741a58c9a194c376419d89c60104241419b83860804a2c4199905a15a2003c00720f1065e00383568327001ca0e418f800e2bc20c1c00716dd05fe0038a5682fb001c9e44177800e34d20bac00726b105ce0038a3682d3001c4d64165800e27fa0b1c00713dd05860038af682bf001c5674159800e2cd20aac007157505160038a02827f001c3ca4137800e2c8a097c007167904b60038b5c8253001c5b64125800e2dea08fc007173104760038b9c822b001c56e410f800e2982086c0071499040e0038b408203001c5ab40eb800e29d206bc007155903460038aa48193001c59440c7800e2e12062c007166d030e0038b168173001c5c940ab88360ea40c4864921f20f349fd40a98d4a1ad41f68000814f41ec01e40a5800e2e0c05c80ab000e2e0c05280b715c502960528a63000e02a45af80a7170e1c8c21080b91706258406140a981522dd42438007170602e42e48bdf14c62e1c0c584e70b3215f2061c5bd16f902e600392af170502ae2db8b808153001c89a8b82814f001c9668b82814b001c95e8b8281271de43bd80228113001c5d14039800e4af40448b9d1576024c57780a5000e106c3cc8b5500722db4a51831b032631b438d87f71396207c9ac8374814b001c19a936281271e6407580a88113001c04492bd1989023600393628117001c5aa8a25056a196458a4089800e171495e8b55173a2e8c512808d0a762c545c882b50cb20c4411a83bf1f0e3bd45b684bf0e463e243a98f8e810f0c4441e4079800e2d5401c897716d901c6188948a80c701c48ec404f800e284c01ec00903b616ec63580071706004e00481db0b7631ac00987990012076c00985ef120e414c180930d18f20f640ee805302fa0e7c01780630bd1004e00481db20a6004c9969329264a177ca3a83d900a6082c069803d0e36013a009d0530012076c2dd801302d2452c104930b185e0f6c02380c3010e024c0cd806b00f21d249de4013800e2bbc0038af1037e004c3c8807701120c54348808b00724b22009c0070025023e0038aee811716ec39c83bf034e2f94219876f1a721c62009d34d20c220cc0098b148113001c5788791192a00e403b8bd7106641849a68aee810f52140f782070186066a03cc169261616d42ed81f1034a034a03bc007162901d634b82b700ea12ec25b903480eb130c81640739bea3f7408a8e4a80d3001c58382351681014e02980071011018e003808e80b7001c58383131405014e0038a0313c60c1c4f7404f800e2cd45d1935920d500de0038036809b001c5c8403d834a01c49de4039800e517a01bcaef005f001c5aa8b6d12220492004d07b0032001c5aa80090f2e001c004802f002a284c01b8b6d12ea01dc5774037800e10740b28aef006b4d34830883303ed00be0038009002a2e8c587800707f64b545b68c5504361c6c3c889ca801341ec0048b1d005e229c017814f006a41ec0048ad70cea2d0a01ad07b001227e2018c007042100be004801d0053001c1f7401d800e2d52004c009029e001c59a8009029e001c0148009005e0c3c0188ba320a62c5414980e719861c6c3918b6d086a067c1df8141072e0664037801c806302ac004402f800e1ebc5c140298012053c00fc0071425002600c8007166a002400cc7a5192d0026003800907f6284c577830f01c6311c90a82050ff22db440887bf00322e8c00f81371629007e3f08291195500660038791228e068c35c85cb0a462e42004d28d0012414c00a853716124b443c88b2b2646281200ac0071705002600380090c7a229c5d14009800e2e0c61a8b86800f005400481af0e0e001a008c299081a22cc01882c8800f179401780071506006400481af002a035c05c8007272a1adc4738197155500262f28009000e2a9a004c5e5003e004400c8009000e288c2d185a90b562ae455b8ab527e614d423b8271091649c200fc5e5003e00442cc8007002a) (q (ReplayFast.packedGroup 6 0x16401c81550b76021c0478e3d0f0620cc83080a3104e0ab416e8158810f177c0584059803a0fec09483a700b2023c92882bd00ee021c08e40598252007418d83fb074e33f408e85bb178e047c058890300ee0c4411a8091106a205c095833b0aae156c02c4071802a04a41d38089011a0564185907b02b202240948015082e05541ff8071088a023c41983710f0502361e2801502520e9c04c808f011a05541ff83bb080a235466d811d0e3606149aa408d979602ec613811d06325272028c079002a007c094804501d6014404683a7078a02640508bcb017605ac03b811d12de013418889aa8143028416f807681430f1400a83a70622069c08e80ad0a763ef42dd845f1fba14847ef804d098237d204cc1e30285023683d801502aa0234047815902520ffc140408d82b601c600a8159011202340ae811d0d7e04a4a4b88bd1022056420b8175074e0c2c668912480a301e400f8015144a007403b807123d63954924805080f3011494680ea80b70c5c02d404580f2011404780a1002a007c04c805f00ed026600f8099002902860948079002a0ea4022808f014202ac08e818d019a055407080890e4603bc00e831b0f86449c2d286b90d120132077c15507fe03bc0948723031a0ea435c8689009a169407886bf02b103c609480f305fa093c243858106f503be09483a9082e525c45d88c1103e1f049b9844302ea0fd407e40e187fe04a408e818d082e2ddc99c871b093a0562066c287023a04a400a83a9038600741e4831b019a03bc8eb8089224e1ae492889b70cb201da066c129019a056461e80f30a06263c0de40cd85aa0c2c12d8e748157011404780ab0be203bc9b840ab808a023c22e815900f200540ba825b06163c0a050c079008a023c0fe8791025200541d480a1023a1c8ca2a83cd038102863c88129002a028438d80ab02e2117400e80b183220562055c5f1025200541d4815507fe179c3c1811f0d721afc2a185b302b216348c2834e81431e4420b92c311821f043e2815502e2118c00e40798f4e01140478129109a00741d286f902aa100c0a6944f00ee028403c81588143513c03b81c3109a007437c8155042a007c18980e080f30a4c11a87d4808b0334022812924ca00741d2831b0312108403c808921f21fdc40f837502ea320c4a6815480f300741d2831b031210845fa8155029a100c78390f90fea1fdc40b881f035609a41ba4045819a03b4052812900f202ac1d48417014204745d987f720c2207c419804506160c440ac909500ed01160c483a9082e01142218159079a1a6a050d30d01420562055c129031202941d48417011243e43fb9061103e20cc05580f108860f341ba80b102e903c605280f101fb0c4403b40f1814a0c2c16f8158815743e4830883303120ea420b844704fe4e54055934b0f8a0ff408e824f0d720b640aa80772786056447d884f05fa1a2c09340a18616028203cc0ed014a00741fd812903120ea406680790efa03f4078813f11a903f61d48149029a054c0aa811f11560ccc08e8077040a528c183871b13960562078c8c3113600741fd831b03120ea420b80f10fc6207441a81d306ea09bc16740f1803a0fec18d81890752205c675833b0466191407e811d261a03c40ac8167106503f61d481b329461c8438140f1a61a0c04455815907ca047c4ad85e700ee1aec0aa4079814a00741fd8129063606241d48417011243e403c87f50fee418408e88170f66207c4198375059e03c41378f0681e305240a6815302aa047c83283330e020a9c03b40ed8252005400f8029003a0fec87c906110660752066c20f0f221e9c06680ed025a05940bb8031091204ba076c791002a00a400e83fb122503363d38791014a04a40c4879901121924055934b07fe0fec1fe827f049e1ae40aa801d00ee0b64066815905fa03b4078826681d30fec05a823681c3053405a8e8d235e38fa030c5c50872018206fc1e103d6079c0f68e1c80bb027c216845707b6150495787550ed21d8437586ed0d8e4b2c47a805c807f09148a0803f026903660f9809a816710cc94f40b18f22106c1e683ff07fa0fec0aa8077003a0124125888702521abc87c818919121fe43fb811d0f7e207c9e184ff06f20dd40ab8139109e1dfc127868b0d0a149c242404588364c344e5811d0e3624f44b083cd07fe0ff408f93f702aa01dc02281288143106c0ac80e921ee25743fc906100ee20444198963059e00741e783f907fe1f843a082e102aa022435c817503f203348748de30e6a06da04cc07d062e00c400e81c3020a1adc04c80a102aa0534058815908720a646e28e8d279a22ba058c07d062e00c400e84190342075c2f38839015e047c3e89101024214ac02640a181321adc03e8317006200741d781c3020a217497380d902b205240d08839106e1f4400187890242074c0268527030a440428992b5235605eca1080fd03a2089204cc09910ba028204cc0dd00fa0c5c018801d02aa475c044841d03ee075c41c810b0fa200c400e81210246037405780990143039c0ac40998872070c42e86b702aa4244166814d043a48bc746405f80620074269808f013220e43e8805f01410266018801d075e256c070815880bf00c400e8235054a01f418b81c3020a149ca46805f02b2039c6ed91a91cd1017e2958031003a134c047823500fa) (ReplayFast.packedGroup 6 0x3ac4002822f218e427c36380d10d2a1b640748f2c81a33cbc798915901e21b6c6a5407980264cac07a80f7033e177c21c928d0b960efc02d827b1a72034403c87510e9a055c372838f112e44e2084c5791b9503ce0848dfb01e63fca084c0e9021237e2093c00b090504961e78740824716f42e392b281271b0c04941219be2009c0638449106622d40ac854d0111046e0558e5c822f0efc0094113846a007200dc4bd00350206040801a821f12dc00d410b896a006a084c4c10035040e2d2801a81f712c400d40f3895e006a078c4ad003503be255801a81db12a400d40e9894e006a073c4a500350396251801a81c7127c00d40e18986006a056d0d10159016e082805a807310fc01c40df8616068201ec105007903660528a0481af19340ce40d18c9e0502049c093131102ee05d879b24c50326086865902e502ee2f780b9924a004a05ac3110616058203fc07f0035028e295801a80e701cc051811680cf010c91d86ea802f019c06c400f801e005c04d409f813e006a03ac07509ee006a058c653222102b68d0919305f102ae243801a815313ac00940a785321ad405480f518a1028e08c81131c9d028623282cc813f032498a8e030956404a041c0830035026604681ef021d025627a80df003501760d28482809b03cc4d492590025010e27881cd0037006c0268043013e2ad44c180b0808701745a5804d0f520254021809f156a100c2f3814d1716080c2de8099161602d49458a0a8133026439e8b628133027c55a809515ce0134311871b0f46320c5ca4095a51a29a202ed2690099010e02187ed20c2013494687a90132292c0df8a2900ba02844a58bdf012a076a050d28d009a1ea40df80a1145102660218b4b01460f0c02681bf0ae21ea4946845315b60262051c043009a029c5a381bf0145029e4cb804c814701343d4928d168e101c1e1927915ca0262050c05d145229aca1f89c280bb0134946805d21ee2902021c09f156a010c0508b8b251a29a419683bd0762066a021c0a10fda418402687ab17be260c2de8b9515ce4a2c02140a18fda4184026928d16c629a4050898321f22b9a050c09f01622ad200dc01b16e9027e00d8b75013e1be4026840b035e03fc05080a313ae039c1868e5881470284205804d0f56115c2158b63013e18ec5ca87ab13421afc60792cf03b50286026840b035e2cb204fc04d0a8249448e4840b0f5606bc30890b5013e07a421592690b7a1da40bd825b11c9006e00d9191009902566368b628037006c5ca4043a87e282a00dc0a11416013421f8043014e2ad405180a11416010c0e180951616422420e934d0c5a4184596883317ae07dc0ea839f00362d2a021c09516160284505841d14d20ecc5eb883320c202e40508a0b012a2c2c20e8a6907662f5c419886100fa027402685ed01562ad402190a101f5010e02687a5014231d40218b8b24c62d8c1b781da812b02548298ab4812b013404a80a3815a2b9a04ac0bb01a22d2c206877d0f22028c20e804d01ae2cb41878d0b20c220cc829907f08860e7c35b8537076607545348b630b922f943e79515104a025206bc0d710ba2ad206bc0bb169606d45b180a307fe51b40ea40d181460344573905320fe311c59680bb1696028402681b516c619249ca8a6903b6172463540d181762d2c05190530e0e41fc0cc8b2c819b0f246e340c58d6e06c205dc04d017602dc57340bb8146107401a40b9a87e2b9a055c0ab009902c62f38b8a815b17b4055c5e70c362e2a051ca0b01430284988804c8143028402687a50a82128457340a1814229a495e804c803702ac4198a690836065c5b1907b156a0ffc0518791058617243e7813d17ba006c317872d05d5028e0518449062e0c444f040aba0c24d3450540a396c60b6c051839f03fd028e0518b6305b60bcc0fc8ab51c7a20cc0558029219e23bc05c40ab96c60b6c17981f9156a028c71e883301462d8c14c84330f3e518c5ca40a396c60b6c14c893715cd02860508ab50156028c1ff83b3171e24f418582df165902ae1ff83b303b624f418b8a0a81430ecc21480ab03b62ecc0509061106607dc50540aba4a2028e1d98b0b07fa0c4449e8b8e8143282c0508429176641844198b4b01462d8c64483cd03a9028e2148bb320c220cc5eb8b0b0ff220440c581f903720fc45968b8b061e038c44a859f08b60f3c1b940a188522ecc83088330f9902662298b630376505a04ac48304b22f72048c3ab167502361d983b10205021e35087ac80f31a2c39b86c704ae1a12038c43f020a01c410480ec80e3083c21f8105006203fc072807102c63962038c41b00e210fc0be4071a6a2258a030c095013a01ac27640598f32068a028c05102060ffc068405187f6100c06b4045818a03a4061403781ca039c0af402f81ae179c0924013825201140758051006200741d1803700261e5c3d383c7085a0554a26807706265092009c1290026023c018801d0746005418b802e802700c400e810517760224946801500260fec0ea81551066179c40d811f03ea047441f818500c100de028804501d605640ba928d061a04a420f8031003a0e8c18d8105002a004c1fd81550bce07540f8811f1066171440d8375030a00dc38d9493023a1c8c64e808880a301443cc80890f2204a403c8015082e007c02280eb074e01c400e83fb0636)))) (q (q (ReplayFast.packedGroup 6 0x8694c94390dd900560718db8800702a400a8013004200c4001801d006a023a010c0290836106420b802117764b5408a4029831e000c0c1402780b201c2011c047026900860af8003026d006603b831102263bba004c0130007510c275801500060064004804d003e01dc02f80ea8013000c03b8009003e031c00a8019005200845eb8833101a20d40298023008a00bc0aa4023a7b60562010c01d075e03aa004c015001206540018df1018e02d40108791007a048441982b5116a3bbc057854d02b100860018015016a00240ca815500420ee400e82b51dde08d485f40218012000c33b8881086a008c34a929b0041008e29d83590dda05b4359891b08de184a010c003002a02d4004853b0cee10d4348868b066e008c270904f017e032c69782310116079490c93b72712009a001c0090006007c1ae8a248007006408280091102076c21a80030a6609ec055809d0102372a001c1050d6e002442b800301461a542e086f108ee0182001c0031e35006600485c500420062022c045020100f605a8448801300bc004401981a2007a004c11f0bce0552003c04f00120154009843f24a2001a004c055003e004c05d803d087e001c0ed8009003203aa027c04f00ab004c4938014809f00f4047807700260c4496a926f02f2056201ec54f1266013c2a7801f005200f40038012809f153c06d402f816e00bc1438028805f02dc01790530172029a017c02f0a661be405b801f0006013c04e80811b8900be01780b7009e015404e8056805f414c37c80b7003e000c0174057803e02040518dcc80ab02dc02780690df20f2421a80550d2a1c946188057040e112c06a83db04620dac0e485cf0eaa051c1ce806f01a5015e05b804f00d21be41e4843500aa1a54392801f00ae087408380d52265015e05b804f00d21be41e4843500aa1a543928c31265a015c23d886d04620c94a3a8063012a0314131839c80c71d9c3aa87610455015e05b804f00d21be41e4843500aa1a5499680750ece018a02ac0b7003e0154103805700ca22ba034d053012e1be405b801f0006013c78a8eef011a0324034404f8df211cc027405580aa00ec8f6821c81230ecc0484057843a081c02b81068173013405a80b9056a3bba05cc11300ed02be0618235020100be37c801f005e05cc04b948b0219029e37c8014814302847f5407180e240ca050cdfb01ce3fca031c6eb00c6010a04ccdc902163742042cdaf01da36aa03fc10f1e7901f61fd893c80e71da42a4406781ce3b9a02dc5392602033c033405980b2038c0778e1880b3388c087902a8037006c6e6405180e6014479e80e31e91014608580ed1e6d00e600e80eb075e014201bc30b02b1009e07994ec800f005405d800700b61e44692937925aa016401385cb0072124c00f81db01fe00dc08d405b8176001ca21879925aa009c01c801f01fe00dc7334007a5aa001a028ccc11c79001e013809928860054013801d02aa009c02d800700a205340ac808f00fe047403e81b318321fd408f859902061fbc05c85330d5501fe3a1879117d101f60ac80eb296a0472039cf451e7203947a940719c56039c81f40678c1e472c30892b50a1a012c091405ba32203aa019c0ab1e310066038808e801b258c00e400588660a649e64003862e0054189831716120c5c00c800d086a00140fd82990066298c03e80c1155e2d0c1d888a9029a1adc0018203015e14dc0508512800703045578b4314c605342f687f1000607642cc92fe80670bcc2068d13014e239a00cc31706b5004605580a31c350036019800d0a7a004a006c019010a05fc00680671cb60444796400d810a019c00c800d00aa02140bf807e801b0064042817f00b604140a2800d27ce019c039400d82fe0414006800b295200441e49466818b19cc3a99193012901fe03f8f2c810b44d40194067820a0344033407f80fe149c68c407f823201fc068817f1b8d01fe03f80e9006501fe08c8dc70066171c078406780520f22019c08501ea00640828033010200a4066403381ea14dc382806724761e94019873e80cf041407a807f13ba14dc38287a500ce021404980f50e0a18a469487a500320f24191870d018a010c5fe831706261fac51940c58ed21d4ca8d86fe80ff03d429b8705010a006403f83c90f4a00cc062837f012501fe3d2807e81273cac79680ef1b8d01fe29b886b0d72031433880f50e0a0064082803312f6076c07b807f062e03e45d7809281f3041401981db020601fc07a85370e0a021407c8117031a0c3458f41179b6a1da46de409385ee024a07bc31714a20c3451f879f0e0e29944a08a26810b006408280f101ee0c5c0428a51061a0c4c51f8a330f4a14dc019879f0e0e21ac0ed8a650c6a289a042c0f501e2006408281170b6e076c03f8317010a17b40dd894f1b61019e1ac898b00cd045e64980f081f300cc05b80f881ef0c5c048c1dd227e0242033c0670dd6069409c40f5820a006404e40f181a205fa074c7a5070a142439d401981a2006464940d1a51a08040094019a51a0062056ce1701c6388203cd031207a039c714401b9ea6006c79c402f806200f200cc5c90b8a0414014803d062e00ba002c14f251a00141878014800b056400c81170bbe4a3402d81050052076c03c82010bbe10e414c80ad17764a340c985031e563cbc07a85750ae6) (ReplayFast.packedGroup 5 0xa4016800b001a489c8988013000600ac003875d0ea2035ca70916700e6024c02380050032143c2e78af5066d001e0118007002600b4005802f008e010402580212952041c4e3402f8006002c006805c800f007c00981f300160034a7080068047002c006802300060172016c01f001a002c01a4015802a3b940338dba802b0054077810f1dc50086010802d18a607140e780ef1dbd00b6010803f18a6071c6df80ed1b71001e00f8006804300cc0178eab01de3ab2003c04d111a0084003800d070e489c6474007801a004c0268021000e489c0168047089a120c310861d0c3e160c001856f07221e72016c013009a000c01580290a1e07cc016402f806600bc0708ea88043007c00980290375001e026888d001a04d402384830c42160c099800700da11c42808021008e0172026c58700a1005600a8db68093006c070807e808b37440768dca807f381c70280ed1c1500de29d8037014100f679480e31e5500e67cf86ea806f00dc071810f1bf100de6fb80ef1fd100d624a84930c3a049a019c0851b5900c603c80ad021e03bc814402f81f603b46d6401d80060072000c05b000100b609180008057472c0004029816e0002012cc4b000100863018000803f16dc000401d8c22000200cc60f0001004e2e48000801b16f4000400b8b8e0002004c5370001001e00082db0f221fca002c09103b9000e3d28001800e004c2758005000205540018089003e0294009824301d60ecc00183f1023e007c12180eb0012023c005811d035a056435f90f720c220cc01b8125059d002e0048003011e007c2cf8c19029206a2002c01300060074004808f003e0294002815921ee418441980de800b000c00e800102aa007c052800501d6240c03b853b077e00fc32c400580020554001801d003e02941d78009011e14ec0248077062208d403e8eef023a50848f59249048a4b8c0218075001616e48fd40018006009401680eb003e02940048013011e14ec0178791001a43dc657815901ba04cc0988001007600140108018801b00a4001801f20c220cc0068a2501f900063c88003003e14ec099813100f600ec04d802121ea006435a802b017a0b1c000402f800603ac00e8009011e00a400f803926260e2a016c013077e000c00f80a501160096001801f014a02240098009011e00b403b862d02b200bc1888003003e0c7c1db93cb0586009424d818100660472017c003003e029407583b906223182016c0130006007c004808f011200bc0168159053217ac0598338805f000c00f853b081a0c7c004808f01121e441dc81b52632056467f871b0bce047c33b884f010e4a02011c0410045)) (q (ReplayFast.packedGroup 3 0x3400082bb000e008c007923f195201cc51c8659149d001e00280132262298a002c01f0016009c94d8763000644c40098005000e009400b8028800f007c0058003004e4a6c003809f2262076c1d9808300220362002c0270ec6000c002802b0a1900160138763002a007c005929b0ea21d740019131002600ec90980190732173c8ae83371b16001401e8f2c802b007c005802725361d8c0019131002a00a601180a4802b002c001801f004e4a6c04f801503961d44018810903b5009e005801f0006009c02188852725009e001800b003e077c0284023813e009c22080368043002c02840078016004c04e40038012) (q (ReplayFast.packedGroup 2 0xe00087690006001e00480010ece1da4005800d000e003c016804501de03847a4400f8012002c0008769001a1d9c003922729b1001e05886ec800b006c02480988007002401040018012007c00081db000a009c00f800b2536004c4e3809d0156028c0408e1a8003001400f800b004e4a6c3b180030026) (ReplayFast.packedGroup 0 0x12007400f800b000e002400087690ece000c002806b0071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32092 : (runProg 6 (evenMask 217) (s32092,get4 s32092 0) p32092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h80 h88 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R Z7667 u88 88),(R u1 Z3 1)⟩,⟨Z671,(R (R Z4847 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1505 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2466,(R Z6828 u88 88),Z2466,Z2466⟩⟩,⟨⟨(R u20 Z160 20),Z3765,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1004 20),Z5067,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u102 Z1756 102),(R (R Z6306 u16 16) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2616 113),(R Z7113 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4119,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1199 u88 88),Z5442,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 Z1957 102),(R Z6468 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2946,(R (R Z7410 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z510,(R (R Z4546 u62 62) u126 126),Z510,Z510⟩,⟨Z1389,(R (R Z5741 u62 62) u126 126),Z1389,Z1389⟩,⟨(R Z2214 u47 47),Z6658,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3234 u47 47) u61 61),Z7500,(R (R Z3234 u47 47) u61 61),(R (R Z3234 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,Z7722,(R u65 Z30 65)⟩,⟨(R Z773 u80 80),Z4915,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z6148,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6854,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z5117,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R (R Z6342 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2720 113),(R Z7227 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4208,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1286 93),Z5526,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z6502,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,⟨Z3015,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3015,Z3015⟩⟩,⟨⟨Z545,Z4676,Z545,Z545⟩,⟨Z1414,(R (R Z5862 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2247,Z6742,Z2247,Z2247⟩,⟨(R u120 Z3299 120),Z7533,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7776,(R u65 Z65 65)⟩,⟨Z928,Z4969,Z928,Z928⟩,⟨Z1624,Z6202,Z1624,Z1624⟩,⟨(R u49 Z2528 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3886,Z281,Z281⟩,⟨Z1138,Z5211,Z1138,Z1138⟩,⟨Z1836,Z6394,Z1836,Z1836⟩,⟨(R u120 Z2815 120),(R (R Z7306 u16 16) u80 80),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,Z5603,Z1335,Z1335⟩,⟨(R u120 Z2076 120),Z6554,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3043,(R (R Z7451 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z564,Z4740,Z564,Z564⟩,⟨Z1451,Z5988,Z1451,Z1451⟩,⟨(R u124 Z2282 124),(R (R Z6779 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3339,Z7587,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z986 u84 84),Z5007,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6258,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z4044 u62 62) u126 126),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1169,Z5258,Z1169,Z1169⟩,⟨Z1859,Z6432,Z1859,Z1859⟩,⟨(R u120 Z2883 120),Z7345,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z492,Z4446,Z492,Z492⟩,⟨Z1357,Z5666,Z1357,Z1357⟩,⟨Z2171,Z6602,Z2171,Z2171⟩,⟨(R u124 Z3094 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z600,Z4803,Z600,Z600⟩,⟨(R u93 Z1488 93),Z6026,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6799,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3432,(R Z7637 u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R Z7672 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z4863,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1528 93),(R Z6122 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u110 110),Z6832,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z174,Z3793,Z174,Z174⟩,⟨(R u20 Z1008 20),Z5089,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1789,(R (R Z6314 u16 16) u80 80),Z1789,Z1789⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7173 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z356,Z4163,Z356,Z356⟩,⟨Z1204,(R (R Z5462 u62 62) u126 126),Z1204,Z1204⟩,⟨(R u102 Z1969 102),(R Z6476 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7416 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z518,Z4564,Z518,Z518⟩,⟨Z1395,Z5768,Z1395,Z1395⟩,⟨Z2229,Z6680,Z2229,Z2229⟩,⟨Z3259,(R Z7506 u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7739,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4927,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),Z6164,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),Z6861,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3855,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,Z5126,Z1098,Z1098⟩,⟨Z1824,Z6350,Z1824,Z1824⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),Z7257,(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z392,Z4216,Z392,Z392⟩,⟨(R u93 Z1299 93),Z5537,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2035 39),Z6518,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3026 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z550,Z4691,Z550,Z550⟩,⟨Z1419,Z5964,Z1419,Z1419⟩,⟨Z2255,(R Z6752 u88 88),Z2255,Z2255⟩,⟨(R u124 Z3309 124),Z7553,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,Z7807,(R u65 Z69 65)⟩,⟨(R Z932 u84 84),Z4980,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1630 u16 16),Z6218,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2549 113),(R Z6959 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3984,Z285,Z285⟩,⟨(R Z1142 u88 88),Z5223,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1845,Z6406,Z1845,Z1845⟩,⟨(R u120 Z2822 120),Z7313,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z459,(R (R Z4364 u62 62) u126 126),Z459,Z459⟩,⟨Z1344,Z5612,Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z6572,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3082 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z569,Z4753,Z569,Z569⟩,⟨(R Z1460 u84 84),Z5996,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u124 Z2287 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3359,Z7605,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z992 20),(R (R Z5019 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6270,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),(R Z7083 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4074,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1173,Z5276,Z1173,Z1173⟩,⟨Z1863,Z6442,Z1863,Z1863⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7363,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z498,Z4470,Z498,Z498⟩,⟨Z1362,(R (R Z5696 u62 62) u126 126),Z1362,Z1362⟩,⟨(R Z2184 u110 110),Z6614,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3098 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z607,Z4815,Z607,Z607⟩,⟨(R u93 Z1492 93),Z6050,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),(R Z6806 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3437,(R Z7643 u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R Z7687 u88 88),(R u65 Z22 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4892 u62 62) u126 126),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),Z6130,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6840,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z182,Z3813,Z182,Z182⟩,⟨Z1042,(R (R Z5100 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1811,(R (R Z6322 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7192 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z363,(R (R Z4184 u62 62) u126 126),Z363,Z363⟩,⟨(R u20 Z1212 20),(R (R Z5492 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6484 u88 88),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u124 Z2986 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z529,(R (R Z4584 u62 62) u126 126),Z529,Z529⟩,⟨Z1406,(R (R Z5781 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2238,Z6720,Z2238,Z2238⟩,⟨Z3264,(R Z7511 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7746,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4954,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z6182,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z6868,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z250,Z3868,Z250,Z250⟩,⟨Z1114,Z5150,Z1114,Z1114⟩,⟨Z1828,Z6360,Z1828,Z1828⟩,⟨(R u102 Z2770 102),(R (R Z7296 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4234,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1315,(R (R Z5570 u62 62) u126 126),Z1315,Z1315⟩,⟨(R (R Z2056 u38 38) u56 56),Z6534,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u124 Z3031 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z556,(R (R Z4703 u62 62) u126 126),Z556,Z556⟩,⟨(R u20 Z1427 20),(R (R Z5972 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2270,(R (R Z6764 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3320,(R Z7569 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨(R u20 Z941 20),Z4991,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6238,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4006,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1146,(R (R Z5233 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1850,Z6414,Z1850,Z1850⟩,⟨(R u120 Z2867 120),Z7325,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z473,Z4402,Z473,Z473⟩,⟨Z1349,Z5637,Z1349,Z1349⟩,⟨Z2136,Z6580,Z2136,Z2136⟩,⟨(R u124 Z3086 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z580,Z4769,Z580,Z580⟩,⟨(R u29 Z1473 29),Z6006,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,Z7617,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z996 20),Z5041,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1735 u38 38),Z6284,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2602 113),(R Z7095 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,⟨Z1191,Z5306,Z1191,Z1191⟩,⟨Z1867,(R Z6452 u88 88),Z1867,Z1867⟩,⟨(R u49 Z2895 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,(R (R Z4507 u62 62) u126 126),Z502,Z502⟩,⟨Z1376,(R (R Z5707 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,⟨(R u124 Z3102 124),(R (R Z7488 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4824 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1496 93),Z6068,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6812,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3454,(R Z7651 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7697,(R u65 Z26 65)⟩,⟨(R (R Z750 u13 13) u47 47),Z4908,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u29 Z1555 29),Z6140,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z6847,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1070 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,(R (R Z6330 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z7202,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,Z4199,Z372,Z372⟩,⟨Z1254,(R (R Z5508 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u39 Z1987 39),Z6494,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2997 u126 126),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z541,Z4656,Z541,Z541⟩,⟨Z1410,(R (R Z5845 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2242,(R (R Z6733 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7522,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7769,(R u1 Z45 1)⟩,⟨Z901,(R (R Z4964 u62 62) u126 126),Z901,Z901⟩,⟨(R u93 Z1593 93),Z6192,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),Z6882,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3882,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1121,(R (R Z5181 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1832,Z6374,Z1832,Z1832⟩,⟨Z2787,(R (R Z7302 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4251,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z5586 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u102 Z2071 102),Z6542,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z3035 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z560,(R (R Z4732 u62 62) u126 126),Z560,Z560⟩,⟨(R u124 Z1443 124),Z5980,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2276 124),Z6770,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3326,(R Z7576 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z981,(R (R Z5000 u62 62) u126 126),Z981,Z981⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6248 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4028,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1155,Z5247,Z1155,Z1155⟩,⟨Z1854,Z6422,Z1854,Z1854⟩,⟨(R u120 Z2872 120),(R Z7337 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z486,Z4422,Z486,Z486⟩,⟨Z1353,(R (R Z5652 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u46 Z2154 46),Z6590,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u124 Z3090 124),(R (R Z7467 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4782 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),Z6016,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6793,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R Z7633 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨(R u20 Z1000 20),Z5058,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u102 Z1750 102),(R (R Z6298 u16 16) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2612 113),(R Z7107 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,Z4100,Z347,Z347⟩,⟨(R Z1195 u88 88),(R (R Z5429 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6460 u88 88),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2933 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z506,Z4527,Z506,Z506⟩,⟨Z1383,Z5732,Z1383,Z1383⟩,⟨Z2209,Z6644,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7494,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4836 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z6086,Z1500,Z1500⟩,⟨(R u46 Z2446 46),(R Z6820 u88 88),(R u46 Z2446 46),(R u46 Z2446 46)⟩,⟨Z3464,(R Z7659 u88 88),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R Z7669 u88 88),(R u1 Z11 1)⟩,⟨(R (R Z692 u13 13) u16 16),Z4854,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1506 29),Z6114,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,Z6829,Z2467,Z2467⟩⟩,⟨⟨(R u20 Z161 20),Z3767,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1005 20),(R (R Z5071 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1762,(R (R Z6308 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R Z7117 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4123,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1200,Z5443,Z1200,Z1200⟩,⟨(R u102 Z1962 102),(R Z6470 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z511,(R (R Z4547 u62 62) u126 126),Z511,Z511⟩,⟨Z1391,(R (R Z5745 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2219,Z6664,Z2219,Z2219⟩,⟨(R (R Z3235 u47 47) u61 61),(R Z7501 u88 88),(R (R Z3235 u47 47) u61 61),(R (R Z3235 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z7733,(R u65 Z31 65)⟩,⟨(R Z774 u80 80),(R (R Z4919 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z6154,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z6855,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,Z5120,Z1091,Z1091⟩,⟨Z1821,(R (R Z6344 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2731,(R Z7231 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z379 u16 16),Z4210,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1287 93),Z5527,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6504,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z3018,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z546,(R (R Z4686 u62 62) u126 126),Z546,Z546⟩,⟨(R u20 Z1415 20),(R (R Z5868 u62 62) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2249,Z6747,Z2249,Z2249⟩,⟨Z3300,Z7538,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7781,(R u65 Z66 65)⟩,⟨Z929,(R (R Z4977 u62 62) u126 126),Z929,Z929⟩,⟨(R Z1627 u16 16),Z6208,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2530 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3888,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1139,Z5217,Z1139,Z1139⟩,⟨Z1837,Z6398,Z1837,Z1837⟩,⟨(R u120 Z2817 120),Z7307,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4346,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,(R (R Z5606 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z6560,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3044,(R (R Z7452 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z565,Z4741,Z565,Z565⟩,⟨(R u124 Z1452 124),Z5990,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2283,(R (R Z6780 u16 16) u80 80),Z2283,Z2283⟩,⟨Z3341,Z7590,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R (R Z5010 u62 62) u126 126),Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6260,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z308,Z4047,Z308,Z308⟩,⟨Z1170,(R (R Z5266 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1860,Z6434,Z1860,Z1860⟩,⟨(R u120 Z2887 120),Z7353,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z495,(R (R Z4462 u62 62) u126 126),Z495,Z495⟩,⟨Z1358,(R (R Z5670 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2176,Z6604,Z2176,Z2176⟩,⟨(R u124 Z3095 124),(R (R Z7478 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z601,Z4808,Z601,Z601⟩,⟨(R u93 Z1489 93),Z6030,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6800,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3433,(R Z7640 u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R Z7677 u88 88),(R u65 Z19 65)⟩,⟨(R (R Z721 u80 80) u110 110),(R (R Z4866 u62 62) u126 126),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1529 93),(R Z6124 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6833,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z176,Z3794,Z176,Z176⟩,⟨(R u20 Z1009 20),Z5090,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1799,(R (R Z6316 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7180,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z357,Z4167,Z357,Z357⟩,⟨(R u20 Z1206 20),(R (R Z5471 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6478 u88 88),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u124 Z2975 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z519,Z4568,Z519,Z519⟩,⟨Z1396,(R (R Z5772 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2232,Z6690,Z2232,Z2232⟩,⟨Z3260,(R Z7508 u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,Z7740,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4935 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z6862,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3857,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1107,(R (R Z5136 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1825,(R Z6354 u88 88),Z1825,Z1825⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),Z7259,(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4227,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1304,(R (R Z5540 u62 62) u126 126),Z1304,Z1304⟩,⟨(R u39 Z2037 39),Z6520,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3028 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z551,Z4692,Z551,Z551⟩,⟨(R u20 Z1421 20),Z5966,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2260,Z6755,Z2260,Z2260⟩,⟨(R u120 Z3310 120),Z7556,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),Z4981,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1631 u16 16),Z6224,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2550 113),(R Z6971 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3990,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1143 u88 88),Z5224,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1847,Z6408,Z1847,Z1847⟩,⟨Z2828,Z7314,Z2828,Z2828⟩⟩,⟨⟨Z462,Z4366,Z462,Z462⟩,⟨Z1345,(R (R Z5615 u62 62) u126 126),Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z6574,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3083 124),(R (R Z7457 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z573,Z4754,Z573,Z573⟩,⟨(R u29 Z1468 29),Z5998,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2288 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3373,Z7611,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z993 20),Z5020,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1712,Z6272,Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z7084,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z328,Z4076,Z328,Z328⟩,⟨Z1186,(R (R Z5296 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1864,Z6444,Z1864,Z1864⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7376,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z499,Z4487,Z499,Z499⟩,⟨Z1368,Z5697,Z1368,Z1368⟩,⟨(R Z2185 u110 110),Z6616,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3099 124),(R (R Z7485 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z611,Z4816,Z611,Z611⟩,⟨(R u93 Z1493 93),(R Z6054 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6807,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3439,(R Z7644 u88 88),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,Z7688,(R u65 Z23 65)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z4896 u62 62) u126 126),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R Z1552 u126 126),Z6134,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2490 49),Z6841,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z185,Z3814,Z185,Z185⟩,⟨(R u29 Z1044 29),Z5101,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),(R (R Z6324 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2666 120),(R (R Z7195 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z365,Z4187,Z365,Z365⟩,⟨(R u20 Z1213 20),(R (R Z5497 u62 62) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6486 u88 88),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u124 Z2987 124),(R (R Z7422 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z531,Z4587,Z531,Z531⟩,⟨Z1407,Z5782,Z1407,Z1407⟩,⟨Z2239,Z6724,Z2239,Z2239⟩,⟨Z3274,Z7515,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7747,(R u1 Z42 1)⟩,⟨Z883,Z4955,Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z6186 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6873,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z259,Z3875,Z259,Z259⟩,⟨Z1116,Z5151,Z1116,Z1116⟩,⟨Z1829,Z6362,Z1829,Z1829⟩,⟨(R u120 (R u102 Z2772 102) 120),(R (R Z7298 u16 16) u80 80),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4246 u62 62) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1321,(R (R Z5575 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u120 (R u102 Z2068 102) 120),Z6536,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u124 Z3032 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z557,(R (R Z4704 u62 62) u126 126),Z557,Z557⟩,⟨(R u20 Z1430 20),Z5974,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2271 124),(R Z6767 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3323,(R Z7571 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z962,Z4992,Z962,Z962⟩,⟨(R Z1654 u88 88),Z6242,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),Z7057,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z4012,Z290,Z290⟩,⟨(R Z1147 u88 88),Z5234,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1851,Z6416,Z1851,Z1851⟩,⟨(R u120 Z2868 120),(R Z7332 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z475,(R (R Z4414 u62 62) u126 126),Z475,Z475⟩,⟨Z1350,(R (R Z5641 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2150,Z6584,Z2150,Z2150⟩,⟨(R u124 Z3087 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4770,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1474 29),Z6008,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,Z7622,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z997 20),(R (R Z5045 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1736,Z6288,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z7100,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,Z4094,Z334,Z334⟩,⟨Z1192,(R (R Z5312 u62 62) u126 126),Z1192,Z1192⟩,⟨Z1868,(R Z6454 u88 88),Z1868,Z1868⟩,⟨(R u113 Z2921 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z503,Z4511,Z503,Z503⟩,⟨Z1380,Z5710,Z1380,Z1380⟩,⟨Z2197,Z6630,Z2197,Z2197⟩,⟨(R u124 Z3103 124),(R Z7489 u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z615,Z4825,Z615,Z615⟩,⟨(R u93 Z1497 93),Z6070,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6817,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3460,(R Z7652 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7705,(R u65 Z27 65)⟩,⟨Z768,Z4909,Z768,Z768⟩,⟨(R u29 Z1556 29),Z6142,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6848,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3843,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1076 93),Z5114,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),(R (R Z6334 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R Z7203 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4200,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1255 29),Z5516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1996 39),Z6496,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2999,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z542,(R (R Z4666 u62 62) u126 126),Z542,Z542⟩,⟨Z1411,(R (R Z5852 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2243,Z6735,Z2243,Z2243⟩,⟨(R u124 Z3296 124),Z7524,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,Z7770,(R u65 Z62 65)⟩,⟨Z908,Z4965,Z908,Z908⟩,⟨(R u93 Z1594 93),Z6196,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z275,Z3883,Z275,Z275⟩,⟨Z1127,(R (R Z5185 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1833,Z6378,Z1833,Z1833⟩,⟨(R u39 Z2801 39),(R (R Z7303 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z4314,(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨Z1328,Z5587,Z1328,Z1328⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6544,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3037,(R (R Z7446 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z561,Z4734,Z561,Z561⟩,⟨Z1445,(R Z5982 u88 88),Z1445,Z1445⟩,⟨(R u124 Z2278 124),Z6771,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3328,(R Z7577 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3684,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z983 u84 84),Z5002,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6250,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z294,(R (R Z4041 u62 62) u126 126),Z294,Z294⟩,⟨Z1158,Z5248,Z1158,Z1158⟩,⟨Z1856,Z6424,Z1856,Z1856⟩,⟨(R u120 Z2874 120),(R Z7341 u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z488,Z4426,Z488,Z488⟩,⟨Z1354,Z5653,Z1354,Z1354⟩,⟨Z2156,Z6592,Z2156,Z2156⟩,⟨(R u124 Z3091 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z593,Z4783,Z593,Z593⟩,⟨(R u93 Z1485 93),Z6020,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R Z6794 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3420,(R Z7634 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u20 Z1001 20),Z5059,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u102 Z1751 102),(R (R Z6300 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2613 113),(R Z7110 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4114 u62 62) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1196 u88 88),Z5431,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z6462 u88 88),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z507,Z4528,Z507,Z507⟩,⟨Z1384,Z5733,Z1384,Z1384⟩,⟨(R (R Z2210 u41 41) u47 47),Z6650,(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7495,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4838,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z6102,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u46 Z2449 46),(R Z6821 u88 88),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3465,(R Z7660 u88 88),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3509,(R Z7670 u88 88),(R u1 Z12 1)⟩,⟨Z714,(R (R Z4857 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1508 29),Z6118,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2469,Z6830,Z2469,Z2469⟩⟩,⟨⟨Z163,Z3773,Z163,Z163⟩,⟨(R u20 Z1006 20),Z5072,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1765,(R (R Z6310 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2626,Z7145,Z2626,Z2626⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨(R u20 Z1202 20),(R (R Z5452 u62 62) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u102 Z1963 102),(R Z6472 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7412 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z512,(R (R Z4548 u62 62) u126 126),Z512,Z512⟩,⟨Z1392,Z5746,Z1392,Z1392⟩,⟨Z2223,Z6668,Z2223,Z2223⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7503 u88 88),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7734,(R u65 Z32 65)⟩,⟨Z776,Z4923,Z776,Z776⟩,⟨(R u29 Z1567 29),Z6156,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z6856,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3852,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z5122,Z1095,Z1095⟩,⟨Z1822,(R (R Z6346 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2734,(R Z7237 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z380,Z4212,Z380,Z380⟩,⟨(R u93 Z1292 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),Z6508,(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,⟨(R Z3020 u60 60),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z547,(R (R Z4687 u62 62) u126 126),Z547,Z547⟩,⟨Z1416,Z5956,Z1416,Z1416⟩,⟨Z2251,(R (R Z6749 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7546,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7797,(R u65 Z67 65)⟩,⟨(R Z930 u84 84),Z4978,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1628,Z6210,Z1628,Z1628⟩,⟨(R u49 Z2531 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3976,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1140,(R (R Z5220 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1838,(R Z6402 u88 88),Z1838,Z1838⟩,⟨(R u120 Z2818 120),(R Z7308 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4362 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5610,Z1341,Z1341⟩,⟨(R u109 Z2115 109),Z6564,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3051,(R (R Z7453 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z567,Z4744,Z567,Z567⟩,⟨(R u124 Z1455 124),Z5992,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2284 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3351,Z7596,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z990 20),Z5011,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6262,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 Z309 39),Z4055,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1171,Z5271,Z1171,Z1171⟩,⟨Z1861,Z6436,Z1861,Z1861⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7354,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z496,(R (R Z4463 u62 62) u126 126),Z496,Z496⟩,⟨Z1359,Z5671,Z1359,Z1359⟩,⟨Z2177,Z6606,Z2177,Z2177⟩,⟨(R u124 Z3096 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z605,(R (R Z4811 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1490 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6803,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3434,(R Z7641 u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R Z7684 u88 88),(R u65 Z20 65)⟩,⟨(R Z722 u110 110),Z4867,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1531 93),Z6126,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6838,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z178,Z3799,Z178,Z178⟩,⟨(R u20 Z1010 20),Z5092,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1800,(R (R Z6318 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u120 Z2660 120),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z359,(R (R Z4182 u62 62) u126 126),Z359,Z359⟩,⟨(R u20 Z1207 20),Z5488,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6480 u88 88),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u124 Z2976 124),(R (R Z7419 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z522,(R (R Z4582 u62 62) u126 126),Z522,Z522⟩,⟨Z1400,Z5774,Z1400,Z1400⟩,⟨Z2236,(R (R Z6716 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3261,(R Z7509 u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7741,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4952,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z6863,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1108,Z5143,Z1108,Z1108⟩,⟨Z1826,(R Z6356 u88 88),Z1826,Z1826⟩,⟨(R u120 (R u102 Z2763 102) 120),Z7266,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4231,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1307,(R (R Z5549 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u39 Z2039 39),Z6524,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3029 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z554,(R (R Z4701 u62 62) u126 126),Z554,Z554⟩,⟨(R u20 Z1424 20),Z5968,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2266 u60 60),Z6756,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3318,Z7565,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,Z4986,Z934,Z934⟩,⟨(R Z1632 u16 16),(R (R Z6234 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2551 113),(R Z6975 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z287,Z3994,Z287,Z287⟩,⟨(R Z1144 u88 88),Z5225,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1848,Z6410,Z1848,Z1848⟩,⟨Z2831,(R Z7320 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z471,Z4380,Z471,Z471⟩,⟨Z1347,Z5616,Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z6576,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3084 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z574,Z4757,Z574,Z574⟩,⟨(R u29 Z1469 29),Z6002,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2290,(R (R Z6785 u16 16) u80 80),Z2290,Z2290⟩,⟨Z3375,Z7612,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3729,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z994 20),Z5036,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1733 u38 38),Z6278,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2590 49),Z7086,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,Z4078,Z329,Z329⟩,⟨Z1187,(R (R Z5301 u62 62) u126 126),Z1187,Z1187⟩,⟨Z1865,Z6446,Z1865,Z1865⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7398 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z500,Z4492,Z500,Z500⟩,⟨Z1369,(R (R Z5700 u62 62) u126 126),Z1369,Z1369⟩,⟨(R Z2187 u110 110),Z6622,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3100 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4819,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1494 93),Z6062,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6808,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3451,(R Z7645 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,Z7689,(R u65 Z24 65)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z4903 u62 62) u126 126),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1553,Z6136,Z1553,Z1553⟩,⟨(R u49 Z2491 49),Z6842,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3816,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u29 Z1050 29),Z5103,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1813 u103 103),(R (R Z6326 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z7199 u16 16) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z366,Z4194,Z366,Z366⟩,⟨Z1215,(R (R Z5501 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u39 Z1983 39),(R Z6490 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2988 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z536,Z4651,Z536,Z536⟩,⟨Z1408,(R (R Z5788 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2240,Z6725,Z2240,Z2240⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),Z7516,(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7748,(R u1 Z43 1)⟩,⟨(R u20 Z894 20),Z4960,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1591 93),(R Z6188 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z6877,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,Z3880,Z261,Z261⟩,⟨Z1117,(R (R Z5155 u62 62) u126 126),Z1117,Z1117⟩,⟨Z1830,Z6366,Z1830,Z1830⟩,⟨(R u120 Z2773 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4247 u62 62) u126 126),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1322,(R (R Z5579 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u102 Z2069 102),Z6538,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z3033 124),(R (R Z7443 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z558,(R (R Z4730 u62 62) u126 126),Z558,Z558⟩,⟨Z1440,Z5976,Z1440,Z1440⟩,⟨Z2272,Z6768,Z2272,Z2272⟩,⟨Z3324,(R Z7572 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,Z4995,Z979,Z979⟩,⟨(R Z1655 u80 80),Z6244,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4023,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1148,Z5242,Z1148,Z1148⟩,⟨Z1852,Z6418,Z1852,Z1852⟩,⟨(R u120 Z2869 120),(R Z7334 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z478,(R (R Z4415 u62 62) u126 126),Z478,Z478⟩,⟨Z1351,(R (R Z5645 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2151,Z6586,Z2151,Z2151⟩,⟨(R u124 Z3088 124),(R (R Z7464 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4773,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1477 29),Z6012,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3410,Z7629,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z998 20),(R (R Z5049 u62 62) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1737 u38 38),(R (R Z6294 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2604 113),Z7101,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z4095,Z340,Z340⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨Z1869,(R Z6456 u88 88),Z1869,Z1869⟩,⟨(R u113 Z2927 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z504,Z4514,Z504,Z504⟩,⟨Z1381,(R (R Z5715 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2198,Z6632,Z2198,Z2198⟩,⟨(R u124 Z3104 124),Z7490,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4826,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1498 93),Z6080,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2433 u103 103),(R Z6818 u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3462,(R Z7653 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z7706,(R u65 Z28 65)⟩,⟨(R Z771 u80 80),Z4910,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),Z6144,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6849,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3845,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1077 93),Z5115,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R (R Z6336 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2714 113),Z7204,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4203,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1260 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),Z6498,(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,⟨Z3011,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z543,(R (R Z4667 u62 62) u126 126),Z543,Z543⟩,⟨Z1412,(R (R Z5855 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2244,(R Z6736 u88 88),Z2244,Z2244⟩,⟨(R u124 Z3297 124),Z7530,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,Z7774,(R u65 Z63 65)⟩,⟨Z926,Z4967,Z926,Z926⟩,⟨(R u93 Z1595 93),Z6198,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z6894,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3884,Z276,Z276⟩,⟨Z1128,(R (R Z5192 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1834,Z6382,Z1834,Z1834⟩,⟨(R u39 Z2804 39),(R (R Z7304 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,Z5593,Z1329,Z1329⟩,⟨(R u120 Z2073 120),Z6546,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3038,(R (R Z7447 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z562,Z4736,Z562,Z562⟩,⟨(R u124 Z1446 124),(R Z5984 u88 88),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2280 124),Z6772,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3333,Z7578,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z984 u84 84),Z5005,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1659,Z6252,Z1659,Z1659⟩,⟨Z2574,(R (R Z7073 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z300,(R (R Z4042 u62 62) u126 126),Z300,Z300⟩,⟨Z1164,Z5253,Z1164,Z1164⟩,⟨Z1857,Z6426,Z1857,Z1857⟩,⟨(R u120 Z2877 120),(R Z7342 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z489,Z4442,Z489,Z489⟩,⟨Z1355,Z5658,Z1355,Z1355⟩,⟨Z2164,Z6594,Z2164,Z2164⟩,⟨(R u124 Z3092 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z594,Z4799,Z594,Z594⟩,⟨(R u93 Z1486 93),Z6022,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6795,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,(R Z7635 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3763,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1002 20),Z5060,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1753,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R Z7111 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4115 u62 62) u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1197 u88 88),Z5436,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z1951 102),(R Z6464 u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2939 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z508,Z4530,Z508,Z508⟩,⟨Z1385,(R (R Z5736 u62 62) u126 126),Z1385,Z1385⟩,⟨(R (R Z2211 u41 41) u47 47),Z6652,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z3211,Z7497,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4839,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z6106,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2452,(R Z6822 u88 88),Z2452,Z2452⟩,⟨Z3467,(R Z7661 u88 88),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R Z7671 u88 88),(R u1 Z15 1)⟩,⟨(R (R Z719 u80 80) u110 110),Z4861,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1527 93),Z6120,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z6831,Z2478,Z2478⟩⟩,⟨⟨Z172,Z3774,Z172,Z172⟩,⟨(R u20 Z1007 20),Z5088,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u39 Z1770 39),(R (R Z6312 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2628,Z7151,Z2628,Z2628⟩⟩,⟨⟨Z354,Z4152,Z354,Z354⟩,⟨Z1203,Z5459,Z1203,Z1203⟩,⟨(R u102 Z1966 102),(R Z6474 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2970 u60 60),(R (R Z7415 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z516,Z4551,Z516,Z516⟩,⟨Z1394,(R (R Z5752 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2224,Z6676,Z2224,Z2224⟩,⟨Z3258,(R Z7505 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7735,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4926,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z6162,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z6857,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R (R Z5125 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1823,(R (R Z6348 u16 16) u80 80),Z1823,Z1823⟩,⟨(R (R Z2757 u38 38) u56 56),Z7240,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z386,Z4215,Z386,Z386⟩,⟨(R u93 Z1293 93),Z5531,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z6512,Z2030,Z2030⟩,⟨(R Z3023 u60 60),(R (R (R Z7433 u16 16) u80 80) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z548,(R (R Z4688 u62 62) u126 126),Z548,Z548⟩,⟨(R u20 Z1418 20),Z5960,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2253,Z6750,Z2253,Z2253⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7551,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z7802,(R u65 Z68 65)⟩,⟨(R Z931 u84 84),Z4979,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1629 u16 16),Z6212,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2532 49),(R Z6947 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z284,Z3982,Z284,Z284⟩,⟨Z1141,Z5221,Z1141,Z1141⟩,⟨Z1840,(R Z6404 u88 88),Z1840,Z1840⟩,⟨(R u120 Z2820 120),Z7309,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z455,(R (R Z4363 u62 62) u126 126),Z455,Z455⟩,⟨Z1342,Z5611,Z1342,Z1342⟩,⟨(R u109 Z2116 109),Z6570,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z568,(R (R Z4749 u62 62) u126 126),Z568,Z568⟩,⟨(R u124 Z1458 124),Z5994,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2285 124),(R (R Z6782 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3352,Z7604,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z991 20),Z5014,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6268,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 Z310 39),Z4056,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1172,(R (R Z5275 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1862,Z6440,Z1862,Z1862⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7362,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z497,(R (R Z4464 u62 62) u126 126),Z497,Z497⟩,⟨Z1360,(R (R Z5691 u62 62) u126 126),Z1360,Z1360⟩,⟨(R Z2183 u110 110),Z6608,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 Z3097 124),(R (R Z7482 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z606,Z4814,Z606,Z606⟩,⟨(R u93 Z1491 93),Z6046,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6805,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3436,(R Z7642 u88 88),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R Z7686 u88 88),(R u65 Z21 65)⟩,⟨Z724,(R (R Z4887 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1532 93),Z6128,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6839,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z180,Z3811,Z180,Z180⟩,⟨(R u20 Z1015 20),Z5096,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1801,(R (R Z6320 u16 16) u80 80),Z1801,Z1801⟩,⟨(R u124 Z2662 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z360,(R (R Z4183 u62 62) u126 126),Z360,Z360⟩,⟨Z1209,Z5489,Z1209,Z1209⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6482 u88 88),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2982,(R (R Z7420 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z524,(R (R Z4583 u62 62) u126 126),Z524,Z524⟩,⟨Z1402,(R (R Z5777 u62 62) u126 126),Z1402,Z1402⟩,⟨Z2237,Z6718,Z2237,Z2237⟩,⟨Z3263,(R Z7510 u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7742,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4953,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z6178,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z6866,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1111,(R (R Z5146 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1827,Z6358,Z1827,Z1827⟩,⟨(R u120 Z2764 120),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4232,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1310,Z5550,Z1310,Z1310⟩,⟨Z2048,Z6526,Z2048,Z2048⟩,⟨(R u124 Z3030 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z555,(R (R Z4702 u62 62) u126 126),Z555,Z555⟩,⟨Z1425,(R (R Z5970 u16 16) u80 80),Z1425,Z1425⟩,⟨(R Z2268 u60 60),Z6758,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3319,(R Z7567 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3644,Z87,Z87⟩,⟨Z936,(R (R Z4989 u62 62) u126 126),Z936,Z936⟩,⟨Z1645,(R (R Z6236 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u113 Z2552 113),Z6984,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3996,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1145 u88 88),Z5230,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1849,Z6412,Z1849,Z1849⟩,⟨(R Z2839 u103 103),Z7321,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z472,Z4395,Z472,Z472⟩,⟨Z1348,(R (R Z5636 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2133,Z6578,Z2133,Z2133⟩,⟨(R u124 Z3085 124),(R (R Z7460 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z579,(R (R Z4766 u62 62) u126 126),Z579,Z579⟩,⟨(R u29 Z1470 29),Z6004,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,Z7614,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3732,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z995 20),(R (R Z5040 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1734 u38 38),Z6280,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2591 49),Z7088,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,⟨Z1190,(R (R Z5305 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1866,(R Z6450 u88 88),Z1866,Z1866⟩,⟨Z2893,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z501,(R (R Z4506 u62 62) u126 126),Z501,Z501⟩,⟨Z1370,Z5701,Z1370,Z1370⟩,⟨(R Z2188 u110 110),Z6626,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 Z3101 124),(R (R Z7487 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4821,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1495 93),Z6066,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6811,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3452,(R Z7646 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7690,(R u65 Z25 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4904,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1554 29),Z6138,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z6846,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨(R u29 Z1051 29),Z5109,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1814 u103 103),(R (R Z6328 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2681,(R (R Z7200 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z369,Z4198,Z369,Z369⟩,⟨(R u20 Z1218 20),Z5502,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z1984 39),(R Z6492 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2992,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z539,Z4652,Z539,Z539⟩,⟨Z1409,(R (R Z5841 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2241,Z6730,Z2241,Z2241⟩,⟨(R (R Z3288 u56 56) u62 62),Z7521,(R (R Z3288 u56 56) u62 62),(R (R Z3288 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7753,(R u1 Z44 1)⟩,⟨Z900,Z4961,Z900,Z900⟩,⟨(R u93 Z1592 93),Z6190,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z6880,Z2522,Z2522⟩⟩,⟨⟨(R Z270 u38 38),Z3881,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1118,(R (R Z5176 u62 62) u126 126),Z1118,Z1118⟩,⟨Z1831,Z6368,Z1831,Z1831⟩,⟨(R u120 (R u102 Z2776 102) 120),(R (R Z7301 u16 16) u80 80),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z406,(R (R Z4248 u62 62) u126 126),Z406,Z406⟩,⟨Z1323,Z5580,Z1323,Z1323⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6540,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u124 Z3034 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z559,(R (R Z4731 u62 62) u126 126),Z559,Z559⟩,⟨Z1442,Z5978,Z1442,Z1442⟩,⟨(R u124 Z2274 124),Z6769,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3325,(R Z7575 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,Z4997,Z980,Z980⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6246 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4027,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1154,(R (R Z5245 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1853,Z6420,Z1853,Z1853⟩,⟨(R u120 Z2871 120),(R Z7336 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z483,(R (R Z4416 u62 62) u126 126),Z483,Z483⟩,⟨Z1352,Z5646,Z1352,Z1352⟩,⟨Z2152,Z6588,Z2152,Z2152⟩,⟨(R u124 Z3089 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4774,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6014,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2322 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,Z7631,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z999 20),(R (R Z5056 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u102 Z1749 102),(R (R Z6296 u16 16) u80 80),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2605 113),Z7106,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z4096,Z343,Z343⟩,⟨Z1194,Z5426,Z1194,Z1194⟩,⟨Z1870,(R Z6458 u88 88),Z1870,Z1870⟩,⟨(R u113 Z2928 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,Z4516,Z505,Z505⟩,⟨Z1382,Z5716,Z1382,Z1382⟩,⟨Z2199,Z6636,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7492,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),Z4828,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1499 93),Z6082,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z6819 u88 88),Z2435,Z2435⟩,⟨Z3463,(R Z7654 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,Z7712,(R u65 Z29 65)⟩,⟨(R Z772 u80 80),Z4911,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z6146,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3847,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1082 93),Z5116,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,(R (R Z6340 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2719 113),Z7226,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4207,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1281 93),Z5521,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),Z6500,(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,⟨Z3012,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z544,(R (R Z4668 u62 62) u126 126),Z544,Z544⟩,⟨Z1413,Z5856,Z1413,Z1413⟩,⟨Z2246,Z6741,Z2246,Z2246⟩,⟨(R u120 Z3298 120),Z7532,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7775,(R u65 Z64 65)⟩,⟨Z927,Z4968,Z927,Z927⟩,⟨Z1606,Z6200,Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3885,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1131,Z5208,Z1131,Z1131⟩,⟨Z1835,Z6386,Z1835,Z1835⟩,⟨(R u39 Z2807 39),(R (R Z7305 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4322,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,(R (R Z5596 u62 62) u126 126),Z1330,Z1330⟩,⟨(R u120 Z2075 120),Z6548,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3042,(R (R Z7450 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z563,Z4737,Z563,Z563⟩,⟨(R u124 Z1449 124),Z5986,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2281,Z6773,Z2281,Z2281⟩,⟨Z3335,Z7582,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z985 u84 84),Z5006,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6256,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R (R Z7074 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z4043 u62 62) u126 126),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1167,(R (R Z5256 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1858,Z6428,Z1858,Z1858⟩,⟨(R u120 Z2878 120),Z7344,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z491,Z4443,Z491,Z491⟩,⟨Z1356,(R (R Z5661 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2170,Z6596,Z2170,Z2170⟩,⟨(R u124 Z3093 124),(R (R Z7473 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z599,Z4802,Z599,Z599⟩,⟨(R u93 Z1487 93),Z6024,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6797,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3430,(R Z7636 u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z159,Z3764,Z159,Z159⟩,⟨(R u20 Z1003 20),Z5061,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u102 Z1755 102),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2615 113),(R Z7112 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4116 u62 62) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1198 u88 88),(R (R Z5441 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z1956 102),(R Z6466 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2942,(R (R Z7409 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z509,Z4534,Z509,Z509⟩,⟨Z1388,Z5738,Z1388,Z1388⟩,⟨(R (R Z2212 u41 41) u47 47),Z6656,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3216,Z7498,Z3216,Z3216⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4844,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z6108,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2460 u16 16) u47 47),(R Z6823 u88 88),(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,⟨Z3495,(R Z7666 u88 88),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32092 ok32092)
