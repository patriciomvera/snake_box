import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s17641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95663954690094) (lf 57349) (lf 57349)) (node (lf 135802102669463) (lf 1130522266074546232) (lf 135802102669463) (lf 135802102669463)) (lf 7449944167) (lf 734173611149213724)) (node (node (lf 117110136348821) (lf 639052) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091053) (lf 675621311187435540) (lf 16980091053) (lf 16980091053)) (lf 9224480056519836713138) (lf 1144008874291871788)) (node (node (lf 1368227) (lf 91269867290636) (lf 1368227) (lf 1368227)) (lf 12322920488879339945998) (lf 8523849825) (lf 783718704608559132)) (node (node (lf 129754989961386) (lf 828747553654112278) (lf 129754989961386) (lf 129754989961386)) (lf 6510321693) (lf 3350935) (lf 138549069316126))) (node (node (node (lf 872488965) (lf 105565196386356) (lf 872488965) (lf 872488965)) (node (lf 106115288719541) (lf 1130533261996294212) (lf 106115288719541) (lf 106115288719541)) (lf 16577781927) (lf 878296495940796446)) (node (node (lf 118208171532423) (lf 14227865684) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292335) (lf 9076861034940148318264) (lf 12819292335) (lf 12819292335)) (lf 69826975260759) (lf 98966985867316)) (node (node (lf 8412526040113757855906) (lf 138005084798988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 134704738771141) (lf 3293449) (lf 9371810766343270563868)) (node (node (lf 104465350082726) (lf 90170355744804) (lf 104465350082726) (lf 104465350082726)) (lf 8523604055) (lf 3457357) (lf 100066833203254))) (node (node (node (lf 2617319431) (lf 864791190456238134) (lf 2617319431) (lf 2617319431)) (node (lf 1548467) (lf 1044953871208480856) (lf 1548467) (lf 1548467)) (lf 15906726059) (lf 94569274826796)) (node (node (lf 1261056277933621256) (lf 85222083428360) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 1663171) (lf 16577896665) (lf 12215148598)) (node (node (lf 8486322021408760414342) (lf 129752774836238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8191327264458147414166) (lf 3440927) (lf 774711505488019486)) (node (node (lf 31339638579221) (lf 1130512369261789222) (lf 31339638579221) (lf 31339638579221)) (lf 1876163) (lf 3408225) (lf 1144052855092527228))) (node (node (node (lf 9887797121270128132100) (lf 105559559340096) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575901) (lf 1130534364192292972) (lf 4362575901) (lf 4362575901)) (lf 1957999) (lf 139649252352126)) (node (node (lf 1302559) (lf 138004279394312) (lf 1302559) (lf 1302559)) (lf 1908935) (lf 2056435) (lf 1144030864524427348)) (node (node (lf 15772016811) (lf 882790749048438804) (lf 15772016811) (lf 15772016811)) (lf 1827037) (lf 3178801) (lf 819742000042917918)) (node (node (lf 6936804533563976614036) (lf 138001997414448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315693637) (lf 3285391) (lf 1144008871808434220)))) (node (node (node (node (lf 1106053) (lf 116559910174766) (lf 1106053) (lf 1106053)) (node (lf 135801968320663) (lf 1130534360702631992) (lf 135801968320663) (lf 135801968320663)) (lf 7986864231) (lf 783715955829489692)) (node (node (lf 954862087049461892) (lf 14362001484) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592303) (lf 1071938082557001748) (lf 4362592303) (lf 4362592303)) (lf 16980549875) (lf 864786796906020910)) (node (node (lf 10773132750418740527108) (lf 138001057775628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16309215443) (lf 3162371) (lf 774704902915325980)) (node (node (lf 26941189349391) (lf 891797948437413910) (lf 26941189349391) (lf 26941189349391)) (lf 8389369933) (lf 3547567) (lf 94569274900524))) (node (node (node (lf 2483134469) (lf 1144013269854961716) (lf 2483134469) (lf 2483134469)) (node (lf 12416639145) (lf 1107993270875504708) (lf 12416639145) (lf 12416639145)) (lf 197919140266084) (lf 864780749256523806)) (node (node (lf 963870385950048390) (lf 138552827412566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 9076861061328427384936) (lf 17114325167) (lf 17114325167)) (lf 16577880279) (lf 98966986031156)) (node (node (lf 1368103) (lf 85222217662478) (lf 1368103) (lf 1368103)) (lf 9003002018649834406084) (lf 3162383) (lf 1134992876326453276)) (node (node (lf 35737416622125) (lf 1130512369127571492) (lf 35737416622125) (lf 35737416622125)) (lf 8523603999) (lf 3424597) (lf 12886278208))) (node (node (node (lf 4764917767) (lf 12214435894) (lf 4764917767) (lf 4764917767)) (node (lf 1564851) (lf 1071975468972752984) (lf 1564851) (lf 1564851)) (lf 68726792233005) (lf 107214464679988)) (node (node (lf 1286299) (lf 91269867290632) (lf 1286299) (lf 1286299)) (lf 11953940565910645915652) (lf 16443580601) (lf 954868685058244672)) (node (node (lf 128105521160359) (lf 135250333057038) (lf 128105521160359) (lf 128105521160359)) (lf 9076798001593970114710) (lf 3178789) (lf 7895981169550786134046)) (node (node (lf 64324987297813) (lf 1062940781927301158) (lf 64324987297813) (lf 64324987297813)) (lf 1892547) (lf 3539297) (lf 783720898397323308))) (node (node (node (lf 9961593105863866925062) (lf 12885540928) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8389107765) (lf 1130538762238869612) (lf 8389107765) (lf 8389107765)) (lf 140203773485231) (lf 810742495423397932)) (node (node (lf 10551960982613777399822) (lf 138004682096648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 15638143173) (lf 1139548161054703836) (lf 138549404860512)) (node (node (lf 26941055082509) (lf 972862741596012564) (lf 26941055082509) (lf 26941055082509)) (lf 1827027) (lf 3375413) (lf 105563719991326)) (node (node (lf 9002857885867424645268) (lf 138004279394352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6778560549) (lf 3277175) (lf 116559775957036)))) (node (node (node (node (lf 1204359) (lf 138550143057966) (lf 1204359) (lf 1204359)) (node (lf 9076626847213796245654) (lf 1130538758749208632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6912794663) (lf 954870333855924252)) (node (node (lf 2080563219) (lf 1144052852273938508) (lf 2080563219) (lf 2080563219)) (node (lf 8523341879) (lf 9076861015148939018260) (lf 8523341879) (lf 8523341879)) (lf 16980549845) (lf 954858789453594670)) (node (node (lf 95119098552453) (lf 118757658394636) (lf 95119098552453) (lf 95119098552453)) (lf 64327135158341) (lf 3293443) (lf 95667980976156)) (node (node (lf 61026184060943) (lf 1044920335768289302) (lf 61026184060943) (lf 61026184060943)) (lf 14832803997) (lf 3260741) (lf 810743601713020974))) (node (node (node (lf 4630814725) (lf 9371900851529957670964) (lf 4630814725) (lf 4630814725)) (node (lf 12953526441) (lf 1044943975603830854) (lf 12953526441) (lf 12953526441)) (lf 24160051300) (lf 954870333990141982)) (node (node (lf 5972877333) (lf 139654889193596) (lf 5972877333) (lf 5972877333)) (lf 11806208975238779568176) (lf 17114783927) (lf 1135014320561684532)) (node (node (lf 100617059377319) (lf 16844718094) (lf 100617059377319) (lf 100617059377319)) (lf 1761367) (lf 3375389) (lf 7896161312436369653788)) (node (node (lf 1466419) (lf 1071946881670430756) (lf 1466419) (lf 1466419)) (lf 139652943757470) (lf 3539287) (lf 116559507619924))) (node (node (node (lf 13356032135) (lf 9371900852629469298742) (lf 13356032135) (lf 13356032135)) (node (lf 1466539) (lf 1062977065811017832) (lf 1466539) (lf 1466539)) (lf 139104127639725) (lf 11275624524)) (node (node (lf 1286173) (lf 101165472088072) (lf 1286173) (lf 1286173)) (lf 12027736546106338197510) (lf 135256306548920) (lf 1144019869408149568)) (node (node (lf 127554691580068) (lf 738675560972320788) (lf 127554691580068) (lf 127554691580068)) (lf 6510288983) (lf 3162407) (lf 783713201815928862)) (node (node (lf 93091568007182266614972436) (lf 1130537658029604902) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1925283) (lf 3211625) (lf 9371756731943835041836))) (node (node (node (lf 14161191059) (lf 9371900858127027437632) (lf 14161191059) (lf 14161191059)) (node (lf 12953559221) (lf 1130538762775740532) (lf 12953559221) (lf 12953559221)) (lf 139654017663150) (lf 107213927055404)) (node (node (lf 1302685) (lf 138005219033096) (lf 1302685) (lf 1302685)) (lf 128656485138570) (lf 2089087) (lf 17046986878)) (node (node (lf 90671650296583557193433100) (lf 1062934734143586324) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1728667) (lf 3408183) (lf 1144001175227039774)) (node (node (lf 65424633159703) (lf 134150821412912) (lf 65424633159703) (lf 65424633159703)) (lf 15638241445) (lf 3391869) (lf 139649520484396)))) (node (node (node (node (lf 1335443) (lf 100067638165556) (lf 1335443) (lf 1335443)) (node (lf 35737953558581) (lf 1130522266879852612) (lf 35737953558581) (lf 35737953558581)) (lf 16577847527) (lf 1144003926019784732)) (node (node (lf 5838921751) (lf 786510) (lf 5838921751) (lf 5838921751)) (node (lf 12953575607) (lf 9076861016248450646038) (lf 12953575607) (lf 12953575607)) (lf 139104664461493) (lf 1135014320159031342)) (node (node (lf 99517413499013) (lf 129752774836236) (lf 99517413499013) (lf 99517413499013)) (lf 102762089264516544363790356) (lf 3547567) (lf 100066027552796)) (node (node (lf 91277957943850287122169870) (lf 1071941933532561430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6510338127) (lf 3211591) (lf 95668786692142))) (node (node (node (lf 107763146588293) (lf 138550545711156) (lf 107763146588293) (lf 107763146588293)) (node (lf 1007679) (lf 1071965573368102982) (lf 1007679) (lf 1007679)) (lf 1908905) (lf 13087522846)) (node (node (lf 5972860937) (lf 10401972232) (lf 5972860937) (lf 5972860937)) (lf 565315) (lf 140204310421687) (lf 100066497511478)) (node (node (lf 100617059360903) (lf 108862053597198) (lf 100617059360903) (lf 100617059360903)) (lf 65426780905495) (lf 3490077) (lf 117658213859356)) (node (node (lf 16308953267) (lf 1130504672680280102) (lf 16308953267) (lf 16308953267)) (lf 843811) (lf 3473755) (lf 138549740404832))) (node (node (node (lf 1006739467) (lf 138550679928886) (lf 1006739467) (lf 1006739467)) (node (lf 2056347) (lf 1099005862830047336) (lf 2056347) (lf 2056347)) (lf 130307833233580) (lf 1376291)) (node (node (lf 10478164998020038606868) (lf 108862053597192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1035945575395639430) (lf 1024123) (lf 963886881576763476)) (node (node (lf 3154485291) (lf 137998641790996) (lf 3154485291) (lf 3154485291)) (lf 1777877) (lf 3326247) (lf 98966650126366)) (node (node (lf 134702591025317) (lf 138001057775664) (lf 134702591025317) (lf 134702591025317)) (lf 7315726437) (lf 3195245) (lf 9371810775139363586092))) (node (node (node (lf 3557007381) (lf 12885688384) (lf 3557007381) (lf 3557007381)) (node (lf 12685058221) (lf 1108015258624950284) (lf 12685058221) (lf 12685058221)) (lf 7986913395) (lf 94568939520044)) (node (node (lf 12886196380) (lf 137998641561612) (lf 12886196380) (lf 12886196380)) (lf 43435743043599) (lf 1148555360443678910) (lf 711654509474201628)) (node (node (lf 130304812884133) (lf 1130538756333289492) (lf 130304812884133) (lf 130304812884133)) (lf 1810525) (lf 3359035) (lf 963857188119035934)) (node (node (lf 93696104703966975552176150) (lf 882806692436803640) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16443547845) (lf 3359103) (lf 9371765740242601426990))))) (node (node (node (node (node (lf 155653) (lf 11677564974) (lf 155653) (lf 155653)) (node (lf 100617327796375) (lf 1130531062167699512) (lf 100617327796375) (lf 100617327796375)) (lf 7986815079) (lf 92369916755996)) (node (node (lf 810733704834072708) (lf 963886874261880908) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091037) (lf 6789077440436839301140) (lf 16980091037) (lf 16980091037)) (lf 2007157) (lf 810743601377476654)) (node (node (lf 1400995) (lf 137999849668620) (lf 1400995) (lf 1400995)) (lf 100949364644899552838074382) (lf 8523849793) (lf 92369446502428)) (node (node (lf 129754989961380) (lf 1130504671606538262) (lf 129754989961380) (lf 129754989961380)) (lf 6241820749) (lf 3375425) (lf 139648580960286))) (node (node (node (lf 1409359877) (lf 954862082686812212) (lf 1409359877) (lf 1409359877)) (node (lf 12416639157) (lf 1071964473856475204) (lf 12416639157) (lf 12416639157)) (lf 15503777959) (lf 783715955963707422)) (node (node (lf 819742003734659206) (lf 138552693194836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 9076861041537218084932) (lf 12819292319) (lf 12819292319)) (lf 69826975031351) (lf 107214463926324)) (node (node (lf 8412490009117514285188) (lf 135250333057036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 119311307415701) (lf 3326217) (lf 954848888547278876)) (node (node (lf 1071961176664260774) (lf 828752501791981604) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6376054815) (lf 3359055) (lf 1135007172930797622))) (node (node (node (lf 4764803079) (lf 105565330604086) (lf 4764803079) (lf 4764803079)) (node (lf 1548459) (lf 1130531064315183192) (lf 1548459) (lf 1548459)) (lf 9224444023324234301610) (lf 95668786282531)) (node (node (lf 1269787) (lf 85222217662472) (lf 1269787) (lf 1269787)) (lf 1728707) (lf 16577798329) (lf 13087719478)) (node (node (lf 8486322024707295297670) (lf 130852286480398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9076798002144061571222) (lf 3473695) (lf 92369580720158)) (node (node (lf 64324987412517) (lf 1130522264866586662) (lf 64324987412517) (lf 64324987412517)) (lf 1876131) (lf 3440993) (lf 6641611587432091074604))) (node (node (node (lf 25840603750407) (lf 12885524544) (lf 25840603750407) (lf 25840603750407)) (node (lf 8389140541) (lf 1099008061853302892) (lf 8389140541) (lf 8389140541)) (lf 69826438291503) (lf 783720904101576748)) (node (node (lf 10551816850382935736334) (lf 129752774836232) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 15638143175) (lf 2056427) (lf 14362894422)) (node (node (lf 1417261) (lf 1130511268542185492) (lf 1417261) (lf 1417261)) (lf 1810643) (lf 3211569) (lf 100066161770526)) (node (node (lf 9002857885867424759972) (lf 118757658394672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7315693605) (lf 3482023) (lf 963864884029276204)))) (node (node (node (node (lf 1204357) (lf 963865984212058158) (lf 1204357) (lf 1204357)) (node (lf 7010591510958326464662) (lf 1098979474550980664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449927751) (lf 810737553593761820)) (node (node (lf 7822230220957683957892) (lf 786508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592287) (lf 8781478922788425629716) (lf 4362592287) (lf 4362592287)) (lf 16443662517) (lf 878307492130979886)) (node (node (lf 10773348923200854310916) (lf 107762541953036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14430134419) (lf 3187075) (lf 94568469331996)) (node (node (lf 34637904994343) (lf 1130512368188047382) (lf 34637904994343) (lf 34637904994343)) (lf 6241755165) (lf 3178821) (lf 94569274916908))) (node (node (node (lf 4630618117) (lf 7896161325630509187124) (lf 4630618117) (lf 4630618117)) (node (lf 106115288703145) (lf 1130538759554515012) (lf 106115288703145) (lf 106115288703145)) (lf 197919140266084) (lf 89620801486878)) (node (node (lf 963870386419851398) (lf 139652339056726) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325151) (lf 9076870070726705397868) (lf 17114325151) (lf 17114325151)) (lf 16577880247) (lf 12080930868)) (node (node (lf 10846928735012479320070) (lf 90170355646478) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8117540287063797563540) (lf 3244303) (lf 1144000075715411996)) (node (node (lf 1369129474381430828) (lf 972867689868099620) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 17114587351) (lf 3539285) (lf 1135012670488936512))) (node (node (node (lf 4765048839) (lf 1144014369366573110) (lf 4765048839) (lf 4765048839)) (node (lf 1564843) (lf 1130534362850115672) (lf 1564843) (lf 1564843)) (lf 13429720636300764741676) (lf 100066832859171)) (node (node (lf 1302683) (lf 137999849668616) (lf 1302683) (lf 1302683)) (lf 14295801989) (lf 16443449529) (lf 12886237248)) (node (node (lf 128105521160357) (lf 698140415546802196) (lf 128105521160357) (lf 128105521160357)) (lf 1777753) (lf 3195173) (lf 94568603549726)) (node (node (lf 93089501971846011145191444) (lf 1071947981182058534) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1892515) (lf 3162467) (lf 95669054717996))) (node (node (node (lf 1543675923) (lf 7896161332227578953792) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 1130537662861443182) (lf 4094009373) (lf 4094009373)) (lf 140203773452463) (lf 878300894926897196)) (node (node (lf 86441664369572064459407374) (lf 134150821412872) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1908953) (lf 1139548161054703804) (lf 139648916504672)) (node (node (lf 59926672416805) (lf 1130522263658627092) (lf 59926672416805) (lf 59926672416805)) (lf 2056415) (lf 3391797) (lf 954849988058906654)) (node (node (lf 1499191) (lf 129752774836272) (lf 1499191) (lf 1499191)) (lf 15906709733) (lf 3449251) (lf 117659287601196)))) (node (node (node (node (lf 1335431) (lf 139649654702126) (lf 1335431) (lf 1335431)) (node (lf 9076653869361651826838) (lf 891820488761327684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040927463) (lf 89620667432988)) (node (node (lf 2080563207) (lf 14227767374) (lf 2080563207) (lf 2080563207)) (node (lf 4228243487) (lf 828744798566744086) (lf 4228243487) (lf 4228243487)) (lf 16980549813) (lf 95668451147822)) (node (node (lf 99517145063557) (lf 138003205521420) (lf 99517145063557) (lf 99517145063557)) (lf 64327403610181) (lf 3449251) (lf 810733699934355484)) (node (node (lf 25841409253391) (lf 1130531059885998102) (lf 25841409253391) (lf 25841409253391)) (lf 16980353181) (lf 3293509) (lf 819750800967778350))) (node (node (node (lf 11074183301) (lf 963869282746941492) (lf 11074183301) (lf 11074183301)) (node (lf 516157) (lf 1130531063107223622) (lf 516157) (lf 516157)) (lf 1908967) (lf 963859941058854942)) (node (node (lf 3825393673) (lf 10402881548) (lf 3825393673) (lf 3825393673)) (lf 12953575609) (lf 16577781975) (lf 1144013272338382900)) (node (node (lf 96218610196615) (lf 101165472088078) (lf 96218610196615) (lf 96218610196615)) (lf 65426915254343) (lf 3391773) (lf 954848889352650780)) (node (node (lf 3691421747) (lf 91269867372582) (lf 3691421747) (lf 3691421747)) (lf 1585320401457348696) (lf 3359067) (lf 14362673238))) (node (node (node (lf 108862792450183) (lf 963870382258569270) (lf 108862792450183) (lf 108862792450183)) (node (lf 1466523) (lf 1130533264412213352) (lf 1466523) (lf 1466523)) (lf 139104127590573) (lf 116561320149076)) (node (node (lf 51129237020685) (lf 138001057775624) (lf 51129237020685) (lf 51129237020685)) (lf 12027736550504384708614) (lf 1108019664322756792) (lf 1144021520621748288)) (node (node (lf 127555698237606) (lf 747682760227078164) (lf 127555698237606) (lf 127555698237606)) (lf 6510288981) (lf 3211559) (lf 783713203023888414)) (node (node (lf 93091568025196665124454420) (lf 1107976778201088038) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1990819) (lf 3228009) (lf 100067101294636))) (node (node (node (lf 12013723795) (lf 963875879816708160) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 1108015258624950280) (lf 12953559213) (lf 12953559213)) (lf 139654017630382) (lf 94568939372588)) (node (node (lf 12953313437) (lf 10401988620) (lf 12953313437) (lf 12953313437)) (lf 42336231399437) (lf 8523800687) (lf 17047249022)) (node (node (lf 90673421238059478307651596) (lf 1130533258775068692) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 2056395) (lf 3424567) (lf 10603839518)) (node (node (lf 93694038668630720082395158) (lf 138005084799024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16443613413) (lf 3416479) (lf 98967723868206)))) (node (node (node (node (lf 1597587) (lf 9371765743541136310324) (lf 1597587) (lf 1597587)) (node (lf 3825655861) (lf 1044942876092203076) (lf 3825655861) (lf 3825655861)) (lf 16040911047) (lf 92369916772382)) (node (node (lf 47830836371475) (lf 16912449614) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575599) (lf 9076861023945032040484) (lf 12953575599) (lf 12953575599)) (lf 139104664330421) (lf 1144009973803499566)) (node (node (lf 125906229502117) (lf 130852286480396) (lf 125906229502117) (lf 125906229502117)) (lf 102762974726248130400632852) (lf 3178761) (lf 9371765730346996776988)) (node (node (lf 91277957943849737030778894) (lf 1098963531296833558) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8523620447) (lf 3227975) (lf 11678318638))) (node (node (node (lf 1105927) (lf 139650057355316) (lf 1105927) (lf 1105927)) (node (lf 417835) (lf 1130534361642156102) (lf 417835) (lf 417835)) (lf 7449976939) (lf 1134996726899245086)) (node (node (lf 5973155861) (lf 16844423176) (lf 5973155861) (lf 5973155861)) (lf 581699) (lf 140204310192311) (lf 954863187500105782)) (node (node (lf 127005338427527) (lf 118757658394638) (lf 127005338427527) (lf 127005338427527)) (lf 103367511432038939215151126) (lf 3522845) (lf 10469769244)) (node (node (lf 8929043885775664726162) (lf 882796796832153638) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 106994141370981130044981282) (lf 3539291) (lf 139649252048992))) (node (node (node (lf 24740957888517) (lf 139650191573046) (lf 24740957888517) (lf 24740957888517)) (node (lf 9224227824150015983770) (lf 1130537662458789992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 138554371817644) (lf 1376419)) (node (node (lf 10478164998020038606860) (lf 138001997414408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1630405) (lf 1040507) (lf 116559172075604)) (node (node (lf 11745468587) (lf 828747553519894548) (lf 11745468587) (lf 11745468587)) (lf 761939) (lf 3457325) (lf 9371756724247253647390)) (node (node (lf 134702591025301) (lf 107762541953072) (lf 134702591025301) (lf 134702591025301)) (lf 7852597349) (lf 3244397) (lf 94563235102764))) (node (node (node (lf 5704491029) (lf 1144019866924875840) (lf 5704491029) (lf 5704491029)) (node (lf 12685058205) (lf 828743699054886926) (lf 12685058205) (lf 12685058205)) (lf 16577896691) (lf 11544059948)) (node (node (lf 303139) (lf 85222217662476) (lf 303139) (lf 303139)) (lf 52232104501263) (lf 1148555360443547838) (lf 86871887822876)) (node (node (lf 103365704237220) (lf 738675561106538518) (lf 103365704237220) (lf 103365704237220)) (lf 6510321749) (lf 3391803) (lf 117658348077086)) (node (node (lf 93696104730989123407757334) (lf 1130511270958104632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443547813) (lf 3383707) (lf 864786791067549742))))) (node (node (node (node (node (lf 548871) (lf 95663954706478) (lf 548871) (lf 548871)) (node (lf 135801968418983) (lf 1062950677531951160) (lf 135801968418983) (lf 135801968418983)) (lf 7047274567) (lf 107213659275292)) (node (node (lf 954848892909928580) (lf 14227767372) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 6789140490831622602772) (lf 1564735) (lf 1564735)) (lf 68727329169461) (lf 819750800632234030)) (node (node (lf 1466531) (lf 10402267148) (lf 1466531) (lf 1466531)) (lf 5839167571) (lf 8523620417) (lf 11275567132)) (node (node (lf 1433647) (lf 882790749182656534) (lf 1433647) (lf 1433647)) (lf 8389369941) (lf 3408193) (lf 9372080983420424912926))) (node (node (node (lf 2483101701) (lf 12080218164) (lf 2483101701) (lf 2483101701)) (node (lf 106115288719529) (lf 1130534361507938372) (lf 106115288719529) (lf 106115288719529)) (lf 1908841) (lf 810737553727979550)) (node (node (lf 963857191810515078) (lf 139652204838996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325175) (lf 9076861042636729712710) (lf 17114325175) (lf 17114325175)) (lf 13798700558169410289718) (lf 107214463942708)) (node (node (lf 8412526037914533249156) (lf 138005219033100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 134704738771093) (lf 3195149) (lf 963856087936237596)) (node (node (lf 130854635823274) (lf 882795697320525860) (lf 130854635823274) (lf 130854635823274)) (lf 8523604047) (lf 3457359) (lf 954868685393788992))) (node (node (node (lf 2617368583) (lf 9371810780636921724982) (lf 2617368583) (lf 2617368583)) (node (lf 1548443) (lf 1062968269717995608) (lf 1548443) (lf 1548443)) (lf 1941613) (lf 107214062026798)) (node (node (lf 237595) (lf 137998775795720) (lf 237595) (lf 237595)) (lf 1613893) (lf 16577667257) (lf 1135007172595253302)) (node (node (lf 101716168335525) (lf 138004682096654) (lf 101716168335525) (lf 101716168335525)) (lf 9076770979996205891734) (lf 3490079) (lf 11275583518)) (node (node (lf 31339638464533) (lf 1044926383417786406) (lf 31339638464533) (lf 31339638464533)) (lf 1925351) (lf 3490145) (lf 6715398563727063498796))) (node (node (node (lf 43433863667727) (lf 954868679756595264) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074925) (lf 1130537662727225452) (lf 4094074925) (lf 4094074925)) (lf 69826438094895) (lf 878297596391964716)) (node (node (lf 10551960965571011592206) (lf 138004547862536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1777861) (lf 8389566573) (lf 1335392)) (node (node (lf 26941055131685) (lf 891797948303196180) (lf 26941055131685) (lf 26941055131685)) (lf 2056413) (lf 3244337) (lf 864777994974527518)) (node (node (lf 9002857885867424759956) (lf 138003205521456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7852564549) (lf 3195253) (lf 11543363628)))) (node (node (node (node (lf 1335429) (lf 117659421818926) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651925158) (lf 1130537659237564472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449927719) (lf 819744752848519196)) (node (node (lf 954862087519248516) (lf 16912449612) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8523358271) (lf 9076626827968315326484) (lf 8523358271) (lf 8523358271)) (lf 139104664576181) (lf 95668450983982)) (node (node (lf 10773348927598900822020) (lf 108862053597196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8929188018558074372242) (lf 3195139) (lf 6715398554930970476572)) (node (node (lf 26941189316623) (lf 972862741730230294) (lf 26941189316623) (lf 26941189316623)) (lf 8389369885) (lf 3195205) (lf 963864889532268588))) (node (node (node (lf 2483200005) (lf 954862083492184116) (lf 2483200005) (lf 2483200005)) (node (lf 12953526453) (lf 972886381565771846) (lf 12953526453) (lf 12953526453)) (lf 197919140266084) (lf 107212987547678)) (node (node (lf 1543675913) (lf 16912449632) (lf 1543675913) (lf 1543675913)) (node (lf 1581121) (lf 9076897092324469669996) (lf 1581121) (lf 1581121)) (lf 17114783975) (lf 13087703092)) (node (node (lf 10847144907794593103878) (lf 91269867290638) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9003002018649834406036) (lf 3408153) (lf 10469621788)) (node (node (lf 167129056133164) (lf 1044925283906158628) (lf 167129056133164) (lf 167129056133164)) (lf 14967038111) (lf 3359063) (lf 1144019869743693888))) (node (node (node (lf 11208417415) (lf 12214452278) (lf 11208417415) (lf 11208417415)) (node (lf 1564827) (lf 1108004265991782488) (lf 1564827) (lf 1564827)) (lf 13429788191944845393964) (lf 100066833752118)) (node (node (lf 1269907) (lf 10402267144) (lf 1269907) (lf 1269907)) (lf 1026937276495052932) (lf 15638143161) (lf 13087801408)) (node (node (lf 101166412513444) (lf 675621316220600340) (lf 101166412513444) (lf 101166412513444)) (lf 53332287348821) (lf 3227941) (lf 9371720695450234617886)) (node (node (lf 93091568025198314593337380) (lf 1130534359494672422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1990891) (lf 3195235) (lf 810742496027377708))) (node (node (node (lf 10134659219) (lf 954868680561950784) (lf 10134659219) (lf 10134659219)) (node (lf 8389107757) (lf 1108016360619688046) (lf 8389107757) (lf 8389107757)) (lf 139654017663206) (lf 819749701120606252)) (node (node (lf 14966579351) (lf 138005084798984) (lf 14966579351) (lf 14966579351)) (lf 127557845958852) (lf 1139548161054572732) (lf 16912769148)) (node (node (lf 59926672416781) (lf 1044920335634071572) (lf 59926672416781) (lf 59926672416781)) (lf 1826971) (lf 3424565) (lf 963857187447865374)) (node (node (lf 31339772698647) (lf 130852286480432) (lf 31339772698647) (lf 31339772698647)) (lf 16443580645) (lf 3187075) (lf 11543511084)))) (node (node (node (node (lf 1597575) (lf 819754093328646196) (lf 1597575) (lf 1597575)) (node (lf 9076653868811560468630) (lf 1130512371275055172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257863) (lf 10940022812)) (node (node (lf 3691241495) (lf 117654187327566) (lf 3691241495) (lf 3691241495)) (node (lf 8523341871) (lf 8707691947592964833302) (lf 8523341871) (lf 8523341871)) (lf 16443547829) (lf 13087653934)) (node (node (lf 125906229469349) (lf 127553751547916) (lf 125906229469349) (lf 125906229469349)) (lf 48933972254741) (lf 3482023) (lf 98966515908636)) (node (node (lf 61026049810471) (lf 1062934734277804054) (lf 61026049810471) (lf 61026049810471)) (lf 1826911) (lf 3342661) (lf 95668786528302))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (node (lf 1007677) (lf 1062958374113345606) (lf 1007677) (lf 1007677)) (lf 15638257833) (lf 89620801650718)) (node (node (lf 5972877321) (lf 137998641618964) (lf 5972877321) (lf 5972877321)) (lf 12953559225) (lf 16577650871) (lf 864791194952532022)) (node (node (lf 127005875314855) (lf 107762541953038) (lf 127005875314855) (lf 127005875314855)) (lf 48934106488855) (lf 3440925) (lf 116558702215196)) (node (node (lf 12282405043) (lf 137999849750566) (lf 12282405043) (lf 12282405043)) (lf 843877) (lf 3391835) (lf 1135024765116842070))) (node (node (node (lf 145136138895364) (lf 117659958689846) (lf 145136138895364) (lf 145136138895364)) (node (lf 1400987) (lf 1071984265065775208) (lf 1400987) (lf 1400987)) (lf 138554371817700) (lf 117660831776854)) (node (node (lf 10478020865789331144716) (lf 107762541953032) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 98531217821735768159698950) (lf 134155989614776) (lf 116559171977292)) (node (node (lf 127555698237604) (lf 1130494775867523092) (lf 127555698237604) (lf 127555698237604)) (lf 14564384981) (lf 3227943) (lf 95668115193886)) (node (node (lf 93091568025198314593222676) (lf 1130538757541249062) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8929278100447367282850) (lf 3309929) (lf 864785691555921964))) (node (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 738671705165299724) (lf 12953559197) (lf 12953559197)) (lf 1144045712696983726) (lf 107213927071788)) (node (node (lf 1581215) (lf 85222083428364) (lf 1581215) (lf 1581215)) (lf 59928551661581) (lf 115457101795695841518534718) (lf 1144052854756982908)) (node (node (lf 90673421238057828838834188) (lf 1071941933398343700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1663131) (lf 3506487) (lf 116558836432926)) (node (node (lf 93696104730989123407855654) (lf 135250333057072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15906676933) (lf 3506557) (lf 819750796135940142)))) (node (node (node (node (lf 7158066364012550996100) (lf 864790089602433076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362543159) (lf 1130531062973005892) (lf 4362543159) (lf 4362543159)) (lf 16040911015) (lf 107213659291678)) (node (node (lf 47832447049751) (lf 17046683726) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953575583) (lf 9076861025044543668262) (lf 12953575583) (lf 12953575583)) (lf 9298262528114529304756) (lf 819754099167117364)) (node (node (lf 125905692565637) (lf 138004682096652) (lf 125905692565637) (lf 125905692565637)) (lf 102762974708232082422267924) (lf 3211529) (lf 864776896805077020)) (node (node (lf 131403384971431) (lf 1130538756467507222) (lf 131403384971431) (lf 131403384971431)) (lf 6510338079) (lf 3293511) (lf 98967321575476))) (node (node (node (lf 1006706695) (lf 864791189114060854) (lf 1006706695) (lf 1006706695)) (node (lf 94905178124558540946620442) (lf 1130537660177088582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16040960235) (lf 1144003926154002462)) (node (node (lf 5973155849) (lf 10401988616) (lf 5973155849) (lf 5973155849)) (lf 1614019) (lf 9372058511608756486326) (lf 100066497658934)) (node (node (lf 8486322024707362447522) (lf 127553751547918) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 119311441649815) (lf 3359007) (lf 138548935098396)) (node (node (lf 1482805) (lf 1130511269750145062) (lf 1482805) (lf 1482805)) (lf 1892581) (lf 3318163) (lf 16912810108))) (node (node (node (lf 42334217805837) (lf 105558351380544) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575925) (lf 1108013062084804712) (lf 4362575925) (lf 4362575925)) (lf 1135037413930598572) (lf 1597608)) (node (node (lf 85837127663780156267462668) (lf 118757658394632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 14564253893) (lf 2072827) (lf 116561319559252)) (node (node (lf 11611234443) (lf 828743703551475732) (lf 11611234443) (lf 11611234443)) (lf 1007711) (lf 3457327) (lf 7084369466302363254814)) (node (node (lf 103915996881045) (lf 138001863180336) (lf 103915996881045) (lf 103915996881045)) (lf 7047258181) (lf 3309933) (lf 954857684640301100))) (node (node (node (lf 5704687637) (lf 138551351017536) (lf 5704687637) (lf 5704687637)) (node (lf 16980091061) (lf 1108015258624950286) (lf 16980091061) (lf 16980091061)) (lf 16577880275) (lf 13087637548)) (node (node (lf 319523) (lf 137998775795724) (lf 319523) (lf 319523)) (lf 61028197523471) (lf 1148555359906676926) (lf 9371657643955939688476)) (node (node (lf 1062952877763674276) (lf 1130494776001740822) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510321741) (lf 3473723) (lf 9371909846634584522782)) (node (node (lf 101717107859607) (lf 891813891691561016) (lf 101717107859607) (lf 101717107859607)) (lf 15369543845) (lf 3441023) (lf 864786792409727022))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954858784957300782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135801968418967) (lf 1071957876786708536) (lf 135801968418967) (lf 135801968418967)) (lf 7047274535) (lf 774708756574732316)) (node (node (lf 954862087519248530) (lf 1144030862041055308) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362592311) (lf 6789149498030877360148) (lf 4362592311) (lf 4362592311)) (lf 13724904574675183108148) (lf 819750794189783086)) (node (node (lf 1351717) (lf 101165472088076) (lf 1351717) (lf 1351717)) (lf 14430150867) (lf 8389402689) (lf 1144006674798854172)) (node (node (lf 26941189349415) (lf 1130511268676403222) (lf 26941189349415) (lf 26941189349415)) (lf 6241820701) (lf 3522881) (lf 783720904437121068))) (node (node (node (lf 4630585349) (lf 1144013269854945332) (lf 4630585349) (lf 4630585349)) (node (lf 12953526455) (lf 1130537660042870852) (lf 12953526455) (lf 12953526455)) (lf 197919140266084) (lf 819744752982736926)) (node (node (lf 963870386419851410) (lf 14362083414) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226783) (lf 9076861052532334362712) (lf 12819226783) (lf 12819226783)) (lf 17114783987) (lf 954862087988478004)) (node (node (lf 8412526040113556504708) (lf 85222083428366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 134704470204565) (lf 3244301) (lf 10469605404)) (node (node (lf 1071961176664260774) (lf 891802896575283236) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6375989279) (lf 3391829) (lf 105564391342144))) (node (node (node (lf 4764852231) (lf 963870381587398710) (lf 4764852231) (lf 4764852231)) (node (lf 2056381) (lf 1130533263338471512) (lf 2056381) (lf 2056381)) (lf 68726792478797) (lf 98967322124340)) (node (node (lf 253979) (lf 90170355646472) (lf 253979) (lf 253979)) (lf 11953940561512599404548) (lf 16443580633) (lf 1144014371850010678)) (node (node (lf 128104447402149) (lf 134150821412878) (lf 128104447402149) (lf 128104447402149)) (lf 9076798002144061472918) (lf 3522847) (lf 6420241643651337650206)) (node (node (lf 64325255864357) (lf 1130531060959739942) (lf 64325255864357) (lf 64325255864357)) (lf 1990887) (lf 3514795) (lf 783720898263105580))) (node (node (node (lf 9961448981879698046982) (lf 105559559356480) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4094074909) (lf 1108015261108060268) (lf 4094074909) (lf 4094074909)) (lf 13503516619794991923246) (lf 810742501865848876)) (node (node (lf 10551960982613777399830) (lf 130852286480392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1908933) (lf 114852565098911132447113276) (lf 1597536)) (node (node (lf 24741897609229) (lf 1130512368053829652) (lf 24741897609229) (lf 24741897609229)) (lf 1810587) (lf 3309873) (lf 864777996316704798)) (node (node (lf 9002839869819446395028) (lf 127553751547952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7852564517) (lf 3252619) (lf 1144008871808450604)))) (node (node (node (node (lf 1597573) (lf 11677728814) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651925142) (lf 1107986673805738040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7986798663) (lf 954852741669879836)) (node (node (lf 1237015) (lf 17046683724) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 8781532965983954173972) (lf 4228309023) (lf 4228309023)) (lf 16980549861) (lf 107214061273134)) (node (node (lf 99517413531813) (lf 138001997414412) (lf 99517413531813) (lf 99517413531813)) (lf 1744981) (lf 3219847) (lf 783712103512260636)) (node (node (lf 61026184060967) (lf 1130522263792844822) (lf 61026184060967) (lf 61026184060967)) (lf 16980353237) (lf 3227973) (lf 11544100908))) (node (node (node (lf 4630683653) (lf 116560312827956) (lf 4630683653) (lf 4630683653)) (node (lf 12416622761) (lf 1130522267014070342) (lf 12416622761) (lf 12416622761)) (lf 24160051302) (lf 954852741804097566)) (node (node (lf 3825393685) (lf 17046683744) (lf 3825393685) (lf 3825393685)) (lf 4362543153) (lf 17114783959) (lf 1135006073083625524)) (node (node (lf 10847144912192639614982) (lf 10402267150) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 9003002017000365523092) (lf 3424537) (lf 1144000075715428380)) (node (node (lf 167130062790702) (lf 1062939682415673380) (lf 167130062790702) (lf 167130062790702)) (lf 17114587295) (lf 3424599) (lf 1376332))) (node (node (node (lf 13355901063) (lf 116560447045686) (lf 13355901063) (lf 13355901063)) (node (lf 2056383) (lf 1130538760896692312) (lf 2056383) (lf 2056383)) (lf 13429788191944442740780) (lf 107214598897718)) (node (node (lf 1269899) (lf 16844718088) (lf 1269899) (lf 1269899)) (lf 1630279) (lf 135256306679992) (lf 1135012670153392192)) (node (node (lf 1044936279962468516) (lf 1130485979774369812) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 5973401685) (lf 3309861) (lf 6715398556030482104350)) (node (node (lf 93091568025198314593337364) (lf 1098969578946330662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1925315) (lf 3178857) (lf 98967589650476))) (node (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (node (lf 8389107741) (lf 1130538762373087342) (lf 8389107741) (lf 8389107741)) (lf 131407344877742) (lf 94568939356204)) (node (node (lf 999903581552459926) (lf 135250333057032) (lf 999903581552459926) (lf 999903581552459926)) (lf 5302231115) (lf 1139548160517701820) (lf 16913031292)) (node (node (lf 59926403915789) (lf 1130531059751780372) (lf 59926403915789) (lf 59926403915789)) (lf 2056403) (lf 3359031) (lf 10603823134)) (node (node (lf 65424767508519) (lf 138004682096688) (lf 65424767508519) (lf 65424767508519)) (lf 15638241477) (lf 3219847) (lf 138550008840236)))) (node (node (node (node (lf 1204363) (lf 819754094670823476) (lf 1204363) (lf 1204363)) (node (lf 1515577) (lf 972885282054144068) (lf 1515577) (lf 1515577)) (lf 15638257831) (lf 13087506460)) (node (node (lf 5838725143) (lf 14362001486) (lf 5838725143) (lf 5838725143)) (node (lf 8523341855) (lf 9002839852772854530070) (lf 8523341855) (lf 8523341855)) (lf 16443416757) (lf 1135002774548742190)) (node (node (lf 125905424130181) (lf 138004279394316) (lf 125905424130181) (lf 125905424130181)) (lf 64327135043605) (lf 3514795) (lf 819740899189112860)) (node (node (lf 61026049777679) (lf 1130533258909286422) (lf 61026049777679) (lf 61026049777679)) (lf 6510338135) (lf 3162439) (lf 954858789789138990))) (node (node (node (lf 13221798021) (lf 12080382004) (lf 13221798021) (lf 13221798021)) (node (lf 516147) (lf 1130533262130511942) (lf 516147) (lf 516147)) (lf 1908965) (lf 10940039198)) (node (node (lf 3825377289) (lf 138005084799003) (lf 3825377289) (lf 3825377289)) (lf 106115624304824) (lf 140204310421719) (lf 100066497495094)) (node (node (lf 127004935774343) (lf 138001863180302) (lf 127004935774343) (lf 127004935774343)) (lf 65426781003847) (lf 3473693) (lf 9371900838335818137628)) (node (node (lf 16308936883) (lf 828753601303609382) (lf 16308936883) (lf 16308936883)) (lf 876645) (lf 3440987) (lf 1376352))) (node (node (node (lf 1138699) (lf 12214599734) (lf 1138699) (lf 1138699)) (node (lf 2056363) (lf 1130534363923857512) (lf 2056363) (lf 2056363)) (lf 1135037413930598572) (lf 11275624544)) (node (node (lf 10478164980977407000588) (lf 138001863180296) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 15503909063) (lf 2056315) (lf 139648916504652)) (node (node (lf 1400875) (lf 85222083657748) (lf 1400875) (lf 1400875)) (lf 1777879) (lf 3309863) (lf 810734799445983262)) (node (node (lf 101716973625493) (lf 101165472088112) (lf 101716973625493) (lf 101716973625493)) (lf 1876069) (lf 3342697) (lf 105564659515436))) (node (node (node (lf 1946329107) (lf 9298122889031309770816) (lf 1946329107) (lf 1946329107)) (node (lf 16980123837) (lf 81367081844748) (lf 16980123837) (lf 16980123837)) (lf 1990771) (lf 954857689941966892)) (node (node (lf 1581213) (lf 81372115009548) (lf 1581213) (lf 1581213)) (lf 12249124504285601153036) (lf 1148555360443678942) (lf 711654508132024348)) (node (node (lf 130303739125925) (lf 1130534358286712852) (lf 130303739125925) (lf 130303739125925)) (lf 9224371956932425629850) (lf 3522871) (lf 9371900839435329765406)) (node (node (lf 93696104730989123407855638) (lf 138005219033136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906676901) (lf 3539325) (lf 100067235512366)))) (node (node (node (node (lf 1089541) (lf 864790090944610356) (lf 1089541) (lf 1089541)) (node (lf 4362543157) (lf 1062957274601717828) (lf 4362543157) (lf 4362543157)) (lf 16577781959) (lf 774708756708950046)) (node (node (lf 118208171532435) (lf 117661971955796) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114341567) (lf 1108015258624950320) (lf 17114341567) (lf 17114341567)) (lf 2023543) (lf 864790095440904244)) (node (node (lf 6641602578041397330052) (lf 134150821412876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 102762974726248130400518164) (lf 3227913) (lf 105563585773596)) (node (node (lf 131404458746023) (lf 747687708499165220) (lf 131404458746023) (lf 131404458746023)) (lf 6376054863) (lf 3391821) (lf 100066833039414))) (node (node (node (lf 1543577607) (lf 864791189248278582) (lf 1543577607) (lf 1543577607)) (node (lf 1564861) (lf 1130538759688732742) (lf 1564861) (lf 1564861)) (lf 15906726091) (lf 94569275613228)) (node (node (lf 1261056277933637652) (lf 16844439560) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 1630403) (lf 16577896681) (lf 12214255651)) (node (node (lf 8486285992611741450374) (lf 138004279394318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9076798002144061571270) (lf 3408159) (lf 139648446742556)) (node (node (lf 31339638579237) (lf 891803996086911014) (lf 31339638579237) (lf 31339638579237)) (lf 1925349) (lf 3375457) (lf 17047027838))) (node (node (node (lf 9887652997285959254020) (lf 954868679756578880) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362575917) (lf 1130538761970434152) (lf 4362575917) (lf 4362575917)) (lf 138554371768492) (lf 138549740724348)) (node (node (lf 990895282651873428) (lf 127553751547912) (lf 990895282651873428) (lf 990895282651873428)) (lf 1777863) (lf 2089211) (lf 14228676692)) (node (node (lf 15772000427) (lf 1130504671472320532) (lf 15772000427) (lf 15772000427)) (lf 104576584825608356753915930) (lf 3506479) (lf 819741998700740638)) (node (node (lf 134702322458773) (lf 108862053597232) (lf 134702322458773) (lf 134702322458773)) (lf 7047258149) (lf 3244399) (lf 11543347244))) (node (node (node (lf 46732801187861) (lf 139650862661696) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 6124994653782087483412) (lf 12684992669) (lf 12684992669)) (lf 16577880243) (lf 1135001675037114412)) (node (node (lf 1351843) (lf 90170355646476) (lf 1351843) (lf 1351843)) (lf 12322920488879339946054) (lf 9408965512754617893054) (lf 774711505353801756)) (node (node (lf 129753983303844) (lf 85222217875478) (lf 129753983303844) (lf 129753983303844)) (lf 8389402717) (lf 3506491) (lf 10603986974)) (node (node (lf 135802102669479) (lf 1130512370469748792) (lf 135802102669479) (lf 135802102669479)) (lf 1892455) (lf 3506559) (lf 105564793733166))))))
set_option maxRecDepth 524288 in
private def p17641 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2d622ddc04116410fe615e83f88b73012c59f433985760ce22c4c0fb15dd126e26e849a81b3031406c40e3818e038a074c0c701d1139e26c84e6821303ec084410d81f6043206dc0c501b5037606280dc81ab031406a40d7818a035a2c3c2190b0d03ae06380ea81cf031c07340e5818e0392095c0fd02550b4e15d82d2825b03f409644f589b613d216ac2bb05a915de2c485768a8f16242a3453b8b1214ea2c0c5c70b89148e2c085228a2316f4288459d8b7a16722d0c5e30b4115b62f5856c8afb17cc2be45098be614222cfc5f30b3d15fe2fd857e8adf17ec2b745b78bc217a2292c5ef0a49001e2f6800686bf16ec1af45b58b6e0d7a2d9c5b906bd15fe2d9835e8afb16d41af423d8afe08f22bdc57d047914262bd823c800f142400345118a22001a594c0471691143e0258b28824f03fc093410b87c6042a27dc3a70a1d1206270848089ef137c27b42f189be13ea09fc101027d04f6080813c85830b0417840df8192037a092c0ff0249048607f8120824703fc09142cd857a0b32276c4dd09d913ae26e84ea89d3137427441bb820a06ea186c2c30619047e07f811e81df032c0774ad5809a2b52578c04d15e112ee15284ba89fb137c27e4acd80a22b325b1c251049608320c1c1bd08b504be20380fd0ab204ba0bfc17f0486060a3ddc02f0f752d8621e8454956f0a8455b45398a7208f42e3857e841301b410480a8960703f4575818f16052c1607e818f16092d7e0178af7158a1eea56ac10104122b5259bc101166d169e2f985a68f770ae41ee87ba957f2afc1584b5d85762d72164c2b905912c7e07e8b49032e2c7a002c10100092d7619a82d286d303f41b44b5b87ba2d44218400583fa00125acc40716412d5e1ee8b55880210aa593cb270b4d2d4e1ed8b12966f108459b4b51804e2d3e2ea85218b7a148402a45e78a360152214c4290a45159e29081ad0b7a159a2ecc5ef0bb114a62f685288bbf179c2ef444b82da0f8417a844a969b15440d641af81fa06ba2bcc5fb0af208f2591c18516452c8607e8b2096970fac59c4b4988160bf41684b47820200125a2c27302f5158603481e90b3506be09681af0aa315842a8444b8876112a5a1c1db010d2d061e483cb00392cfe15d81f106722ca458dcb1b0b392cf62368b3b894e0f522e6c04316390eee2f785cd077505060808140967310f422c4b3783fe050259ac2b9004e0b22599c43d08dd2cc615781aa965f058c22c4b2d8a6614fa595c027068d2ca607e8411025d2bc620b8af0964f17cc592c5c107652c8e15781ae964306340964b1f8b3a2c6c0964b1d8576103c19982d28ab310a42ac4323801200441918084963716f42ab4b1987b210b258acb1508592c5e21682d1162b2bfc2e74369831e04b21a3c2b907ca0c4c1644345868a0da41a343f988f60fe41ea47bb862a0b22214c5810bae10a219cc40f06720b4a076c0ed1621084e2de8520842308441248212805b03ec016452b8aaa07a62f3852a8017002c00480a283cf07a412081e6800b014400247b98f72141c28287c08f731ee428187ba81570d941b082a509f5029e0558011014d117e2588aec88b701b404143bf88be0efc22d455b8bc6156a589c4050859049e1fe8126962301b4052410b81f600a40b7810a8bfb01b40444081810207922f2c1f70bfa15ce2f585728b3316642f785e482bb040c0ae801c9603010c58042d185760b42587c2bb00960b4a586c1b504b52c2e122825502f52c26080841d07a92c1e239851a8a9701542a585ef0a39174e2e985658bce1592582c42b160704b423985ce8ac317b42b04b0185760b442cbc0550b2e17b428d45a98bd616a223ec3d509c211f41bb42c785720b1a57fc5ed0b2d2bf607d810a95f706842374af985720f74163402d838a0f7c016810c95ef0f74216449b893613b257ac06d010913f61d782ab09f912ee26f83ab097613ea289c0c7051e0254073450f818e0a4c03280e886770cec289854089df21e445785031159023626e84ed09de11ec1f983d4810f021c005808c8a1b001c287850c95e7137c25384fb06d21202297c5eb0a5d2bc608081fd02920502577c3df02152bb615284f895d710042174ae98372096a269c49709a513fe26f84fe95cf0af407f803700392b964a2894306ed2b8e57085d08b2716f42c94ae18bde152a56fc06d15bb00cc0ef808895a30a6c15b453d95a214f256dc5150a852b661fb845895af137c27e4ad5884205020a1c10102852b4e03680a295a317ec2df4acf82b6069216cc2bf05b12b36080842302852b2e2c785278bce149a2d1c5fb0b45176e13e85af89ba13ba2c6c5ef0b19001621181408003001400083e108960b1c2ed85e70b1d16b62fd85ac8b4b14cc2e045158a2a1692289c5130b5d2b262b685eb0a6913e626f84f8958f10b4562c58d0bde17421e6c43d08ad0f1e1e383cd08d917d628b85f49587040c082825a9583056c0c04587850e161a55fc5850a6717cc2994abd821e09e40bd456b8be615aa55dc2c105860dda55cc30506752ade0da8ab582b609e412d45cb818a0e3406c4587836607da239c5ed0aa111c623883c508e5146628c85868a17142c2e583ba8abb178c2ae45f18be617c2559c583156317ec29e45458b8e15122fcc5fb0bf1145e28b8538955f031c1ce828b01cd110e221825506ed) (q (ReplayFast.packedGroup 6 0xbd4479467b848a09540c080cd019e0af433d801c97370b9c0a8863e8cfb033406789190cfa007407f89af02d2091412a81810cf519f6122825503020f0448c89c9057e28d40258411057a287c01588e300aa146c2398b2112810f0606680cf0202007415e82bf078219f448c8a1f146a00ac5d089af0246051c4718a51008610145cd4ba1857a287c1f4802b057e28d45d088e2973f010c02a467d973e05ac33e4ba1808629f25cfc3c1057e0af45cf816d0cf92e7e06680c91216243447f83e1024605140a38907117224540138405085617442c682c9061e02dc04288f48ccb033406786650cc600725cac16b11fd148606780cd15ce242c20081010bf6007415f890d085622e42ea8027008614822fdc0cf019a2b9c4858033117223d42fd8317123e0fec05b8907028a2e4a072c09701c9126e1c7827d09352e4e0ec81209703017406d45a186fa017406d85a105ed15f61c081d289330e6c26d80c5070215f217bc37d05ed1236246849907a90e461c8849116fb0a0c2764b7b860a0d3c18d4aad87262ab20b9c25f035205ca5bcc2a916e712bc1d582f082e705640b94b69826208425b3c2a915ad04f6210813c96bb09dc2d74af187ee048a242c26b1536121429d85f707112b6e0b281ca95a707f40268ad280df11fc037455f8926078a0ccc55f03312ade25882f08ae314242b881f28abf15142af45f5871217d406e438988920e242734aad850616ba0e6c23b02ca073217bc2ef05ed2aa624984ec954f0fcc59c4aa58ae61502551c41d027916ae29d85aa95430e9c03280ea953f043c0f1430195b60c020e9c07901b1059e0b381d28387070c2bc4a9d838605d254dc2650706017403f80dc8b43168429b411f8066047a54cc131034122063e584650fe11f963f2888100ba1cb2014c3e900512a46208812c94fb152c014406f80de06ea53cc0250a962e5a539c03f00a9178e15583af05e1080e18b85e28283050454e82030822101c55282e11551080e5398a7d007a29e4551802700aa146c239814104062a7253cca7902822a745398a7d05ce2aa42038b8b0a3611cc2dd8a9e94d3008c5ae420396422a7a084c1c5021107762908556828329cc0a08aa903ba2a845788a9916d2050455481dd1542179c1018a9a8bcf00cc5bc420382822aa40ee8aa116f629cc53e803d0a96050455481dd1542132455683e704062a7a0eeca73153e077454d802502822aa453e803d16e6147457080bd154e0ba455183e9040700a453c41dd94e605045548a6914ce051c0ee8b95156d07765c98a72833f051c0924141970229cc2f3841d033e2a440ee8141016e2a820eeca73033e2df20a0c04d03fa05020cfcb81153e29f42f3841d14d2299c5b3804d027e05040cf819d0406096c5cf803303ba047c13f845a96cf2e045398a7d007a2a645d08b671746007c012802715362d245514ba394e629f401e8a9f00aa14745708ba315362e5c53c4ba394e629f401e80550a3a16345c08a9917422d9c55683db0bce1074019811f024a0ff455182c9061e021c044827f00222b0409f4b67955a0f6c0de8ba50a3a2b845d1810d16cd2e8e5d18a72974b29cc02a8ba3804a2d9e5b38a9a974329f454f8b8117322e7e54d8a7314f22e5c2a7821317152e6601983fb03be04925c0ca7314fa00f45c08b5b15452e065c08aa514e629f401e82dd17312e065c08aa7173e0b945514b9f880a29cc53e803d173b009c5cdc0550426175457b4b8194e629f401e8b8097332a9c5c0cb0514e6015401280bd17022a6a5cbc3df00510b361fe803705992e5601980b715212e4e0598a9897230154582c21316092e3e2b281ac971b101401283df17050c36038830c9717008401e8054970f01b40eb80888bcf179c5c34b89828a00125c3ca73170e00f453e4b8794e629e4555c02100a9179e10985d51556179c5758aa8969f00fc0108b4e970b00842008b83885201525c0c14515412dfe0cb85ee96eb075c04145b387ba0b241638383060a0bdc2d085b286d310341b445e7953e2aac5398a7d007a06442f3852916ea01a402c8a7896fb2a645b4c0ad1521179e5b48aa116f629cc01e85e696f729cc00f802500462a6c5488b7982960fc45b6c1d702492da65398b6d004e2a8c1748b6896db29cc555803d16e6146c57f8b2916d92dde20685ba96eb0bf45b64b7380aa29ca5b5c40d00422daa5b8c1b5041d2dbe16485950a4601525b6c2e115492dae0cb8b0780aa2c1c0964b69817a2a9a55bc04d156d2d9e53980b3015a2a840eb8a9096cb108c09f4029805205a457e45b58b5216d22e9c1ad0ba610ba5aec31505912d661878088956f105c1f88141027e049455b812296930ff40924b3f80922d722dbc0e101f116462e8842e894b11e41a384a50b6e164258fc299056d15ee2ad857a8ac3011c59481910ac105860b083d496372b142174b17880a0f7458b4acb87c20164015816d00c22b2c16343f9887a0fe2582c5d5085d2c0e1ed842c8bc70f94164452b87ba178a218c18d0a5510be21883b5085d2bbe1d780ee9353269c4d483768bf72bdc1ee802f0ba2163416445f3880a0b42022c04516b117be203812c8bdb2c6c28745eb87b610c2295c0690a5604b22f4c1eb014d178e2038b048bc3101c58145c7880e10ba2e2c40b163d110e27184428413013410445bd807a) (ReplayFast.packedGroup 6 0x233401a810b12ad01de000890513d605ac122825503020f8417a807702de268401988cd12ae0424085c0b913c504260198957058a007c064836706e20424163858b08e6042c09083fb13e20cbc18b882300f21c8a085c03312ae233406680cb015a02dc4bf89d7001602940a281eb067a26cc28789de821300cc4ab88cd0192032c05680b712fe275c005822101f101de000890513d60bd40b5824504aa060403b803302121f3408987888213110c4ab4077800224144f5816b003e268417a83e1021619bc2a740018002238c000824504aa06040b58077143e007c48c8109135e00cc1658a5107ba25c44a08b8b0172084c52285d50856101416f8a348597287c08489af07e225c4165851d0a361634239820314c60b8451a83e31392051c5c982e287c710442dd894085c702dc50242cb81720154522804305c628d2084c0290a9e084c5c5894080ef007c01b80350c4226bc471897100ee02e452280ad132a042452885890a9211cc06680cb016e002c0528a0503d60cf40fe8a350a1e2722084c01f05c62e7c51a4077923214745708afd172e04241f38a51140a1324531406180b20182000c16b000222e403b82f5059501de1f788d507c60b9c16d8076859705ac000824504aa060445c816d117a018c064870911aa00d446082cb00f61f7203bc8df11b210142158ae3021500060b5801f000210ec4868409122a0f64233807708ef2b842c84467806623d416f80b9122110260008409087700040b5801f08ee245402180550a3a1634570843b11fe0f8c03b443b803e03340678ae70066242c47a83e114d2080c48884c7123d01de3108afd11fd0006000816b003e091412a81810876119c03b893d08ef010c1ec8405170501de02182bb02da007c02c847700c6286c01b8035135a25b407d810b0a921534003852700ee017a23bc3d9080a10a62148b8a88cf007c233816d146212e42a98563035a061423b803512ca24e402289bf015a02dc20e81431312142e0fe89fc88ef11dc50944b987b20dd4066836d06ce0dc4067858d15c2042c4d48ae709fe284a233c2db08ce05b449a847785ea1f7a233c0631436118e5828b8a8897010c49c443b887210ea221c0c900f21c2221dc16d048a09540c0878e80c70bd4565400180c606140b5800111ce22e40b681ad0ac61764570844b02160fbe46a8037118d000612a824d00c6068c0c2816b003e000431083ef07c62bf45c7854c800309541268063034605ac12281810066033c0668ae7030a007c000843b019e033457380550a3a147c2c68565035a05b448588f507c229a41018911123e148426389148877061448d8a2302da0bd43c481470ba62952000c03f0086033c0668ae70196110c00080a5014610ec0fe8965016e27f221dc03f00022e24231833d016e02f44b44001887623ec000898488c710ec48389f9000305b417a8000888700fc02189751472266405b8b89140d0fbe31088ff136206b42b185d90896269401a8951019a032c05b80ad134625ec0a4c1fd0145018e0a4824504aa06040b5846700c618841228255030203241b6824d0fca2b5c4404149848a09540c0816b08ce018c310836706da0dd41b88443003e23fc45c83e315fa15242398551029224040e3c04106d1052621d88ff07c6007c57e8ae10ba2152407d800d001e09141298b55122a105c0a48143120e0fbc48582b908c6142c23b83d507da247c0f181c70f9d118e205840985c224321f7c90711fe03ec006800f048a094c01a83ef11ea07841ea81c508ee19a43e1850b0812118c49184b90fa115461228255030219943c340638c4226c42a880fb1236007c06480cb021619043c386ff0e82153c0318975006a288c17a878880c7246c4a1805900c601dc288455187c6246c085854f0b26154401a88e712ea033406480cb016e02b450389990146089407c45519236007c51184ff85ea0b1a233c16b048a09540c080cd0192033c573803308ce288c48d897505ea05b43848789022601e43e64467819e0334573816b0066091412a81810876154427f890b117223d41f08467120204fc1ff84170bf6245227fc16d0bbe0bd43e383c10f8e0db4126813f084213fc3f084650fb5177e0b688d50bbe26ec09f8423082e284c50d804307b22e122efc18f0f0d154601980cf019a2b9c00f85df02da19cc46a89610cea26ec0c7840d008206b42a8812c8ceb033c0668ae7028a02dc4fc467385ea0f842eec44b0bba19be2c982c68bbf10ec01980cf019a2b9c48588b911ea0f842338901028e245420085fa88cf063c2068041025a154c2aa858d0bbe29a4233891111e60bf416f890c8ccb064447946218c422e5448c462182d205b44d743c1878206440c689ca87830dd41b6836706e224b40c78ae482d7091412a818102d627ac48283c1134205bc06680cf0cca0bd44ed82bd003a04045cd43c1920a27ac06680cf01fe2b9c00e89db057e0bd41f0802b13be0b1c2ca88cd0a462e7a0b5c67d048a09540c083c1019a033c310816b02da23fc07f801d02da240412a824d034223cc337818d08921a3a337c90104aa09141268367034223cc0c685af0d311886122825503020f0433e867b0c41199606680cf0cde19c400e462184aa033412680cf019606843328621003a19cc30f8ba10cdd188606586750ce218845d0c065126a))) (q (q (ReplayFast.packedGroup 6 0x50e4d680290a9e084c5c5893c825f0fdc59c4077891a13b2016c001000a003c12a824502f600b4097891502c610f41fb8077019e0334573802101fe050c1768419057e0b641ea84b708d9050e520843d06da093452e810b1462106c0a1410b8086165c2e6407780420b7c518804303560ffc085803312da02b402a89910a3601dc57f8331007106ae16f8a310402010c01080551666147c0c285650355080606480cb02d70ab407c412f825e00041b68413087a09340a1412f800210f4122825502f60fdc1b384bf09da1152016c00f000a091412a817b019e033457380ff049a0d9c1b888d511be0b8417588dd005a00740198111023223041958315025e130c15b88d1055e1e92097c8dd11b203241b6837111de0cfc199882b00f21cc2016c2e1019e033457382eb11ba23641b68371087200b4477833f06661952016c8dd11aa0d9c1b884bf065223ac1898652800b03340678005025e0ba457382e300420804016816b080a010c02a851b04262bfc2ea832f067b2d5c5948934865f2bdc511402d840204bc00282e905c6033c0668ae705be0cbc2eb852300590cbe5248b57142d00b60108b8b00aa24ec01f802d125105ae01080cf019a2b9c0658a3914262d5c1ee85d10baa163410982c900aa0c3c020803f02d626fc4c48965014602dc2854201800a0ba4197812f001e0b8c00080cf019a2b9c19e843d07ee03fc1b6824d040228b415f841b07aa0b6423684b705e1080621e83f705be08041ff846f030a24e45c5851f0aca2cbc0d6433d942e0b7c509432f825e001417482e30042010c5c842e385c6244218bc3f516710ba6007812f000a0cbc010833d062e0b7c17489aa867b101402182c500aa26ac10985d515ee0b944d2432f92220b7c165431786ea0db41b38371135229e401e893885d329e401e893a85c70b8c15f80cd019e03fc00e803311ea02b401688fa85c70334067890d059610140218ae7173a242a165c8ff121a0b160218b8c8403008457b85d504262e2c2258054825f04bc00282df11b904be007812f11ce22e446c81fd917a076e02c82fd0ac104be000843d117204bc46a800511ba003c122836705be23642028af70ba2173c5708473172e231c1fb845509da1304202836d049a0bc42368471083a0614464804b0259050e178846c825f22e400780cd019e050a002c00f019a033c002812f117223540a1cae70286231a097c00f025e242c21780210ba217545708213172e01544d280bd016a010c02089f9130a284c5c489ba825f003c06680c9019e2b9c09788ff07be009421785d115c204340de80b5017223ec47a8149806a116a097c12f028711dc5cb412f819e03345738b05004203340658055017a02d402089a312f605244cf4005800a003a089c113083a10644e9411394da10844e5403980860b4a002cb05028604bc58d802707ba0b143dd82c9068e0c3c0028907171624ca002c055000a010406489cf1686254a002c055008602d406680cf020200140a281db12ca00e408941db8192032c0ed40058192032c02a80b5008600140edcad3010e076c4cd400592ca00144a5416b819a03240198084828704bc45c88d102d60ffc201840711de23240ff8b37028605140c288c702d2174a0b5c02b07ba0334064842d16be1744460858d15c20b241a38029061e23ac46381db0066022a097c3dd019a0324097842d16be17442c68ae1017a22e4460802b00520b241a388c7061e23ac01981df011504be2c88407080a0334067858d15c21eec05e88b911b2232446080290202231c0198113857e007200fc43d1611003e00f800f13ae02f446640d3880a2bda007c01f001e279c06680cb01a6029405181eb03fa08044d9812f0596044a097c37106960db419f82bf019a033c00e80ff13420f7c089c12f00822332069c01f12fe02d4466402d819a032c19e80a4803f003c4f380d30596007c4f188cd02260154016816b13ad0b2e1ee83df13b600dc4d0416b82d613144fa416b84261754072c403085900b610985d50a3a2b8401689db07ba10b420280e4805b00dc01a89a1005a255a089c04301cb0b7c4ef40d3819e03344f18113003a0afc4ef800f13ce0b944ed88cd00860f74482802b01a60c3c5b740d393c6003c4f382e513b6033c0668113003a24140b589f1057e277c20282bf13be2334021802b0192032c0b78957062e080c30886310dba162c2ca80d3073a0ecc57f85230b7e0b4c5c58ab101c905be06680c90109044e007890504aa091407f817b01fe04040648151022505ae06680c90996275c46680b7010a255a007c0cf019a003c0b5801d05d623344f1816f017a275a0b7c9e3057e277c15e89db06da0d9c1b884c9098627c419489f5067e0c4c19986d882d703fc122825502f60f4400083eb08b1048624884ec822718fc301805d0ca1042e06680cf1681042628e851b0b1a2bfc59585cd13e212fc4fa400f919a042c209800107d60034007843d07aa0bac4f1810913b6241417089df0226010c28e851b0b1a2bfc5958b1d13e211ec4fa410b8212276c17589e3119a27b400f890501920db4126810b006626841f481130a3a16345708b2b058e2bf44f8805d15ae12fc4fa84f308721c1a089cb8b125d042e17589e3119a02e44ab410985d2042203bc0cd01960292000c16b000201dc4ed82e50213) (ReplayFast.packedGroup 6 0x1e2c100816900d104be4ef892f13ce27b420082fd160104ae5858001087a11bc1de8b38821b10341b4812d032e24ba066c24d000a095402881a100760024000810d02a6033416d812b13da26cc4978b6b120904ae0958943127a24b429589348257008c28d821308e6175409585bd16ee2952095c9c513962d5c4dd412587b611ec4a3402380aa2e2c011410d821a033e4828005125e01444d9803b16d6033c4f6410d800a093412a8051034204bc067c24d000a095402881a10002033621e841b08dd02c621e8b3c806b0cbc4d9403188e20bc400ec41908dd00064718035143e00744d783e9000228d401882130baa02c41758b1314a102c601a8a1f006214742c6851b15fe000451a8a4505da2cac2e68a63097e299a018c001146a010c01a8a1f003a26bc0188054800300d450f801d135e00c40008055019e25c400e89af006a287c1f48031019a032428e858d15c20b24086830f037a02c4045400180760002067c2df02490076058801d14a20bac4718a45019e179c05e8a04819f007452882eb148a04ac471401d91c603fc06680cf027628d415f82df003a291402780b5132904ee2028035143e0f7448c8429128100d648c88e305ca291401a812b817225c201ac035135e00dc47182e5148a033406480bd0106075c5024035825625c401a88e3004204ac4b882e714a20f7c16d8a35019204ec5318b530ba22d3c57089950306043209dc12b12e203340648327010904ae47182e5024b02e452240fd87d200c42a58afc8163002400040af80a22d9203bc585056101a6165891480b7063c5a68368800722f445c88cd000a002400188d900a223240c6805b015e237c02285550aca01dc4718069035902be466800500062364028804f049a09540d088c9031a016c07e88c31172002412280af00d21e1c058817a81fb230c464824d04a6234410581ed0f2502c626685e711ba02c446040af80b62334002800311b20144464818d049a09540d088b9048a0604471816d0f0d016e02d80af00062364466800500a223240c6804f1186093412a81a10076091407e88d10296130c114817b11de07c43e240fd831a230c0f6812b0aaa1594598405b815e000c46c88cd000a0144464818d01fa013c461824d04aa068445c80590076032412980cb02d2231c0a588d1041607b4343874f0e1a04ac02d855701221442057c0050006236446680511192063401d80c90196237c20381aa80ef05b40d64003835e2334001819111ce10740c2807711ba22e4172813e80c71d04032878a80c30bcc2bf400380ee237445c82e511aa00ac00288cd117201dc46e81af009a230c03081330272095412681a50076000c09d80130012005446a805905d6018c46f88e307ba10f405785490b162e5c0ee88c7061e0fdc0b78455024a2304246820311d502be20282bb15fe14a400382d300ce027435f406982c607f2001c05900760024064800300d623040b78323064a0c3c46a88eb07ca07742c585290122019a030c005035e013446188b900b200ec065806100d207a42cd80af11ce102c3a8809705a902be0d7841d1666233445c8255048a0604471816d0f91018603b88dd0196032407c8005035e013446188b9119a0bf4473841d00c2230445c88cd04aa09140658b330302238c0b68747012a02bc3e2822711a1018600480c902de0c8c192830f11aa23ac01583e503ba163c2938b3311c605b417a806083bb0b2446a41af919a001401d80c901962324208818d035703e415681ae828716fc1d94077800a050c464804d11860cd41a5836d06e20b3c1a088b9119a095412280cb00ee06140c888e703560604471816d0e9201943f141ab883a2cca03bc0050286232402688c306960db41b882cf068206ac0998077066a22e44668255048a0604471816d0f1901de12a824d034a01dc0ee41fd82d22bc446341dd862e0d2c1678b4b05d901de12a824d034a10f4002813b0266004c0048015048a0d9c0bd83f7024a01dc22a41ab800a0134461833506960db41b882cf068220320a1c0050252093412a81a1119a104445c805900762c84218855708e60bf42ce85cf11ce2c7447781430b8e237a0a1c41905ce04fe46a8b3300c6238a011c0cd0192008c0128b7511e904661ba836d06ce0dc44868169135100b64d88a070bce25d2007c48909d90016002800f005a046448a8a5511be008409f81ab0286271402081dd06d1050e15f80cd019e040400e80350066050c50d41ab827e001408c88df12da0b7c05c8a40827f001408c8a31000a04640168a55122a003c0ed893c823300b4007811911720b8446c81fd11cd0466175800f04aa00b412681a50232105c1e082e90f3504660078255005a09340d280cf019a09140d5817b15ce0b8c07f80c906ce0dc417082e9027e0f0418a801d023200cc195832f00821c043c880550f2e146c03f847312ea2ddc493432f9202272c4df81db12590c561e0864485d300b40078255049a069406780cd048a06ac0bd80ff0222051c00e83c10d290b8e0108027121508064d889a708162c020d5c255005a09340d2800107d611641e2800f087204fc097c3c10f3500f601e81dd0b7500b6000843d005a06ac0974025804a008447f41ab87d6115c209824506da09341b3846d09da12fc178412f800200b418b8005001e245446f8a1b025e)) (q (ReplayFast.packedGroup 6 0x6fa205c1b30a7203a2204c43902a50fe6147856f07df07cc09481a086670ccc29a43ed8a6214d42bc856d15b505960b28578837f14c429b85790ab608ec0df817087d304c45b1809087cf0d6426a423d82ca08f21f2c267070e01fc06c416f851e05ba1f1c0371691027604e83a303ee2a9407343e18ada1502170cac9039d018e1c6826f05c2018a1efc49f03ed060e23481828783107423643b983ca00cc0f143b787520a5c07343b58a7616c21c4c8ed09ca23921bac44911150dc614382b086bf0fc41f681e68683026404a8778867b128c27a433b84fa2aa219ccac303f70e4c0648aad03f610f427e43358a820cce29780be865f125c040432b854a2ada0bec1b502f90b8e1d1834f05c50c8e1d680ee862f12c410742e18a760b8218ac0c50a710c261b783650655030e18283a301850be61c382f885f70e1c13082f980f603620fdc4dd0bc613f41d7841903f50bae166817a85d309bc2e541cd861212a424581cc85c70c1406142e18bee139a16ac56f0a610b2e0da84b1041904f6551813d09f10b162d3852c857312c42f142a3869e2ae2129c09503ed08de1d485128407113c1db844c840312c405584ec83fb124c08441fb957602320fcc43909a907d6271815f04b5046e13c811b092a078a0f4c49f0bc5065611d819503e905ce0b9855b0a6d07761d38512810309ec04041db84a2090c0f141d390a6025c3b041cd836e12020d7c1310f6d06b637386e507a906ae0db848b15e5067e24a84ce833313ec149819882c32b0c0b0825a832f0a2414387f48323096c561815f07a9060e23583d482fb0a8c12d406b8a8e01aa0b7c09d0746039a09fc11502a904ee0878154827309ac2d0413384ca073204dc397013504be1ed80e4825b099c0e9412b84f22a7a093c04116fd049613580e880d309f4034406384de018a091c04b152104661fd8b92805f00bc101411384da0e22086c049067104261c98b7c81f700dc09340e987162e02067c38b157e2e02066c38500f609bc06c40c38676039a058c3a3012e039a04dc34d157102461508a9880d70bbc1c1835e80d3124c275406784a20904087817c80c70e3406d4059874e0bc427b828508c20c040744053895a2cea01dc2ab15dd00d61f9801e806310141ee8b13004e17442e7858d15fe0b241a78038805b07ec11b81f8805301042f7402587ba2b1c5954007883611b2001c55902590006001800705c20db4016836706ea0dc40008007004a0b9c509890d0062014c002803b00aa147457080291352146c2948473057209541268939006a016451c81a5021a06444df8067028e0134321898901221432016c007005a014e17382e2805b00040038025005a00d6209843d04aa093457d800500260fac2098015087a0f541298371006a12042458489033e2c2c22b403580260fac2098015016100b602180550a3611cc28e8005057600c4003837506da0d9c1b88035009a014c1da83b90816246c572899914fa0164286806b016600b2029c04300aa146c57f8b0105a6014c4cc833505d62922029c2fd12520bac19a893a806b0b3c01a83c1152100c6067800705ce276c17589e3004e277c021810900a9009600480048047101c215401d880a0f6c5c14007819a001c518890d08c624e2003c007019a001401d800900c6101400e804d0046008402a8b010a36147c1098aff0aca17540128929167e24ec018894305ca0cf2018c03b009a24a419c8949080a00041fb8015087a2c24092842a804b0014026800107ee002417e802512fe266421e841d08de0614099812302c606b2012c405007604a400083f700260054122836706722cfc08980d300622924526843d004900c60948113002a00041728a23145210f423684a71611008e20280c3116623cc47d80230a3a146c2c68aff05a20b4c59f82f905f6244417282e30b66242a011c8fb004602cc483401d880a001401d800104aa09340d0803105c6008448288f3120216f42e285571236167421e82e505a600744888333124500c60028053080a00ec06580550a3611cc57f82d3066200c4034892c80631014002803b00aa146c57f82d3066211cc12682550342014c0658031136601a62f4850e806300041b6824d008a0cbc21e803080c7001401d89e7122a24f401080550a3611cc0318991009a271420885ba80c700044f3893d122a00140ed8a55000e03340478053083a018c0c28b3280c7000400481db14aa107421e803b07ee018c0b18123026611ba031c0210ace0152012c08d08a9001e06680050076095412680cb1616009402a851d0a362b8457f80690576018c0c281a102720134099800713ce26b448a893d132203ec53e816900b214341da874101360b4a003c2bb000a00ec01280550a3614a457f840505a60b1449588ff12f60164033809b013a192c00340699462277c08c8589134d018e002806302a204dc01d802500aa146c57f806902560b1409f412b96660002034c00502a204dc026803b004a000402a851b15fe1474570801313ce26b448a893d132200a453e81db0672286c1f38a5514ba0fe452c4063819a0094095812f06ea0db45858005007603241b3837100aa146c57f813b00d2018c09f89a880d31c043c3826b0f3216843ca4063804a04bc58580050076032c0348a7902d2018c49e413f92562ca44d8413b804a) (ReplayFast.packedGroup 6 0x27a40a28a030086287401380550a36147c57f85650046295c594893e8047138c26f841d164611d200ec42f0046008400e8589084204dc09a84050b9e2bfc01c8331017a00c4054806d05ca164a018c031021a0b94527403185ca263a011c021003a16242108145142210bc2e78aff0b9a0b94500401d880a010c0108145003a2e744fd401d803a101402184d70046009c0188037116e02dc02d4037806e077c0188027080a010c26b80b7116a016e0698b170ba2173c2c68aff024e2be401c8383060a0c6c177839f0b6900de1fd84e109ba127418780d3158a049a011c01d144e02f405b80b31432258c4c3832515bd007620280430042051400e8b030b9e2bfc01c82d1066227ec27184df016e02cc4b189870412013403680a907d204d449b847505fa289200ec043004e0072010c40900b6008c4658021137a015c4e080d30ba21634011805b119600844de840900ae270401889c309962744093830f0baa084c01b405f80662e1a02bc0571386132c4e884c513aa04bc2e885d50b1a084c093830f006d015e15f84e306e609641b5836501fe015c4ea841f07f6274458d8b2a80af0f7401384e109ba100c0728b5f0ba225542c681d7024e0d1c18784a913a100de013802f12aa00cc0eb808900da29cc4be40218046232c204805b0216270401082dd138500862c4841b139a00dc57585d10a4a02d405c897d12aa01b402781d701062b9c07d80d100ae058c481802100bd042e01188cb02160084481410b8046016c46582e51386010c2c4810b00aa275410984190baa2bac4e6404589c6137c23a40238046233c02d83d70b9e11cc02288be8047008c23985cf0b8e016a093c3dd1669008e02d84090046104401382c88047016c09380230baa084c189841180b6049c1938045126d008e2b18022864f101c0208b9d13b90c865a8842c85930f7427084dd03b20fec24e830f05922b14011412780b610242c48411024e0c8420d8aeb13dd0c8609389e116a627cc1fe84e109ba076424e83270642256405c89e4824f16242e78aff024e27bc20d841913c227dc2e682e513c9049e09389308823016c022804106d22514014818509be11c21ebc42f00b50c4e013854e8297271c02089e914ae0da42ab82131556245a02dc4090296271c2088993045e052c470804113d2138c27080ff00b6287401380550a3a146c2c6847306d2295c2c58a33057e106c1ea83d707f62cd452d83130b2b0b7c521458b8b7202d452f84c51485016e02089e90b1203ec2ca8163146616e402d8a5e88231024117814b138e23844f48597143a009c01e854f057e238402084e309c203fc28e851b0b1a11cc1b48a5708360f542c583d7022e25bc59a806d16b100f64708a1d004e271c4f48a33082200f449f4597938e01044f4858901f6058c2cb805b8832016c52b4597938e16545198a5f122e008408582e5148516562c4841b14ae058c020805b13d115362f6854c8827138c27082bf0825164e05e80b712d513fe01083d909fd163e27184df000d162e27184e101fe16241ea8a1d07f600bc52d458989c6138407f82bd07fa0f522bdc2bf09c6138407f857b07aa0ffc20d8af715d628922beca6116ae28822bdc3f707f615ec20385eb13a115ee58c8b0314c9159e57f8473008a273459489c08ac70f741ed8a268ac308b45684003880e000a2acc28b04ba06cc15881f30b05155603d833305f1154604a851304360cd20fac279156a07d4237454f808201522a6c411161d152e17a802b0bb9152606b85478b4a0eca287c2710a1e0ada29cc37b072e2c9c5bd452d85d22cb4073452b825a2cb4058447f855213e20fdc28303f50b2e11182ca84ab0a0423f424584ce15f2000c255000211141228180819f09ac0674529886a16fa06dc26b01b5149e1cd839d072e1df2291c28b0161148621183d48a2309ac06c450f849208fc0f1417d819605f2286c37d06f6217a285c3530e6d13a61a9835110d5139e1c0837d06f61c8a266c2930ff1053607f814c86ff0dfc1c0837d0e51064613c819081d309b4074414d82020532263c53d01cd10d65588512868310d41a041f38526031c0f941c1871e07021f6c0c500fe0fb41f241bb819606ec07744c382122a9c55644c187e611620f9cab10ade15e4071819303e512e60d9846687d70fac1f984ce868304d40a941d38682074a129c28f04a512de11483e889530fec24e41bb8376096a19cc2ab0192137c1418338840f0aac15c8b73015106ee10381ba88ff114c24784ea837701cc0dd41bf905a0d3c41941bb88fe06ea04ec28f013905c606280c70df1037606281bf02e203721fcc09507f1129e06f8b9902f5110e03c8442891b12d4052448b84ee10ee14c843a890309dc090447d84ba073a23dc18703e5107e20f847c88ef01f45bd42538a8215cc129446782b2099428442538366086c12944638436073a22dc4b506aa13421bac8ad06ea1fb2007c281001d115e140825a88ab0fdc22a42e184ce0b841f2444f965a04b2226c21b03ed0e8614f8428867b0a4419e84a30132179219ec3a1067906560ca84f48897111424184e6888701f4399414f81fe04040a7443b844e0ada090c38f02410b8603f82e088630a6c214c231056d105e14c8225056d104e20a83d4881b090410741c1892213a20b8c1c5038215ec0b841bf84ca)))) (q (q (ReplayFast.packedGroup 6 0xe613982710cd61a8c3528449027100de15282ca806701ec2a440318d9a1414379402f84e62b42015c6f30a021bba014c2770741009e13983a0804b09c42b04023887a11040d24021877a0f1422c401d89660cfa001c003059a007400183e3092e008c00e800307fa0d941b7802100660cb4166402180060b3401180030b1200741f181bd061e0b9c16d802511a6280c5008a0d13fe0f6c0218021142210642108a09137217844ec402580061624012842108320b9c013814b11c1009e0018589004a108420c82db004e10bc2e784730052270451d81c713c100a62e78aff005227bc59489308053173c02184730046159c4a28369017a270a013c8db119e23a4465804b0bc1009600182e7003a0f8c269802385ca000a010c479163a16642434007892e0792001c0390006001c470802111b5001e0018039000e015451940078042000c0038a0305be00c2003c003004227a42c78a57143a00dc0138a5b138e01041b480b90aa5000e01c8023000628542c78a248007008c001803911b6138c26f800711d1000e212802b00720074001805b006e28f417684dd09be13943e084c506ae00f451f87b5044e128c3d14003804600ac1ec801d005200dc0018a6b005e27342038024805f2d1c0ff8a6f0806009601282df1495000e27184df083611d40c2802700ae0104001402985be008c00e802f080e100c2c8858d005228044e18a4f01662b544c7402f805600bc2c685d1163100be27184df0052001c5254029965602f401f4023804600a401788cf13b20b7c05e89e4807f00744fd8a01141a1eec5cc895e805f00bc0144037803a138426e83fb1732017a017c8cf004e0c9c4da402980722782011c03f080200ac1ec802311ae10ac2e78473005226f401380468053063c0144027803a0dac1b78423168e01445c481ff05b20b7c1a140238056008c1ec854b088a2d5c2e8858d003a095c12381810232248401788f903ae047a011c02b07b2152c01f801d16ae17442e7858d08e622ec484802701662be447e8023030a063c05789028047013c01384010056111400e80ff0052240c2118b47006e2b5416f82d903d60fec011891306621294490403f80560f6401c8a150a96243a015c039005601b451b402b89c6138407f82bf004200fc50e8a5307ee245c01b83d513d200ac4e383ff0836295c0c788e100822c1a01fc4e309be001c01f80ff144228944ee83f7006e26f42f0804111ad00fe07f803f0afa0fdc01b857a807f17442c6801d007e247401582df14961eec1a38044807f17442c6840105be01b400e8a4711ca1eec012803e80bf132c02f406d89c6137422a405f83b20c2424e40398072016a01ec7b90079016e00e8247049e137426f87b9056e00f201cc03900b6132c02f84c514e1017e02d84cb007201540368a5f145610142b188f1084e17442c6802f166a25e4187805f00aa297c202899d11e202d40568978816b132c2b1801d0066075c08f83f702c6050427284270ba21764011820280db131402dc055059e0bb201ec7ad0f4e14043d5403980b6015401c8a5700aa138c26f803d0782271a01ec055059e04a401e403980b6138c26e806d144a00e422a8a6080730f74207801d09ba137c21385d10b9e2bfc01c88e880db103c27184df08e211b40c2841d00da173c2e38af7137901b6239806d07ba048c4de406d88e6103c09189bd1196010c19040398b1a103c15d8039004e1efc3de8659058e128422383ba806700cc5b6405b803a137c27987be80ab10cc07f84e109c60fc41ea84dd09be1bbc37980498a0206b2022ca6b173225da01fc97317322992011ca2b02820bd4492402181fe0fc4209401d803a00840a281470046012401f89ff146601141fb83fb022e045451b8a3d00da10bc2e8858d024e00bc18785fd12cd01160248021028e007401f8a3307ba27840228055146e138c270890f0a9605b417a8a3b0ce22c2202ac257048e0602022c021028e007401f8a33028a27fc011804909c6137402285d10b1a049c059830f016e262c22e8967027604442fe4045803a00fc0108147085e28ca01fc0ff004200dc08a811707f60fdc0248045004605140a3805b016a00840a38145004603fc01b83fb008a012408b811500b6009c52d8993007e015428e80b98b1a2cac2ca40b5816a01b40598996816b260c01f8b5a80db10bc2e8858d09fe02cc47e405b86ca0dbc16f832900da016c501406d804e016c5068a0116360d1a02dc5fd0b2501260228023003a00840a28a15008f27ec05e82df14310116011801d0042051407f83fd006e27fc17280bd145d00de27184e1057e1482011c01d0042051427184e101fe236c15f842307aa0fec16f81f8803b00840a3801d11c2101401b88d707ba2c5407f84e109c6016c010801d028e238402488c5008e008c1ea801b009a02a445f8131165201144744023883a008c4744047880a0cc41698047117d012602d8021028e00744708405119e051446984e309c2091c12784df01fe012408685f305a623c41988421097a0f5415b8131055e0114369868b08ca23a202dc021003a233c0a288d3048e093c26e83f707f60adc157838910f900de0108147003a238427184e1057a0ff458488e9085e173c57f8023965222fa00ec021028e00740a28a0300460b94018c0bd1485008e0108147003a) (q (ReplayFast.packedGroup 6 0x9c432382b501ea186c32b812d073a14c455885130c9a04040098019020a0a640eb8101020a00fa03bc08f076d014604286ab0c2a040c05d8105003200340428083029e01e44af825b02022a1c13380c50366004c02880d500ee028c5418095013207c431e818f0c6501de1428101150e257415382ab0d3629ec0c9818d0a1201da06ac0d5053a0aac36840d5802600640518a83012a18f414f862880a301e400c800d010a020c0a78103017604144af825b050a040454380ff150a257413380c5036603540b4805105d214042988ab10af208dc31a8101032a2a1a0b4c14f00320034042808300f2257407f8a8502022a1c08180bb020a257c12d80d5050a099c06281b3024205a424184ed06f204b42988ab10bf215bc2bc8237030e065614e82a70d12064c53d4187850a040454380130032028c314863515060a6c1cd81f1032a188a0b4c26700f206cc0e782e10ad21b24558829d046e18ba028c01300321b3c14e80a300a218ea06ac28504ce01e40d9810301fe140c28281870a6215a42c1812d01aa11f41588379090605a4276817b0cfd061e28182ad050a099c06281b30af2071429985850562061c07c82a70d25071609683e507161ba409086d4831f12bc546414f8032021405d8013029e028c0c7829d1586137426f821b0d661abc28086a8831f086c10e869e829f00640068085010602ec0808103020a053c0e2825b050a086c10e869f05360a7414f86830c4a1acc04a83a9046e29fc2a281ef0bfe2a040c784f4838b25540f6894e829f086c042860b043a01ec323869f0d4e120435786a90a020e8435940bb801a004c00c80cb0192021404181d90146079c0fc814f0c4a182c04a8981129602ec03d898d06b21a9a0a7c0190026032c0ec80a3020203fc0e289b7134626044ad81f10392283c50584bf029d071608080ff03f607144bd81ed133d07ee4a981ed129507e600c81d9001a03240428083049a183434e807912b6087c15b86b483cf006400680c90106180c323864d00f2086c4ad41d9849a032c0808013003204140ec4085801a006408280ff03c6078424b808483bf041407f855f0d39076610581d7891a08320e3c1b30899069619982e8833314cc17d4183851a060c42d406b909a215c07b806b10850646256846b08fd060e07a884301e21c640c185e3095e21520c1c8570702141c42c8183048a0bec40c81858936213a0c1c351109a0e7c2a340f396f60584058406b80d6141442d850710b20a0c090810909122ab41f9839309ba032406f8849109e03cc22c843d087e13dc1bb84af061901ae282885b0d82141c42c81fb0ec60a0c090884f155a04241f9845100d6014c15488490fee0bbc03280f300b100c60ad803082f3056c567803183422b04018817a82930cb40a4832882ef0e4c5568109028a1302079c383072a213417781770ec60ebc1d6885710b62154182834d0766170424c871901e605e20bbc857109a031c1778383072a05dc42d83ab10aa0c141a683b30b7e2ac42bf8239016105de07084f10762215c1a983ab10b6215c1c1839506c20ecc2e0853302ee140442c417782ee1c6407b81798a0a210a0bbc3e5067620620b6c33501cd01ae140884910ae048412a8b73109e05b442a8451060a0d342758aad00d2120c38c806b103105b626f86c102962dcc029848910aa13e41d18461026e213403687f680d70e1c03f806a82c7025c17141618b5215020aec17702f2096a0a5c4ed06c20d9c1788ac300a5051e3db87a90a0e1ef20a2c281001e09542d78451024d023620c85af087a023209dc39d098e0eca00ac015032104de00a8182826b00540b04053802a014a00fc015003d00d600a8034825f00540ae408d802a0232093c01507a9048e1d584af09ed035e03d80d6823f09bc02e85f4803713a400d4031802a0fdc00f401b90da0d3c43940158036005401886e6822f01ec28840b9854e069200ac0f50dce18e41ce8117002a006c379848109161b7c3618353017208da08bc6e7070203dc30b402b853200aa01cc29f0071044613582f8805708845b84015802a00aa086c2970161034e13b8428816f08b4249850e814b022406f404584e20112019c353006500e613b82b680371b9c00ac03905562dcc01c82b900720aac1d7801b002a02a40774039802a006c05280a30222043401c8639016e034c36186ad0dc60d442a88079022d02961e783c90036005415284b116e613e4052846f022a197208cc3810179045e30b807d0506048436f411584522da2088c2bf05860eac2578348821b00e405b81fd01f102de36685070ddd00e614f80b301ee185c1c0829f016e0adc5b980d3007202f41a886e2807309dc01c86b0816f0a7c00d801516e6029405b80f70462195430e864f0c0a192414783810a55042e1a880b90a4503ee13083530766169417c40e585562dca069c399073a18b2068c07d0aa102f61d985a5048902e629e83b2816f0a9411384b1081a10ea05ac2930a5502be138829f015d02ce13880af845a0ada056c079017d01b627d82ef00ca0c02035c3e50b560c6a02fc523012e0cd202dc1a900af0564032819880ab0a7c5b94051812a2a0a027c3a7018e0c14035852280970adc1248006808f0a0c06f404584422c7a021c49304fa0792020c1b5054a0c5a01fc299041500f6117810f03cd) (ReplayFast.packedGroup 6 0x12bc1d5888d00b2226a049c505026e1e0c4478093092206e40e081090fe2111408b873e81270df41ce8289114a03ec1a98393021204ec1d9833b0906024c2e085c30b9220ec2b585a70a5e146410f825d00fa0ac409981d5018206a407e4137827204da0aec44f0a2504e65b9823f024212bc25d83ab0512057409c8353110a0164449415d86fa0dec4424139873a04ec1d980950b8203740cc884e826f2dcc11f812103b22dcc11f8121038a2dcc11f812109761d8c3ba81390b8204dc1d941398a6615ac17d86fb021207f424181bd0eb1029605281ed003a0eac257876910d2016443140a590c604e4052887f015221a20a7c1250fb1029609c829309762dcc11f81210a1a053c41e80a510bd053e25783ab052601645b9823f024212ec0a7835310c9053e09d8095107d04e600e8768801700741d584bb095e2dcc11f80f9029e07f41ab800a826f0e643b9403386fa00ca00ec139003a03942828813003a1414072888f003a0394078837d0a0a057405e82890e5e1f9c0d48117026e11140348828817b0e641be873f0fe202f407d415d8a0a05741cc889c82bb0df40dc80fb8e7e03ec452401d803a04e607281ec803b03c4431801d0ffd00ce02e8032817b057409c401d8e3e0df44348399003a1f5c09c805d088a00cc0e0886e803b0a0409081e301ca05d41cc837d076602f42df8821039a0cec0ef8363003905d6232887e803b168c1778399075a0bfc1678357003902961a9817480170d1419f800b060e02920ebcb3303ae11ba0fdc3530e6907e6280888c83e3043c0ed8abc82f706041fb817a83df06cc03c846280b30bbc032805883db07b42828507116107b643f850110f9079e38f886f019a21f20f1c35310dd010e249804307722bd20efc1a500d1028e0ad80a283b30d4c3ba41d782be06020e7c2cd05d90726283888c802b046c00a40a586c60c2c05241c586f60df43b540898f060046280878080130044004808883870d4c44f41bd80fa01fa0dcc281024106b612a8052801f0954081800f010a12b423f41a588a6114402b419590ea1414455419384e610ea0c7c28f012a01ec29641878a0e21d20bcc835048a1ce20bbc3a71129000e560817b006206e40014175812a04ea0b9c501115105a629f85410a1215cc23d404b845a012a0b2c44503c6041c0ba40a987360bbc27d806508ca0c02039c2530a250136039804d015100ae25a802a806b00d4108415d888a070206fc27f01bd053e55682d70247048c21e80fe817f0b1405f414d811e10320a2c49f013904de130821f157e04b2099c31d06b60c7a093c27d09260802046c12d05aa071a002c0050119040e002814481ff00140bb4085800a04da029c00500a5015e00281268027119402b40058cb6040c009800501fe05ec1408084823f11240a04005820603fc5a28004822f01740b9812481470a9c0514105895606e4107407780ee083a000c28109ba0a840ad800115d205e2001c00302b9035e1c380d682030e2c08f40418446010206ec06b0e31036613583ec81ab09ac06e40bb84fe129a051c4dd08ad022e13f817a810b0f441e583c307a61bb43658507035901fe10c81b308f90146130838b01b1012603c81a4808f0e74289401983520ac2009c013029a040407f84c902a1004e00286cb000a004c07c83d107960f0c1e98109035a141c376401387a20f2c1e183d3002606b428286f08027004c00c8207007500361c98046800b00341168049000a08fc14c8050809300140068299053e1b1c0de823f045a077c36285010d7900360068005053e1bc41e883cb07860f4c024400d800a0a7431b800d000a0a7c14c86c7047e0acc028c0f700a100360068005053601fc331829905361a1434184db018e0a74009801901460254042853f076d021614c829b0d0a086c0d98265050a15ac284813305662a4a03fc07f0a66136c063800505320a1404580850cfe12e435740858a66120407b80850d52184c1f286da810b14cc26d80c7000a0a1404280bb09721a9a05dc37b01aa045c305408b8d8a1a7424086bb07ca03dc306407f800a0a6429f84fb01761ae2006c00505360a6414f829d050a003403f867f0dea1abc31d86c501aa1a5a03fc07f000a0a6c14c829f050a136404580c7073a041435986810d8e1a6c13481590366142429f8512820b140403f408b80fe001414f829d0a0218f203fc00505360a6414f829d050a19e437586350d7a1a4c06a86a8807f0e34096400d890604240068005047e13b41bc80190902022c14d8299053e0a741428085007e1acc363863d0d361b5c30c86e104ca06cc06381591536017403f853111ee15e201fc019001a022c08286250d3a1a84305805d007e036a082c4db04ca0414315862f0c4e188c3008a9b0366056418a410584ca136c06381050c1e1a4435d86d502b2102a082c0c704ca136c07f81050d0a1adc30681591536017403f8531038629d2082c0c704ca136c07f81b301aa182434683e500fe01742988a7502ca29da06ac1b3018e136c23380bb8a7e08da042c00505320a7c14e86810cce187c33686770c0e020e1f2803f8a622ac411b4005800a00fc11884dd09be197c33085010cad00fe0028247056d00160818013020a00fc13b8004807f020c15a814d007d020e0818013020a0016002825a807f197c13a8603071a))) (q (q (ReplayFast.packedGroup 6 0x21bc41085a708ed011e3ac80bd0ee9010e07b81948057002c04480470a4e00ac0ae837d02960ecc2e08533008604dc13b809702cd052e1be8173019a12040a54173812e0a5c09d415d8a4e0654019c7eb04ee048444f80330e7100ae0058089008e00aa030c0790665011e1a88353032a120444f402b8a4e0df4023802b019a12040a586fd0eee0ecc2df85c10a66169c030414b86fa1bec3ba80a981522c92015c37d012e0ecc09d85bf0b8208cc14b828f156214cc0ae8845005600940a5415d850204840c9887105f21c82023c527032a064c1d985bf15622154023877a811303f407b800b02ba149c044809706a20df40b983b30276170414b85330e7e04943f841738112025c1a880fd06fa09cc0b3c13b050a10ec059802b82760a5c015415d82e622aa008c0c7072e0df417783b3027616fc11c85a30021055604c80970eb9054e2518162829f0264024414d81320232024c21b009100ae1d9813b00560a3c38d414b8a2613340584149892e0f9a09cc6fb00c21dd2080c27909be124c034825508a2052a06bc839048a1cf2030c0c5060a0be406b807b00c103960be822308822b640ed4061863208d403040bd80fa0292054c5a70a660d441be830500f6035c24c82f3063100ae2e08533025a00ac3ad40a18902070a008c2ff066e15fa005c01100162de40508505111d0286008886301ea004402a888f0022002c14d839b0a0202cc446876f104a120424588850152212204fc72306a6054a018c0e501f90046008800b054e0c8c07880a116f203f40188101013e04e443f80bd113904e6282839b0e3e00cc4374031959e0a041e38030814303d4008409f89ba0eb4065830706aa0e3c248837702920ca42ed83f5087e116202bc41d0646027c0508281078e015a080c7f10a0a1f5a025c2a1161900460058b79020200441be814d019a03f41ce82830242012c2828139076505360808011001616fc2e08ab1019a0e74289814d0a0a2abc035808f096a04543df414d873a144c03580fd155a0424244848f09060a0c090839306761374064800b054200040108135029e06c4222814c829f04c43d6414d818e167c2b584db052e208443787d710d2099403e82f702ce1422001c2a1019209fc0ad8003159d04c611481310811040600880f8819b1da4282878280970df40f183b28087053c390401181ee002c14d804300aa02cc025801109021bec3c1839b03b204643ac401180221e12025c29b0166012c39e848109160e7438a81fb03821cd2025c29b016601541be810104ee120424582b7042e03341ce8297029a20bc40c835300f6012a0a6c39d048a14c45588513109e0d4c08c410185360154458839d016620e412285311562144c1db814d10b103461ce80a8816f16fc2e08ab10a66144c08e4063812a0a3c0314077873a04641d985291031010e005829b00aa14043c180b310761cfc1ce8079048a14c4558851310b6089c01787f1090a0404452848308b500ae2df85c1156214cc289812d1035002e00580550056200c015800b00ee204c07b804301ea1d52021c711090220241a9839b008600cc3e5404389022024021848b0fe603443fb40778056204c2808810805700ac00580f70305012e04a816c8057002c02a8077001600ac0aa404386760d841b1822d039a124c240827703be02cc2598249099e010c20a83488057002c0258077016e00ac240813880570a4c1ce813b0766023c04a85bf156213ec015884c816f012c03b800b02ba0a4c24080b7027603dc28540b7812a02da0aec481091603361ce80cd06a621440ae8830819b0e7441d885b00f2154205bc48b01ee1c6a031c07b02d9012e03180770016015444880f70e5605fc149839d016e212c28980950a7e14b42998079009609c441340b7853212d4113843b008a090405b88268097091406682e9104e221c03a804a80c701dc005805500c6055607a878280c7002c02a807702aa22c4149839d018e1fc40ac80f70e7e0494031853110762ac4022851310b5018e136844909b2049402e85310a6e018c2bc855b153905561498055116209cc21d839d10b6144c04a853f0a6617c40ba822d0166092412580f702aa1cfa0bac83b025a05d20aac26f0a5a01d40f2844b030102de1078079011e14b2036c39d00d902a61a980d080ef02a414a839b0a02002c4468481110a0d4c05b87df02b201dc42481990902221411b80d10a7e209429981fd02221c9a03bc4db053203d425a82270ede03dc063872704d601dc08840b78902221407a848b0ede21240688825016e043c3d741538e26034438b40a98a02002c0548231034a120424583570872054c0aa8acd039d070606880dc828714c41f240a98016070407a848109161d141cd80a9038a224c5588353028501de2988579156206c403b41c5815208dc42641c1801614040d2c1a501ea00420d2c0a91135060e0c1837e833303d43b7414d844e10ec25a814c83071204273417f81ea1dc20bac0f70e7d04be3f982450e21047606e81250fa5015e0d2818102fe057c097811d00ad04e61a988a4826f1d3409286fc82671d2c09286fa8217099c0f740fd83da13ba060c2190ab102961a8853881270e8c0854059850e060a00ec0790a59002e00e80590a0e204402c8505003a002c40940598ffe007600e80a5012607b404985070f02) (ReplayFast.packedGroup 6 0xae401e85e310ae0164453849f043a02640fb81c7106e1edc249822f00a1010e3f6873b024a14cc2c2853115621dfc14580b1114e00f44578043046e0edc42b808f096a04543db403d89762de442b803d101d0086010805381e21dfa010c28307260a2c03d88af0042215c11b853f02120cec090856b090620dc0de88a080432ab4261802101fe1104029880f054206bc0d14053851601ec45787ed00a6004c44c407b850607f40908aad021220dc45080210246120c1c1807d01e6229a03bc34f0aa901b62c1806386ba10d2030c0b110a6077444a405383521fb2028c1b1047609f40b284ea805700ac27d40478716017406d85350ada145c10c81b3039608f40674043851a136c3f6873b101e05640d48117008611140348836801f0aa4007836116ce0bc423481ac80870e2c02e80d5019d00ce001804901ee00460168003001600cc44483510e4e0e04023804900860aac2f1849f00a209844248099043a00442aa882509362212028c38106a220f404c8011103a126c080885f0faa026c1da8110808f0cac1ca88890092049c023882480930724431404786a20462008c12d0a6a14bc02880111079010e07c8033806600b414f8003001603d4240818300c2014c1cb835101a602bc02480470f3e010c0288757051e03a40b640538e4a1db4441839d06a603a4029406183260282029c76d108e018c441403381ea00b414f80b30016000c444835106fe014c04c872700a200cc3ab405184360142029c00b000622241a8839700a6205408c871680a7002c001802d11120dfc393882509621dbc05a8803096e1eba028c0610259012604f86f6808f026404b875e808701e403d8822805b000c4478003005a1414431402d81ea00b201dc49301ca01a2016c02d0006002c01d888909021dbc4248885052e054a01dc0f7005a09dc001803b0242064c3b78727110a1f7c0868b2d022100ee001800b111100b600181f8804b090c0484003804a03c4012800b0006010c283837d005a00ec141810903fa04842418093008d00ee001800b00860094283802d06fa024c3c0402d91521dec1418aad021207f409083f3091220d444f80d110aa117c44b8461010a01b440640258016000c021850700920aac27e85e3093e00ec1cb80770572009424d810100d22d2c21e805307ee022408e8051043a026439a82a30b6215dc016812902a21c12044c351072e0df42a3405185f604943f4402585720d441cb850706fa1cf442c80990766098410e85551146125c15685c10a6601440928075004a1fba03bc351072e178c24f837d057201dc044871501ba02642c385750b020eca044c2b904c20d441cb8119017a20640dc821d0132155441740778e7a20e442c8287029900ee0058003008601242f1849f09fa0aac28388a90572215402c803b020201a45a5843d08b21ecc117813e80771ce41be8835011a023c01d404982d6000a021c505055a065407e835100860e4c141833b024220ec452821f00fa017c07880cc80870e5c15680fd0a0a0df439f80431076126c07d404386a20e5c08c403d843a0062015cab30033097c14480188023087c0564003802203c40014011805600441be800b0e3e21d43eb839706a200f2015c02b05020044001800b0e3e21d41cb835100860aac08081191041010e1a8839706fa21fc09080a910dd00ae008837d0016010c1cb83510e3e00ac3eb803d8a8e0492015c003002203f42f1849f0016010c15c871f1086026401581e710de14c42d6809a805703f415c884300860d4443e8099009220841cb837d092e0ecc2e0853305d201d4012c03d028d004607a8003804a03dc3b4802b004a000c07b8aad02120fcc14180c90016004422c8441087a21d404b8351073a137c1be83b3027602dc142829315da096c3ff8205034d0046012800301ee002c43a837d012e0d4409d8293051e1ffc0008842800700ac01280f70ed2002c021809706a20e5c1be887d00060efc3eb8449002202dc1d940118962117c43480110281000e015802501ee1da40058043012e0d441be8003108600ce147813a8007117c434846100da000c3ff40258056009407c800b011200cc005807701ad03a610b803881af0d441ce837d0766028405b4033801601dc01940a184ee0cac100845f06c2123c59c8b5c80670e74019407780ee02263bd86fb06a20e5c1be83b3023216fc2e087590a66169c24d813880ef01dc01c837d012e0d441ce8217076604ec2e0823305260a3c29980a101ba02242aa818481430884000812e80ef0a7c1be8739014204040c98076804b00ac01280f88087061c43b4025804a0efc005804306a20e5c1be80d70a8e04ca06bc0d700850046230801081af0d441be839707660a7c05b84b108be1184059835106fa0e5c1d985c10a66025c06b80bd0e5a1c2c008811e817b0df41d985c10a66046409287ce804b002c0218351032602bc01286fb0f021d640a78762804b0d441be80970049022606e812d1031009609d8293051e1fdc06e802500ed010e14f877b0112010c454873901d21faa021c39d06fa14c4299853b156217042fb8043076612c4113834b09a2120c45481130fd502263bd81930166010c596817880870e742898854805700ac02180f710fd010e00580890056010c084848305060e4c1be80f7019a0434090833b0a7e)) (q (ReplayFast.packedGroup 6 0xa1c24f843709aa0d2c00a8033018600dc00740158006003401a809901e2004403b8149001d0026000802f002e00d407e84df003600942c18ab10a4600cc06582ab09fa178c0d58419002a03c40048010804b006c001800d002e00d404c8039005e087400c8027005204ac13c810f0906125c0f0800f00ea0d3c1c280bf16f5005e0178003001a0874028801716f2009c5b9801b0496006455e8028802f000c00685831562009400b8032806f020407c4025800200c200bc04f0a25004e016822f004d002601480130076045a001c00100060ae407a80fc800700dc01c8001005a00cc004800301f900260198037007200b425d80350746005c01280f7003600240084017897600cc01b802f08be00f400f8033006e00b4026821f004e005c00d802b005209fc1a081d6807b00bc1458035007200b4008838d0a5500de02681b5000200e4022802f01fa0ae422f832b09be0a9402080370962007c0198461083a0db41ca81f50356023c145802901ce016c29f801b0a66011c042804b033e09ec1af8075007900fe07a8032800703dc0128011007e14c4558800280a3000407e404f874e007a026c229004d012607b8010804b009c112829b004a0ada023c19d16c5010e2b781e903ed00e60008038800b0254002806d018100f617480108007006c27d801e8003000c000403b80060dd201cc003115900d600188a68067000c3bf402f800621e2016c003106d00a600187ec804f000c3db401f8006226200dc003101d004e001888a8023000c39d400f80062282006c00310ad002e00188ae800b086412e83708007002c00280031111002614980970039001600880f7005a00cc19c8027155a04241f9848305060e4c19883910912003c0148039001a130c002801f01be01d4004803b162201ac017821104a208a405d400d867200e401380290212120c22f806b007601d4006400f806a00cc19c810909060e4c007839706620e44286801b076616fc558801308be130c06f8075014a21ba009c00302aa1d9400987fa807701fc1f0816e8073000c3b7403580062172007c02d006a2ab408483f305060aa426f80c903fa06440078489026a130c23f845f00de003201ac0f700060122017c2a50429009e01380328053000c4124027892604240084023818e02540b480e3031a06242b8402187d60f3200bc4b1096d004e1498aa080031edc0008013092608bc0f840018002005c14d80d30f3a005c000801301ea00bc10b829b01a6122c240815b01ee1e84381874303660fe40a187b0802f004c00080f701ea120404388370916215c2408443002e11c445780210e1e1d4c0418806804305c439d82670efe0a440d9821b09b602541d4823700e605a42798a88802f12042218171091600e402a8027053e085c05381d3027a1cec4a68a8114fe099c42b81b3002e20043a9880b07160a3c295401783a6062c0b480610e850006009802102b6005c40f886100461c741c5800f10f60004420821b036600a405c82a708c2068419e805710e500a638e8767089e08da011c01302b603c4006800101161d9c03a8841020e086c0d9800f10f608dc29f81090ad6120c0e84017802e004c010800f0046056c07c80cb01720a9c05181a1083a015c02680ef06c2040a011c0010025005e01080130002005c10e821f102d005e009800110ae20dc0098281158211440ad808b020e003403a839301e2032426e825d0366072c2b48ab10372042456e801700e20b041bb83950a261dfa010c879106e008c0108197002600a43bf803508e222bc40784db04ba0a04445885711321cec1c581b3074a0bbc23280c500f204b42988535037215e42bf856d010e22840ab810b06220bac54740358502137415583af0bc606b40af81ba805316dc011c02101e2003403a810909061dfc01187f5100a01fc1d384350ad1008e10f825d10ae06cc03f80950ad2018c0f9402190f2008c01084f10026014c41b880f0e76087c03c81b9010e1edc114847111321194545402390f2008407080f9052e0ea426d81eb0026003403a888b106e203c44c821f05de119403284fb0a7e150c0dc81090ad6157428a88a1090611f4181804f047615340cd4021804222bc15c877e8043004c140802110f61ff440f8861024212ec100829310da21cc01a886709060e0c04b806508ee0584075402180260a0445781210976229c291853f0a66008439d826105f22282010c4b10156004c00680750502048415284b10976080419581030012117c453848301da10742918023042a14fc10b81b10ad6017c23e81be8027004c01488af0fda008443c803b0026008402288788077215c07b80f50e761dfc11b853f0a66044401d4013804221e444c87ed106e00a445787b70902228426d827701a610c420b8285053a03dc40788570efe1cec10d81b301b2004a014c7b7004200a443c40218042222a01dc49b114100d61d1817680470a942588201020a117c01a85ae80431fb412f80210e76049402e85310a6e14cc2b7855b0b0a010c01e88af09b60a3401d8857043a00643db880f054e011c41b8493067601a41178361004601440778459011e0f7c1f54047818a097c03c804680771fb4010873b0086137402c883704fa00ea02cc1250a66161410f80190f6e04c4407403d824a14cc2c285370ab614c42b7805d04be) (ReplayFast.packedGroup 4 0xe4001800d000a00cc04a828f0002001c00f83a7003a0122002c0f500030144000803909b2001c002801b005e0974001800d050e086c0d98033018e025402882a9003e0e9c073853f0a8214242b9815707dd00160178005006600040284005800e0974001800d050e086c0d980050046136401c4001800600340178287000e000401c80310bc600d4078849f013200441c6808c800f00b400480270006003407a8033051e03dc008801304e200e411582b704920a7c00583a90a5a063c03a8007001d004e001800d012a00fa004c02d0026000401c802f002e00d407e8003001a026410e8009036209240db8037004a00a400c8495002a00cc053809d152e127c272802115290056001800d0072098c10e843700290066001800d043a0a1c042801b003e00640158583008600ca012c003001a00bc10e8017006a000407e80090362092401b8251048205ec01240378006003427e84f9028a00ca012c001004e2d840334009800203f400482a9035600dc042811b004900de000802f002e00d407e8003001a0a1c27e847f0066127c0b180f9065e003a012c001007200bc00b803501fa002415481ab0006003404c821d010a125401285e30042029c54a84e5152d00960008039005e098c00b803501fa0aa40d58085092a000c0068099043a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17641 : (runProg 6 (evenMask 217) (s17641,get4 s17641 0) p17641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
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
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h80 h88 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u100 (R u72 Z2069 72) 100) 104)
  have u112 := (R u104 (R u100 (R u72 Z2074 72) 100) 104)
  have u120 := (R u104 (R u100 (R u72 Z2075 72) 100) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5554 u102 102) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1396,Z6508,Z1396,Z1396⟩,(R u49 Z2576 49),Z4122⟩,⟨⟨Z504,(R (R (R (R Z5792 u56 56) u102 102) u103 103) u120 120),Z504,Z504⟩,⟨(R u93 Z1535 93),(R Z7176 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2942,Z4366⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6050 u70 70),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2001 u40 40),(R u64 Z3267 64),(R Z5074 u20 20)⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z6250,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,(R u45 Z2333 45),Z3613,(R (R Z5308 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5604 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1440,Z6552,Z1440,Z1440⟩,(R u113 Z2616 113),Z4196⟩,⟨⟨Z556,(R (R (R Z5843 u56 56) u112 112) u120 120),Z556,Z556⟩,⟨(R u93 Z1590 93),Z7725,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z3011,(R Z4434 u102 102)⟩,⟨⟨Z931,(R Z6092 u70 70),Z931,Z931⟩,Z2176,Z3357,Z5147⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R Z6354 u88 88),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,(R u45 Z2394 45),Z3675,(R (R Z5358 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5658 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1485 93),Z6630,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2714 113),(R Z4255 u20 20)⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5962 u68 68),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R u113 (R u65 Z1704 65) 113),(R u124 Z3081 124),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨Z986,(R Z6150 u71 71),Z986,Z986⟩,Z2237,Z3463,(R Z5193 u20 20)⟩,⟨⟨Z1310,Z6416,Z1310,Z1310⟩,(R u113 Z2509 113),Z3759,(R Z5417 u20 20)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5720 u102 102) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1503 29),Z6676,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2787,(R Z4310 u20 20)⟩,⟨⟨Z724,(R Z6008 u68 68),Z724,Z724⟩,(R u104 (R u100 Z1850 100) 104),(R u109 (R u93 Z3150 93) 109),Z4670⟩,⟨⟨(R u93 Z1083 93),Z6194,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2313 109),Z3545,(R Z5253 u112 112)⟩,⟨⟨Z1354,(R Z6460 u88 88),Z1354,Z1354⟩,(R u49 Z2528 49),Z3823,(R Z5480 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5568 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1406,Z6520,Z1406,Z1406⟩,(R u49 Z2586 49),Z4134⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5803 u56 56) u102 102) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1555 29),(R Z7234 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u124 Z2973 124),Z4378⟩,⟨⟨(R Z904 u20 20),(R Z6060 u70 70),(R Z904 u20 20),(R Z904 u20 20)⟩,(R u109 Z2121 109),Z3317,(R Z5093 u102 102)⟩,⟨⟨Z1151,Z6258,Z1151,Z1151⟩,(R u45 Z2337 45),Z3620,(R (R Z5318 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5631 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u124 Z1448 124),Z6562,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z4210⟩,⟨⟨(R Z562 u76 76),(R (R Z5858 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1594 93),Z7835,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u124 Z3028 124),(R Z4450 u112 112)⟩,⟨⟨Z936,(R Z6106 u71 71),Z936,Z936⟩,Z2183,Z3382,(R Z5163 u102 102)⟩,⟨⟨Z1203,Z6368,Z1203,Z1203⟩,(R u45 Z2398 45),Z3710,(R (R (R Z5369 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1489 93),Z6638,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2754,(R Z4264 u20 20)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5978 u68 68),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R Z1736 u36 36),(R u124 Z3093 124),Z4526⟩,⟨⟨Z1024,(R Z6162 u71 71),Z1024,Z1024⟩,Z2241,Z3488,Z5216⟩,⟨⟨Z1327,Z6430,Z1327,Z1327⟩,(R u113 Z2513 113),Z3764,(R Z5423 u103 103)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1507 29),Z6684,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2828,Z4319⟩,⟨⟨(R Z748 u16 16),(R Z6016 u68 68),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u100 Z1858 100),(R Z3205 u128 128),(R Z4702 u112 112)⟩,⟨⟨Z1107,Z6206,Z1107,Z1107⟩,(R u109 Z2318 109),Z3563,(R (R Z5264 u56 56) u120 120)⟩,⟨⟨Z1359,(R Z6472 u88 88),Z1359,Z1359⟩,(R u49 Z2532 49),Z3855,(R (R Z5490 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5582 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1410,Z6528,Z1410,Z1410⟩,(R u49 Z2591 49),Z4164⟩,⟨⟨(R u12 Z513 12),(R Z5816 u102 102),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1566 29),Z7285,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u124 Z2984 124),Z4394⟩,⟨⟨Z921,(R Z6074 u70 70),Z921,Z921⟩,Z2144,Z3325,(R (R Z5111 u56 56) u120 120)⟩,⟨⟨Z1158,Z6270,Z1158,Z1158⟩,(R u109 Z2362 109),Z3637,(R Z5327 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5637,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u124 Z1457 124),Z6578,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z4228⟩,⟨⟨(R u12 Z569 12),(R (R Z5871 u56 56) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,(R Z1627 u16 16),(R u124 Z3032 124),Z4464⟩,⟨⟨Z967,(R (R Z6124 u71 71) u88 88),Z967,Z967⟩,Z2189,Z3451,Z5172⟩,⟨⟨Z1254,Z6386,Z1254,Z1254⟩,(R (R Z2433 u103 103) u112 112),Z3724,(R (R Z5398 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1493 93),Z6654,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2769,(R (R Z4278 u20 20) u102 102)⟩,⟨⟨Z671,(R Z5986 u68 68),Z671,Z671⟩,(R Z1788 u36 36),(R (R u124 Z3101 124) u128 128),Z4550⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z6178,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R u12 Z2249 12),Z3498,(R Z5227 u103 103)⟩,⟨⟨Z1331,Z6440,Z1331,Z1331⟩,(R u113 Z2517 113),Z3794,Z5442⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5737,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1527 93),Z6704,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2837 u103 103) u120 120),(R Z4336 u102 102)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z6024 u68 68),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R (R Z1920 u102 102) u103 103),Z3211,(R (R Z4718 u56 56) u120 120)⟩,⟨⟨Z1116,Z6214,Z1116,Z1116⟩,(R u109 Z2324 109),Z3574,(R Z5284 u102 102)⟩,⟨⟨Z1380,(R Z6482 u88 88),Z1380,Z1380⟩,(R u113 Z2552 113),Z3874,(R (R Z5505 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5594 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1414,Z6544,Z1414,Z1414⟩,(R u113 Z2612 113),Z4186⟩,⟨⟨(R u12 Z522 12),(R (R (R (R Z5828 u56 56) u103 103) u112 112) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1580 93),Z7390,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2990,Z4416⟩,⟨⟨Z926,(R Z6082 u70 70),Z926,Z926⟩,Z2158,Z3339,(R (R Z5134 u56 56) u120 120)⟩,⟨⟨Z1172,Z6278,Z1172,Z1172⟩,(R u45 Z2384 45),Z3644,(R (R Z5335 u20 20) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z5648 u56 56) u120 120),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u29 Z1476 29),Z6586,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u124 (R u100 Z2674 100) 124),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R u12 Z580 12),(R (R Z5954 u68 68) u70 70),(R u12 Z580 12),(R u12 Z580 12)⟩,(R u49 (R u1 Z1669 1) 49),Z3038,(R Z4482 u103 103)⟩,⟨⟨Z979,(R Z6134 u71 71),Z979,Z979⟩,Z2209,Z3456,(R (R Z5179 u56 56) u120 120)⟩,⟨⟨(R u93 Z1293 93),Z6408,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2498 49),Z3738,(R (R Z5410 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5703 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1498 93),Z6662,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2783 u102 102) u120 120),(R (R (R Z4297 u20 20) u56 56) u120 120)⟩,⟨⟨(R Z694 u16 16),(R Z5994 u68 68),(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1817 u103 103),(R u45 (R u29 Z3115 29) 45),Z4652⟩,⟨⟨(R u29 Z1044 29),(R Z6188 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u124 (R u100 Z2282 100) 124),Z3506,(R (R Z5243 u56 56) u120 120)⟩,⟨⟨Z1348,(R Z6452 u88 88),Z1348,Z1348⟩,(R u49 Z2523 49),Z3811,Z5463⟩⟩,⟨⟨⟨(R u12 Z471 12),(R (R (R Z5743 u56 56) u112 112) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1531 93),(R Z7029 u70 70),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2895 49),(R Z4350 u112 112)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z6036 u70 70),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,Z1990,(R Z3259 u128 128),(R Z5068 u112 112)⟩,⟨⟨Z1139,Z6228,Z1139,Z1139⟩,Z2329,Z3589,(R Z5298 u112 112)⟩,⟨⟨Z1384,Z6494,Z1384,Z1384⟩,(R u113 Z2556 113),Z3880,Z5531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1400,Z6512,Z1400,Z1400⟩,(R u49 Z2577 49),(R Z4126 u20 20)⟩,⟨⟨(R Z506 u76 76),(R Z5796 u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1536 93),Z7177,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2946,Z4370⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6052 u70 70),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2003,(R u64 Z3268 64),(R (R Z5083 u20 20) u112 112)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z6252,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,(R u45 Z2334 45),Z3614,(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5618 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u124 Z1443 124),Z6554,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2617 113),Z4198⟩,⟨⟨(R Z559 u76 76),(R (R Z5848 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1591 93),Z7761,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z3018,(R Z4436 u102 102)⟩,⟨⟨Z932,(R Z6094 u70 70),Z932,Z932⟩,Z2177,Z3359,(R Z5158 u102 102)⟩,⟨⟨(R Z1196 u88 88),Z6358,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2395 45),Z3680,(R Z5361 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5659 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1486 93),Z6632,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2731,(R Z4257 u20 20)⟩,⟨⟨Z618,(R Z5966 u68 68),Z618,Z618⟩,(R u113 (R u65 Z1705 65) 113),(R u124 Z3087 124),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨Z988,(R Z6154 u71 71),Z988,Z988⟩,Z2238,Z3464,(R (R Z5203 u20 20) u112 112)⟩,⟨⟨Z1316,Z6424,Z1316,Z1316⟩,(R u113 Z2510 113),Z3760,Z5418⟩⟩,⟨⟨⟨Z317,(R (R (R Z5721 u56 56) u102 102) u120 120),Z317,Z317⟩,⟨(R u29 Z1504 29),Z6678,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2805,Z4314⟩,⟨⟨(R Z745 u16 16),(R Z6010 u68 68),(R Z745 u16 16),(R Z745 u16 16)⟩,(R u100 Z1852 100),(R u109 (R u93 Z3151 93) 109),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨Z1095,Z6196,Z1095,Z1095⟩,(R u109 Z2314 109),Z3546,(R (R Z5254 u56 56) u120 120)⟩,⟨⟨Z1355,(R Z6466 u88 88),Z1355,Z1355⟩,(R u49 Z2529 49),Z3830,(R Z5482 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5572 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1407,Z6522,Z1407,Z1407⟩,(R u49 Z2587 49),Z4138⟩,⟨⟨Z510,(R (R (R (R Z5807 u56 56) u102 102) u112 112) u120 120),Z510,Z510⟩,⟨(R u29 Z1556 29),Z7244,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u124 Z2976 124),Z4380⟩,⟨⟨(R Z906 u20 20),(R Z6062 u70 70),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u109 Z2122 109),Z3318,(R (R Z5098 u56 56) u120 120)⟩,⟨⟨Z1153,Z6260,Z1153,Z1153⟩,(R u45 Z2338 45),Z3632,(R (R Z5319 u20 20) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1450,Z6564,Z1450,Z1450⟩,(R (R (R Z2651 u20 20) u36 36) u56 56),(R Z4218 u102 102)⟩,⟨⟨(R Z563 u76 76),(R (R Z5859 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1595 93),Z7844,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u124 Z3029 124),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R Z957 u20 20),(R Z6114 u71 71),(R Z957 u20 20),(R Z957 u20 20)⟩,Z2184,Z3385,(R Z5164 u102 102)⟩,⟨⟨(R (R Z1222 u8 8) u20 20),Z6374,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u109 Z2420 109),Z3715,(R Z5371 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5679 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1490 93),Z6640,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2757 u56 56),(R Z4265 u20 20)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5980 u68 68),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u100 Z1753 100),(R u124 Z3094 124),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z1030,Z6170,Z1030,Z1030⟩,Z2242,Z3489,(R (R Z5218 u56 56) u120 120)⟩,⟨⟨Z1328,Z6434,Z1328,Z1328⟩,(R u113 Z2514 113),Z3765,(R (R Z5427 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5732,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1508 29),Z6692,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2831,Z4320⟩,⟨⟨Z750,(R Z6018 u68 68),Z750,Z750⟩,(R u104 (R u100 Z1861 100) 104),(R Z3206 u128 128),(R Z4706 u112 112)⟩,⟨⟨Z1108,Z6208,Z1108,Z1108⟩,(R u109 Z2320 109),Z3564,(R Z5278 u102 102)⟩,⟨⟨Z1360,(R Z6474 u88 88),Z1360,Z1360⟩,(R u113 Z2549 113),Z3861,(R (R Z5495 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5583 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1411,Z6534,Z1411,Z1411⟩,(R u113 Z2602 113),(R Z4170 u112 112)⟩,⟨⟨(R u12 Z517 12),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1567 29),(R Z7332 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u124 Z2985 124),(R Z4402 u112 112)⟩,⟨⟨Z923,(R Z6076 u70 70),Z923,Z923⟩,Z2150,Z3333,(R Z5118 u102 102)⟩,⟨⟨Z1160,Z6272,Z1160,Z1160⟩,(R u109 Z2365 109),Z3639,(R Z5328 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5638 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1468 29),Z6580,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u124 (R u100 Z2662 100) 124),Z4230⟩,⟨⟨(R u12 Z573 12),(R Z5879 u70 70),(R u12 Z573 12),(R u12 Z573 12)⟩,(R u80 Z1638 80),(R u124 Z3033 124),Z4466⟩,⟨⟨Z968,(R Z6126 u71 71),Z968,Z968⟩,Z2197,Z3452,(R Z5173 u112 112)⟩,⟨⟨(R u29 Z1255 29),(R Z6402 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2457 u16 16) u40 40),Z3733,(R (R (R Z5404 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z5693 u112 112),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u93 Z1494 93),Z6656,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2778,(R Z4288 u20 20)⟩,⟨⟨Z689,(R Z5988 u68 68),Z689,Z689⟩,(R Z1789 u36 36),(R u124 Z3102 124),Z4552⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z6182,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,(R u12 Z2255 12),Z3500,(R Z5230 u112 112)⟩,⟨⟨Z1332,Z6442,Z1332,Z1332⟩,(R u113 Z2519 113),Z3795,(R (R Z5450 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5738 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1528 93),(R Z6876 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2838 u103 103) u120 120),(R Z4338 u103 103)⟩,⟨⟨(R u80 Z806 80),(R (R Z6030 u70 70) u71 71),(R u80 Z806 80),(R u80 Z806 80)⟩,Z1931,(R u64 Z3216 64),(R (R Z4720 u56 56) u120 120)⟩,⟨⟨Z1119,Z6216,Z1119,Z1119⟩,(R u109 Z2325 109),Z3575,(R (R (R Z5288 u56 56) u103 103) u120 120)⟩,⟨⟨Z1381,(R Z6484 u88 88),Z1381,Z1381⟩,(R u113 Z2553 113),Z3875,(R (R Z5517 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5597,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u12 Z1416 12),Z6546,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2613 113),(R Z4190 u20 20)⟩,⟨⟨Z525,(R (R (R Z5833 u56 56) u103 103) u120 120),Z525,Z525⟩,⟨(R u93 Z1581 93),Z7559,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2991,Z4418⟩,⟨⟨Z927,(R Z6086 u70 70),Z927,Z927⟩,Z2159,Z3351,Z5137⟩,⟨⟨Z1174,Z6282,Z1174,Z1174⟩,(R u45 Z2385 45),Z3645,(R (R (R Z5336 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5649 u56 56) u120 120),Z88,Z88⟩,⟨(R u29 Z1477 29),Z6588,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2682 49),Z4246⟩,⟨⟨(R u12 Z581 12),(R (R Z5956 u68 68) u70 70),(R u12 Z581 12),(R u12 Z581 12)⟩,(R u49 (R u1 Z1675 1) 49),Z3044,Z4486⟩,⟨⟨Z981,(R Z6142 u71 71),Z981,Z981⟩,Z2212,Z3458,(R (R (R Z5183 u56 56) u112 112) u120 120)⟩,⟨⟨Z1304,Z6410,Z1304,Z1304⟩,(R u49 Z2505 49),Z3741,(R (R Z5411 u20 20) u112 112)⟩⟩,⟨⟨⟨Z264,(R (R Z5704 u56 56) u120 120),Z264,Z264⟩,⟨(R u93 Z1499 93),Z6664,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2784 u102 102) u120 120),(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨(R Z695 u16 16),(R Z5996 u68 68),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u104 (R u100 Z1845 100) 104),(R u45 (R u29 Z3121 29) 45),(R Z4654 u112 112)⟩,⟨⟨(R u93 Z1070 93),Z6190,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2298 45),Z3531,Z5246⟩,⟨⟨Z1349,(R Z6454 u88 88),Z1349,Z1349⟩,(R u49 Z2524 49),Z3813,(R (R Z5473 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u12 Z472 12),(R Z5746 u112 112),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1532 93),(R Z7042 u71 71),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2921 113),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6038 u70 70),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1995,(R Z3260 u128 128),(R (R Z5069 u56 56) u120 120)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z6238,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,(R u45 Z2330 45),Z3591,(R (R Z5299 u56 56) u120 120)⟩,⟨⟨Z1385,Z6496,Z1385,Z1385⟩,(R u113 Z2557 113),Z3881,(R Z5533 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5561 u103 103) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1401,Z6514,Z1401,Z1401⟩,(R u49 Z2578 49),(R Z4128 u20 20)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5798 u56 56) u102 102) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1553,Z7204,Z1553,Z1553⟩,Z2965,Z4374⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6054 u70 70) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2084 45),(R u64 Z3274 64),(R (R (R Z5084 u20 20) u56 56) u120 120)⟩,⟨⟨Z1148,Z6254,Z1148,Z1148⟩,(R u45 Z2335 45),Z3615,Z5312⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1444,Z6556,Z1444,Z1444⟩,Z2628,Z4202⟩,⟨⟨(R Z560 u76 76),(R (R Z5849 u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1592 93),Z7789,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z3023 u60 60),(R Z4440 u103 103)⟩,⟨⟨Z933,(R Z6096 u70 70),Z933,Z933⟩,Z2178,Z3373,(R Z5159 u102 102)⟩,⟨⟨(R (R Z1198 u71 71) u88 88),Z6362,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,(R u45 Z2396 45),Z3684,(R Z5366 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5662,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1487 93),Z6634,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2734,(R Z4260 u20 20)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5968 u68 68),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1712,(R u124 Z3088 124),Z4506⟩,⟨⟨Z1017,(R Z6156 u71 71),Z1017,Z1017⟩,Z2239,Z3465,(R (R (R Z5204 u20 20) u56 56) u120 120)⟩,⟨⟨Z1321,Z6426,Z1321,Z1321⟩,(R u113 Z2511 113),Z3762,Z5419⟩⟩,⟨⟨⟨Z320,(R Z5725 u103 103),Z320,Z320⟩,⟨(R u29 Z1505 29),Z6680,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2807,Z4316⟩,⟨⟨(R Z746 u16 16),(R Z6012 u68 68),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u104 (R u100 Z1855 100) 104),(R u64 Z3169 64),(R (R (R Z4694 u56 56) u112 112) u120 120)⟩,⟨⟨Z1096,Z6198,Z1096,Z1096⟩,(R u109 Z2316 109),Z3547,(R Z5259 u102 102)⟩,⟨⟨Z1356,(R Z6468 u88 88),Z1356,Z1356⟩,(R u49 Z2530 49),Z3843,(R (R (R Z5484 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5573 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1408,Z6524,Z1408,Z1408⟩,(R u49 Z2588 49),Z4142⟩,⟨⟨(R Z511 u76 76),(R (R (R Z5812 u56 56) u102 102) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1557 29),Z7246,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2979,(R Z4386 u102 102)⟩,⟨⟨(R Z907 u20 20),(R Z6066 u70 70),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2133,Z3319,Z5103⟩,⟨⟨Z1154,Z6266,Z1154,Z1154⟩,(R u45 Z2339 45),Z3633,(R Z5321 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5633 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u124 Z1452 124),Z6574,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z4224 u103 103)⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1606,Z7846,Z1606,Z1606⟩,(R u124 Z3030 124),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨(R Z959 u20 20),(R Z6118 u71 71),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2185,Z3433,(R (R (R Z5168 u56 56) u103 103) u120 120)⟩,⟨⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z6378,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,(R u109 Z2421 109),Z3716,(R Z5372 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1491 93),Z6646,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2758 u56 56),(R Z4266 u20 20)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5982 u68 68) u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1763 u102 102),(R u124 Z3098 124),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z6171,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,Z2243,Z3491,Z5221⟩,⟨⟨Z1329,Z6436,Z1329,Z1329⟩,(R u113 Z2515 113),Z3767,(R Z5434 u102 102)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5733 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1509 29),Z6694,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2834 u103 103) u120 120),Z4322⟩,⟨⟨(R u80 Z757 80),(R Z6020 u68 68),(R u80 Z757 80),(R u80 Z757 80)⟩,(R u100 (R Z1868 u68 68) 100),(R Z3207 u128 128),(R (R Z4714 u56 56) u120 120)⟩,⟨⟨Z1111,Z6210,Z1111,Z1111⟩,(R u109 Z2321 109),Z3566,(R Z5279 u102 102)⟩,⟨⟨Z1368,(R Z6478 u88 88),Z1368,Z1368⟩,(R u113 Z2550 113),Z3866,(R (R (R Z5499 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5589 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1412,Z6536,Z1412,Z1412⟩,(R u113 Z2604 113),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u12 Z518 12),(R (R Z5823 u103 103) u112 112),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1568 29),Z7348,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z2987 124),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z924,(R Z6078 u70 70),Z924,Z924⟩,Z2151,Z3335,(R (R Z5123 u56 56) u120 120)⟩,⟨⟨Z1161,Z6274,Z1161,Z1161⟩,Z2382,Z3641,(R (R Z5331 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5639 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1472 29),Z6582,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u124 Z2663 124),(R Z4234 u112 112)⟩,⟨⟨(R u12 Z574 12),Z5886,(R u12 Z574 12),(R u12 Z574 12)⟩,(R u80 Z1644 80),(R u124 Z3035 124),Z4470⟩,⟨⟨Z971,(R Z6130 u71 71),Z971,Z971⟩,Z2198,Z3454,(R (R Z5174 u56 56) u120 120)⟩,⟨⟨(R u93 Z1281 93),(R Z6404 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2490 49),Z3735,(R Z5406 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R Z5694 u56 56) u120 120),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u93 Z1496 93),Z6658,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2781 u102 102) u120 120),(R Z4292 u20 20)⟩,⟨⟨(R Z692 u16 16),(R Z5990 u68 68),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1791,(R (R u124 Z3104 124) u128 128),(R Z4594 u102 102)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z6184,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,(R u124 Z2271 124),Z3501,(R (R Z5231 u56 56) u120 120)⟩,⟨⟨Z1333,Z6444,Z1333,Z1333⟩,(R u113 Z2521 113),Z3799,(R Z5455 u102 102)⟩⟩,⟨⟨⟨Z459,(R (R Z5739 u56 56) u120 120),Z459,Z459⟩,⟨(R u93 Z1529 93),(R Z6903 u70 70),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R Z2839 u103 103),(R Z4340 u103 103)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z6034 u70 70),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,Z1943,Z3237,Z4730⟩,⟨⟨Z1120,Z6218,Z1120,Z1120⟩,(R u109 Z2326 109),Z3578,(R (R Z5294 u56 56) u120 120)⟩,⟨⟨Z1382,(R Z6486 u88 88),Z1382,Z1382⟩,(R u113 Z2554 113),Z3878,(R Z5527 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5599 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u12 Z1419 12),Z6548,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2614 113),(R Z4192 u20 20)⟩,⟨⟨Z531,(R (R (R Z5834 u56 56) u103 103) u120 120),Z531,Z531⟩,⟨(R u93 Z1582 93),Z7625,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2997,Z4422⟩,⟨⟨Z928,(R Z6088 u70 70),Z928,Z928⟩,Z2160,Z3352,(R Z5143 u112 112)⟩,⟨⟨Z1187,Z6288,Z1187,Z1187⟩,(R u45 Z2386 45),Z3649,(R (R Z5347 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5654 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1483 29),Z6592,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2708 113),Z4250⟩,⟨⟨(R u12 Z585 12),(R (R Z5958 u68 68) u71 71),(R u12 Z585 12),(R u12 Z585 12)⟩,(R u113 (R u65 Z1695 65) 113),Z3051,(R Z4494 u112 112)⟩,⟨⟨Z984,(R Z6146 u71 71),Z984,Z984⟩,Z2224,Z3460,(R (R Z5188 u56 56) u120 120)⟩,⟨⟨Z1307,Z6412,Z1307,Z1307⟩,(R u113 Z2506 113),Z3756,(R (R (R Z5413 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5717 u102 102) u103 103),Z267,Z267⟩,⟨(R u29 Z1501 29),Z6666,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2785 u102 102),(R (R (R Z4300 u20 20) u56 56) u120 120)⟩,⟨⟨Z696,(R Z6002 u68 68),Z696,Z696⟩,(R u100 Z1846 100),(R u109 (R u93 Z3141 93) 109),(R Z4656 u112 112)⟩,⟨⟨(R u93 Z1076 93),Z6191,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2304 45),Z3540,Z5247⟩,⟨⟨Z1350,(R Z6456 u88 88),Z1350,Z1350⟩,(R u49 Z2525 49),Z3816,(R Z5474 u102 102)⟩⟩,⟨⟨⟨(R u12 Z475 12),(R (R Z5748 u56 56) u120 120),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1533 93),(R Z7165 u71 71),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2933 113),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6040 u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1996,(R Z3261 u128 128),Z5072⟩,⟨⟨(R Z1143 u88 88),Z6244,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2331 45),Z3594,Z5302⟩,⟨⟨Z1394,Z6498,Z1394,Z1394⟩,(R u113 Z2558 113),Z3883,(R Z5537 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5567 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1402,Z6518,Z1402,Z1402⟩,(R u49 Z2579 49),Z4130⟩,⟨⟨(R Z508 u76 76),(R Z5801 u102 102),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1554 29),Z7216,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2970 u60 60),Z4375⟩,⟨⟨Z883,(R Z6058 u70 70),Z883,Z883⟩,(R u109 Z2110 109),(R u64 Z3280 64),(R Z5087 u20 20)⟩,⟨⟨Z1149,Z6256,Z1149,Z1149⟩,(R u45 Z2336 45),Z3619,(R Z5313 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5624 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u124 Z1446 124),Z6560,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z4206⟩,⟨⟨(R Z561 u76 76),(R (R (R Z5853 u56 56) u112 112) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1593 93),Z7825,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z3026 124),Z4442⟩,⟨⟨Z934,(R Z6102 u71 71),Z934,Z934⟩,Z2182,Z3375,(R (R (R Z5161 u56 56) u102 102) u120 120)⟩,⟨⟨(R Z1200 u71 71),Z6366,(R Z1200 u71 71),(R Z1200 u71 71)⟩,(R u45 Z2397 45),Z3708,(R (R Z5368 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5674 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1488 93),Z6636,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2742,(R Z4262 u20 20)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5974 u68 68),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R Z1735 u36 36),(R u124 Z3092 124),Z4510⟩,⟨⟨Z1019,(R Z6158 u71 71),Z1019,Z1019⟩,Z2240,Z3467,Z5208⟩,⟨⟨Z1322,Z6428,Z1322,Z1322⟩,(R u113 Z2512 113),Z3763,(R Z5422 u102 102)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z5727 u103 103) u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1506 29),Z6682,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2810 u56 56),Z4318⟩,⟨⟨(R Z747 u16 16),(R Z6014 u68 68),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u104 (R u100 Z1856 100) 104),Z3183,(R (R (R Z4696 u56 56) u112 112) u120 120)⟩,⟨⟨Z1101,Z6200,Z1101,Z1101⟩,(R u109 Z2317 109),Z3550,(R Z5263 u112 112)⟩,⟨⟨Z1357,(R Z6470 u88 88),Z1357,Z1357⟩,(R u49 Z2531 49),Z3854,(R Z5487 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1409,Z6526,Z1409,Z1409⟩,(R u49 Z2589 49),Z4162⟩,⟨⟨Z512,(R (R (R Z5813 u56 56) u102 102) u120 120),Z512,Z512⟩,⟨(R u29 Z1565 29),Z7253,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u124 Z2983 124),(R Z4388 u102 102)⟩,⟨⟨Z920,(R Z6068 u70 70),Z920,Z920⟩,Z2136,Z3320,(R Z5110 u112 112)⟩,⟨⟨Z1155,Z6268,Z1155,Z1155⟩,(R u109 Z2361 109),Z3635,(R (R (R Z5323 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5634 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u124 Z1454 124),Z6576,(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z4226⟩,⟨⟨(R u12 Z568 12),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,(R u64 Z1624 64),(R u124 Z3031 124),Z4462⟩,⟨⟨(R Z960 u20 20),(R (R Z6122 u71 71) u88 88),(R Z960 u20 20),(R Z960 u20 20)⟩,Z2187,Z3434,(R Z5171 u103 103)⟩,⟨⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z6382,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,(R u109 Z2424 109),Z3719,(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5689 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1492 93),Z6648,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2760 u56 56),(R Z4268 u20 20)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5984 u68 68) u88 88),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1765,(R (R u124 Z3100 124) u128 128),Z4546⟩,⟨⟨(R Z1037 u88 88),Z6172,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u12 Z2246 12),Z3495,Z5223⟩,⟨⟨Z1330,Z6438,Z1330,Z1330⟩,(R u113 Z2516 113),Z3793,(R (R Z5439 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z5734 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1510 29),Z6696,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2836 u103 103) u120 120),(R Z4334 u102 102)⟩,⟨⟨(R Z776 u71 71),(R Z6022 u68 68),(R Z776 u71 71),(R Z776 u71 71)⟩,(R u45 Z1873 45),(R Z3208 u128 128),(R (R Z4716 u56 56) u120 120)⟩,⟨⟨Z1114,Z6212,Z1114,Z1114⟩,(R u109 Z2323 109),Z3572,(R (R (R Z5281 u56 56) u102 102) u120 120)⟩,⟨⟨Z1369,(R Z6480 u88 88),Z1369,Z1369⟩,(R u113 Z2551 113),Z3868,(R (R Z5504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5593 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1413,Z6542,Z1413,Z1413⟩,(R u113 Z2605 113),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u12 Z519 12),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1569 29),Z7350,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u124 Z2988 124),Z4414⟩,⟨⟨Z925,(R Z6080 u70 70),Z925,Z925⟩,Z2156,Z3337,(R Z5129 u102 102)⟩,⟨⟨Z1167,Z6276,Z1167,Z1167⟩,(R u45 Z2383 45),Z3642,(R Z5333 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1473 29),Z6584,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u124 (R u100 Z2668 100) 124),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R u12 Z579 12),Z5942,(R u12 Z579 12),(R u12 Z579 12)⟩,(R (R Z1654 u88 88) u128 128),Z3037,(R Z4478 u102 102)⟩,⟨⟨Z972,(R Z6132 u71 71),Z972,Z972⟩,Z2203,Z3455,Z5177⟩,⟨⟨(R u93 Z1287 93),Z6406,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2491 49),Z3737,(R (R (R (R Z5408 u20 20) u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5698 u56 56) u112 112) u120 120),Z194,Z194⟩,⟨(R u93 Z1497 93),Z6660,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2782 u120 120),(R (R Z4294 u20 20) u112 112)⟩,⟨⟨(R Z693 u16 16),(R Z5992 u68 68),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u100 Z1799 100),Z3105,(R Z4618 u102 102)⟩,⟨⟨Z1042,(R Z6186 u88 88),Z1042,Z1042⟩,(R u124 (R u100 Z2276 100) 124),Z3505,(R Z5238 u102 102)⟩,⟨⟨Z1347,(R Z6450 u88 88),Z1347,Z1347⟩,Z2522,Z3800,(R (R Z5460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z460 12),Z5741,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1530 93),(R (R Z6905 u70 70) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2893,Z4342⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z6035 u70 70),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R Z1948 u40 40),(R Z3258 u128 128),(R Z5064 u102 102)⟩,⟨⟨Z1128,Z6220,Z1128,Z1128⟩,(R u109 Z2328 109),Z3579,Z5297⟩,⟨⟨Z1383,(R Z6488 u88 88),Z1383,Z1383⟩,(R u113 Z2555 113),Z3879,(R (R Z5528 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5603 u112 112),Z35,Z35⟩,⟨(R u12 Z1425 12),Z6550,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2615 113),Z4194⟩,⟨⟨Z551,(R (R Z5839 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1583 93),(R Z7680 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2999,Z4426⟩,⟨⟨Z930,(R Z6090 u70 70),Z930,Z930⟩,Z2162,Z3353,(R (R Z5144 u56 56) u120 120)⟩,⟨⟨Z1192,Z6350,Z1192,Z1192⟩,(R u45 Z2393 45),Z3672,(R (R Z5354 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5655 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1484 93),Z6596,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2713 113),(R Z4254 u20 20)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5960 u68 68) u71 71),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z3080 124),(R (R Z4497 u56 56) u120 120)⟩,⟨⟨Z985,(R Z6148 u71 71),Z985,Z985⟩,Z2236,Z3462,(R (R Z5189 u56 56) u120 120)⟩,⟨⟨Z1309,Z6414,Z1309,Z1309⟩,(R u113 Z2507 113),Z3758,(R (R (R Z5414 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5718 u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1502 29),Z6668,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2786 u102 102) u120 120),(R Z4306 u20 20)⟩,⟨⟨(R Z722 u70 70),(R Z6006 u68 68),(R Z722 u70 70),(R Z722 u70 70)⟩,(R u104 (R u100 Z1849 100) 104),(R u109 (R u93 Z3147 93) 109),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨(R u93 Z1077 93),Z6192,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2312 45),Z3542,(R Z5249 u102 102)⟩,⟨⟨Z1353,(R Z6458 u88 88),Z1353,Z1353⟩,(R u49 Z2526 49),Z3821,(R (R (R Z5477 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨Z478,(R (R Z5749 u56 56) u120 120),Z478,Z478⟩,⟨(R u93 Z1534 93),Z7175,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2934 113),Z4362⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6046 u70 70),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1998 u40 40),Z3263,(R Z5073 u20 20)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z6246 u88 88),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,(R u45 Z2332 45),Z3595,(R (R (R Z5303 u56 56) u112 112) u120 120)⟩,⟨⟨Z1395,Z6500,Z1395,Z1395⟩,Z2575,Z3885,(R (R Z5538 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17641 ok17641)
