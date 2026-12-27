import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s33842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358953199) (lf 9076689871766028861448) (lf 57349)) (node (lf 6509797393) (lf 1080953531370700830) (lf 9076843027138708570180) (lf 6509797393)) (node (lf 97926681115943860034904130) (lf 94568603549726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321431) (lf 1153006725885853704) (lf 15101321431) (lf 15101321431))) (node (node (lf 1122313) (lf 3408159) (lf 8781388847497343172622) (lf 1122313)) (node (lf 7315234853) (lf 524323) (lf 7315234853) (lf 7315234853)) (node (lf 1044953874296242312) (lf 1080958476085624876) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443547845) (lf 1130533258909286422) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3473761) (lf 8560172038198548529174) (lf 10671480967)) (node (lf 64325255864357) (lf 6420169578360718196752) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 123157382692916) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 1130512371275055172) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777031044682629126) (lf 107212047908880) (lf 9002839861568947552294) (lf 10256777031044682629126)) (node (lf 1548443) (lf 9371909838938003128336) (lf 1548443) (lf 1548443)) (node (lf 1549287205854937160) (lf 139651399532616) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13724936101521842143284) (lf 1108015261108060268) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1204359) (lf 70926889394241) (lf 9076842994153359736840) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 918841537910636588) (lf 8707908146763358076998) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 918821190502973470) (lf 56630687899719) (lf 56630687899719)) (node (lf 106390194929471084095537232) (lf 972862741059141644) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 1044913185855504398) (lf 7453250302387237781643)) (node (lf 1433647) (lf 954875284275494988) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 9298122878036193493036) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 1044925283906158628) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957261) (lf 3244397) (lf 9002758795676143108132) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 8264852992934283558928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 116560447045686) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194343) (lf 1130537660042870852) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551422750854) (lf 9664225296) (lf 9076861025044543668262) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 6715389547731715719196) (lf 4362575901) (lf 4362575901)) (node (lf 761883) (lf 123159530176596) (lf 761883) (lf 761883)) (node (lf 69826975031351) (lf 666607517010395144) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630814725) (lf 3260675) (lf 9002749775282748817420) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 11678277678) (lf 1071986461069115472) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 8855355976573503766558) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 137998239399950) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 3391821) (lf 7305793440084505690132) (lf 112709673787525)) (node (lf 8781505959233624260750) (lf 1008923970718318659) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 11677466670) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957033582820) (lf 91269867634726) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161191059) (lf 3228023) (lf 9445615761434799013924) (lf 14161191059)) (node (lf 105015777091751) (lf 95667175669776) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 1008922871206674496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584211025) (lf 1153059506604736582) (lf 7584211025) (lf 7584211025))) (node (node (lf 118759605043336) (lf 963856087936163868) (lf 1044936275599687736) (lf 118759605043336)) (node (lf 4362592311) (lf 98966515908636) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 9372081028500401651824) (lf 1728667) (lf 1728667)) (node (lf 1112522164304265398) (lf 9002749773083725561864) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 1062926485121794060) (lf 1543626759)) (node (lf 7046733833) (lf 12215148598) (lf 9445795942803289505896) (lf 7046733833)) (node (lf 57729796874249) (lf 139648580960286) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 1130522263658627092) (lf 1876069) (lf 1876069))) (node (node (lf 9961376916589078724614) (lf 3539287) (lf 8707601875600417259542) (lf 9961376916589078724614)) (node (lf 7583670289) (lf 16107462768) (lf 7583670289) (lf 7583670289)) (node (lf 53331750395977) (lf 139649654702126) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792233005) (lf 1130512370469748792) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 3383707) (lf 8781623046772594769956) (lf 117110136283283)) (node (lf 1515577) (lf 7822320286348798918672) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 16912449600) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753663525096) (lf 1130531064315183192) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 8117414155484147122316) (lf 810737553727979550) (lf 9076689904751377694788) (lf 8117414155484147122316)) (node (lf 1144019320927797406) (lf 9298077833243826683932) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16980386013) (lf 1130511267736879112) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 9445561702846107680776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 1062924286098538504) (lf 155655)) (node (lf 1297089473536049168) (lf 10603749406) (lf 9076897070334237114436) (lf 1297089473536049168)) (node (lf 97926681115943859833552900) (lf 95668115193886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 698140415009931276) (lf 1827031) (lf 1827031))) (node (node (lf 13490004103) (lf 3277089) (lf 7231952417295469838350) (lf 13490004103)) (node (lf 130303739125925) (lf 138546787147840) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 7527172396562072010796) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 747687708499165220) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3195235) (lf 8707754997987748134934) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 7822122127965194256400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 918834384642506806) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368015970476) (lf 972885277557686299) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12282159251) (lf 918813493921603600) (lf 8560172046994641551398) (lf 12282159251)) (node (lf 1564827) (lf 9372026932528314974224) (lf 1564827) (lf 1564827)) (node (lf 14564384981) (lf 116561923440716) (lf 14564384981) (lf 14564384981)) (node (lf 139104664461525) (lf 1153059509691744372) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1335435) (lf 141304358904033) (lf 9445831918823750402056) (lf 1335435)) (node (lf 1026915284114751620) (lf 1080971124496269356) (lf 9076861042636729712710) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 1080950779504230430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709958095064) (lf 1062934733606715404) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 42334217707533) (lf 3178821) (lf 9076861011850404134926) (lf 42334217707533)) (node (lf 7449468943) (lf 13690830915) (lf 7449468943) (lf 7449468943)) (node (lf 100344237589254090412032012) (lf 9371954890327439704108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 1071946881670430756) (lf 16040911047) (lf 16040911047))) (node (node (lf 663569) (lf 3211631) (lf 828752496758816804) (lf 663569)) (node (lf 9002857885867424645268) (lf 774698305040252944) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319301) (lf 139650191573046) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175194287) (lf 1153029265336860699) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416376969) (lf 1143993478645571600) (lf 8560172056890246201400) (lf 12416376969)) (node (lf 8389107765) (lf 7895981168451274506268) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 123159664394326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086115580952630) (lf 7305586267904576503816) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 828739302619283468) (lf 13221568645)) (node (lf 7046750245) (lf 98960543318068) (lf 1108019656671526992) (lf 7046750245)) (node (lf 44535120453641) (lf 116558836432926) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 1130533258372415502) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3178833) (lf 9076689878363098628116) (lf 95118293049477)) (node (lf 7583686701) (lf 1135024762163740739) (lf 7583686701) (lf 7583686701)) (node (lf 16040681671) (lf 7822320302841473335342) (lf 16040681671) (lf 16040681671)) (node (lf 131957033566408) (lf 1044926383417786406) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 7748434236364146507923) (lf 3342711) (lf 8707755005684329529380) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 819734301314039824) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1144030862041055296) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084153425) (lf 138004279394384) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1302683) (lf 1080949679992627228) (lf 1153022668267192376) (lf 1302683)) (node (lf 4228309039) (lf 918820090991345692) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 1130480481410842632) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 7305658325498614562824) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764917767) (lf 3277077) (lf 8707908114877520871436) (lf 4764917767)) (node (lf 7046897673) (lf 112155286855744) (lf 9076897092324469669996) (lf 7046897673)) (node (lf 110514274869385) (lf 8264925065921484406828) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 1071941933398343700) (lf 7852630117) (lf 7852630117))) (node (node (lf 96216999387275) (lf 3277145) (lf 9445471638550141501462) (lf 96216999387275)) (node (lf 7583834129) (lf 1135039060579942512) (lf 7583834129) (lf 7583834129)) (node (lf 53331750395921) (lf 900818886352961588) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016824881924623227781164) (lf 1130522266074546232) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12147925125) (lf 734172510832263184) (lf 8707908128071660404772) (lf 12147925125)) (node (lf 4362543157) (lf 109960827043856) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 8855355999663247949896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662515) (lf 1153059507812696152) (lf 16443662515) (lf 16443662515))) (node (node (lf 855771350710796430) (lf 86865915412510) (lf 1062957271447371844) (lf 855771350710796430)) (node (lf 1056833) (lf 123155772080156) (lf 1056833) (lf 1056833)) (node (lf 14832803997) (lf 137997836746760) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131228) (lf 8560172030501967134728) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 286739) (lf 70927023841393) (lf 1152996279988125704) (lf 286739)) (node (lf 352291) (lf 1144021518340046878) (lf 1062958370958999622) (lf 352291)) (node (lf 125908377247941) (lf 98966650126366) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 1130494775330652172) (lf 1826975) (lf 1826975))) (node (node (lf 900799099506311300) (lf 3326247) (lf 7305793436785970806798) (lf 900799099506311300)) (node (lf 130303739076749) (lf 918844280247222307) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 109962706092076) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 882795697320525860) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973577) (lf 3178857) (lf 9076861016248450646038) (lf 1140973577)) (node (lf 103916265447589) (lf 6420178585559972954128) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610181) (lf 12214337590) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574767) (lf 1044942876092203076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429708439) (lf 963849490866135056) (lf 972868784883367974) (lf 14429708439)) (node (lf 2056371) (lf 6641539521041959993372) (lf 2056371) (lf 2056371)) (node (lf 123709622493385) (lf 123158993305676) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041812513980628) (lf 8707493781512778776584) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1089541) (lf 141304291885280) (lf 6051207673089068548108) (lf 1089541)) (node (lf 3691372583) (lf 1144021519279570988) (lf 1062968266563715152) (lf 3691372583)) (node (lf 13490512007) (lf 7822320294045380313118) (lf 13490512007) (lf 13490512007)) (node (lf 140752589652184) (lf 1107970729880502284) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 6789140490831622602772) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 1144026463994478659) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 98967723868206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 1130538757407031332) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724123619464) (lf 3309935) (lf 9002839860469435924516) (lf 79724123619464)) (node (lf 65424767508503) (lf 7895981161854204739600) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 1135017065582231616) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114718383) (lf 138001997496390) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563844233) (lf 783715955829489692) (lf 9445615772429915291704) (lf 14563844233)) (node (lf 12685058221) (lf 6715398554930970476572) (lf 12685058221) (lf 12685058221)) (node (lf 2056413) (lf 131956428636256) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 6125057697579801018376) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 882782498147827724) (lf 11074183301)) (node (lf 3825524745) (lf 963869282075697204) (lf 9003056061838852423768) (lf 3825524745)) (node (lf 48933703852101) (lf 9298122870339612098590) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 1130494775867523092) (lf 1892547) (lf 1892547))) (node (node (lf 6346382602072256233604) (lf 3391829) (lf 9076861015148939018260) (lf 6346382602072256233604)) (node (lf 4362461201) (lf 15033720928) (lf 4362461201) (lf 4362461201)) (node (lf 14966907023) (lf 8855392014166615818286) (lf 14966907023) (lf 14966907023)) (node (lf 15906726059) (lf 1071947981182058534) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 3375485) (lf 1044925280483409956) (lf 46732801187861)) (node (lf 135802505322663) (lf 918813493921579024) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 1144031961552699456) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192107241) (lf 138004682096720) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946329101) (lf 13087506460) (lf 9445777902016500924472) (lf 1946329101)) (node (lf 8523341871) (lf 1134992876326354972) (lf 8523341871) (lf 8523341871)) (node (lf 6510321693) (lf 698140414741495816) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 8707610875103090622472) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208302727) (lf 3277079) (lf 6125057700878335901710) (lf 11208302727)) (node (lf 15772000427) (lf 117653516083264) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 7822230229749414133804) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 1130493676490096662) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956871) (lf 3391835) (lf 7969741119849947774998) (lf 9731956871)) (node (lf 12148170899) (lf 16913031292) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 1008905279020466228) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127639725) (lf 1130533261190987832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670533) (lf 711647910458277904) (lf 9445777891021384646692) (lf 117108525670533)) (node (lf 1007677) (lf 112159850332176) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061472918) (lf 116561655005256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 1130534363923857512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140077751713934) (lf 900827138461597726) (lf 1153029265336959044) (lf 8191210140077751713934)) (node (lf 680003) (lf 9372026939125384740892) (lf 680003) (lf 680003)) (node (lf 9298167940976408625308) (lf 1130531058946473992) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9335178535360133824700) (lf 9076680864566774104072) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204357) (lf 70927023743041) (lf 9445705818034183798792) (lf 1204357)) (node (lf 1400995) (lf 94562496806956) (lf 1153030364848586822) (lf 1400995)) (node (lf 8412634141899923931268) (lf 8264961087021922041886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 70925010280529) (lf 891797947766325260) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11476770955) (lf 3522869) (lf 891790796914212878) (lf 11476770955)) (node (lf 1062944631225090188) (lf 1008916280780783688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 8855355984270085161004) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798663) (lf 90170356006948) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140957193) (lf 3309929) (lf 747687703466000420) (lf 1140957193)) (node (lf 134702591025301) (lf 7379409277394614468624) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 8855337975369133785142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735787) (lf 1071964473856475204) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118209782145171) (lf 1008885487811190800) (lf 8560262118987189125158) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 7895918118056491204636) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008925627905638600) (lf 138552156323916) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041811574325428) (lf 8707502788712033533960) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7305649320498383061004) (lf 4630585349)) (node (lf 819750800901554310) (lf 107214061174830) (lf 1071984262045827152) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 109961766567966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876647) (lf 828747553117241358) (lf 876647) (lf 876647))) (node (node (lf 95118293049483) (lf 3260743) (lf 7969732111551181389844) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 14227767363) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 954858784151830574) (lf 121509793800333) (lf 121509793800333)) (node (lf 13282160193960349040712) (lf 1130504672680280102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1204243) (lf 3277173) (lf 882795692287361060) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 9371720687753653223440) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 13690830912) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 1130533262130511942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118757323341960) (lf 900805692213452828) (lf 9002902921859335503928) (lf 118757323341960)) (node (lf 16980091053) (lf 95667980976156) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 139653010145376) (lf 2056415) (lf 2056415)) (node (lf 135805189939383) (lf 738665111048454152) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1006706695) (lf 3195149) (lf 8560181039900245147660) (lf 1006706695)) (node (lf 303113) (lf 12080144436) (lf 9445831962804215513176) (lf 303113)) (node (lf 48933166948361) (lf 9298167906335885885470) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 1130511268542185492) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980775231620) (lf 3359063) (lf 7305649325995941199894) (lf 7527046286980775231620)) (node (lf 368657) (lf 1135030264486920288) (lf 368657) (lf 368657)) (node (lf 130855441318030) (lf 8855446057362144362542) (lf 130855441318030) (lf 130855441318030)) (node (lf 68726792478797) (lf 1130538757541249062) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12147925139) (lf 3473789) (lf 1107975676206120996) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 1080943082922835984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1144037459110920256) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153054011731837160) (lf 138005219033168) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 846763051944411276) (lf 774706001822973982) (lf 7969885260326791331908) (lf 846763051944411276)) (node (lf 17114325175) (lf 7822338307344378200092) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 1130494775062216712) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 7305739390291907379208) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355835527) (lf 3440925) (lf 738668409583337486) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 123158389325888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258756) (lf 918828887084367916) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241445) (lf 85222218137622) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3318163) (lf 7969822184643240591382) (lf 96217938911371)) (node (lf 16308920467) (lf 1144052852273938499) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078722576) (lf 8855355988668131672116) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104396091597) (lf 1153022670079524920) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 783715955024183312) (lf 7305739406784581795878) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 116557896908816) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106603593) (lf 8855446071655795523656) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329169461) (lf 1153049058358591592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 4362330129) (lf 963857187447791646) (lf 9445705851019532632132) (lf 4362330129)) (node (lf 1728707) (lf 774706001621647390) (lf 1728707) (lf 1728707)) (node (lf 6510338079) (lf 1130534357481406472) (lf 6510338079) (lf 6510338079)) (node (lf 69826975227967) (lf 8560181037701221892104) (lf 69826975227967) (lf 69826975227967)))))) (node (node (node (node (node (lf 90117) (lf 141304358953151) (lf 9445624753240890982408) (lf 90117)) (node (lf 6510092317) (lf 1080950779504255006) (lf 9445777908613570691140) (lf 6510092317)) (node (lf 97926090784102505085681668) (lf 9297933719155262193694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843423) (lf 1153059502443986952) (lf 1843423) (lf 1843423))) (node (node (lf 9740205138888510980100) (lf 3522847) (lf 9002749776382260445198) (lf 9740205138888510980100)) (node (lf 7315234829) (lf 1335360) (lf 7315234829) (lf 7315234829)) (node (lf 1663051) (lf 11543248940) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1130537656955863062) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 3490145) (lf 8707745990788493377558) (lf 11745222791)) (node (lf 64325255864341) (lf 702640711002193936) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 131953475846196) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 107757508788251) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10256777044238822162438) (lf 900799095143424016) (lf 9445561719338782097446) (lf 10256777044238822162438)) (node (lf 2056381) (lf 8855446040869469945872) (lf 2056381) (lf 2056381)) (node (lf 1549291054346977352) (lf 7896161338824648720460) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104664576213) (lf 1130538762238869612) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1335431) (lf 70926084087873) (lf 9445777875628221857800) (lf 1335431)) (node (lf 99517413499013) (lf 954857684640227372) (lf 9003056051943247773766) (lf 99517413499013)) (node (lf 12027736550504451858498) (lf 954849988058808350) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 141302345490649) (lf 1130522263121756172) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1155085) (lf 3506491) (lf 1062927584633421838) (lf 1155085)) (node (lf 3154468903) (lf 963882476215304259) (lf 3154468903) (lf 3154468903)) (node (lf 59929625468997) (lf 8855446056262632734764) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257863) (lf 1130531060825522212) (lf 15638257863) (lf 15638257863))) (node (node (lf 139273) (lf 3309933) (lf 9445480653445977653284) (lf 139273)) (node (lf 9002857885867424759956) (lf 8855148803294062952464) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 123157516910646) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192058031) (lf 1107993268392067099) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659209) (lf 13087408144) (lf 7305793459875714990136) (lf 10134659209)) (node (lf 8389140541) (lf 774704902110019612) (lf 8389140541) (lf 8389140541)) (node (lf 778323) (lf 131955623329876) (lf 778323) (lf 778323)) (node (lf 13798732086116386390070) (lf 8559955857719852957704) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 7231871351402665394188) (lf 9463472261)) (node (lf 319525) (lf 11677491246) (lf 1099008059235991632) (lf 319525)) (node (lf 40136939708425) (lf 112160789856286) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 1044920335231418382) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3440973) (lf 882786896194338836) (lf 95118293082253)) (node (lf 385069) (lf 14362632278) (lf 385069) (lf 385069)) (node (lf 1062970472097464460) (lf 1135002771931004974) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080992019110461640) (lf 137999850012710) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013723795) (lf 3252619) (lf 891802891542118436) (lf 12013723795)) (node (lf 135802505339063) (lf 9371729694952907980816) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834291348) (lf 1080980466318344256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129722695761) (lf 118757658394704) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 237595) (lf 1008895937198424092) (lf 1062950674377605176) (lf 237595)) (node (lf 4362592303) (lf 819740898383806492) (lf 4362592303) (lf 4362592303)) (node (lf 2056395) (lf 139654889193596) (lf 2056395) (lf 2056395)) (node (lf 1144050110474928310) (lf 9445471630853560107016) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2617368583) (lf 3260687) (lf 1098955282677628940) (lf 2617368583)) (node (lf 466953) (lf 12214362166) (lf 9076897090125446414440) (lf 466953)) (node (lf 57730333745161) (lf 9372080983420424912926) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448974183116652550) (lf 3178841) (lf 8781388851895389683734) (lf 9961448974183116652550)) (node (lf 532497) (lf 16107044931) (lf 532497) (lf 532497)) (node (lf 62127843418185) (lf 7527091336166825705524) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630956) (lf 101165472284728) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537312389) (lf 3408255) (lf 9002983975657512042532) (lf 10537312389)) (node (lf 35737953558581) (lf 7896107262643771342864) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 17046683712) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 1130533263338471512) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 810734798842003486) (lf 9445624786226239815748) (lf 1302559)) (node (lf 532541) (lf 7896161312436369653788) (lf 532541) (lf 532541)) (node (lf 15101304989) (lf 891797947497889800) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719085) (lf 7305793433487435923464) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 548871) (lf 9445881521099197104318) (lf 1071931485487497224) (lf 548871)) (node (lf 1297089473536032784) (lf 13087522846) (lf 9445831951809099235396) (lf 1297089473536032784)) (node (lf 117111747322053) (lf 9371729702649489375262) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 738675560435449868) (lf 17114587351) (lf 17114587351))) (node (node (lf 9731907717) (lf 3326245) (lf 7969822180245194080270) (lf 9731907717)) (node (lf 130303739125901) (lf 138551552344128) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 7896107278036934131756) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 1130494776941264932) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973581) (lf 3228003) (lf 1044917583902015510) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 8264843985735028801552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 954863182198341686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298226494919463764140) (lf 972885282054144068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642899) (lf 918841536031588368) (lf 9076680881059448520742) (lf 14429642899)) (node (lf 2056383) (lf 138548129792016) (lf 2056383) (lf 2056383)) (node (lf 123709622509769) (lf 9298113888429124780108) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664461493) (lf 1153059509825962102) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597579) (lf 141304224686305) (lf 9445840926023005159432) (lf 1597579)) (node (lf 1026919682161262724) (lf 11544059948) (lf 9076897071433748742214) (lf 1026919682161262724)) (node (lf 12027736550504384708614) (lf 10603724830) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1153045214564942040) (lf 1130533258238197772) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3195205) (lf 9445840929321540042766) (lf 42334217805837)) (node (lf 61026049777679) (lf 13691805772) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 131952938975276) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 1130534359360454692) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3244399) (lf 7969822192339821985828) (lf 79724190736521)) (node (lf 1499191) (lf 7379472327789397770256) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 963880277192015936) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040943791) (lf 1153029267149291588) (lf 16040943791) (lf 16040943791))) (node (node (lf 14563860617) (lf 1144021517400522768) (lf 8707746009480191049784) (lf 14563860617)) (node (lf 4094009373) (lf 8264916049926136627228) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 131955757547606) (lf 1827037) (lf 1827037)) (node (lf 113039213249465437307715638) (lf 675614716265152520) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 8707691942095406694412) (lf 10000375941)) (node (lf 466983) (lf 107214463828020) (lf 1153055653616320592) (lf 466983)) (node (lf 57730333745223) (lf 9298113863140357341214) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 1130537656418992142) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3211601) (lf 1044916484390387732) (lf 112710479093893)) (node (lf 532527) (lf 1144031961552699459) (lf 532527) (lf 532527)) (node (lf 13624729743) (lf 109962840309806) (lf 13624729743) (lf 13624729743)) (node (lf 7449976939) (lf 1130531060959739942) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3449251) (lf 9002902910864219226148) (lf 1220629)) (node (lf 100617327796375) (lf 100065222246416) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 1080981565829988416) (lf 65426915254295) (lf 65426915254295)) (node (lf 8657969257) (lf 129752774836304) (lf 8657969257) (lf 8657969257))) (node (node (lf 1269907) (lf 1080971123422527516) (lf 8560262128882793775160) (lf 1269907)) (node (lf 4228309023) (lf 954848888547180572) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 698136016694919176) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 747672310303211528) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 9076861010750892507148) (lf 4765048839)) (node (lf 3154485291) (lf 112163272884288) (lf 9445831973799331790956) (lf 3154485291)) (node (lf 128107668906183) (lf 8855220876281263800364) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693637) (lf 1107970730417373204) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956875) (lf 3293529) (lf 7231871356900223533078) (lf 9731956875)) (node (lf 11216124835161132335120) (lf 1144046259834699888) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 62127843418129) (lf 918833285130879028) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091627) (lf 1044936279022436408) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295408773) (lf 878287698908119056) (lf 8781695104366632828964) (lf 14295408773)) (node (lf 12416639157) (lf 7822338300747308433424) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 9371864833728054919240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880275) (lf 1062977065811017832) (lf 16577880275) (lf 16577880275))) (node (node (lf 999886538786652302) (lf 107212987432990) (lf 1071964470836330564) (lf 999886538786652302)) (node (lf 565315) (lf 9298167905236374257692) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 972862740790706184) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 8707745983091911983112) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023841377) (lf 8560262102494514708488) (lf 77978150488493595035746308)) (node (lf 417827) (lf 783720904101576748) (lf 1071965570347958342) (lf 417827)) (node (lf 117111747289221) (lf 819741997895434270) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 828747552983023628) (lf 17114587295) (lf 17114587295))) (node (node (lf 1138699) (lf 3309873) (lf 882783597659455502) (lf 1138699)) (node (lf 130304812884109) (lf 918844288233209928) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 7986864231) (lf 1130511269615927332) (lf 7986864231) (lf 7986864231))) (node (node (lf 139279) (lf 3211625) (lf 6789149506826970382372) (lf 139279)) (node (lf 103916265447573) (lf 6641539514444890226704) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 1135007169977516086) (lf 48933972254741) (lf 48933972254741)) (node (lf 110621361578709332567834670) (lf 1130531062973005892) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12282159239) (lf 963849490866397200) (lf 1044926379995037734) (lf 12282159239)) (node (lf 1400987) (lf 711654507326717980) (lf 1400987) (lf 1400987)) (node (lf 15101272277) (lf 9298167931624653324364) (lf 15101272277) (lf 15101272277)) (node (lf 1135041812513980596) (lf 639585919246123016) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 872488965) (lf 1157564759124345056) (lf 6125057699778824273932) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 810743601377476654) (lf 1098997064119550032) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 7896107270340352737310) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 1153006726154289164) (lf 843877) (lf 843877))) (node (node (lf 86321394720907) (lf 3162439) (lf 7231862348601457147924) (lf 86321394720907)) (node (lf 131404458746023) (lf 1008922871206674499) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 819750793988456494) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 1153011674963247140) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731948684) (lf 3342703) (lf 9076626836764408348708) (lf 9731948684)) (node (lf 65424633159703) (lf 8264916043329066860560) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 954875276826345536) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372026984762366017710) (lf 1130522267014070342) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14564139157) (lf 89620667170844) (lf 891813886658396216) (lf 14564139157)) (node (lf 12685058205) (lf 7822203199355556839452) (lf 12685058205) (lf 12685058205)) (node (lf 1810587) (lf 9298240000213807661152) (lf 1810587) (lf 1810587)) (node (lf 140204310323415) (lf 6789140484234552836104) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 7969876222341210996748) (lf 13221666949)) (node (lf 7046897703) (lf 1008905279020490804) (lf 9003074076237361938520) (lf 7046897703)) (node (lf 57729796874309) (lf 9371909846634584522782) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 828747553519894548) (lf 1892515) (lf 1892515))) (node (node (lf 7526974222789667537028) (lf 3424597) (lf 6125057705276382412822) (lf 7526974222789667537028)) (node (lf 7583834159) (lf 15033172035) (lf 7583834159) (lf 7583834159)) (node (lf 16040648847) (lf 116559910174766) (lf 16040648847) (lf 16040648847)) (node (lf 16040943787) (lf 1130534359494672422) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 1062939679261327396) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 954842291477413904) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1080987063388209216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363565) (lf 134150821412944) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 85837127663780156267462668) (lf 1135014318951071772) (lf 9076861034940148318264) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 1144000075715313692) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 738675560167014408) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 9002758780282980319240) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3326231) (lf 6789140487533087719438) (lf 13355786375)) (node (lf 11745452171) (lf 117660831105088) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 98967589650476) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 882790749182656534) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938927759) (lf 3440987) (lf 8560036930209727168534) (lf 96217938927759)) (node (lf 16308936883) (lf 17046986878) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632368042000) (lf 12080119860) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104396091621) (lf 1071957876786708536) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136348821) (lf 878288798419763216) (lf 9076861023945032040484) (lf 117110136348821)) (node (lf 516147) (lf 9298077826646756917264) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 8265105225299742343240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 1130537662458789992) (lf 2007157) (lf 2007157))) (node (node (lf 2080612369) (lf 918821190502998046) (lf 8560262135479863541828) (lf 2080612369)) (node (lf 1614019) (lf 138548935098396) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 1062934733338279944) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 9445615746041636225032) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 70927023611969) (lf 8707908112678497615880) (lf 1335429)) (node (lf 1466531) (lf 107213926957100) (lf 8560262136579375169606) (lf 1466531)) (node (lf 8412670170696942895236) (lf 100066161770526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510288977) (lf 1130512367516958732) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3424567) (lf 8707754993589701623822) (lf 13624254603)) (node (lf 1062952877763674252) (lf 13422362691) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 112161729380396) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798631) (lf 137999715794980) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361882121) (lf 3342697) (lf 7969741127546529169444) (lf 44531361882121)) (node (lf 134702859460757) (lf 7526983229984559317008) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 109963377180726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194347) (lf 1130534361507938372) (lf 16175194347) (lf 16175194347))) (node (node (lf 100615985488007) (lf 1080971122617221136) (lf 8707908129171172032550) (lf 100615985488007)) (node (lf 1548349) (lf 8855148809891132719132) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 139651667968076) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 9076437670186895654920) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 738667310071709708) (lf 1409392645)) (node (lf 1035927981531652258) (lf 954870335063883822) (lf 1099005860212703312) (lf 1035927981531652258)) (node (lf 1646665) (lf 9371846796239801221150) (lf 1646665) (lf 1646665)) (node (lf 942183) (lf 882790748645785614) (lf 942183) (lf 942183))) (node (node (lf 112710479093899) (lf 3293511) (lf 8560027921910960783380) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 1135023662652096579) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 963865983540789294) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 882796796832153638) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 3309941) (lf 7969876235535350530084) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 783705504295010320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 1135019264605519936) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584211053) (lf 1130534361642156102) (lf 7584211053) (lf 7584211053))) (node (node (lf 118759605059732) (lf 918841536836894748) (lf 9076689898154307928120) (lf 118759605059732)) (node (lf 16980091037) (lf 810733699129049116) (lf 16980091037) (lf 16980091037)) (node (lf 1826971) (lf 9372081019704308629600) (lf 1826971) (lf 1826971)) (node (lf 1144050111280365782) (lf 7969732104954111623176) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1543577607) (lf 3244301) (lf 8707754992490189996044) (lf 1543577607)) (node (lf 860197) (lf 1144013269854871604) (lf 9445840970003470270552) (lf 860197)) (node (lf 57729259970569) (lf 131951999451166) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 81369229385748) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980976582788) (lf 3408215) (lf 738672807629848598) (lf 7527046286980976582788)) (node (lf 925741) (lf 1144037459110920259) (lf 925741) (lf 925741)) (node (lf 130856783528078) (lf 123156980039726) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727060930637) (lf 1153059504457252902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295408787) (lf 3506557) (lf 1153011673150914596) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 9664200720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 16107044928) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990184) (lf 140747891277904) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 990878240020267148) (lf 878296495940796446) (lf 8560181070686570725444) (lf 990878240020267148)) (node (lf 12819226783) (lf 8265060165114212745244) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 828747552714588168) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419772) (lf 828737103596027912) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 7969732108252646506510) (lf 11208417415)) (node (lf 1417261) (lf 131952334995520) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 954857684640202796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443613413) (lf 137998776270870) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3375457) (lf 8560117995003019984918) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 1144052856904466556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 101553901350691461164236816) (lf 112162266251316) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104396091565) (lf 1153059505665212472) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832446984211) (lf 810727102260609040) (lf 828753596270444582) (lf 47832446984211)) (node (lf 1564861) (lf 8265105194513416765456) (lf 1564861) (lf 1564861)) (node (lf 53332287348809) (lf 123158724870216) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936101522781798484) (lf 1153059508886437992) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6509813777) (lf 1008895937332641822) (lf 8707908145663846449220) (lf 6509813777)) (node (lf 1613893) (lf 7527046288075924013086) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 1130537656016338952) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634616894) (lf 8707754990291166740488) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))) (node (node (node (node (node (lf 155653) (lf 141304358887647) (lf 972852292208951304) (lf 155653)) (node (lf 6510092305) (lf 1080971123556745246) (lf 9003074065242245660740) (lf 6510092305)) (node (lf 97926681079912863791333380) (lf 783713200876404766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 698136016963354636) (lf 17114603743) (lf 17114603743))) (node (node (lf 9731907719) (lf 3178785) (lf 9076536752677232869390) (lf 9731907719)) (node (lf 59926403915789) (lf 548928) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 1135001672419377196) (lf 5167996939) (lf 5167996939)) (node (lf 15369543845) (lf 1107970730551590934) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 3514795) (lf 891795194960723990) (lf 11745353871)) (node (lf 64324987297813) (lf 7379400270195359711248) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 138550545711156) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 107762542051396) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10256777044239291965446) (lf 900799095143686160) (lf 7305793449980110340134) (lf 10256777044239291965446)) (node (lf 1564851) (lf 123154966773776) (lf 1564851) (lf 1564851)) (node (lf 1549291054346960968) (lf 8265096220299510841420) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 139104664576181) (lf 1130537662861443182) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1597575) (lf 141304359002353) (lf 9076861008551869251592) (lf 1597575)) (node (lf 810742502000967812) (lf 963864884029186092) (lf 9076843028238220197958) (lf 810742502000967812)) (node (lf 12027664485213765386246) (lf 963857187447767070) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 141302345474265) (lf 1044920335097200652) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 24740957888523) (lf 3350935) (lf 1107963581578215438) (lf 24740957888523)) (node (lf 3154436111) (lf 1008918473160097859) (lf 3154436111) (lf 3154436111)) (node (lf 59928551661581) (lf 123156845821996) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 1062939682415673380) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957257) (lf 3342701) (lf 7231952429390097743908) (lf 5435957257)) (node (lf 9002839869819446395028) (lf 86871082516496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 131953610063926) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114734831) (lf 1107993270875504708) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416376981) (lf 1134986279256612880) (lf 882806687403638840) (lf 12416376981)) (node (lf 4094074925) (lf 7527046286976412385308) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 138552693194836) (lf 778315) (lf 778315)) (node (lf 13798732086116386258998) (lf 8707529810309797806088) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 8560036924712169029644) (lf 10000343173)) (node (lf 3825524773) (lf 1135002774548742190) (lf 1108015258624950352) (lf 3825524773)) (node (lf 48933703852103) (lf 9298077834343338311710) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 1130531059349127182) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3457357) (lf 8560172037099036901396) (lf 112710479126669)) (node (lf 4362461229) (lf 14362001475) (lf 4362461229) (lf 4362461229)) (node (lf 8707854107422429315212) (lf 1144009971319963694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108541542600) (lf 972868789379727398) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161207443) (lf 3277175) (lf 7969885242734605287460) (lf 14161207443)) (node (lf 101717107859607) (lf 810727102059282448) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 14227767360) (lf 1761367) (lf 1761367)) (node (lf 7584194665) (lf 138003205521488) (lf 7584194665) (lf 7584194665))) (node (node (lf 253979) (lf 1008913529384468508) (lf 1098979471933440056) (lf 253979)) (node (lf 4362592287) (lf 100066027552796) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 16844980251) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 6789149491433807593480) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764852231) (lf 3326223) (lf 1152998479011381260) (lf 4764852231)) (node (lf 860217) (lf 1135007169977540662) (lf 9003083094431732973676) (lf 860217)) (node (lf 119310502125765) (lf 783720897457799212) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 1130531059751780372) (lf 7852597349) (lf 7852597349))) (node (node (lf 9961448981879765196806) (lf 3211609) (lf 9002749780780306956310) (lf 9961448981879765196806)) (node (lf 925761) (lf 16107724912) (lf 925761) (lf 925761)) (node (lf 44535388905489) (lf 8264961099116549947444) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016382146554406048989228) (lf 138001057972280) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12147990677) (lf 3441023) (lf 9076770951952484466724) (lf 12147990677)) (node (lf 3825655861) (lf 8265042144118633463824) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 1144052852273938496) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577896691) (lf 1130534362850115672) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563215) (lf 819744752982736926) (lf 972885277557784644) (lf 2080563215)) (node (lf 532537) (lf 116558702215196) (lf 532537) (lf 532537)) (node (lf 14832804045) (lf 1130512367248523272) (lf 14832804045) (lf 14832804045)) (node (lf 141304224653533) (lf 882780299124572168) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 155659) (lf 9408965512754617893054) (lf 1098953083654373384) (lf 155659)) (node (lf 303139) (lf 1134993975838007326) (lf 972886377069412422) (lf 303139)) (node (lf 117111478853765) (lf 810734798640676894) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 1130493675819008012) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490004101) (lf 3162407) (lf 8560117990604973473806) (lf 13490004101)) (node (lf 103915460010125) (lf 139646432993344) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925323) (lf 8265042159511796252716) (lf 1925323) (lf 1925323)) (node (lf 7986815079) (lf 828752501791981604) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898509) (lf 3309923) (lf 1062931982679932950) (lf 44531361898509)) (node (lf 101716973740197) (lf 85771570872336) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 963870381587300406) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 972885279906660420) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546503) (lf 954842291477438480) (lf 891803991053746214) (lf 10671546503)) (node (lf 1466539) (lf 139647641436176) (lf 1466539) (lf 1466539)) (node (lf 15101272279) (lf 9371900864724097204300) (lf 15101272279) (lf 15101272279)) (node (lf 139104664330421) (lf 5239505895649074839560) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1335443) (lf 1157564759124345056) (lf 6051171644292049518604) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1135014320024813612) (lf 9445831952908610863174) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 1144001175226941470) (lf 14430052551) (lf 14430052551)) (node (lf 140752589668572) (lf 1071941932861472780) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 6051207677487115059220) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 1135019264605519939) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 138550008840236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 1130537657895387172) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724123619464) (lf 3260783) (lf 8560118002699601379364) (lf 79724123619464)) (node (lf 31339772698647) (lf 7527046280379342618640) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 1008916274136809536) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718439) (lf 1153059506470518852) (lf 17114718439) (lf 17114718439))) (node (node (lf 14564139159) (lf 878288799225069596) (lf 9002893914660080746552) (lf 14564139159)) (node (lf 8389107757) (lf 8855211860285916020764) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 138552827412566) (lf 1810643) (lf 1810643)) (node (lf 140204310421719) (lf 8559964864919107715080) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 9445561705045130936332) (lf 11074117765)) (node (lf 319497) (lf 918833285130903604) (lf 1153056753127964752) (lf 319497)) (node (lf 48933166964745) (lf 8265105202209998159902) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 738675560972320788) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3244369) (lf 1098959680724140052) (lf 112711552835717)) (node (lf 385041) (lf 1080987066810892384) (lf 385041) (lf 385041)) (node (lf 16040681615) (lf 7822338317239982850094) (lf 16040681615) (lf 16040681615)) (node (lf 7449960523) (lf 1062940781927301158) (lf 7449960523) (lf 7449960523))) (node (node (lf 46731190509587) (lf 3187075) (lf 9076689887159191650340) (lf 46731190509587)) (node (lf 135801968418983) (lf 9297978747454954586128) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 14362001472) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584161873) (lf 138004547862608) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269899) (lf 10940022812) (lf 8707908139066776682552) (lf 1269899)) (node (lf 8523341879) (lf 963856087936139292) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 1130481580922486792) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 7969741112153366380552) (lf 2089211) (lf 2089211)))) (node (node (node (lf 9597689991) (lf 3162391) (lf 6051198666989325418510) (lf 9597689991)) (node (lf 11745468587) (lf 116553870237760) (lf 9445840980998586548332) (lf 11745468587)) (node (lf 119310502125705) (lf 95669054717996) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693605) (lf 1153059503249293332) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365063) (lf 3342681) (lf 7305658333195195957270) (lf 87420906365063)) (node (lf 3691421747) (lf 16912769148) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 954862082686713908) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873101) (lf 1130531062167699512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14295670933) (lf 711647908310794256) (lf 9003056033251550101540) (lf 14295670933)) (node (lf 12416630964) (lf 7896125277042280857616) (lf 12416630964) (lf 12416630964)) (node (lf 9076798002144061571222) (lf 7896161336625625464904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 1130533264412213352) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459926) (lf 900806791724818462) (lf 1098986069003206724) (lf 999903581552459926)) (node (lf 581699) (lf 131951865233436) (lf 581699) (lf 581699)) (node (lf 14832738461) (lf 1130522262853320712) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 8781532959386884407304) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1106053) (lf 70927023841345) (lf 8707836055084459556872) (lf 1106053)) (node (lf 1351843) (lf 810742495423397932) (lf 1098987168514834502) (lf 1351843)) (node (lf 8412670172896167502018) (lf 7379517371482252951582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 882790748511567884) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3375413) (lf 8560172033800502018062) (lf 1006739467)) (node (lf 846771849111306380) (lf 954873077803057219) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921925) (lf 7896125292435443646508) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927751) (lf 891802896575283236) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435957263) (lf 3228009) (lf 7231871364596804927524) (lf 5435957263)) (node (lf 101716973625493) (lf 6715326490739862650896) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 1144014369366474806) (lf 64327403610133) (lf 64327403610133)) (node (lf 13503521126143666995246) (lf 1062957274601717828) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14429642887) (lf 963877532305375248) (lf 1098969576328790054) (lf 14429642887)) (node (lf 2056363) (lf 7526983236581629083676) (lf 2056363) (lf 2056363)) (node (lf 14564368585) (lf 131955086458956) (lf 14564368585) (lf 14564368585)) (node (lf 1135041812513849524) (lf 7969633025762309292040) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1409359877) (lf 141304291786976) (lf 6789140486433576091660) (lf 1409359877)) (node (lf 100617059360903) (lf 819750800632234030) (lf 1153040260453302352) (lf 100617059360903)) (node (lf 15503909063) (lf 8265042151815214858270) (lf 15503909063) (lf 15503909063)) (node (lf 876645) (lf 738675560569667598) (lf 876645) (lf 876645))) (node (node (lf 95117487743115) (lf 3211591) (lf 7305649324896429572116) (lf 95117487743115)) (node (lf 131403384938639) (lf 1080980466318344259) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 100067235512366) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 1153059504323035172) (lf 1908841) (lf 1908841))) (node (node (lf 9731948680) (lf 3482023) (lf 9445561718239270469668) (lf 9731948680)) (node (lf 93696104730989123407855654) (lf 8855211853688846254096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 963882476215304256) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974385) (lf 1044943975603830854) (lf 1974385) (lf 1974385))) (node (node (lf 14564139145) (lf 85766403784732) (lf 8560181064089500958776) (lf 14564139145)) (node (lf 16980091061) (lf 7895990175650529263644) (lf 16980091061) (lf 16980091061)) (node (lf 1827027) (lf 9372026976508780085344) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 7231862342004387381256) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 8560172032700990390284) (lf 13221798021)) (node (lf 7046750217) (lf 1080962874132160564) (lf 9076861052532334362712) (lf 7046750217)) (node (lf 44535120437257) (lf 8855446048566051340318) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 882786895388696596) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3473749) (lf 6789140491931134230550) (lf 7527046280383705464964)) (node (lf 7583686673) (lf 15033983072) (lf 7583686673) (lf 7583686673)) (node (lf 130856783528134) (lf 9371900848231422787630) (lf 130856783528134) (lf 130856783528134)) (node (lf 9224444023324234301610) (lf 1098969578946330662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645083369476) (lf 3416479) (lf 1071946878650286116) (lf 10182981059645083369476)) (node (lf 7010591510958326464662) (lf 963849490866372624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 15033172032) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303419363561) (lf 138005084799056) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 103914386137229) (lf 1144000075715338268) (lf 9445831945212029468728) (lf 103914386137229)) (node (lf 12819292335) (lf 7527172387765978988572) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 1130493675550572552) (lf 8389369941) (lf 8389369941)) (node (lf 70926889558125) (lf 9445480638052814864392) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 7231862345302922264590) (lf 10134610055)) (node (lf 15772016811) (lf 123156241842240) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 819749694476828716) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 1130511268676403222) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671497359) (lf 3473755) (lf 7231952421693516349462) (lf 10671497359)) (node (lf 12282388627) (lf 17046683715) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226405969936) (lf 7527172400960118521908) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057823949) (lf 1098979471933243419) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283269) (lf 774708755769425936) (lf 9445831934216913190948) (lf 117110136283269)) (node (lf 516123) (lf 9371864802941729341456) (lf 516123) (lf 516123)) (node (lf 1777753) (lf 8855401035659521736776) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 1108013062084804712) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 4362330141) (lf 918841536971112478) (lf 8707836088069808390212) (lf 4362330141)) (node (lf 1630403) (lf 139648446742556) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 1130533257969762312) (lf 6510338135) (lf 6510338135)) (node (lf 70927023792239) (lf 891787498379329544) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1597573) (lf 70926889525345) (lf 8781695088973470040072) (lf 1597573)) (node (lf 1351717) (lf 900814488306475052) (lf 8707836089169320017990) (lf 1351717)) (node (lf 8412670172895966150788) (lf 9297978755151535980574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8657838169) (lf 85221547048972) (lf 8657838169) (lf 8657838169))) (node (node (lf 11476787339) (lf 3522871) (lf 9002902898769591320590) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 13423370312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 116559775957036) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 972867689868099620) (lf 6912794663) (lf 6912794663))) (node (node (lf 139277) (lf 3178861) (lf 8560036937906308562980) (lf 139277)) (node (lf 134702322458773) (lf 7822131135164449013776) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 7822338321638029361206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090799) (lf 1098986069003108379) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782210711) (lf 9663963152) (lf 9003056034351061729318) (lf 118209782210711)) (node (lf 4362575925) (lf 86871887822876) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 8855401042256591503444) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 7231790284410349322248) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 7969732107153134878732) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1008901984982138926) (lf 1108013059601662032) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 7896125284738862252062) (lf 44535120453701) (lf 44535120453701)) (node (lf 843811) (lf 882783600545136654) (lf 843811) (lf 843811))) (node (node (lf 86321394720901) (lf 3342663) (lf 8560036929110215540756) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 1135023667417153620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464516) (lf 1008901980485582894) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132506789388489) (lf 1130511269750145062) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10134659219) (lf 3162487) (lf 8560172045895129923620) (lf 10134659219)) (node (lf 101717107957927) (lf 7527055287578597376016) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1144026463994478656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 1130537660177088582) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972878684649324680) (lf 954848888547205148) (lf 9445624779629170049080) (lf 972878684649324680)) (node (lf 1135011022027194524) (lf 7379508363183486566428) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1728715) (lf 138554572243056) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365750) (lf 8560027915313891016712) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 972854491232206860) (lf 2617319431)) (node (lf 3825508361) (lf 954863182198366262) (lf 8781713156148537688168) (lf 3825508361)) (node (lf 57730333810761) (lf 9298239963929923944478) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 85222083919892) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3424599) (lf 7969732112650693017622) (lf 1171471)) (node (lf 4362444817) (lf 1144037463741677664) (lf 4362444817) (lf 4362444817)) (node (lf 130856783495310) (lf 131953073193006) (lf 130856783495310) (lf 130856783495310)) (node (lf 68727060930605) (lf 882806692436803640) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626131) (lf 3539325) (lf 8560262117887677497380) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 1134986279256588304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 1135039055815114816) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753663541484) (lf 140754333728848) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 990895282651873428) (lf 783715955963707422) (lf 8707755023276515573828) (lf 990895282651873428)) (node (lf 17114325167) (lf 8855355975473992138780) (lf 17114325167) (lf 17114325167)) (node (lf 15101305045) (lf 1130504670667014152) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672658288700) (lf 7969822176946659196936) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 8560027918612425900046) (lf 13355901063)) (node (lf 3020251173) (lf 131948912074816) (lf 3020251173) (lf 3020251173)) (node (lf 1044945627757707400) (lf 963864884029161516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676933) (lf 1044920335768289302) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3408225) (lf 7305793441184017317910) (lf 11745222795)) (node (lf 1482805) (lf 5829873768000938803216) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 116560312827956) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 891820488761327684) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 89619861864464) (lf 8560118003799113007142) (lf 47832447049751)) (node (lf 1548467) (lf 8855401004873196158992) (lf 1548467) (lf 1548467)) (node (lf 53332287332425) (lf 131954818023496) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724936101522781667380) (lf 1130534364192292972) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6510092319) (lf 1008893184392585246) (lf 8781695121958818873412) (lf 6510092319)) (node (lf 46734412161093) (lf 8264916051025648255006) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 1107970729612066824) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186097745982) (lf 8781541966586139164680) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))) (node (node (node (node (node (lf 286725) (lf 9445881521099734106334) (lf 1044909887320621064) (lf 286725)) (node (lf 1297089471254331408) (lf 10940039198) (lf 9076861041537218084932) (lf 1297089471254331408)) (node (lf 97926681115941660810297348) (lf 8855220868584682405918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 1130481581190922252) (lf 15101321375) (lf 15101321375))) (node (node (lf 110510650499207) (lf 3244321) (lf 8560036925811680657422) (lf 110510650499207)) (node (lf 95119232770189) (lf 1597504) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679563) (lf 1144008871808335916) (lf 1679563) (lf 1679563)) (node (lf 9003074085041038983332) (lf 1153059503383511062) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6420178585566483398790) (lf 3162467) (lf 8560181045397803286550) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 7526974222785304559632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 139650057355316) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 138001863278660) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546515) (lf 900827137522073616) (lf 882796791798988838) (lf 10671546515)) (node (lf 1564843) (lf 131951059927056) (lf 1564843) (lf 1564843)) (node (lf 123709622509781) (lf 8855392030659290234956) (lf 123709622509781) (lf 123709622509781)) (node (lf 134706483601589) (lf 1108016360619688046) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1204363) (lf 141304359002337) (lf 9445795890026731372552) (lf 1204363)) (node (lf 1026919682631049378) (lf 1008900880973979692) (lf 9445777909713082318918) (lf 1026919682631049378)) (node (lf 12027736542807803314182) (lf 1008893184392560670) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1153045214564942040) (lf 1130531059214909452) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42333143965709) (lf 3547567) (lf 9445777878926756741134) (lf 42333143965709)) (node (lf 7449468967) (lf 1080976073842098252) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947140) (lf 9298167914032467279916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 1130533259848810532) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957257) (lf 3162479) (lf 7305739405685070168100) (lf 5435957257)) (node (lf 9002857884217955877012) (lf 6420241635954756255760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 138550679928886) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735727) (lf 1130538759554515012) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14563860629) (lf 1135014318145765392) (lf 7969876246530466807864) (lf 14563860629)) (node (lf 4094074909) (lf 7822194192156302082076) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 139652204838996) (lf 680011) (lf 680011)) (node (lf 13798700558169410289718) (lf 7231799291609604079624) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 7231952416195958210572) (lf 11074084997)) (node (lf 2617548809) (lf 1144021519413788718) (lf 1153051255569743952) (lf 2617548809)) (node (lf 57729796874311) (lf 9371864810638310735902) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 1062934733740933134) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3490125) (lf 891794095449096212) (lf 112711552868493)) (node (lf 3154485265) (lf 14362894422) (lf 3154485265) (lf 3154485265)) (node (lf 1062970472097415308) (lf 7527172397661583638574) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131957033582792) (lf 1130522264866586662) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 14161436819) (lf 3309943) (lf 8560181053094384680996) (lf 14161436819)) (node (lf 135802102669479) (lf 98965710602256) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1135023662652096576) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194641) (lf 127553751547984) (lf 7584194641) (lf 7584194641))) (node (node (lf 1286299) (lf 1080953531236483100) (lf 1107986671322398776) (lf 1286299)) (node (lf 8523358271) (lf 900805692213428252) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 698134917183275016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 7231871349203642138632) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617434119) (lf 3195157) (lf 8707836057283482812428) (lf 2617434119)) (node (lf 860169) (lf 109955995164736) (lf 9076870070726705397868) (lf 860169)) (node (lf 128106595147973) (lf 7527055302971760164908) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 1130533258775068692) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365067) (lf 3227993) (lf 9076536757075279380502) (lf 87420906365067)) (node (lf 925713) (lf 1135039055815114819) (lf 925713) (lf 925713)) (node (lf 62128917192781) (lf 100067638165556) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630434348) (lf 972878684984377400) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14295474325) (lf 3506559) (lf 9445705833427346587684) (lf 14295474325)) (node (lf 4362543159) (lf 8855337954478412857360) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 7822338331533634011208) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 1130537661385048152) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572064459407374) (lf 89620801388574) (lf 1044942872669454404) (lf 86441664369572064459407374)) (node (lf 8657575993) (lf 117658213859356) (lf 8657575993) (lf 8657575993)) (node (lf 16980353237) (lf 85221278613512) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653501) (lf 7969876220142187741192) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 286731) (lf 2105473) (lf 1107960283043332104) (lf 286731)) (node (lf 319523) (lf 1135014319085289502) (lf 1044943972181082182) (lf 319523)) (node (lf 125907571875973) (lf 7379508364282998194206) (lf 125907571875973) (lf 125907571875973)) (node (lf 2089183) (lf 747682759690207244) (lf 2089183) (lf 2089183))) (node (node (lf 13490069641) (lf 3309863) (lf 9445561706144642564110) (lf 13490069641)) (node (lf 130304812884133) (lf 139651063988288) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 8855337969871575646252) (lf 1663115) (lf 1663115)) (node (lf 7047274567) (lf 1130504672546062372) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973577) (lf 3342691) (lf 9445777883324803252246) (lf 1140973577)) (node (lf 134702322573477) (lf 9371648630159615164432) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 1008906378532094006) (lf 48933972369477) (lf 48933972369477)) (node (lf 1957999) (lf 1130522266879852612) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 954870333050617872) (lf 9076689888258703278118) (lf 12282224791)) (node (lf 1466523) (lf 6346391615862070296604) (lf 1466523) (lf 1466523)) (node (lf 14564384969) (lf 8855446073854818779212) (lf 14564384969) (lf 14564384969)) (node (lf 134705544077493) (lf 630578719991365640) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 7158066364012550996100) (lf 141304291885296) (lf 639588118269378572) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1144008871808360492) (lf 1044953867785797712) (lf 1368103)) (node (lf 15503794375) (lf 7527172388865490616350) (lf 15503794375) (lf 15503794375)) (node (lf 140752589668568) (lf 1130537656284774412) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 81000833945388945089052676) (lf 3260741) (lf 6125057704176870785044) (lf 81000833945388945089052676)) (node (lf 131403384971431) (lf 1135019269370642508) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 139649520484396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781927) (lf 1107975678689460260) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724123619464) (lf 3285391) (lf 8707691955289546227748) (lf 79724123619464)) (node (lf 65424767508519) (lf 7822194185559232315408) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 13422362688) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040911023) (lf 108862053679174) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416360585) (lf 878296495806578716) (lf 9076680890955053170744) (lf 12416360585)) (node (lf 8389107741) (lf 94568469331996) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 139652339056726) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 8707538817509052563464) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 7305793435686459179020) (lf 13221601413)) (node (lf 860199) (lf 954862087988478004) (lf 8707908156658962727000) (lf 860199)) (node (lf 57729259986953) (lf 117658348077086) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 747682760227078164) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3375445) (lf 1107966880113098772) (lf 112711552966797)) (node (lf 925743) (lf 1080987068958376032) (lf 925743) (lf 925743)) (node (lf 16040845511) (lf 8855355985369596788782) (lf 16040845511) (lf 16040845511)) (node (lf 16040960235) (lf 1130533259983028262) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 3219847) (lf 972867685371740196) (lf 46731190509573)) (node (lf 135801968418967) (lf 900799095143661584) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 1135024762163740736) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8657969233) (lf 130852286480464) (lf 8657969233) (lf 8657969233))) (node (node (lf 1286173) (lf 10469531676) (lf 9003056044246666379320) (lf 1286173)) (node (lf 4228243487) (lf 10469507100) (lf 4228243487) (lf 4228243487)) (node (lf 8389402717) (lf 698139315229851656) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 8560036922513145774088) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10134560903) (lf 3211543) (lf 6051207674188580175886) (lf 10134560903)) (node (lf 11611234443) (lf 116561319460928) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 7527082324569524437036) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 738675561106538518) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387271) (lf 3359067) (lf 747680006884605974) (lf 96216999387271)) (node (lf 12282405043) (lf 16912449603) (lf 12282405043) (lf 12282405043)) (node (lf 62127843385361) (lf 963869282075672628) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057873069) (lf 1062950677531951160) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626117) (lf 734173610343907344) (lf 9076843009546522525732) (lf 99516339626117)) (node (lf 499739) (lf 8855355968876922372112) (lf 499739) (lf 499739)) (node (lf 9076770979996205891734) (lf 8855392028460266979400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 1071984265065775208) (lf 16309182643) (lf 16309182643))) (node (node (lf 999903581552459918) (lf 900806791725080606) (lf 1107993268392165444) (lf 999903581552459918)) (node (lf 614467) (lf 9298239962830412316700) (lf 614467) (lf 614467)) (node (lf 16980353181) (lf 1044920334828765192) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 9002893888271801679880) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1138821) (lf 70927023743073) (lf 9002983960264349253640) (lf 1138821)) (node (lf 1368227) (lf 878300894926897196) (lf 1107994367903793222) (lf 1368227)) (node (lf 7822338331541218279556) (lf 7527091324072197799966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338137) (lf 1130511268005314572) (lf 6510338137) (lf 6510338137))) (node (node (lf 9597722763) (lf 3424565) (lf 8707745986390446866446) (lf 9597722763)) (node (lf 1062952877763674276) (lf 963880282359513160) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710789) (lf 8265060173910305767468) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 1130512369127571492) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435957263) (lf 3260777) (lf 7305658340891777351716) (lf 5435957263)) (node (lf 134702591025317) (lf 711647910256951312) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584177088541573166) (lf 1130533261996294212) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 14429905047) (lf 1008895936393117712) (lf 1107976775717748774) (lf 14429905047)) (node (lf 2056347) (lf 7822131141761518780444) (lf 2056347) (lf 2056347)) (node (lf 15101272265) (lf 9298239989218691383372) (lf 15101272265) (lf 15101272265)) (node (lf 1103514964915290292) (lf 8559928836122088685576) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483101701) (lf 141304157569248) (lf 7231862344203410636812) (lf 2483101701)) (node (lf 127005875364007) (lf 95668450885678) (lf 1062977062656868432) (lf 127005875364007)) (node (lf 14430036103) (lf 8855337962174994251806) (lf 14430036103) (lf 14430036103)) (node (lf 942181) (lf 1130494775464869902) (lf 942181) (lf 942181))) (node (node (lf 112709673787531) (lf 3227975) (lf 738671708118220820) (lf 112709673787531)) (node (lf 855780147877691534) (lf 14228414548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 918829986595995694) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584161865) (lf 828753601303609382) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731932296) (lf 3195253) (lf 7305793448880598712356) (lf 9731932296)) (node (lf 93696104730989123407855638) (lf 94567664025616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1008918473160097856) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946281) (lf 1130531063107223622) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101165137297544) (lf 107212853215260) (lf 8707755016679445807160) (lf 101165137297544)) (node (lf 12684992669) (lf 8855220867485170778140) (lf 12684992669) (lf 12684992669)) (node (lf 1827019) (lf 138553498501216) (lf 1827019) (lf 1827019)) (node (lf 140204310192311) (lf 7305649318299359805448) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1105927) (lf 3178765) (lf 891789697402585100) (lf 1105927)) (node (lf 466981) (lf 12080930868) (lf 9445795934007196483672) (lf 466981)) (node (lf 57730333745221) (lf 123155906297886) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 882790749048438804) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582794) (lf 3539285) (lf 7231862349700968775702) (lf 7527046286980976582794)) (node (lf 532525) (lf 1135030259721961539) (lf 532525) (lf 532525)) (node (lf 122059348295822) (lf 117659421818926) (lf 122059348295822) (lf 122059348295822)) (node (lf 1941613) (lf 1130537658029604902) (lf 1941613) (lf 1941613))) (node (node (lf 10537312403) (lf 3441021) (lf 1098968476817162276) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1008885487811166224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1135030259721961536) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419347177) (lf 135250333057104) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 121506572181645) (lf 1144021518205829148) (lf 891820483728162884) (lf 121506572181645)) (node (lf 12819292319) (lf 109961632350236) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 747682759421771784) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 7231952413996934955016) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 7305649321597894688782) (lf 11208351879)) (node (lf 15771984011) (lf 123151745310784) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906121) (lf 100067101294636) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 891797948437413910) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745239183) (lf 3490139) (lf 7305739397988488773654) (lf 11745239183)) (node (lf 16308953267) (lf 17047249022) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755344) (lf 109963242962996) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507057823917) (lf 1130537659237564472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957683957892) (lf 774698305241579536) (lf 7231952430489609371686) (lf 7822230220957683957892)) (node (lf 417835) (lf 8855391997673941401616) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 117661166649416) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329300565) (lf 1130538761970434152) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 6509813789) (lf 954849988058832926) (lf 9002983993249698086980) (lf 6509813789)) (node (lf 1663171) (lf 6420241643651337650206) (lf 1663171) (lf 1663171)) (node (lf 8523620447) (lf 1071941932593037320) (lf 8523620447) (lf 8523620447)) (node (lf 69826975227999) (lf 7969885227341442498568) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1138823) (lf 70926889525313) (lf 9003056017858387312648) (lf 1138823)) (node (lf 3557138469) (lf 918828892922937388) (lf 9002983994349209714758) (lf 3557138469)) (node (lf 1630279) (lf 900806791725056030) (lf 1630279) (lf 1630279)) (node (lf 8657838161) (lf 137998105182220) (lf 8657838161) (lf 8657838161))) (node (node (lf 13624270987) (lf 3359035) (lf 972855590743834638) (lf 13624270987)) (node (lf 1062952877763625100) (lf 954875276826345539) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 117659287601196) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 1130522264732368932) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435957261) (lf 3195245) (lf 8707610890496253411364) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 7895918111459421437968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 112162400469046) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203907735783) (lf 1098986071620747332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782145159) (lf 10939924496) (lf 9445777892120896274470) (lf 118209782145159)) (node (lf 4362575917) (lf 9297870667660967264284) (lf 4362575917) (lf 4362575917)) (node (lf 761931) (lf 117661971955796) (lf 761931) (lf 761931)) (node (lf 69826975162455) (lf 7305577260705321746440) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 8560027917512914272268) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1008901980485607470) (lf 1153049056546455632) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 8265060166213724373022) (lf 48933166964805) (lf 48933166964805)) (node (lf 942187) (lf 1130511268139532302) (lf 942187) (lf 942187))) (node (node (lf 95117487743109) (lf 3375437) (lf 828743700665794580) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 1144030862041055299) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 990904631520952460) (lf 1080959575597252654) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1080992019110461640) (lf 1130512369261789222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 3211639) (lf 9002893903664964468772) (lf 12013707411)) (node (lf 135802102669491) (lf 8855220860888101011472) (lf 135802102669491) (lf 135802102669491)) (node (lf 9002984002601856041108) (lf 963886874261880896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584211049) (lf 1130538759688732742) (lf 7584211049) (lf 7584211049))) (node (node (lf 118759605059720) (lf 954870333855924252) (lf 972878680488017976) (lf 118759605059720)) (node (lf 1564735) (lf 7822230220953321111580) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 139654083887216) (lf 2056403) (lf 2056403)) (node (lf 1144050111280234678) (lf 8707601867903835865096) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 1044912086343876620) (lf 4764803079)) (node (lf 7046897701) (lf 1008906378532118582) (lf 9076861061328427384936) (lf 7046897701)) (node (lf 48933703852041) (lf 138549069316126) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 137998642053140) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81604190059559036492267526) (lf 3490135) (lf 8560027923010472411158) (lf 81604190059559036492267526)) (node (lf 7583834157) (lf 16107044899) (lf 7583834157) (lf 7583834157)) (node (lf 1071978770662473870) (lf 138550143057966) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722466349) (lf 1130511270958104632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670547) (lf 3359103) (lf 8707836070477622345764) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 1143993478645547024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 1144046255204073536) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753663541480) (lf 1044953871208480856) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 990895282651873420) (lf 878297595452440606) (lf 9002902928456405270596) (lf 990895282651873420)) (node (lf 17114325151) (lf 112160655638556) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 882790748243132424) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672121417788) (lf 8560117987306438590472) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 8707601871202370748430) (lf 13356032135)) (node (lf 3020201997) (lf 131954482479168) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296258696) (lf 1008900880973955116) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906676901) (lf 1130531059885998102) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3440993) (lf 882787995705966614) (lf 96217938911367)) (node (lf 31339638464533) (lf 6346382602065745772560) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 117659824472116) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 891820486613844036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256632915856606773254) (lf 79169334018064) (lf 8707691956389057855526) (lf 10256632915856606773254)) (node (lf 1548459) (lf 117657408552976) (lf 1548459) (lf 1548459)) (node (lf 12691792317210438565960) (lf 138551887888456) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13724904574675183108148) (lf 1130537662727225452) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 4362313745) (lf 1008913529518686238) (lf 9003056050843736145988) (lf 4362313745)) (node (lf 55531042054213) (lf 8855211861385427648542) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523603999) (lf 1130538755527983112) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 9002902895471056437256) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p33842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1645988b9129a24bc4278871010600140c153cf804e03629e6c347047d4f2e1f58039080d4f263ab83e722b54ef61f993bca78f4e9c38153c58eca1f8c3c853c3a7860a9c8aa47178e6a1fcc39291550d960a9c38b47c387d600e420393150a261f0c8ab8319216d4f0e26982a520f14c9699288aa8f5307540bb47a58f5218ec3d247c38072101c98a850d22ae19d43e153bd80a64ef29e0c6a525dd4efe0188039006a42dc89c852f07e619dc9dec47108354eee1f686990a8e10a29dcc3df276f184c0f653b5a55a22d29d9c1b5035e453c85b8549027606029d6c8bb275a1ae29d8c5b709794ebe32a8732a75b23e448c53aba61a24429d4c705274f19543c8531587d619bc28884068ae30fd423493148adf15bc2da8570a74b162427f856c814318240248217036a15b404885bd0a0e13fc07b802f082e09cc05b80a0a74703dc83c53a18eca1a0432f539f801a03829cec513080d4e6e1f58069088215349cbd395272e060a9ccc6810a5a4c5a483c3f3120d06061f6842903024e5e9c288b8a72b1a642a6842886bb1ab4039843886b70d6c1c2835ca727010c0959358a72301840f28180a71f13fc29f538d8cea1b129c5c79105e61c329c4c94310c14e1e2af8438a70b24bc438432986520df419253838bba180431452ab80fe4aaa9c0c1670bd214f29bfc6030c594df63078725100d4afe1ee92be8f471a3433287630d7224444a6893d0f454dee10a804d04494de624384d68f331de45f247958bba1644314470d8f32191c3ca47098e1a191438453778bc24dd6415862ca6e71a141165371829200ba9b7c52b0b8d4db604b80d0a6d71d943c953698eca1a043c9536781f600ba120c3d707b609029b2c3d506a94d8e32e802ea6c3190c3228732a6bf16e426b535d812e041a9adc6090b8d4d6604b80d4a6af1f343e588308f871d943cb47bf8f7e193c3e1529383924a4c2e353558d5e09029a9c5df25f94d3e2d5934ea6a3180c314934f8b5e1352318c3f30bba177c20e462f8c6216ac317534d8bc64bf219bc33712ca226e4a5889aa6970a5c14f826f01a54d261ed81ee83bf071c0ef53478c0e18a29a2c205268708045e75341812e034a99fc1cd038e034a99ec8b5126f253c49b533b843209bc0175339854a2cea99bc0f102694cd634e842787da109a999c5bb09ad4cc61f6806b085124e64978938a65f0bbc1cc4f97822a3e5a996c2170d56197a422c88f108a22ec2154559828a1564285532b88ea1afa994c60309ad4c9e355807104794bee03692faa64b253c4285323a61a2322990c8b3129a213a98fc461088e379298ec5192637255c469c94b11a54c66398810709ad4c5e1f98473262b012420d53138cbe1f3c3b585c6a6231a7c360530f87d61012211c3ed08454c364a688b2a61716cc2e284be8fb71f1c3ed530980da4c1e03984d68fb31f1c3ec530580ee4c02981c69f0d7d4c0603f84d68ecf1f3c3b352ff87d6199c2298404a5fb180c31447678ece171a97dc26d013a041a940c78d0fd9036e30983df1015035e06b801701b536ee1eb92808f131f3430587b710111e0e3c487830cbd12c61d686e10fbd07b60e481ec895712ac2cf84b09b6b172c2be86209ab336d46ac8d531022355a6dacdbb1b6a20546d94dbb9032207c6dd47ef8bd61fba97cc7cb0fda1fbc3b2867b0cbd4bde10a80470d060c5c11552f580a6105a41ec013107a20ea979c3dd10194bc633b8414a5df085c1a2823ea5db157421c52eb8a5214cc2e352e98d4a08fa973c6750d810d263b283490f814b9617b8398a5c71794261480d8f9a2032970c3f3042a015401752df89fe171a96ec67d096e1072445c5e50b8d0026004800111154b6e4a78866924f2534493493b908a24ea96cc68500aa106244cc8f91161222e0aa88990b01211e423888a90d723b40a9884710d54b5e0e680a091d324bc47452d5860633f2969c5df25a3121c25f52cf804e0682966c7cd04821aac357880ca5971abc11f52c9842e090293bc5e324ed4b1e08282bc82e30edc0ee415f82e2057c017416b82b605ac01752c584da0af20eec5e903b94b0e2f2853aa5831cc426d41ef8c22072408281eea57f1f34307873110154af610b86b104814aee456885b9286216a95cc5e902ce150a95bc8af256b24bc434492192862482959c7650f214a9e2ef84be91334a9c433484d909a2262958c5e1076a4abe3e587eea55b253c45552ab8d6208fa46cc96111b1237e46c896112a1237648288de9093212446e52a3838e4a8a954c8ab254f253c47252798bda49e2951c5ef25454a96455894f12254a8e1dd81dea543225c4a58956a53f09b415c46c98c861ef2363c6c70c861b2294ec95f12a10b061c682c0a537032c0ef52998432086c1cc529784da0a6a94ac7cb07721c043f852838f8e4a0a942c3c1250921de4aa8876a52705140f6529187ee0fe42e3528f89fa154a946c2ef251709b41d88398a5130ecc943c16524e54a161768336a507176c3ee52818392063c0f649078d02106a446c94d111920e641c89070c8104f609e802ea4ff07240f7527d89fe14f24a9c95512a521fe4b0887e92bf25844af527b87620a5a93cc1c7019e49de1db81de9097212c43d41dd838e059c0ee52758caa19340e481ed0322063c3e05273838e0772938c6d50726171a937c48d09a9) (ReplayFast.packedGroup 6 0x6d40d780490086436c8a790b7227240ec4768325a56e501a0c2c6a308de042404880450d8a19d44a34139a2a2003c7dc82eb027204240d481b5064a024423a8184864b003c7dc915105d604e40d481b5009206169cb91388273450c192847708ea04e40d181848f5722cc4a688e30b010616894914f227242dc0c293fa8a87453c89c90b70a2644a48ab83290a7e4b520c2c3ed042e1a9411f832b06a6456434c854711d504e68949143064a436c2a18477229e15240348475227202341f687ab216e04e488c869d085222cc45c894d125e238c438818503f6160a09cd0db2286453c2a482170d4a08f411f83d5271e15bc1a6821700d244a474d8e99023a044c1f2903b20f2025c15682b5073245540ea8695150e2f3c01781f302714e3e1718d4c8a870cac1968542928f42dc894894722ad0c9608480910086047481d42eb801e3ee48a8832505d54ba610b92aa90d314fc6b843258d460fd42378439064a4e1c8a793dd0d8a44e433a91570a2235c40d1938e864b1a8c1fa846f0872151486d8325271a4f74362866122720fac8ab81b5035e453c85b853f0a2204ec01f8b61080e22a4457894d125e21b44349391280e41e4095903a864b1014351846f042e08f45b480f7064a04ca4a3c32927e923b60188049262a44e22a1d119042e4ba229fc53f0b5a150a475c513007e160447288eb129e23e44558947080e18dc3d347ab8276144c0c1858110e6229447642eba2a2003c7dc82eb22861eac23b8475227206a49cbd14f001e3ee48a190db272e1a742bfc54907da01a421488b3129a238c45a894f10ce06bc9d990b7027600fc289815303ee15fa9cbd143229e436c2a4806922a2003c7dc83ed2232085c352823f035e0cac1a390b722b204ec9cb54098cea1d549885407807a04ec28981d102a5218603283ed0a9207942148181116e00344a1886101bd1eae74c87ab012201240228043036a44e485b903b229e144c0e88b6111622c123d5c7ab27f306a486d47ab8f56446434e806b27f240ec1f681b5035e022c8a790b70a9204ec01d81d1085222d44a7886702a6143428a851322ae44e433a940587e6106a9fcc12b20f24f260f293b28f570fb410b86a525de08fc9c690db06560d1c8ab806922b21d8c34c854d0f564e52175d12905d619849fc8475227219ac8a993c927f5500e213940181c64ffe9c488b6a79344a435286c127924ff60478b5aa7f344a436286a527f522c62f481da91271a8436042eb85d6101688c824b22510bae8a193f9207644a4175808f07ca2d6a13ac6c10cbe09d438e82bc85d74fc489c803d0d4a085c11e82a107da1b1c36287350ce6454c2528405116223e4449828307ca0baa9fcd12927f24fee1259118a7a722ac4a7806b27a54fe68a182170d4a08fc1928477229e4fe486d835322b2151c047819716fd4fe68a1832508ee453c3528217047a08fc1ea832b27e244e402183ed02f201a42a493ed216e023c4d18b7f27ee025c0178609028215aa9fbc1791d3241e40f493f383ca2c92192c6a5042e08f411f83d5008644a474c80910d8a04ac33a907922ae4fcc86d834b034642dc19293f5860633da9f9c17903ca07a461c53f18d4a4fbe23a93daa7db00fc289813b080e060c45493eb929a21b2007c123001d4fa62de8568a7a30fcc02793d08f5722ec3d587a6827304e40c053e7890e136a9f2c8ab0a26253c4728584a7c71b2c37253df8276060a9c3c6a307ea11ac9c353d98ca2194c01753d7821e41e29e8c4bb083112e625c84b50b8d4bb62b185c6a2b7145c8ab493d87ea1a8423592ec8e271a54213400fa2a2003c38993d48f4b178497e47138cc218cc31a82170d4a08f411f86c10d8a0a8419587350f4a4564131912925de436c02d893d227219ac01c91530ea21d5c8aa915b0fea1c4c49580831286214a49ec47108ce453c00291428f4b1a949eb476980be4eea31fc76907310d461a683510731003e0079150800b1a64002400f801e19cc49e91590c7e1a8c9ee86c10d8a44e43a8875708d600e48aa915b229e1fd4131824d225244649778217047e436c195805b0a96020c3d28855114a252231fc00f228618fc4c1c6a527a924c64a789090c811eae47c89468c7f24f48ac869900be0fb433986c10e6a1d443ab915522b61fd4131824d225244649778217047e08f486d832b05424e542a688bb11f224c44a387130c7e1eaa49ec6a104c609348949119068e24ee10b823e8f8724ec458405d929a24f2007d3d527a2003c02e915927ba44e48a786a307ea454c10b823f047a098c19583d522524bbc19e90db0a964f6202ed3dd227200e48a793df22320174128912913061f0a9f0c85101054f7e35193d7842e4f5c11f53dd8d46119c9edc6770d894f6602d8e9b1d320fac01c808310a2213c4a7894d115621b498a8405080e060c8ab84a50a1a144c09c903b216e012c18c802f02ee02640ea8398a7af0d1c9d1c2632251260e9928082801f4f4435183f522a611ac21c86c50d8e4e342af855d0c9619dc8ab90db22b244e43b1805b07d6003c11e93d4801f1cd4150872922aa1b2c3498715125224cc4a788a512122194320800f1306038c9d153d1a286098c89493d127ab093488c400580be0fb42a4800508514f4e45a9334a7a3017c1f682170d4a4bbc11f90db06560d1c8ac93950a9a)) (q (ReplayFast.packedGroup 6 0x40ee39b86b8914716a41bc88a311ed24b61278004864b003c0248043125a44e4192903a925b003c0028031009244e422b892ca5db0fac333845727d94b561498398a59700fc49652b781ee04ca946c46d07ea15741ae51578b56453e2d784d6929b19f49e848b387aa4a3243dc87b06f2228e48288a2847f01c410b93270d560abc159823e912301c40114581914a224220dc00f083600140d78fb88aff079404a80e0847f08fc19e8398883700148a1914f089631c485b868f07da003c0d490db0afe15249d9913908520fcc02488b3129a238c2c085830a1a14540fd81fd22ae1a049fe841aa2b707440575153890e130a8a7c00f22a6453a433c6a710cd4556367926ea2a706d46385151916e4e24072512982764e6a7dcc26522513a6e10b8353259531c689482650009090610b824103d131be304856c928f085c1a386af0475250624384d48047085c01148d192aa2342496c3eb0cce4e7219fc3ed067d24263b385c7028a142a455c1410b8d21c69d787ba8a6b14d49b7440787d6101a433c8010f75218603d821706a64d52422c67b278920ee34784268307085c0c1471781fa00ba19fc5490851060e1a292aa8273026c2e340238d5e4f32007c00f1f71004639892f2801f099c002c00f128e3ee49fc80050876003c4a38fb9027201cc8a881af216e31bc422806727ba1a8c9c6853f0d8a008c339915322720fac330915707ea10e42a286c71282060c8ac876306660044669872922a9060e002843b001e251c7dc813900e645440d790b718de453c09d884500ce1a8c362867322a6191c9ee913907ea10e42a286c7067e060c19587bd0e2e24a44a7836d10ce0bf4430433f82724544351800508760fd44a38fb900e610e42b1800f035e42dc09d884500ce05e49ee9139007e1b14339915307d6192c32386c7041e3a644378871129e24bc455883b125a24240098717094a024c3de903b067e010c9b84c6f801e251c0da8fb8928f093442245658aca4bb24a0c845278604e249fc07d270d134626885c692570fd403e85670871211688c800f22a204e4351800508764e348ab807f042e08fc1a391590ec60cac11e82a107ea10e42a286c70d8a1cd4394867322aa454c34986cb0e2a24ac4a189410f4d150e2f2853c801f44a400793fa83df1a8c362400f8272001421d91510d460fd403f84390c12085c00793f122721b1c362823d047e19d41ea872922ae21148a785110a86011404881a301ee07bc86d907909b607942de85af0a723122422d151000a10ec09c86a30d8a19d48ab83f5087244a40d890b706520c0c28b858919f900463498010827304e402b914307da454449f8fb900de01c403690db223241e4107869d128e1a7c350915522b20aac2a683331089251e49f8fb9128e4544002914327de44e421f8983836a453a4a3c93f1f7244a409c807127f524fe8a88983000a24fc8a1491f929e247a422c8450465137624385c689b313642db84dc913f19bc28b877e8273450c1f6800522a204e44a3914f089a10fc44f8fb9227244649f7806b0d3a1a840d481af22b2436c85b854702760ccc0c18871125e22e4215485d929a217258ac9431255251e0da894692930a0c33584a527c5251e8a88fb913063ee4002893f888644e48a8843b27b504e609c914290db19dc43649098cee44e43308023007e1022202c8290c0a18b209cc139080923b60f280e4801b00340bf4139913e453c09c805f00d23ee40d590da913f00148a8844d087e3ee49f89138827300148a8889f027122f63ea8d60827304e48a886a5042e001421d93a31f7208f411f938d07aa455c86d907922523a640d881e9216e0ca40f283e50606303209cd151000a04e444fc89f0cee44e422181ab1f71227e8a886a5000a21ce21d86c490db14bc9de434d92c2227c1bc4139a2a21a9410b912907da001421d90db0272456434c854d06621b1411e938d0cc219cc15a915722a645543b180118d961e9c49f8949129e229448488730c8200440c14139a2a21a9410b9129000a10ec00793f10d8a08f411f938d227219cc156834d22ae454c09c8045008642dc194903b0532008c18184a5050631bc63885e5098d04e68a8867322a6455c3249129000a10ec74c8091025603a40d8903b053200bc85b83290506052401183030a0631c2007d12904c63ee2002c00f000a01cc7dc807f27a900160079151228604e40028071223201b4037805720f2436c34e93c890c304ec289803f02a900168a88005001d21563018626830b1d943dd4005800a44641268fb8804719dc33a915b2271001609c8057004601ec03b90791f72450c08790db1f7241e40c2914f0d4a04d4002832b04760a84430869522aa0acc9fb4005a1b641e40f28e99000a45641a3823b162a0f6c0f441858d4a4efc087808310aa061445285450a9a22f48ac8713068e45543e087bf0476191c39386c0827304e40388404909f229443946338ce61b3c3a88706884b0cac0bf42eb8c66109a0c2c855114a22f41f68424827304e403d9119225209447dc41399f7204e40df805722523ee486d8251223201dc83c86a500464efc041884f129a217443681e5030a01dc83c805706564e7c0bf418584760a840724139a25204e41289118827301dc9eb400fa2a2003c7dc82eb021204e4351846f030a4e3404891570352) (q (ReplayFast.packedGroup 6 0x190c20c848709b6183c3089415036206d49cc832906b64fdc60a8c3b18664fe43d09132a82b001454c93fb00e60d744a593c10872190c0248419090e501426d86110c0634b4a0a813316322d940d788b103ee2c12a0ac1bb06b64e540b693f727f150460398944a7f7504403993fb2827136434f93eea8234fec4a280490cee501420c85e509b21a7c35f875122a5503e30981f0a81b449c222912aa7f72a64002940d00e601c49fd937ca81b01240998090a8173a5474b85c6a7fb437c22390d8a7f7253c0da93bf03624f6c1f6844700ca437c81f911d21760cb409d81e5012a00ec107817f270a004a9fccc1b06ca30429fbcb6327a2094c9fac1e521bd4fb630881eaa7b7451c9df8253222d4f5e86e845d21bd4f5685d845d21714f460f290d296c7079486a4b6185d64c3a54cd3d100de2d8c4a28a99008a010c0248b6100094f460378b63128a2a64024800503564a6a9e6d1170496449a9e4d077087a41d29b7d36f224d4e868a3824f222d2d8e9d080051532012402193cd008a2d860d5808b1a5a2d8c8ab93731286076c29d8b65160a2d842bb903d03a242e29d0c06f2782252c0028a990092010c9e681ab01164f2495e8d2d27414f36037939f270e252c9e4c1a9035644ac94ad29522b94e1e9c3914708a644da9e2d03f08a640da9cfc45d08a244f254cca9900de00149cf8945012206ac08481a9128644ac893861b088a35cc2a3913318e24bc4889539f83564e7a9e1d32321b54f063548438a77f44b42239126a6fb41f42239076a50b4a143a6937d087a253489e53bda0fa114c83a53b3a23a114c88a539f953201bc002939f129e024408481a920e644ac8969127275f019430d93a98d1e1d349d1c42726474c8c27c53a18c362d929cfca9900de252c0d49394a73b41ec22e907ca737446c22e911ca72f1d343a0916aa72b44b41279112a71f127c97f5387888e10f489e53838cfa10629bec74d0e8e45a29b9c5b50b7a135a9b8c48f005d4dbe1329146a6ab02cc01753358c0e49fa993c5e303b534b608a811f2059253e4a79145088e457254cc06f000a02440d58109034604cc696821718e2252c26c89430d5608f449d82a10e520624966929b153241ec8a2916500ca1a6421388b72712038c049802f0c921b0c646c26522b92a6630d8a991af200bc05a82db19194b368ab83f3005e02dc2478419082e135c34085b50a7934b600292cd12864b6496e861b07ca34b297ac7550d8d4bc686d88b7119a13e4976c7350d8d4b6696c92dd8496446a96cc4450496445a966c9452597099495a52bda5fa180c26e52b584964472955c6ab04794a6e94d9145087a44ea94dc451088a44da94ac25322354a163a69146a50317749bf52718c064de28a7c61107be49fa4b0c30322d9255695a8012929f1174222914692971ac421c494992862e124a2c6a30871250e97e8603229d24269488908883711a420d418180d20602120c1c9048121c63538870926b085c966492f8fa249c2487c73b129124361f993a092170fb49ca44b18f8e12c2482c7cb2501240e2f6929a8fc31f1c3f04221841a08820e9c1c303a510061f5840088070fac201440987d6102247cc3632509079e0e281e68467083c119442987da10a23ffc7c90ffd1fee3e487fa8fbb1f1c3ee442b87da10aa3efc7c70fbd1ff63e487fc914f115c965489d914e2272441c8a7110521f6453887c9143241445048c7920a240a452c905118d21964528864908723e442148bb91f222ea462c9351189225e4a5889690832554420437992aa0de2460c955118123be4b088ee91ef24bc4a24889925e2222466c9431199221e4a1888690b3253c42c4641921e190247ac90d0c8123ce48586408b5323cc2d448f191ea16a2477c8ef0b51228647b85a8908323c42d4437991420de2009c841002520fe41f80129087210c00952838fc619ec9d448b1838e22c2389c0650e2549de2f19346a2b3161c9c1435d87ea0d723b4c44d0ed1450e10a9372a273085c993455987f2156288cc7cd26f9436e03593348fdf1f2c3f750b787e64bd283cc3f325b93ee61f992f09d37071c93b4149839605223b8c7cf0ee109e610c8278900f1f3440348098f9a2022405c7cd101508f610b823c8477085c11d41d9838e07620edc1c703b507860e381e0845b0854116422b842a08aa113c215044d08a610a82288473085c11c441787e6105a20ec3f308391b563e886d48fdb1f2c3f647eb8f961faa3f4c7cb0fd110e61fa843885f7086c17d450b87f2142a112c215044907ae0e481ea83e307240f841e9839207a23f8c7cb0fe13a661d7928288330fcc20c441587e61052638c07b1d350046307801092571ab4495498380f64f023c4c3d90f11036e3e680da925b01fc95e48eb87e64b62299c5eb2529003e08e800b83a22c32002c00f001600140d48fb88a53061c017429f90ba22a214cc29906fe0a7a26ec5af09b5106e02483f50d0215c420c85330a521372005c00b18e10c96394875a8143052c0dd400b801e260c496800f042e436c050806922864aac19580710d6208f40309079001622448ac854b035e42dc192841b01ee024220dc0050d1a003c21d846911d644e2050c92d001e085c20d92ab065601c4358823d07ea22448ac90db0a963a6400281af216e4bb489c8469014210e2496c92d2231) (ReplayFast.packedGroup 6 0x4f343528933271a0ca48a58303181d0aae00282ab186206d46264207836a06c4021820700e22ef4619800503ca27c2617c1e907ae0f6c11c49f189b24dcc9f686ab13e208f44278729016e123c61b8c2f09ae139c3018c349867435413290de977b00145de8c31822a0794a104bbd800a435408a83e5169d0d0e0bd834320ee2a64837907b0a920384a18494f807e4c521a1cbbd02f6038454c894f010a0d0c42bc6a5047a215c26c4343953203840bd894f02122ef40028c8d035e0d0c0328c311866446c0f28c55a1b60a948a84c3398aa0012618d0dd21a6186c9784343a1b242d461981e50d424e349f786c50a7e452c89b86470a2e1f04618834303d1323664692dd225532360028c4d18ab250c9f6939e989b435412590d2977b05ec0708a99000a2ef4837907d285241ea61dd0dd0a8e439a619d0d9228a505c94a81e51ae650b46194bbd977a2a64070817b00e2253c0578c4d112206bc10b8043000a13649b9894327da1aac89c893b0e520cac19e8c3b02924b3462a8d2b217245748b29129227531569cf9144989b001426c894327da1aaca0d823d0e5230ec9cf8c8c9877437486f861b0e9a35e25dec17b01c22a640028bbd20de41f4838907b20ee1a440358549284d2ef60bd80e1153200144a193ed283a2ef49cf8c15849e45725dec24f21bd253e0028943022a508a0bdc0e1153201cc1ae89451296253c0da93ed02f60d6c9fb8c1525964354899833322252d9626d84871633026c06949ed85e205224a7ca9901c2253c03993c11296251400292bd27da27b49cf8b13a2ba093c88d49eda1be093c8694961808602424a7cc3b20f5215e39486c681c300140708bbd036206d442b938709b21a7c9b99157271a15042cc86c70c061d5431648638eaa1afa42bc073128a252c4318453256a44b2070c00501c2215ca09937c90af01cc4a2894b273a41f483881b504a641ca155c07101210616350818481c3038415581b1035e215a499c0710d4a090242bc005129e50349f892d885570aac070941285570aac0708a99000a4ff408a81e5000a06d49df939906522a649f68857010a01c458993db088e258485d4857815e010c42b841726f2180c2cc485795324fb426c81b507e602bc02180050b26215c20c8643250a24cc394823d02fd24ce62a84e11881215e26c8a9927da4dcc0578043164a02dc0bf884f842e1aac49d802f096b0bd40a442ab81c202bc0218005129e19dca0284190bca13649b9869f271a14f2070c0af129a010c54c800500e60d744a2894b278210e49f686890c86106425a84db0c06038414fc1af02fd03860708207836a05fe965939481c34f549eb939b02760794070915d22de186c2a58c4c81c3018422e915f22ca45843a186cb06660aac38a817f109e24ca057ca99000a2d9414f81b1036a34b410380e1015e40b483a906d093e074442b48898bda076a42bd15703b64b445ea40af95322d9414f81b1036a0014696820701c200140d88d2d015e07949f68133163115fe28b8d66815f40c486c90d7284a025401e849f00ca02bc42b885b261a22b45b040e180e60d744a2894b27da03840bdd07320fa094c83840e186b615fc030886327ee30cc60a817b01c2345c81f40e187d6025401e80e113da501a431d3fb2229081e6968207277a50449e44207a7664ed403093c5087a40dc8598095007607440f280e110be218c42c8889015e138410353c580c244dc81c942b007a127c04a81e5015e215c42e80e0a76b436421e90d6a76701cc4a2894b278a4ecc04a820f00c64ed49fd83eb08a600f485d93f502760384a03d389107d4fee89e825322494ed686f845321ad0a7e5b28a99000a2ef414f902d20ea41bc83d8c3b20ee01a42a493b520fa00145de9432a76b00f4347938f276a10a26bac5b70c510a7e002829f16ca2ef4a0a429f800a34b414f8b65177a35d294dc061226e40e485a911707d600f404a813b280e083c4aa52958a92152c8a65033919a22b214fc00516ca2ef454c807306ba252c9e0829e9a2f40d412990328aff437c86a825321a50a7e0028d2d257a4fb414f81af06b64e542bf939f252915fe86e90e721a6186c1978d16853f4a6c030939f2276457481e857f007a0a7c9c7539f83ca186c61a529ba062437486f90ad284a435c04a88a70076127c95d80ae977b4a6c0398945273e44ec229915c96cb01249fd8b65205a50bc0d881b5273241b48399083065207441818bbd1162076c2f68416a85f2a645b293fb000a41eca17907d286741ec54c906f282241dc2a49431800a186c4a18d72a85f41bc61d9429a0ee01a42a4868f284f10a445c88e90c36160a61dd06f06ba42142a58d7696cb4fec0248a99187619dca0294270362164c45880051a5a4fb45b2542798764feca0ac0051a5a50446baca991286509a61dd3fb153230eca1480490362455c0ed93ed1aea164c3019379082d35d60028d2d16cb04cc582941516c934ae2a48d2b05ca35d2a14cc3b128650a2a16c60703d550ae81c81d1216950a60028d2d27f62a64a13c1332845509681881d1215915fe81e857f21b9508e5b2941f28434fb458c541f83ca186c86e541ba1aa449ca0d912aa83b434c88b911b2837186c2a48d72a83319f48a954178c364512a0ac1f716314fe629b890698774fec0248a9900e60d744a593c10872)))) (q (q (ReplayFast.packedGroup 6 0x133e26793ff121514de0328537272e1a3c9d1450f815e11cc06f8065000a107c031843b0c3e143c8b891410d1e199c3a693ad084d143e30a84d922721cc4394883486a716ec2e284d684830194002841f087611e48ae868f084e22dc98688cd122231348af867d0482459c3a4902c848300143478065084e4c344888c4d22be22dc58a88cd0e9a1ae427a86350cca124c8b187e30482458436787530e05090615487148127001408a80df015e0d4c23b8093011e107c4a4409380c60d4c17580af08ee037c002843b011e01c4352893b047a0a840328217048222dc9c484cf01c643740498095207a010c0c489a3005d09063528065084e1a648b28c710482507c59243538a1e0d4a29bd16b272e4c8c389435385d6457406f806500c601c4057843b0a6e109c3448699127645bc1a993f50482023c5924537916e4e2420f806300e21364355823d0542133c0d590de8a1f0bac06f8065000a02bc21d868f084e4c34488850f0cce1d3435c450f8a6e11cc287453784ca4492287c26522550d2e29b841c85d70bac08a800485d702bc06f841f000a15d430d808f1291082e32687028303151c30d8b7a81bf02bc0c08c0f11c6082c002874d0cce045c031807108760bac448914d0d1a1ae4488885d27d61364355913912760a84195834521b201840f2800d801a037a175c6b526dd026604c82788417001403180af0d6211b43a68667022e01c421d82652256060c44890dd047a4594150868d099e215c35c418180c60bac00280af0c36143c8a386a500e224ec11e83d508ea44dc2ba8117011e082c1f2912713060602105c08f00e210ec002820b21b209049f9420b9d2e3a540d1834b216a144c01f8585163e239c249849f093a221c81c91490416073c06b828b25a9143e03180710d6208f497480af08de11a489e83f5011a023c9a48005022e10ec28793f51649143e1ea8071042e068c0c490bb005e144c01f848f04e6161458f82bd11ce127439488cd22d213e4287874f22e1143e7508ea300e2085c0d1834b031242ec1cc802f0a2600fc3f392d7163e0a4c249870885d7001408b86b505d602bc04780050aea505c0318b7b26de22440d4929521b1133e03088ec85d7018c03886b1015e11a41fa80050e9a15d408b8217011e0234974823d26920bac30d88e50e1e1cc439484cf16fa2e0c5918b890c5e4bf43ca81c50bfa1f241e9880f0b92177c5bb87fd16de143c4b18495108123961ea8005022e4af415e826d16660b5c5ab42eba69200143a68575022e186c47287291646099417581a9224923961ea9349257a0af4590827305d6062401748e391c6451c23b914491c711b4237915c90d71a2c39e84f91192233449389150e2a18d435c44f39266127c6b94063800a04a40319071015e21ac83d847709e521ae00280af0876018c838886b20ee238c30d93c291c71d343a3874120fa41fc072908090d711bc279c24f20f90bae0f290d6853f19ac04a803d050602c495d930e8303001408a90d9282e40ca072c69f0ce61d443604063800a0454057808f00c603940c0817f035230cc869418188ee11d488d91150c36238a072c06300ca001408a80af011e10ec86d88b711724e24466938511d203940da81a9035e060423a829f21ba0a94476429f800a10ec81f8c3309e506060d781a9036a1a7420f80af0876305448d818081cb02bc0bf847701ca092c89540e5800a02bc21d806302fe11d414f90db116e4e240328115054a092c0728b630c36068c17590b0853f092c8924063815e001414f806308ee11b40da936e853f10ec88b8c3b08de11a430d911d222a229c14f90ae80c702bc046808f087600141078063210606a40d78c3508de11d4a0b914521b242d489b929b0276144c01f83eb10d62c7c2c281cf092623940698093107930d660a93a1186a30da841c17f08de4f325bdc94316f540fe86b90b30a9204ec9c8503383ca40c69f68943164140b630f84f89af34bfc6b9d03309e930ee88b846d2235303e61d846d181d30ee8a284692275060686f93f52176152409d8180963f1614954840291c7019421d808f05d642bc0d190d327a215249f68b1e85d700fc289858511ca238c956930d05d6101a2c1c03f022a025424f915a89e7186c279858309f2127461d873521c21a846b3c6730d8134b62ef86269a570f641cc4d178bc21fa2674d15710a932361bf81de923702bc04781a9035e246a62ac6650d71246e002811508760014619857521b242b486d861b116e22e446688e909f2160c2c2873d0e9230ec28a90e321d2246c8724c4d8cc61d0c35c4c35815e001404781a9035e313461a90de989b001408a843b000a186c61988a7215921ae4358584986f02bc2348005011e06a486b8c35822a30ce0f293ed1649229e9f288a698631dac4334c1f8bba14ea607c473226d2ef630d84f89533184c93f49f18bbe12f2499c03d271d246e3b2886690cb19bc203485790ca246a1afc37b06bd0d0e02482ab8cee10620bdc5b70c59038635086c4815f03841a181b1036a02bc836907307ca05ec103907d0d4a4e341949083060633a2103c26520e505ee839824b20e102be1a181b5036205ec07080af00862a6410382ab02120214499885700ca31344f8911316c631524f8c1e509b24fb434f938d0652303c1b48c1e9267436485a912703ca) (ReplayFast.packedGroup 6 0x1a14341920724d20a341928511035e14fc6b74869802607bc434925e864b1d6c354832490d3099412791d323420dac9744325a4be0c9411e88a683df004c03091730cf211bc0f74857818e1302156c01300c245cc02392551f063e0421d82ad24be19e4a08822b0c124914228920711d6501420d85e502da49f2156c85724a9024e0c581488027024c92a922910d2497c2258013021204ac85493af2489024e156806122e6011c835809304560ec44354093a4aa48a4434925f08961a3c03091730d0a1a0c9039269051a00f498a88a9261a024c0d4911090d70ab494b829b10d2497c0309173008e229c1c3838d00e208e411e836b06b219440c4933a90d348a492a886b248a3e047c1806122e615248d08679043a48a4009810924aa186c9e187350e821b0c34f92668a93011c038886e868719e411442ad843a48a40309173008e495411282290d0a19e4341920724d210fc288828d062a21a210ec08f0025018645a806108ea096c92f4061a4aa004c0309245116a04ac10e829920d609fc1a1854905590d0e024846909a6245c33b834311c6501248bd24524ce1d0492f875b08ba323a030c061055b0ab488848ed89fe4d6a030d0a9116a0124009810924aa05e403092450c3623b412d925f0cee0d0ca0285e5122e1114914941109fe31ba48bc17927da4bf49cf48ed887611a423a92292752497a2a4c17924aa48a42b78549088a322a471c5e522a522d6156911124aa481c12191a100e2096c92f86a512760cac11e82a104ae474c0208671043a004c9228451116a42a4095906b0532130413f849f011e322245ad25508a2004c08481e5001a22a421281af21a10036030885d27d60032037c5b50c51004e037801290d7111492244258a26101a037c06f1f063e041569173008e06a48e9826504961092156c25b0486095c92f91a11306474a146d1d3047f099492f40a180de0242009c01320d6010c156922900e60284471925e81430ab4914801320d60284348868b2342499c0218f831f02099412d92e923a645cc11f836b051a0892050c2ad24520284854925510d610ec2349207248a199c3a686b90e9a245446688e6914f093c8d0486b855a48a4039801312c241aa156c0a124aa444485488a724890286009906b0086444492a806d012210ec15691a100ce21ac91485490d3a10a445a88bb255a246412591d3035e434412180a122e6497c97b847524d2253c903486b88de093c92f42ad80da004c83580430122025c92a82170302499c156922907ea11a423786b125d200bc903925f248a1d6c11e83d505ea1cfc1ac81af21a2052409485130a062dda156c06d0302499c009906b0086024421d8097222249547c18f8100d2152434a8429116a22ec95689190142497c23a886f0d4a481c8b9823d0ce2010498782ad092603549a083b7052d218e34f88628027495400990a911da21aa47bc047053121ae03680a301220124023920722e60a6413f886b023a2caa476c013215201b4051811d11da48a4234846f240e497c92284c10e9a127c5b7875b049e06048d048eda4aa444400990a9023a10ec20f80690a9215bc476925f0d1e02849d5842891db028c23a9207248a130424f8b6c814301b4132824f04b6474c8d0917303024bdc93392690e7e315201dc74d2489004e08580a1002600ec06e8089035e30bc0f491d307ca46841ed93388077434408580dd0146022461781e903a246841bd83db054a076458040138142444492a808d011223b4868813b0076004a476cf831f0206bc8e9825704ca092c8b98425a4be21bc8d040138112042c04a80610146109486881e503a225b44b88afd00264c9c458938516422c742bb939090df1a9433c893b047a08ac4598228884b01840d791d303ca25b44b88265049620f492f91a110de1a94212893a815b1a1411540a1821603748889255014243440d791d307ca07940568b1682a70e1c14d40ad83d650b43068b4f16ae15ec5aa40a1821602548888061014604ec01d80a103a2054c8b98299041a09fc4bb80ad107f216c41f4153a22204ec92a804725ee024493480730a2a48a42b7815307da15244c8895491d31a1411448e7822a2ef2472c0470449238e2378090914f186c08a81e502f215d420f9030910f18440f6486b88a2491242bc45d2489131e0b283b30bda49ca260c4c10b5e131a368c6b101ee08f219fcb7f170a15dc5bc428b8dfa1d6a103c2b50d564b220c0c2b5255502be284876d0291018e03181290009024e034833e80c702bc049806320f611dc0da820720f9018e049806320de02bc047828b20ee00142ba861b0a922dea031c093015e023c145907700c600140d58c7120f60604842428b80c601c435880af047a0a84047809308d241d4237907d08da41ec21d80050c360a2c83788570e521d345be854b04ca1b448424857800a41ec30d886b21011b460119072851741ec0d188a720d9026614586d101311d2601e849f0b0b13d446588c9255a4c345b0453780ca1c4c15494008a1f0bbc18f44cf8d5e08f2175c6b90f4e23dc48b42418b6a16f426d40df92261ae2049c005022a018c049889105d6037c0328071015e10ec12084770d4a260c8b2823d21ba0a84267424180c6024c44882eb01be01940028071015e10ec120850f0a6e1aac89c893b05420d149d4916f21be)) (q (ReplayFast.packedGroup 6 0x4dbe13982bca6cb0fcc1fb84bc8f171bcc375865e8f0b1e143c5865e833b0f5c306819d03d94d6e32786430f2d4ce61eb818f03d14c8e306819103d54c86306819103d9066e1eb819b03d14c563408955280a032c0f052ff8b7a16dc2b652f18b124aa258bcb9316072c0c0fb8b16972708040fd8b92a5df479c8038443241d4b7621e84551fb14b6e078843709b14b66321864d25ab1c2c3ad48a18f8e207c45052a187761fb2873c5ef21cd48a62f79228a4bf16ac2d790e29f7f3efc8b48255223d0c2e950830a892b17bc92f42bf8b4e125428d42bb857e0e1c15d52cd82ce22c289dc3b322754b2e03c84388963173461a84b0a5771be425e52b5905249b6393926c914322843ef51458f6e4512954c1670a754a6e2c6934ca52b203c9bf52858cf208b2936c3dd101549a62f19288a4cf25943fd525f82ca48a292ac0c5254549162f08605104e18b2914c3bb24e5437e2f090de9f0734bc7c182d71921481e2c99084a40b052c99351d3818a076a8d0c6010c5545ce05181d8a2d71de4184516782ae45962838148a2c710dc9bc5161808a02428adc6010b1a15b42d68628a2a301dc11c5147a5d2136286ed0dd12ad45160cb8358a2830f4c2ff87fca27705940ec495d8cfe08a243ec3ab16ee1de443e895d21d122ce33d88b30e0d44ce2ec87dea2571dac285512980f608e2893c67f044d44962f1937ea22f177c20244ad895a1694310511582960762888c6830cfe1fc2874c6e10bb21f82873c3bb255d43962ec84b086ef121c25e43078776077213ec37704fa0c1a607c779181d438e39480f709b543860a5851aa1bf20ac9bf50dd91a61472856c48f2159435e11a93648def1bdc377865ea1ab022c09b50d3878e1fea868c35506ae065c43850bb87521de43ee4f839f0630e27c0c3b7018607640ab8163010a4cec7c05031877240c285cc5df0c5142be05f90aea16b09b407b873107ba0af2859c18106b542c638887fca15f02d401750ad81d64b5a854c5b70985421631786290c0a20ba841c4950a31420625f907f8cfa5012450c8a112b541f62f087eca0f72d8c25349498bc6252283bc8290c5d41d630288270c55252674d9273009602e44a4507385da303e1d48c0f0fb940c62f09030a0e31a0420c423b847624b439684d8a0df178c939506d8e4e0f7415c903380ee0af27c1cd2f1f0607e45b45025876e40927c1cf831a5e0edc819503f8e520ae27c1cf83207e34ba835c503029140fe812903383ea2f5a818c82b186d40b6415862ea04b178c5b04f839af607f46974f818186076414d829502c619fc1154e9781864a8a6b7c5e126fd323e300858d0c55322e6ba84c298df163497e4c558bba30ee2c992fc866b01dc01742a385460cd261bc6fb255d30d64ad88c70c4130ce37e80c7053530be3038dba96e70f6c5b94c158f4236aa607d2a106112fbe193838d052d05ce0b99272977b1b845f747ff96ce1ffa5c4c7f51e552e0e469851896fb1e843fd4b7b85da0d325bbc3a50ba602ac5bac15103a52dce079933496cf23744b34b63914a256a5b0c0c303bd2d5629e853900a64e0a595c679044d2c8e11382250c86005411e4b1f8bc6077a4c8c67912c3011c114491b88de5042451c6750cee48120ebc04b02ee071c0eb85c6827b01d409e486589fa228a103c13f05f5015e03b8206806b145c4324013806a015c009818180ee0602459c6550f2d21be0268228864b1a144c84035806a004e8d08013049a4092146c051123500d6192925f006a004c8128057051a19e498847a980961ea2006c1e50019214611e88b312750cf603d92ee863b0144341831d04550ace5b3842d16f90abe46d854e847f013c20b41558d0a015420e40358e6a004c81290a900ae1aac192925f0eaa4914936823f23a600d411e8727051a3e0c7c080570d5624ec19e823d05660abc1cc92450026409485481110cf221bc4b08311009a481c260822720d604c41dc849f16ea2dcc40a8b50806b08fc8e98983222200d400990250222016400a807f2452112412c91730cf2246c115808321a20bf418b885110a604ec93492db119a055427a850d0a2e124c20e92068da71b4c13c499180aa50122adc55b0aae171a4b6c52f216d258602a886e92ab014c9fc494f918a23c2268c4cb09a125260ab802e806f23344294035802640940188037006a45cc868891b8cf2245e18a822a91c719d435f448989121b5245ac2ef06b121ae33b84710d890ab635184672719015e9338013204a015c192925f055a21ac835804d0519229e33c86c490d70c9492f803100264094126826304b204648d091d322e6260c02a9111240e016c0418853119a4914009902502321d0424f84f490d31a8c23586c48e271a9436242ad855a48a4009902527ba481c22a9244864b004c133902482371ac411e40618d2a017c019811b00c2109a156c013204a112492240578026409402b828d84b245ca02bc013204a08fc8e98057049a468211fc01304c6409202bd267248a004c8128f831f02049c133925f0cf221bc115805700fe01dc18a92292152434422480350e26018699080828027004c03081b523a50186030824b23410186030823e843b234c2d441ef8d0608aa030cf831f02152412b9172807716ac2b64013843a07bc92f82ad002601cc0309173008e495401d88690456) (q (ReplayFast.packedGroup 6 0x2cfe59f8b3516522d661648b58966b0b141698b34967f2c9c59f82df16753bce12c82631d193bbe33987070c9a1afa4cac0952805263e4ca8577131d3a561f38a8696df2dbc0e581cd1d2a4b84777845b27653bbe6f384531bbd3a561338e6896df099c5b74e6b8caa1c2a5b7cb6f1bee1cfc7358ddf1b8e3a546f34ed58b8a16ec26a4537812a042c29b4b6f814e3b543a98e6b1bbe371c35a85c50b66379c25f874d093e04846b48b6f08fa134c0984ed59b8e39ac6ef8e011bce1d2c74ac933093e04846b94e6b839607349708e6984b6374a71cc6cf26592b1e2b9854d158d35ae0e581cd0cb64d8a649c1cb039a4f62633c6191b212cc63fa8d6a943f17142dd869f0d461352493c64d0e15223e68288151a0d10ae44788bb08550ab6090849f165909d60e48f82814f029c1c083930536287c4938f1504ea37cc02393950b6617142628e291e96127c64d4275814e0e041c9829b143e006c00e827504ce3daa13ac2591d4a19e42e28393071209341318ecd1dde1a9411e82ad0cbe1b540c08274924f01540248ea5053f09646f940b1812a042c05840a787020e4c14d8a1f014e0a7c14185c50b66249c497c4c31bce12840908c66924f0a7c14181c7009201144938e57023a07440458afe924f16cc2e28049098a21ce141892e853f17142d98dc70092011c262939510e5029e14f80a71662099c712869f1c4a287c00d801d07020e4c14d8389049a09641318e0f1c1639a411e8679124d2cc612681811c1d0a7e2e285b309860a7c08c828301020e041c9829b1662319e09b8b2c966312841338f46853f096414f492f894a326a439d3a319350a7e14f808127420a0c50f838107260a6c2e281cb0b6617040e692e100a219e4262826310e64e442a0824d1d76393c76a84a50a2e324a439c24d1d6d0a7e13180a70d3e04641418a1f003600741c0839305360e240c0823d10e619e414f89278caa09d2439c18101020e041c9829b0b8a16cc2618131000a1284596429f83021a7c00e81cb039a4b8433c932d055a38e476e84a510e60a7a156c38f0b82008c49340a7943e006c00e838107260a6c2e285bb071216cc1c785c1125e319c15c80a704b2099c1318e69055a3aa47b78b311de539a61c785c11c1638947098b318cf21a940118b30855b16cc2e28a1f0b76170449783930712319c15c80a704b2099c13182ad098a0af41c0829b02324e8c14180f71659394e4918899261d2cc632f8927a7221dc2156c01b003a0e3c2e080551c163a8474686a50cee008c32f8771271a0ab421d8e9500c20012053c3930712319c15c85b30b7617142e0892f143e006c00e838f014e249c1fd93c504b6095c6f78ddb0d4a19dc011865f0ee20ab426a4927814e371c141838107260a6c1c48c67057a17142d984c51bbe129407b93c91659029e1c9838918ce0af407b8a1f008e4e542d985c5009213141c0839305360e2463382b91cd2071c2dd85c1124e4f1470a825b04ae3c4476e8891130606d47928e731e1615b42a58ba9192a029c598492787260e246338a1f008e4e542d985c50092131402282b9054200c41c0829b124e382c2528b2d02420012493c73b04ae4e8c33586cb038e2e94372891d124624944938899108e1c5420482210d121a4c0a8893b1ca60d1c7354e698b8a071c2d98e2d1bee0a0c0248045098a3c6473484a527854f266e381211bcd4f169e280550092374a9e2cddf008e3a429dec127023238729dad3c51e313b4670a84551c39319e9da8c671da2374c9d08267047a1a947504ed198ce4ed49d0825904b608f43528dee98cf4ed46338e0b04b6090c71293bf1c1d319e2d985c5143e0124262838107260a6c9da8ed1272a012439d93c91d2212946338c99054e4ef474453c98092096c12193c9094a3c449df8ebaa793319c166808b16593b46754825b04863b429e2c4551e9d4ed650f838107260a6c2e281cb038e16cc0e692e100a213149da8f191c5a39a42528283278707445d24ed19da23dbc9dfc6a504794ed62d985c5039a072c97084c5143e011c018838107260a6c9da8dc7049a383c11e86a504ce38929dac73b05064ed4252866b121e319c64c8923054e226498793bd1bae115476053bd847a1a943ad53b59bbe093475d823d0d4a099c78853b388c23c129d7c55d06b14e569d793951c514ebe13f82831d494ea62dd939d87ea135a9cdc1cb039a4ea250fd39d07020e4c14d939b0b8a16cc2618a1f1c1e090c1278e0b0686389250fc1cb039a0a0c50f93a309424b8476093ab848600129d4c229042a19240174a1f8396073450f8a21005d4e8e9d184a1093a38529d1ce1d094a3c129d0d3a1048609646eb53a19d1209346e9539fa73e096c1278e88a73f3a841218ec8a73b0e041c9829b2736072c0e68ecd273a00bc10a82431d494e761c08393053638a42e285b307e6131478a939f273a3a929cfc64904514e6e2e281cb0b66073410b802f07e61924262939b1c524e7c1148ea4a73f0fcc78a939d84fe288424f8f4aa73716cc2e283f3098a4e6c2d985c507e613141408a21273a385424e8e1ca73b0fcc9ce539b8c920fcc9cd828314424e7625284a11e094e6e1148e0aa72b0a0470549058bce0ed448247ab8a8e1eac9dd4b93840a2e4a9c8c317044d4e3e37686f50cbd4e1e10c8217056d4df6951804b2451) (ReplayFast.packedGroup 6 0x2602052cb1716ad00de324864b005d00c60538031014a00dc0728f46806f00dc1f3821715fe029478280310d56029c0e585bb0b6617040e683530cfe011c115802f07ea3cbc1328ee300460cf497b83151eae39e42b98f531cba15042a685171b3d0d4e15680a5806e0f9c10b8aff06a6160c052846f888e114c77e40a58b060d4c1f380310d5608f4150846f02421c3c01b821715fe08bc2798efd014a1a3c032899489e707340e583e7042e13cc0178031030211bc09085c50b6600dc57f84bf093e04cc4c544f386a61d3405383e7006e085c57f803101ca11bc09084f3107d160e1a980a707ce00dc10b8aff006203940c0846f039607341fa802f008e011441f8933115a216c12d8e350b06393241fc04716d90d4e05383e70b8a16cc01b821715fe12fc01880e5030211bc1c981cb07020734788849f06a60fd40178047052a3a8413f8c9a88df00c405389bf07ce00c40c08037042e17140e585bb039a11bc023939d005d11be12d8e0a806311bc01b83e7042e072c0e680311e8e3b541fa802f008e0ab612d8004806300dc1f382170b8a072c2dd81cd0062011c41f4031806e0f9c23780310b8a16cc10b8aff097e0e4c1c08389052a3b5408d82bd16de2db407b82ac96db3c4412d8e90907f00bc319c3f509a900c613d82b300622db2159c047273500c610b8aff107e00c42298e2504fe3a82018c21715fe20fc0e581cd056618cc1fa802f00622dbc090827f093e3a849cb8d7896df382c12d8e2488df171401b83e7014e16ec33986a508de13525b6ce1d04fe001241fc83f1c292dae3ab86c08c6717142dd85b30b82386413f940a87cf0f9c9cf8633014e00dc1f3939f143e19cc76a846f88de1b1257fc1cb039a0fcc024802e952310f47884633814e0e041c983e7052a00dc3398a1f0c661d44995930a907f09fc74846198b8a107c99943e787ce07340e592e10b8a16cc25f8215006e011c0178619014e20fc70781cd03960854023802f07ea17142dd84d5049e26fe0728e24907f07340e58215008e00bc64992e10cfe20fc75d8047038e16cc2e08a9125ee3c7c11583151cae15040e889bf049e14547888f0b152711dc3624a9184963b7241fc121093e10f44c5808f152518661fa81c70392386477e849f080726ec4fa81f514d50f9e7608e1d006e072c0e385b30b820734127824304963d1c0028ee3042a4b84023828d25ee00bc7828e5d1ea6150428b81d1137d0ace20f8ed480b719cc3a89302806f2dbc01b805b04ea029a052cf19014a38ea13ac5c50b76039426a40a583023aea02dc5c50396071c2d981cd1c4a37bc7a38f3500664ef422483ed00be016c13a827f1d42085497084bf08fa3c445ea8a911526029401780511cc64f84956883d029a100a13ace251bde3d1c79a93bd00b6017c22480330b8a072c0e385b3039a0964750821525c212fc23e8f1117aa3224549802f00a2088c7318cf502a2020c992840280b7072c0e6849f04ea3c4201bcb6f0396073402d8def006e09d6970805984b23a8201bcb6f00b63d1c02c8f6f0e8237bc9de8e25039a072c1fa8b6b042e00bc0188f1108aa127c13a80371cf909d60c18f4a80b32dbc02d8def277a3d1c71281cd03960fd45b58217005e17140e385b300b212fc788849f04b23a840288e63030204c40e88b0680b3029c3678b6f00b638940e681cb07ea2dac10b802f0d620e4c1c085b30cfa4b8499682951d42083413f80590e0e1c2c3a992f91ef23d1c1fa85bb0b660e3c2e087710f0610542328f5f0c4e1864652405980a6398c6f793bd1c4a00c40e384930826134c0988e43165e2bfc4bb8059012a02c40a6883e80b7029c07280a70ce607340e583f516d6085c01780310d6217141c985bb071216cc2e093dd097e09d40c1811b10d2008c15e880d0ada251436883e7277a016c7a78f431cf23d5c2a58b810fea1b043ab8f5a80b710ec2dd85c10ada0e24406805b1e323c2c7928e730e82152c1598b810eae2e2202dc5bb0b8215b402d8e21093e2dc202dc43b071216ec4068b6d1c623e1c742849f0e8200de02d84f5006e020a5b6c43b16e2127c7168e090e82152c1598b810eae1fd471943e78b7617042b685c50b6612fc6e38de71bbe37449e48deb1bfa127c2a58b6c84eb029c3398b6b0d6209d421d8e4f16d64f7413a85bb0b8a319c2d984bf0712202c7098de71bee377c6ed8e0108a2127c1f38deb1a7a24f46e74e13871216ec40585c509b61ac49de93b51c2624f475b92c901ee3b4422a8ee31eb63b147ab4ed19dba3cac7928ec587ce1fd45af4e139c263c2c22a8f429c27116422f8f0498cf3b446e34275a7ba029c13a846b1d8a3dac3ab8e130b8a16cc25f82630b6616ec3138ee31dba3be4773849f18cd384e1318e129ed72dac3588d67014d3b162e285b327ba12fc0538dc71bce37dc6ef8741093e36546ed87571c020f9c69c4eb787120e3c49e893f06b1393e3ab86be9b9f1fd46fe4b6b96d6375c6f38dc71ed6029c33985c50726072c1c485b30b82073412593a11bb64b841468869097e377c6e7853b1bd6127c28980e5057237dc1538ccc96d7029c7b586730b8a072c2d985c1039a4ef412682632742383c7608eb725c20a3443484bf1d7614ec7278ec5093e144c09b8b6a9ed72dbc6f7824d1d913d2e1318eea9e2b31fc5d181f717f1))))) (q (q (q (ReplayFast.packedGroup 6 0x36c2705c61307be20323d7c7af0cbd09c613884889c1316549544e058b7a12f2700c6db226537f64748229008e120238dc71b0e42197a6fbc3b324e51c8e30484da8e3b1c74391865e8e932f547c0459f887a1d2215fc59f057d09f61d2827c99eb1a0467a4c2187a242c259ac487184121662fa885887cf1a2c1f34a7985a22cd204ac09514f137ce1ec91448da313fc978406188920182212c07f0da100fe01f84249a7b17fc69e4b7d879a2df26f1c60327cd34b63018d2c9bbf177c8a948a38ce6228a6edc5d5217500d601f80349baf0eb48744b61876e2d820b9c5e902e5374e2f09074921701a44854903838e240a6e8c61119110dce33f837286971a041a548e980aa23a26e7c5ef2541252e03f894a9b9701548a14dc78c0e164c3154d7983be4df406a4d3d87a61fea5bec5fb16f933d620a85ed262932261ed810503e1319e356856308713086a0c84be92930edc4a44bd5818644ea5b7c837257d2db606292cc943f388c71085c6937f0e1c1bd8296928f136c2d7862691e30ecc0ee48b781ea04ba434c4870bd61c04261485f8c2203d493f48598aee4a3a429c61307be202241ec18f07ae0d523d4c72501b51bbe93f8f82866b0ae415e80970669160e2c184da8a6b014c29a907e8c7b17b40ef45bb8e021fba2c1d35d00f2135225bc3df281d0dce026829104590cee25984b70b8d0ce619d837306710dc61b8836f11e1075602581d5279e1ea2237c67f051e08a21a5c05306950f9e331903a86a7179424388ec8107072c0e6808284eb19ec9e3413b83ea34da072c06d16dd02c66108352814b031c381409588de3cbc2208f0481070854026802e80b3029c019c0e50106160c02c82b3006201fc072808300b20acc018858300ee00ca02cc26700b100ce04185c50b7600cc26f408381ca029413a8def056639a2019c6cf01ca0e3c2e085830d560f9c19e826704b23cd47218e7d1d420fb402f81110cfe0acc0188e25004a00540198095265a08ac1148315062e09ec73187710276251c15080e310be4e2442c883d116e214c058863d137e020c2498f11087623aa1f3c2671e950396072867310d20acc1f3889281cb287c072838f0b8221a41598031002a0d0c339822b004a029410a86c10d8a1bbc37e865f0ee21e1c0aa843108f5039633985c50b760394362846b09a90ace02682b290d319cc05285c50b760e249d086a518ce374c12b8ddb13062dac70080e51bee2f544058b6d10d213525b6cdfd1ba216ec2e0856d16da37aa633c0a52742096477986a516d63acc4c18e6f0ce616ec1c485c101ca2f54754880b1d5e3b54434856d16da3a725b5c67316d52f561c98389128e40cc0114b6d8a961fd46d74a9196da2a446444b6d9bb62db46f7489f98ce2f546f747c38f86227a644ceeb04c23a32548c2691521319e6338ec9048e3a82633c25504c23a225eacdd70492374a5b6c25f04d2374a548cdef04ba3a8253cca911e8d27fe0cb81ba814b2db405242b38cfe0a4411440a58062010c01b8c93056617140e585bb039a29e40178217273e27fc23b80a494f317142dd83f518422f541a949c594f207d40fe89c494f326dc0fb8a789843071c0e48c6697ab2dbc26b49ff81221b0c5b7875109b5270e4f589ad040627fa052c1cb038e16ec2d981cd0392023c31480a517aa270c0178c2113fd319e61089eb03fe26b2610c1f303f226da5eac1c703922e4c05249c3838e07244cb89c303e627ea5c4cad1139a07dc5034b6f825600c2159c29105652a465488f34806f072c0e6803696db17142dd9308937f110c213429f8a5a1e5a053c5c50b760a7c26b80a71c522db402783f3137e3a945b782431d992dbe0e581cd042e01fc0174b6d937e16cc2e284bd053e029c7148b6d026a0e4c1c081c7039a010c14b80d896db26fc0538e2907260e04585c29716150a7e4df8ea5014e38a41c98381052e2c2c095829e961717140e385b3039a035c068804f097926fe0538e290b8a072c2d981cd009a26fc7668b0b25c212f499f8b6f02562db25b7c0a71c52073402685c503962c2c10a93a9005d2c2e5b785c50b76135c0368b0a9703037426b4b6f80e62c2e6f989bf16152c460da8322937f17142dd9305014e38a402682150b8a072c2dd81cd005e0fd426b80a71c52073402685c50396085401783f50b76060426a40a78146029c7238b11137e2db61268df296431a8c3604b178b2a11fa588cecd00ee00c24dfc0a71c8e028c4df40a7962237cc06e85c5014616ec26b8073014d2c4606e85c5014616ec585930100612c2e1268ecc937f01b4053492f83ee308241fc6b9254a24ca052c1c7039220fc0e381c9014918665c6881b16b50f9e1f38619125d26562ed83af0fbd24be01880791da9046e03f811a90b7008c2b643e787ce186630c8751006217142dd885b04ea4c042c1485b8b8a16ec983483f907e2bf40fe8b0a907f080c0fa8b208c331d44018807700da09d42c1c24d04ce3b221f3c5c50b76136a13ac381072609d414d8dc71be60a0c2e285b3125d09d62c1803107ce372c03c82748b0700c41f38dcb00ee375c1278dee89e707d458643e7806213cc6f1807d1ba201fc6eb82a5071203741c982b707cd13ce06e861887cf03741f381c9025a079458843e78062048c08e81131b8e01b47024353838e07244b5897303ea) (ReplayFast.packedGroup 6 0x39f69c48e7ca32334e42748005245e09248c84b2785960b5c59354198bea153a373cc8316b60b1c66042799d0a453c07d83b30f9a0f7c373860f03da4d243928e0b038e4a64a0582792286064478f865b0ca21f0213cc3df03da382c1d987cd038e4a6460c8191227649d471480d504f20074716865f0d5a4d3aa0bc5e916c1505607a9322a827008400a8176a82317f40be81e6a81f196c3248796a81b0f5c42f540b81ea453a94ed29d0fbd0e9617683a49e17071c785540783ba1e5a785c5ef1e15500e34187928da317a4368412382460e62a00d2991d5d1b3e1ef81c70f9a0eec94c86ce869f03240a1c16303b1048e1a78142823b048c08e8f8ea7ff182c4054e21a52238842e353fd89a611e29fdc37b0fd9050e0a1876d05f54fe66aa81ff17d12dd61d385d716e94fde11c8e1d00f606da9fac1f918ad364e2f681631b254fce0be8336a6270da46aa530781464a8a6d9d34918ad0c261ce83089b27032c0ed4d8f87461f7a653ceaf260e00ba651c6ad2625325e1fe8518874b09ac1d283788fc30ea43f049039206364c65386df1b65240e48186db192d240e6c78ca28dcf18440e392990bda240c24392930dcd16ee1dc85baa7e30ee41cc53ef835607b23d7c67f0e0509c640082710f5d2dee96193690a790f261e48b7aa74b1edc9d244dd8b5613729f5c5090ee14f962848148a70f0f6c0829386a7c310b423f53db875238029ecc04301a54f5e17a8358a7ab1a8c32f42b1904a1ea204ec2b101390cde1e687a1066e2df29e8c295279f19fc9e253cd85ea0e629e4c297278f013433c822aa78b011c11553c38cf20a629dec1970c124e928b5c15122d5391e3528e34981f176c0a88c0e9a1f09b47238731253d02b602a80ac99cb4ef467283691a1d4ef61b2836719e14ed614d82970f0301340f7477d809a012c18f44df8e62137a31bc7810c6e1df29d9c3b50f1a179c3f85397a72e011c18f4b6389562d8c8724e738e6239ca6c7c6e11b1d4b0624392c0a75319e433a83289e9f18247a75147a28e0aea9d1c6550c9a1f029cfc40b25854e7635787c0a737086410b82b88ed71c5c3b55397863e4e24114472b8e561cbc32f53038c9a1c126e8cdd1260601ec15b476b85764dbc11a802e89bf1dac26f4e2d8f9e38b2981d30305794e56355893a9c1f383c6aa52df8bca4b7a9c0c60f2702160c2d7848f18311b4e2f586f922a5027604e86d2a6034e546db46cf8bde071c87393010d9e036a9cacdb9102a35529c8c5070b8d1b9e30892910dcd21be9c4886f063d4e2618f868306454e0630787251cad4d9e2f59366a6e30b441638c7ea6cf1be43f85363901e1ea29aec1611d5d4c5698a8d54a6b3179425e53338c2236ea3acc67b0cea1d62995cfc51f62097c7e744898e321222992c5bf0b6214ea98acf251b714c2e3099290a1531a7c85442e785c60b9c6a953098bde48a418c87f0a60f06349f6530592422452981c72f12760ada86bc19321ad0c3e1c6830f052d4c063e5885301b6184c3538f0aa5170a440f0430d87620c349454f798762088c7bc52f98b6e02e496b52f184c6099c126917ca58f092c7e352a99d5e4fb2723c73100221abc72352a588823fd2950cfd5049e408a947c2ef06a94a2e1448398a28b07b403a927ea2870ec40b780c903b144ce4a890e992be2df285dc5b503d942c66ee82651be142a6350880ca0eb10b481dc60909a940ce1c682949f0f1e441934e4d8c1239327c0c96316f920f628585c6831f063c7c0883c83e3184475781f109b606349b84f1f8c2207b478f927e9f030d64357823d00ee07a219cc89b06713de602182949edf0af415b86ab1ed701c449d4c218bf63082374c3db0dd13d6e392875e9eaf18241ec87b71e553d4e2f691529e9f4dcc2b54e0f9c1e36da7a5c61307be24d279ac38d064d3cbe1d187dc9e571c9440646e98e524b1a373ceaf24fd18d637486350dcd3c9640c8db08ddb06440dd44898dda122278fc1871d5d3c6637e82989c9b39342b54f11885a11ea785d29125f13c169ee84c09d531c9475447ef8df21fba77ec60f0e4a160a77cc04f0a753bce036807503713bae0d681ec9dcf13941fe84aa9dc71c9c7394ed58c221ca476a4edd82da0bc47594ed5820a4f9a768c21b1cb93b3639380da9d9306446e84ec5894a4692760c5ab215114a60c685289d7701b40484eb7809a0352759c18720d53abe08093669d53183c40540a1838202840dd441b883614ea752c58909fe4e0238bc1030e2d03fe0e582f1251503e607f80f89d43088c0b483288477454411d4e9d84464d02748d35d002a4d62746c6f71532197a744c7630f853a163098dba9cfb1e441914e7982ba05bc0174e73838e183c24385ed0ed6135254cc6bd0eb524d649a8077153103e607c802e9cdf05640174e698baa1f82731c2f30ee11f0e3e18034959f2b34567865e992f1b7464b4e5d85e200ba72bc4870b05393e15983268f5f1ed43d74e4d8b7a1352723c2b91c6a0af2721c6ad0f811dae3e692f30b8e1ab43b585630f8138ce0278480983349cc71981de87830f141e08c189c7701dc0114e3580ee24ea719c04b01a938c60ef927300964d62716c2f3073138a632386430f8118ce1fb86329c4b013c20e4e218ed6197a70ec0710471386604e82789c2b102c2ca853e9c270c341cc4e0f903e)) (q (ReplayFast.packedGroup 6 0x284a0bad3a31c521c2a098c77d01b10356392860f01aa0c6c26d85af0b7a1364138813102ea07c43ad813502664a3415981b1047620320f8c6a327ba4e340b6854082eb11b409a41318e4a183c06a831b09b617142d785bd09b209c43e68b1702ea1d6c0b681f10a76253409841758d4605d43624b1781aa0c6c582c08f0269249e060802e8f0f121c9ac93dd09a9158633f896081270bc4049441b8c86249a18dcf0501a904060fb81fd179d035606a810102e508ee1c2837b036a0c7a0f8c41b0a7905d62d785bd0f1e19dc29c4161840a2dfa080c3df0c1e49fc30787250c660f7c13887cd03e2040475d804902ea13549f7816082eb07c476e41018e4a035413881f1162e0404082823b1c160f7c412860f0f9a3b7426a848702ea23ac18d852f0a5a3bac194431ba642158c18d857b17ce2dfc0ff8d4c86370c6c5a78201178d0c6e1028203160905d60f684d5090e16bc2de926f0c6605842b0816d1b7606b42a08e290f0e4b543e086531e3e088c12e41618b5e16f40e4853b0a7205d40b0831b280142a666b8b7f05a2353276ec7250693183c70583df06912c5e30786331c160f7c85486c50c961e3c33b834909aa16f42d7854102ea4d721a4c92b03d907c6392860f0c66382c1ef827106923b749908dbb011a07c432e86530f810d26138834922ba2c5a8c8c3b1064545761a482710c1e1c943198e0b07be132c2ca8dbb09025094206865d1e3d0d261ef860f04e207b43928e0b0d76457426a934f0b7a4c840b6859503820d2429e515d8c1e1c9470584cb27ba11ac74294250f0e05b429f512d83124f92889c37b10193b1676291c284e309c406a940b1df939be0258e6e9f67036409b4f879c8630aa5cad20d245e113c802423b8c1e08ec26783d9101924be5ca892f17912e560fe820317292fbe1d88bee9e6b4fa426a4f0581aa03d477ece911dc730ac75bc1f7179d3a460fe8e4384062e72712c14109a1384e33e84149a5719f47124c05870a0dec1934bf785e20c9a1b3c36718552c0e5fb8c04960301cc49ac047012109c613880d5229e05ca37ac0471d750c461888e1284d31f341778d2a84bb097413486f504920984995426984ba09a4129932a8deb3ecc12a911284bb1bd449a824504ba4caa49ad17d048e3f7a37ad12d223a09447de456782d2056475745638ac6159c12482611f99159e7dd82552235158e8ae9013048e4662138c0d502e61c943078563090e13541ef8e0b04e2159c0f642718e4a183c2b1848709aa382c35683df039201e431987cd08721bd458083b10dfa4a6449a8271019a1f047218eaf05e61d941438159064d2c060828278953350846a646f58dea2a6249acf050eb5158e06a856302e51b9e21c864f0a15158e30a80d5104a17c430787250c661f340e483df1c163a441d892990dce1ecc3d685630dee49bc3ad865f0cf219d49a58299052e012c79a46e787be1f340e48e9107624a64373860f1606041449a87251c1603543198f1f044638a430a859901c22c04a14919116b52c06101820505962c02746c2f11d193a46373860f07be2c0c392882526423a422b1c56309a13a461ef8e0b274638a4385875b21521b12746c15902911b9e3928e0b07be0724581860f0c6603543e686150dce0ec494c8e91085a1ecc3d6926f1d193a461ef87cd03920ec494c87251c1620942f8860f0c664e8c7148e911d6e3bac78f92b31d413ade1ef87cd03920ec494c860f0e4a18cc78f8223011a11fc23d8757009e0a62748c4cb19451b9e392860f0dce10b483a85bd1cf306442c7856a8dcf035406b860f07be2c0c08287251c16209431993a31c521c2c3ad86bb0f82197478f808d1cf22c3410186e69cf30804102811d09d22f225c9c67901c12c0e06a8e8502e52bf603a8077251d05ce5c98b03040607f457e40d5876605cc06a4e5d89c212c213cc2790dcd0356392860f01aa136c2d792889c8720347168e42996f4a6472e8398867f185419f4b278222045c802427985c62c9a0aec64f0c861e4206ac0d5283a32dc1d9827901aa057494385af1dfa44ea687c1fb16b505768a183b30e4a183c06180f101d618cc0ec815d1cf24cec10a8294996f0f7468749ed989e15dc62440d584f20ecc41287250c1e203c06a8385077e0f744f68cb70c7b031431e4cb78c6603ac07883b302ca44ec94380bd0b5a3a44017814902f2037475b8c050bf2079c440895319060b0c66190e5196d3ade0fe8bf69d23085432e864b1f0d301660282c317f127b626380d507ba09e474840d5a83a0ecc0e387250c1e1f3494c880d01aa0ecc07b80f101d618cca158e791bee07642d685af017a509426a802f125627b207ec1fd040a2c9206ac7250c1e20341d987cd038e4a64a0e93811dc6040c07e80d50cb63ada06ac60f0e4a50741d987cd038e4a6440693811dc6040c07e942f076630642d7863309aa39e4356892b03b21f0406a80430aba06e2a17c3b3183216bca1286331d6f0bcc3b28e79064e3adc0ec538184f24e02748ce9122754e061d98725270244eaa15c3b3038e195470c8e2ca85335142be8d2e86cf0d9c60d542793ea276c8728a0ea84b41d472184d4a847173c2e685cb1b1550862bb8d44a83b0ecc0b983d9104a1c94307941d1019507e2d68148a83b0bbc1d9816506d6506a5fbc2cb05ae2fdaa0dc3230eca) (q (ReplayFast.packedGroup 6 0x199c3b186b912264ab449b93cb080e10043bd946f1be92b7e9d6890a922f244c1f3478780a2245a1cbc91315be24c2181c43b072e1e1c4758303186611242218f06986737a421e8de086070e5c21d878711d60c0c6f28f0108aa3cc23c3cc33087616e472c88e9289e0c9434f86c70dfa1e1a72cc5c30b6212fc15984bc986730cc1cb830328d237c2619c397060630ca659d45f1bca11046f04c33a63e37a42278f30872f0e5c03685b90606170c26b4397808e0c0c1cb83f30c921944115843b07060e449c4945719664e3479b8f13087a3d221cbc38307220e5c619947901590e5e21d804701220e5c013830307060e4410a9389036206d472c90af10de089272cc04708760c0c2e1839501220e5c9c481b5036206ac1c592d701d2328c7e2928f1e66396421e8ebf04963b8272cc3830b6249cc70b8ebd1cb23b7c73a81d107ca0cb45e14f339dca092c7614397808e0e442df8215005e0e5c619c43b008e0244181839507064e2447488eb18661b1c79993af1e62112c7a453af88ba111479b4f339e6651547b05389a7124ebc799843d1e894ebe228843f1e614e267808f07088a3c3a651c39507060894115867f05350e5e0d581b102910c0e21d830328e64e245db838b07220e5ca2d81ab036a4ebc76f82531d790e5e21d830328e64e245db83f50fa2170c1cb83830b7216c41c885bf042a1a14056944f0ae23e5465186a902da51e429e92f728b21174a3dc24f1d8d51e69cc8cb2976f2c04a38839507060e2c10a8f1311d21a14056944f0ae223ac5ea8f950d5205b40638c331d963dc47328e2705720a9c7a4874103a22edaa39c30328e251cc7899477a8e208543428f9528eb093476554738606118412a8f07042a1a147ca8ec2a8c31b2c39b86e4a71308541818de10d0a39fe7ca8dd928e2093c6f84ce3849e3762659c1b116210c0e181845308b60fec21d838b072237a4a2d81ab036a4ebc320cee504a63b0a2c0c20f0ec60ccc320858104650c0ea3894611be232cc33f86831ee63db41fd85c307060e2c2d883911e9212f4228849d1ec206ac0d881b5251a39fc1ac8e6527123bb47bb83310606338a659d47128c237c41fa87d10b861f3c1cb85b9071616c41c882151f2a328c32f8f770d523d242288f61035606d473f83591dda0cc46595471842a19e49ea53afa5d24ebc4a54f958fa21f3c1fa8f94a8df1b640038930a8db1f3c3e686af0f7551ae3e787cd0d5a15743dd53cb8cce116c9e554038f9e1f2c18b9402a8d33cdc2248f48a7ab1f443e783f527a9519e1fa8ca2a8cb1f3c3e587908a5b1a143e787cb0a594f969f28324a8c71294987546188aa3d22296c52d0f21517e227845b1e015176a2e8bcf03e62d6aa2ec1f503f22c32a2dd45b08ae1174783545b9e1e114c7a25459872a0e2c15c839106ae3d647618ee51ea20cbc1538cb4a8af515c22384531e01515e79884411e0d51562238f4499673b2c1ca838b05723dc41538eed07ca32caa29c32f1a215146761806b1e614d5e3149356a89f1f443e7821507e61a1432f544d8cd2144424e8400a8973cdc78984431be149f633386651e4140f6140903c926b01c449a44278d0249f2000c43d093a19ac2138001261d51262ef937ea88f07b47c1488b890e222a3c0c3170f01511675d84d8a6631a749984e53894a00f4729890ea88700148e290bf860a42faa09d41322c149f62ee858724f9510637c88250fd150fe9a48172a87b1cb430784d4a823376c3bc90dca51701dc9df47238e461362186c1c7061a16c49454e098bd23822792c81b1e490f2e1e594109d67056c7594dc78bba371a9f5c2f927d550ee1c980590dae0e0414d4335a7360cd2450c3a31141161621e8584a87319243625437879a32caa1ac25b0486464aa19c0f5026950c61e889dea85f157c84f4f358c123cd2a15cfe708a6404a4aac32112aa0c7aa12c323185b0dec1ac4c1398262df46165421803e005406c409382b2024aa0ec2031855454633b9150a80327449f7c1f714154b1e9639177049a3f5a963c263258d314e2fb85f90bea314a9f4c68108394f9629683229f37049408a8f9aa14b403c08790a49f1f4394594411192961362085c1110216045c7c753a78b72170c26d53818eaa13629aec6090ad53e3609381211f19427e03e843881a3007c00a80d09f2b1ac432f4d2b809e1062391c723087112ee25d8d2a84ef09dc36a4b27964e427c0938f94a5170ec418a928aa13f2c9c84f534b8c8610e2995c38506f60c82978c24304b23f2a830c21520c13a761d882971d3a0a6a96ac5ef0fe14a1e2dc85c309a949be86581d120bd457622d91e4a16342c413182671dd945460279404a2370fe432d86510f7a15ca830c219052d1c2e33f870a9fbf0c9426040938a0e024a7e6c20316b53f168a884cf11693eee140827f20c13c162848e7c9dd723ac20a90b70d020ca276ec5ef2546025c6bc4e6b8cf64e9c385416f82de105a5ecc67728092f1e3d08d4c969f081458bc20316192a862e885cd0b962f62187c3b1061d284e2e685cb154105be1d9816f009e076208ec129023920f6978883d049e09947e2483da5e23f3c1258fde8efb17ac25e431b85e20c6a2e2c6471cd50c6e1c882f3107909c61388fcd04863eea138c259049a446a11dc5ed097907c60f88979058a25d20f8c2dd05a2) (ReplayFast.packedGroup 6 0x45e76b85b10b7e11b40d88e510a8215fa071c24f1da501fe23684d30ddd017601e8007060637c46fc8de10e86127402e8c4d122a233467181811b9a045c27a405d9be21a443468dd91bfe01fc01190b0807b001c02e8de1093a0fac6f8868b0cc61ce438786d707ea3964181839507161f2c1c885bf007a394c3ad8ccf1b92365c15482b9009a42c403c818300460cd4a0181491bfe37ec18a84010ef233e202ec0070e721c3c36b83f51cb20c0c1c185b1042a011c03980e30cc61d6c19e849d1ca635a423682a9072e084c711868300ba38ba154c70f072a0e2c15e811b199e0aa471b433d80e61ce438783f5072a0e0c1c585b1067a0e5c15e811b07cf093c75e43978256025c9a0802f02ae49ca19ec6d7072a0e0c14d8e1709420a0c64c405d80ba5132109c047045209ec33180070606084c70b84a107ce4c14a304213808e08a413d868b0cc6001c181849d28c2247c4898c4c81c7001c39c86d71e26127407142118a7214446c440e39e261c3c72c83030b6216fc3ad8d6908da3d8407186831ee614e4107c5111b0d038e1818e591ad21c3c1c582151f2a37f4765929f054e333a032c6890d3e1a843528f3b1e7e3afc3658763041e20e202ed2ad122d00f615082a702363762003c001042a3cc4a388f49000e3d3433f8f95006b093c761400780023cc4a388f49007a000479894711e9201947aa803504f63c1c3338dc506061f140718ec325d201fc0c1832b068e39ec7ac87630d1a001c7a887450d72244402e87a70a8a152c9e08f4508da04361338de8800f1a343b1866707d61b2c39b83e70f46244c48887f90fee247c956893100ba51843718211000e084c3d3849709461f5c432840681c700047989471049e3d22032c0011e6251c47a482150d063e54a018640806b396401a8e1f01be01947a640df8fa21f2c385406590e63c1a01ac0011e6251c47a48f071cb20c0c159804d26f63d3411482fd0d063d5406f83151cbe145c01a8065115e24e431b86db0dba326a06fc0011e6251c401e8f4880cb199c01a87c3255a18ec06f403d84ca3b92000c423000200f47a480651eaa038c18182b30cfe099c132824f1bd23b94761804711221e1c6518f591216397a071c0011e9a00f47a480e31ea21cdc365842300ca3d54333868f07da0c0c3ad826704ca093c6f48ee51d8622447ac8763072e0f9a071c0011e9a108c01e8f490cce1a3c181826704ca093c3a28de91dca3b0c44886ab1eb20cf456f8e7a80cb099c1328de925ee3b9201ec0010cf200f418e9465264a500c7728263049637a476184770e2500f600083031cb219e401e80031ea20acc70f85371c821f443e587030eae107c3e785b90b7e085407186a50cbe019471d89831eb22b1c73d406580ca3d72071c0011eaa396433c803d00063d443e887cb0e061d5c7ae86d708460c0c1ca838b0b621f342df8ec305720a9c1258ee5051a397c2a0851719aa332451d87f51f8900f620f928700023d3433c87d1072a1f3c1c182150d3e197c00e834326221d5414d8f5d007a019674a8ee4807b000421185b10f9616fc14687811cbe15047aa85170faa2af2000c4231cb21f443e782150f56000433c869f0cbe00741a1822b00060e541c1829b007a1274555403d803a16c445d81811d9e09346fa812b25124d02001c7d10f961d4438140018846000424e849f00063db41598e2680071eac2118001093e19ba000c7ab1cb2107c18180010f5e000c7b6883b03021d1c7658d69049611e423e81b51dd9000e72c80010f5e1eac211841f060620ec0c0859f126622a4456930d119a047c86d84f50e863b3a000c7ab007a00041598e27021a167c7034001807a1cd43d58423083e0c0c41f8f6d1c4e000472281811d9609341258df11dda04ac9e586f4800319ac032811709ea161446588c90006247c956930d10ba0004071863905861b9241fc7ab007a19be20f85c30b72135c2cfc41f030213ec026824f04ce09946ec8eb900da04aca2a44fb849e3842086c41f0b8616e45c0403d8e6a1eac211841f0606170c2dc803d275e04347b68ecb0cd64f4c799410d88460c0c2cf403d88461cd4086803d0f560c0c33f87530b3e3dec09084fb1c8a060476544fb8846396418185b10f961f342df824d049637c477692f70f0e19bc7b985411cca4c3c28b88ad1b1a362c466881309f5167e3478667107d0436032810d0b3d38de722824f1c6d24662e185b9275d1ebe3e887cb0f5d242e17e8e888847396420f87d10f96108c789867912163b6478b490b8f5622ec36b84231e2619e43e883950f9e0e0c10a869f0cbe0074114829b08463c4c33c82150f9e1f4434f865f003a08ac11481811d7a39641ca85b1049a378409592891d3922ee20f883b8b864d7a211cf0706061a3c2118e3f107622ec48c830304ca099c3a68edf1bc24bdc93e86b888471a3c783830304ca099c127874d1dbe378475e806d25ee008c93e8f270d72244498684231216151c73a81ab1e1d515604893cb836a11e241dc06510754ebe0c084d6a75b1a7c94353898eaa4a1a50fcf630566287a98fd32d250d4a3e3e68f6d030a004a7e2c7d10f9e1f2c10a86790cbe1a8435d8703002519be333866f1ee53cce01e94629db31c0c3a892868f57107c94340098a8e00243d54c338a8e3b623bdc7cf0f9a1abc1a387bc8803)))) (q (q (ReplayFast.packedGroup 6 0x1e003800300123d22003c007000202b41c1839108e221b49f240098006008c0048f54804714b400040098d6a001c00080ad0d0a0e0c1c88773064614bc98b90b0800f000c000944f0d1202b434283f306061f443e7831700124cb40038f551ea21994011873f0d71008e0018001015a0c5c7aa8007289e00243578f590cca1d8c34282fd122624dc3bf850d262e0432003c001289e002435280068013000c000944f001201747a44009800600d2003cf49000700040568383072201540048003273214bc58840038002001c011944f00fe000c071407f8046001c000944f0d56038a011c00900aa000434285b10b7e4bdc011400980aa000434283f30fa21f3c2b8931f00021a1402a8571250e00043428055262e001ca3d80010d0a001c004807f01021e1c07140098b72000434280550ae24c5c2df944f0d4e15a400383f30f9e085438d800880ff000434280070f9e1f2c28a879100fd038e12782651d7102061278e5080ff093c76b40618ec64eec99e877e80131d346ce824f18663afa003c055000e0004a2780ad0d0a23a41f985b9071616c42df8061001211d42398f6d1e6e3d841598e2700fe4bdc3c3830d1ee614f473281550a2a1bf404080e30d4e3ddc2b4854703a22f8a071cecb072a0e2c15c8f710e82037e1538cd081031f443e7931e80ff0154000800908ea018434283f30fa21f3c776824b263e3b2a004c05500c2001c000944f015a23a4181838b072223ac192807f00123ce479b8ee10dfa1a7c35086a51e763cfc1ab8ebf0e820cbc68c400982da143417e83830b720e442df83232732020435086c70ad21bf49478e6700123d8a040ceed1cca3d841258ecb0d5e00247bb407f80020c9447580550d0a16fc97b8787036a150a030c00107f611a45db405580020154030807f28ee0004a278f370d4a093475f407f84ce018600080550d0a085473f8de480ab107c3e8800107e61f3c342931f0002513c02a807f00c21a7ca3a4061800e09347678ed305660184708407f883e4eb46f8405584ce338a003c001289e1a142e185b9042a001c01e80551be201fc26a86ab19c501fe03f8df080ab000447486d7072a0e0c14d80df01020004a2780ad00aa0fcc2e185b9072216fc10a84d70e5e01b40958097020e4b842b385290291037e00088e90dae0e541c1829b250e020600088e908d22c0406388ea807b000402e944e807316e42d89356800f001c04086d70002513c01c9477275a11fc01e405da8e24eb201cc00701021b5c35a8039007b000434285c30b6216fc4758325098642c43c087870a8500e635a800701020004a27842f08fd008e3c3853c800f099c000944f00461aac003847128e9008e000800708ca4a1a003c0010b861b5c47588e90b62130c0638303024a2da2001c6b1250d000610a8001007a3e54330800328e2008c003830300ba3c4c01c849d261e049c3a38d7280bb099c011403d80460004a38826728e9000e000947107ea008c72c87cf042a099c1268f6d1d961ebc06f86b10ded000601180010006099c79b4003804600047808039000e396418182150cf2000c79c866b093a4c3c456892100ba09ec032803d1e75019639c93e280bb0004780800700063ce424e802300720c0c335930f115219e41f587d10f9e08545958343003a197c35280651d7e3cf412883171dc1008e0038e5900020854011867928e23c040018f39093a4a1c01ec7d10f9e1a7c555865e80070004a388f010cf2001c72c83030fa21f3c3e6821505661ebc0018e1b0eae3cec24f8f411556197c35086bb16623cfa011c02300023cdc01e8919250d00f61278ebe80470854011803d00ba37d433f807f9f2a338a02ec3f50fa21f3c10a8073022e048402e807f01c63d8c7be86a90cbe1a0c7bf8511041e093c767811b04ca3bc444881830422004c740854b0e523672107c74d000d038e1fa87d10f9e085433f8f950cbe1aa4071412187ea1f443e782151e2e3c6c33f86a90cbd045e10a81171e2e19fc7ca83e6822f1a2c003873d0606199c02e86b912264ab449981170b8616e42d885bf143d045e181868b000e1cf433386b912264ab44998915119a01cc02383f51cb2085408b82b30cfe3e5427d4117870616c4715839711ce392203fc5b10b7e4c9418e853880bb0c0c2dc838b08da06aca23403d80460fd40038e5906061f441ca87cf071608547b68f131be20acc33f8e271f2a197c24f8ecb0d5204847b882b9054e331c0478b3c80470fd40038e5906061f443e785b10b7e085401e805d00463c4c7b8849d0d52197c3418f7300fe3d8429c85111ec216e42d886290c36361203fc5b9071601fa011c3030b720e2c08b8f1b00fe0f9c10a87cf0fa20fd4354865f0d063c3c79080070e86198c039830325d20cac1078183004639d4793868d0ec6152c175420f84ca3b7a08bc38b0722045c974820f251a06ac0da8358841f085408b8f950d06001c24e820f1f0a060410a8f950d06392c7b380071cb216e41c585b10c5249fc30d8c3f04ca079477b81831d05083e10a81171f2a1a0c2df85b10a72001c24e87430dae3964109875b041e3d92109c2a90a2e144473081af04250aa608d87291b0d084e1328ee8842316e42df818310b5045e003849d07ea396418187d10f9e16c42df821501c61aa432f8683049e3b5c08b82111d8d) (ReplayFast.packedGroup 6 0x1fe1d183ad143500ae048810727dd009657b801d90262bc2003c025003a1f3423680070c0a00ac0e481170afd00ae922802b0516108c2cb8f8300fe138c201407f939629fc0fa8a048057195c32486d70e06177c02c807e800f009400e86570c92025406780b10056167c00340b18c821f9405840cf95aa0fdc1f9877d092e183ca0584a32801025641b8ad50cae192407180950e0a033c38140e3803a02c40034095804a00743f983f707e608ec0714025803a1f34236857507ee0fcc04a842f08ee08440128ad5000e1cbc34781c721ce101c94885f309da031426244ed8dca173c31088fd12a61bbca1384b103fa286a203d0e70dca1a3c39785ed0bd21bbc3858a0a804b194432483f507e6181401285970d7e3e0c31685df080e48448f48441246d00962f0802507024aba23bc42f012a0074236880508ee189456a873d000e13b44db940b012113b610182050d1511de3e686412522071c0539365080e209c003442f803a025432b86490e0a10bc320870707ee0fcc23b8ad509da12fc062940089db007404a86570c921c14217864108ee1a3c56a4477a48a0072232c441204510be32b86490e721c1a203c40715d228b436f8aae861b268c10089d0856b283c0fd89a6812b007404a84230e7a2b54397821107e647c406786570c92183c01584a301861c0c8329247094a2aaa108c01d012a108c39e80b18c2615fa04ac0b1020e001c0588ae5003a11b408387cd248a194432483f507e6165c10886bf1f06025408b8690842311dc57840b1803a11b4108860f0f9a02c408b857f005508464e88ad5012308044d140258bc201fa00ecae5003a194432b873307ea0fdc01280910c06177c14584d70dae0ad402c929102520004082d3ab1d850246012801d0ca2195c399810515aa042437181fb019e0b844ed4025803a194432b8733134604141fa83f707e603dc8ab84d7097e180c0628006803b194432b873308da0fd41fb82110c06135c07b830d0b2e2a744d18025003a024435c84e509de2a9a186c6490ca2165c35f430380020a5a108c46504222b5432886570e660414181849707ea0fcc2a18f82860710bc18686570c921c0c416924706062bc2108c42f061a2b542768211105a1a461fa83f323e24864220923e89db13b42708aa6885f195c328842f0c0616ac39981050e6e001c32b864907763a5c38386910fe11cde32886570e6610bc3018ad5020a1a3a217c7cb0ca2195c39983f507ee135c25180f7085e4a442f0873715a91d0e659944a8e7b20142518836819f0fdc1f985ed019e12fa082c3f507ee184408284d68e2726ac0fd8a108d1f1a3c38947398bd61c1239bc6570ca21ccc9a486e2892f125c4cd84e9154d1b8e371896b03f626b2371c1f70dc51cbe543882315c9125e27384968e2726040fd89ea8e1717342fc81fd0c4212c453788fd1436254c5ea8ddb14951bbe53581fd13e91b9650781fd15151b8e10089728057183c1fa802507ee00ac98c84d48d730fd41f986b925de110435dc44f1fc91ae61fa83f323ae083c90746a9918a2402348d28903ba503a347c20503fa25ca346c20513451a2ea05896a8d0b0354754457f90a636ec2bf464183921902004c25b001119be2e785cd1516100453546678df2439a332c5cf0b9a2aba040c3f507ee183c04046638ba217344dd465b8c92196c3c988f10f2119361fa860d0322067488d46418f9a4c2a31dc7a905cd18de2f783bb21ce1fbc31b4639877230da200c5eb080118de37d8d788c670fdc1f985ed018a12fa2cfce9724aa1c1a0f0c3bb03c116162f48540846308c48cb457f8ca2196c3e087bd0a970f7c9904543811e11f229bc5ed23a514b619991ba89f744841268fc089eb13ac92144f18c1a39e2251c7cb038e17bc948449789e2262a190c32703660c82090c3f507e60482200c3f707e64aea154c46d08020aa43174479934607fc4e84477903e2a1a236c40108cb194432486c0885f009400e933f0061108e0e385e300fd0c0e1818ae4880f101c55386e11451101e36d86dd1441100618e83f507e611e454e43e784b6090c8cc43578c0215aa18ec31d062b0fd418a8357087e115c228920e872f0f948d1435787ea0fcc1ab91db08ba475a1abc44b088a479a1a1c5e123410cf62d59272863b10ec328864907ea0c7419e86c524350cf61fa831d07e64764229920c863b10ec32886490d8a0fcc18e432f84fe419a18ec31d23ca1104917431d888e10f48f9431588761944a1c430d8cae1944324865b061a2b3c56c881115b90c36186881710262ba2186caeb103a2bea181c6db15550bae1ed927e85531d54128428b8bbe4d92128c6030c65084e30185c6842310ec32886490d7d083e22d92a4824f176c83d89948243023c23d41178c4a188c948410787ea0fdc3088106821b21e4469851a820f03d426b40e395ee0fd41fb8aab09ce183c57280818e4a135203fc7cd0c0a4a42030c0431c650176321864d0e0d01566278579189100f629d90710a7900d635b8c5a80471774314400984ae4702003c9c51385000e6d886b71af5000600180011dca00f41328f488003001c0018f45000202b417e944f0d0a23a418185b10b7e0c5c3c38f550a7a397c0aa8515007a3d24332802305160022011c6a90d561a9c798945100c23d62004cda30e7e093c7a886ab1d85)) (q (ReplayFast.packedGroup 6 0x95c7764069807e01a42dc85b1036a4d5a034c0690002045c12d8104822f3a8c1338dd4820b09646f84069800e00fc00087d1072a1f3c1c185b9071601a410b86a51306197c3638b6b271a19dc3aa8297020a4a2ca2385b10b8612f415a8f071e2e0e449c981170942385a1c8c0011d2609646f042b5800e16c42e184bd0f9e1f4410b865f0cc21dec15a8f4d1eaa3d643b18f510002001410683eb0d961a4c41c891d121e387c12c93931bd10ad622a8451056a3d8c0da8df4856b00042e185b9093a045c6ea828121c604a4596411780024e4c64d828105063832082c03f0d8e1d549d34069807e1f441ca838b0f9a01a408286a309a61d5415b8732820b1a8c23b8b6b271a0e541c582b90d461b14330800107060a5c2d885c327ba12f415a80730e464e4c1c881050002045c75582431da5045e2df85b10a72000421482a70486045c7538e93093a3332214cecf1d7a38442288e528723000474f82431d8d0ad61ca838b057210a415a839108f23d1422a8dec88f311642288de887230e442df85b10a7200047458117054e332215ac001056a3aaa23bd46b127e1a8c000839507064f745b5938d0d8a0a5c33084771d563a2c7538eb11ce23a4c75682a70d2e1b2c03383eb0b0111de2d885c3097a090c7618ecf1d7a0a0424e8c9a88533af41268de080d301a401f4391848609646ec4315a6923e0a034d3890d8d00fe0008eb507223d042768f7b08f239b40348f2d0ce211dc7b4843f007e22a498683151db601ac99893bb0a8a14447c54315898a0e447a084ed1ef611dc7b484791cda000475a80691e5a19c421f803f11524c342518e030a2616fc2d8853b130610a44488e87062a35b2251c0011d6a091c3b48edb0ef63e2a23bc06909da3dec26280011d6a13c470182471db6260c23b406989da3dec26280011d6a01a443586a51db6091c0da8e0280d3001c1c88f4109da3dec262867701c23e2c34c84791cda000475a87d10f9e16e42df8f690ad2151c2518069152e22e432f93850d4a3b6c123806b1c0606a4743833327bd128e7b4839109463d02288c7cf0f9a1a843dd44298b7216fc2884069a66210a476d806913063a1a288c9830ef615ca278c1b5098913b6000825b1d690e460008eb50722096c7bd439188f239b40008eb5070616c41c885bf0d464e347c48327060a13b479685410a2e33f2276c0071cda000475a8f89060a0e441c183270fa21f3c2d885bf0cee21ac32f8f690a7a145452744c59df6000412b8eb4894711147ae44978c861eea23cc0011d6a11e412b8efa88f3001c0008eb50fa21f3c0d78e0304c2091c7bd8edb042e260c352865f0cee11de79685b907163d7422a944688db0504949837b24e5119624386030e624bcc7398de309aa1ed43db8103087110be261853525a10c7e1c6837f063d041e0838f15175607d45fe44238f961f344174407800e02dc4934403800e02f49aa4401800e19fc71c4083800e020c01843f99b36206c69c43f787ee0fe482e849d20a50fe625084a523c90fde9189067093e47d209dc92f187e04ec5ed4107820e07dc0fe8ba2820f2e3c1018bf8800f001c08343f587fa47b2083cad5020e2a1c0fe8a0a820f041c3468a8687e7438491443ad81e64ce218ec8d311850c562a68f8a861b178c94a43038c0a201a175c5b10b7218b215ac2591bf10aa61d781d28517030c14a4251902643920bfc17f04ae096c121917c842303dc15d4121811e04da08bc0011d3e3a4c2888eac81c70e541814091888e11847f14007800e094200ed2f10009001e003801d15aa0aa42cb8a9c800f038c048801d15aa178c0e382a9000e0fd41f98755022e0e0c3a181b124e5038e00e8ad5224a0242067c2590486096c7e7409181222a1a04ac80f1add024623c810713a207d45054081893e41a2015c3e507d2472200ec0070e1e020400e802b056a048406782050242025404889b6812b001c04080e3012a08440b392290cb50256090800701020254326868e812b0074509870f000e020401582b50242033c1028a6f056a00ac2fb809514e615dc31040cf8bee0fd41f983f91316033c4c085cd078e1ff4347820312ce25ac46386210aea0c744c38e0909e2263a090c02b003a0a2c40d81210cca198c1838a128517001c145866f0243041c0038729056a00ac2fb870f061a259c463862102420baa186d14128621ff2175c621062a3e0a15ac2b5020e282c30f802b0e1e45044b1895303ee07f417584e11f060ad400383f507e6023c23e87550ea204dc18690e728010c3657889d10186439450d42eb803a1bba090c57502410ad64d184e9003a2aaa145c08101c50256003870f11f6257c04a423ba2e2093c891421187e60fe40b3858481c72a1c40d8af6819f260440d89aa816308ac14b407f9fe61194801401d87ee0fcc00e823b061a041ca00402581e60baa00ec025000e100400e802b800e020457b4025804a00ac00386fd0dae1004040870f00fe18cc2f68713056a02c44b189530b9e1f7c1d483ad2512285a058c5f7000e1c3c8a087fd07a21ca44ef407f93ae274c4d789ad0b9e0eb494e9140804b041c00384010102009400384010dae1bf4058807f134e0814545407f8b9e01fc3ef40b1800e1bf4040895112be02c45188a8f058a3b5452340b1800e1c3c2fb80958ffa0f1c1e887291471) (q (ReplayFast.packedGroup 6 0x1215bc3d504da0adc11a87cb0772100423c81cb279910061dc87cb07aa09b4a1d92e50801151e305854685170f5414546418aee1902147c001051d15263098648841f114c1074547832e4e921cac82507290f8e385865a871f00042a4431b8cf24f12188c7cb1e150a2e9cd854684370e3c18d4219875e45aa0b7c8f102dd03ce000831081c7182c345880881a70bdc3b840a5904a1fba019d3b70d1a453a016ca2b005a1bec019402d843628ac10b8219014a00b41bd83b7207e0a2a016c219042a0a5406980c320c21b5c0168a45146e25e40fc820513ba28f461781710bc649a451a92731466052c39780e2805b086410a829501a6030c01686e90f5d00b683086d701a6086410a8295018605c4079864b0cba178c93492730f261cdc0a58aed005a0f541ed89e513c2279c071c3e30fb6255c44b8308805b418436b8059003600b494c80e31f1103ce54181f9133d034e83086fd0432085414a801b0052034c14580f30cb22e22052c21b14561c6c3d380a50e260a2a3d3c71b042e08641bd828b056e03dc38d8713a70e1c4a145c9b1146e080c0f88a3c843728ac10c82150faa0a2c3d387ab059e29ea019c3b90066086a3d5c2d30f56271c0f881f50436072450047a7842a086451587d505161f5c3d38a828df70ee437d47f5818e3c623ebca2b0faa085410c828b206219623eac7d715051c4e3d7871303e2279a10dc2190436033c3ea47e586f6217a3ebc2d1133d1f563e593f08f8b0f741cc428b876e0a2a32cc1f11505029632c864b0432085414a80a520c11dee3bd8a828f87165c9a347b38b2e4bf23a1c5970c5d033e04a86530c96033c360823b842e08ec121825b233d033e1bd87b30cb2192c32e8743019e17bc74b863d0e0e1fc49849406819f1f0c3a188350bc2194c32586c1042a033c1268243049e1f147de40cf8bc2085410b80cf223a099c3e28fb0819f178410b80cf0f8b06d497e47c387be209c5c4409595062b84411809515a11ece4cf878595061e141028ad086130d8c17683088df71bec83042b9842e086415c4785821200a42f087b307761e14818882b0fde35e23e0c58b25f91e163d985e10ca6192c10b821524521f043c281b3268d1f0654181f9140d1ed6325865d24d2501a14fc3b5053d1bb62c686ec8f6727340ff8a828f5f1ebc4f3896f040a27ea3d7c7af03fa07ec4be47af94ea07e44cb47ab938e080c56642b987ba0ae23d3c9cd0f47080c56847058e0a2bca3c2c6c102fd07c63d181f10b1a1804329865d0f0a30bc0c887bd0ada16b49a347858f0a27323d1c9cd03e2152c3c241f1939a07d450389cd03e207fca05899e8f17138c7c14033806641823c3c0f5257907c64e681f1185e1e160fa8a0683e32bcc38281f115862df453041f18e0a27340fa8a0712c6254c57681f10e57177434c41f1939a07fc4cf8e990e56085410c89950dae49ec07a81f08d33164c9a341f1a85a1a6400d802903e204d409981ab01b2177c9a347838c0a4ad23c0c58b0c5d1dfe40d8af28ed707243b547278bd6510215cc727057103ce10b821907b603ca3bec8271b9d1dee576881f15c11dae3e683df25311b5636a8ad083c317bc0f0476994820b0c515474990f62dda3a1c215042e05fc329864b0d811cf6141828120811ce67e1824d22451cde576872b8e5e295a27dc72b09f503ce07982b68477085c10a823a8e6744bc13f904a8e5f1de455b472b84b2090c7e947238bbe322a38ec179066d1c6e32c864b24f20edc38190608e2f1c5c38d90c708aa430238dc4430892430a38bcf9f1f3a10f47d047138e2607d40fc89688e2726cc0f9897c8e17071c3e583bb25311c1640a8aec88cb11942cb93528def0dec1aa46ef95061b564108aec872b1bac1ca880b0b5616dc957837f0da90e561bd8387255e16bc36a41198f6619ba085c10b1f1a3e4c08c902e866b01d403e915681c700041ca80e3052a1d4c19a46e5803e005406946e385de0dac19146b98f8e175442045a78952169c28d469987b64cd234bc0f527d91a4e1ed80f303d11a4633a92b28d1f420c477468d81ce001a345c7b30f5a0d62338c42d26b9100613692c5056e4a5c20082948cdf182c4034665876a1fb2147c289051e0e62044c08d011200ba331c0970096001a330d27f0cbf0dec0ef465b8bc2181c1dd9273163e4df499a81ed012e001a32bc3c70bf61ffc2aa46519f364292326c4c11b960012324c7cd07be4a4a320c4fd0bea1542319c5df0c59170e0c48193080d09a63e082690f7504f602784bb083a1a043f84007800e04f22dfc0071da1159e00385668b73001c65b459f800e39ba2c2c007194d14a600385288aff001c9544547800e1daa2a1c0070e5514ee003871a8a73001c78f4535800e1c5a289c0071d5d03e600380f8866b001c19a4511800e2522278c0070ded13b6003871c82d7001c0b544cf800e1e2a262c007271d128e003878482bf001c0af4479800e42ba23bc0070e9110a6003884e8847001c99d4391800e1e0a1acc0070cbd00be003802e856b13f411cc5d528210416024841680d3133c1ac8238807f00fc034810500020994747410584b600fe034803f000204146ee82571ba90416000825904c63a3a01fc105007e00e401f84230b861d542dc84d50f9600fc3e688310b1a246a08bc6a51ed5041603480011d46) (ReplayFast.packedGroup 6 0x18aa2f9c5e3038a00941f583f107de20ac1dd8dcf0ee633d428c8f0d119e23bc2f986268cbf197c57a878b139e1df43c987a90f4707d450442af8e0a0aba3c9c12710522b8a3c5c7d50ef91e1e32991188efb049c571465f8b1a197a388c1790d2d197e3e4857509260fac1f883ef158a17ec2c98ab90ba6195c6178a09038a07d447789cf119e49a428c851b14b2052c3bc922915dd195e55c8ac50bf61fcc3e4802507d60fc41f683ef0f7e298c3d0854f11b62344420851b03863c8c0a589cf047e4c9a2c5c417082a00549a54555843a146a093c58b024e174c2f092fd0743164c55c4127824e07141d085ff0b161f241f583f107de23bc45f85550952028c95187d68b17049c3eb83a10fe61cd44179124874315542c58aef0aaa0e8432b87110cbe2bd2388caf5077600941f5877d104e33d48f8465795ea0e84302880f21ce1b5c6e787730aaa195c2f183eb07e20fbc2e984a71186234c28c85750c55195e32f8ab88b170fac1f7882c8aab049c0f180250f150e863eb8127824e273c1d08a0907c60f6c1698a4289d7055c2bf43a195de28243038127004a0fac1f786db103e17641d18e0109d6256446284a7095e138c05189b9130a178c3c94127941207fc093881f0aaa502c32b412783fe162c1d0940b024e195e92289a48b1707fc4d0869702f250349a494150b15155640c8af48743009427189ef28162612093c3eb07de049a012c7a314120e842a288050c0e00943fb8555150a1a5ca0681790b172bd452187110cad0e8640287f70aaa2a1442785c90bbe178c2f083a10b1603d43c343a187d60fbc5658aa313822b2440c86db074238044ac88c5095e023c05188b6909f1f04562483f8b161f0441dc62f1073178441747f78f4620e450445558fee155441cd40b100915563d1855514111e1e21689428aab20e457a88050d2e05e4a068a850f0e162c5778a63158a17ec2aa88dd102a259c5be4787900a1a5c0bc80f5281a2a143c389430e1e10b432bc3f107da298c56287a10cad20e63858ae2905b0e8c2ec86db103e20b2275c3a30bb2207c27548058b2e2012275c3eb07de13ac36d882da0f63802405c2ef06d637ca402c7a30ffe2a14283c1ff1341103e216935d1c9a3d3c28285070eaa4ff429c840f0a211ffe5049277139d19c62d686708ff343943708959118a12ba3fbc7a314111fc630385e30c591fbe536830713691f6e4a784a88aab0fc41f687a10aa91e8e3d18a848faf07d44e747a383ea165c97e85e3139d04be047812e824f1b6c093478593aa2ac45b689a88b3b2e0c2d4451f8a3e1674291477b8c1e3caa1f3d30107ce208440d8dc287cf4c043bd8d60850f0f9c58940f3850e03ca3bfd3b30f1a393a3bdc8131ac51dae136837d05ea0a5c94b804d005d1da63b492030886489a3b4c45b089e478a2a0c5e902be1502382c3ef07e2210237dc07912891b0e2f087f08d83100c64692d68d17055c201446d9a0236843bc8db6800f184424385ed0a2211b41c5838303da001c939446d838e11b42e3466387763b72160c38505810ade30189408037006c15b440180361002071c01b01c500ce00d80328cbb006c3314089803602222e1c01b0b85194e00d868a8807006c20144078036101a003c01b000d192e00d93d48c7f006c71045678036159a2cfc01b0b3d0c4600d83108b0b006ca33457f80361612294c01b0a51150e00d857e8a77006c2a14539803614ea29ac01b0a71144e00d85348a23006c28940f9803603e2278c01b09e113b600d84ec899f006c57f416b803605aa262c01b099d128e00d84c488f3006c251415f8036057a1c8c01b08f10d6600d85108573006c486429f80360e42147c01b06b100be00d802e84770a3c11442178c7e1fb210ac5df0c5216dc5b680c521021c8a0f8cb51160e07d458d401b8036203c32e40cf83b2076c1bd80958b5607b2016c6050053178c314401b8052006c16b802c803707c400d80948053006c0f8878512fa025400d86530c9608ec361808f0e09006e54181f10df61e1436086530c9600a411d86c5011e006a014c02903e2033c3f9902d0efd033e01481f1019e0eec57989cd1ba61e8a067c02903e22bcc3b58dd3140e07f45684029803600a410b8215036a05fa014c6530c962a4a00dc1f10df61e1436082b90df6006c014829f019e3eca15cc70503e21bec15c4705842e1c14121873984b23f52382c217042a1ce236ac24d1f851b064be82d712e90ae63bf82b90ed107c638286c10ef61b5454181f10fab178c20246c18ca6192c016823b05ae0b0c36082b9146d1c16382865d805a0b5c54144bd818a04da14fc5e10c9619744159377205a1be43f785b70fd20a7c25e47b58b26008a3d7c0d50f511c2e3039376819f1c2c1dd80cf0f6a20ac6e747ab9f7e1eac8cd824720351eae13082491fa11e9e1d9863c8eff2a0c3bf8ad08f2703d43304771818a3d4a39bc245233d1cbe8e89183049244d2382c70515051bbe2e78c351bb51b5637786d514e91c6e2f587f08e27088c2df433d867a07b213ac7e304e91ba617a91648a031404445468d8dc22d8a32fd2290efa14c46e9465b838e182c27f84b90da119661dd92d48c9319d433987e8862f07ac0f485ab0cbd07be18b81ee8803072c23c943a815b02b426042b582a20ad2057c58d036202bc3dd40098012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c0b284af029610c42fa88050b3a213c4c6459d8bea0fac1f883ed0a36233c46888d911fa50643cd854f0bfe1884274897a8a9f203c410881313d2214c54644af804a2a945348a9f10d62932184c9a5004a20b456b419b869600940cd830702e20774966837d06f602f405981e9061210c455685cd15ad10c601285cf0bb22a92184c0a3004a0fac1f883ef06122b5c55289fd144e1f1c0e285fd0dc223bc45f84ae8613028c1f883ef0bea0c240e28aef0f8e07f447788bf0fad0dd60c4819308050c2642e8a0c83d33acc073852903d1066e1a5859d061248a409e937d02ae0c5c2a7843113ee195c0cd8abf14ba1f2453687a110360dd2218d22925461a2c042814b01460fac1f883ef0a362354462859b13e616a425784e709c21b5c50189ef01e2439c218938108f9166e91492a301664df4275454fa452055c0a5937d004a0fac1f883ed156627f428d86570336233c56d8a5f11b217ec3d0854e862f00943138ab30ba62a92184c025061217242cd85a128464a242a48ad6861300941f583f107da1fe40a5816302ae0c245068ad71576039c0cd851b229e29944678af911b21e84a0c43098ff2055c0b1814b07d60fc41f787c70f16146c46788d511ae2364462884d0612028c061831713e61b044ec43178186028c42e86930fad0c260b2815702c6052c012831713fa294c0cd877914be0c2453b431782ae058c1f6864102f2282407383168f17009455989f701ce066c8a78a5d0f162afc3d083748ff300941f883ed0ff22acc55d89f7153e17d442e81d9019e29b41db81791042288c2a888df21c91fe601287f915ae2a944fe88730d2629da439c02507d60fc489d81d914a60edc3bc8a2710cb146498d8dd68d27009405e80b3018614a45138693058a28fa3fcc865141a21cc05e80b30ff121ce3f281d890cb17d41f883ed10ba44ec0ec83b710ca236c2a88179019e27a44f1886b90421fda432c3eb07e223444a985190ef229345248a151042439242ec0a3017a02cc06187ef0ff314a434b47ef87d60fbc4f489d913e620843fc459d869621ac2ce86278b96173454f459d869621ac2ce8627119e21741f583f12452052c28d81fd0fdd189e435859d0bfa07141f883ed07de236431388ef283215443cd817d10e621940fe8a6890e74a8c42e486590ca48a442e48658146052c3458865027a2be453283d910e616a455d487389ce1dec573486587d60fb4432486b8b3a17f40e2802507d60fc41f683ef15ae2acc55292a3245204f42e9868b0296146c46788d911de1544432ceff03ca01e471e459d8bfa071401283eb07e20fbc3e3859d251244ec5ea85c9014623bc45f87d703fa289c3608aa48faf0fac1f78a190d8229a22cec5fd038a20142a4c02515661674529434b804a17b43eb8b6d018a4a2495185371b26055c0ef834b13fa2b5c2a48ab314a607142ce434b8296219457789e9104221aa0efc1df06f6039c0f48661031a0d2c29440e781da039a0cdd3390336039e073802e90d70fc44fb823913c521962fa880510bb07f45444805838a07f4402485b83f607f44bf484f840a29b2416c20515112016536859d14911ffe1ed80f903d11fde2ea85fe8a9317b401285fb0bfa2b6c4fe914f090e364c2a485108b3b1f1c1f583f107de17543bc859c8aab0fac1f883ef0b9615523ebc02515a62a143d1c20513411e4e29493b8833703b40cd43758bea0fc41f69419055e21241ba92668d53188435484a88f172aec4098abe8d831b84257415f82be22c231dc0250c750d2e2db86c0827b0eec2f7813d03c2014c1a5841d0cfa19622b8c073269615c23bec02515a5195e9dc92a3245219748a745a987d60fc41f785a88c5715e428d462787e20fbc3e485fb11dd0abe1f883ed055d16a62e983a189520c7428d434987d60fbc2ec907b21c900960128a84824f453c2698348804b009455485df07422bd4302862907422bd409385a9139e502c3d145a987422bd43028127004a2aa42ef862d101e4914577857507e214dc31e814b0766296411c8b6d15710e86093802515520fc431385750b5214dc92a863d02962bbc1d9881514b208e41d045a98c4e15d43e483eb07e20fb41f789cf038616341d08ac50bae17ec2d488d31092146c28c85510a9e052c0a8877302f21e6c3d08a5914c60bbc1b59424842b364c10a4127804a2aa409386070c56177c32b937515dd195e09386070bbe18b44d086270c5620a457a85930aea195c55c465f809e241a32bc1ff102a17542ff89cf098e2962313c0250c4d18ae4d082e915c5189e9a98aa8824f28240fc89a0804b049c57180250cbe41da2f9c8290c0a1c9488c89470c4e4d3c35692ca804b00942ee865f25f900960128ab88a0f178431540258be6197c9a385d30bc617cc01286071b76124c4e78af50a0e505432b45ff87d60fc46ed8779263900962f98ab9004a078c32f85070ffd00960128a9b282a1e2a2f9c5f315721df42ff478b8af22b123bec5e3004a2a6c2bc8c6f158917fe3eb8a088be72bd43e481270be62ad450185ff0efa07d44e4477d87d6174c1f883ef038a23bc467851b029614642f18df7245229543bc8ae68be7197c2f989f703ea4d344de45f38ba62bd43e4865f07d60fc41f78a09038a17fc47788cf12a2146c0a587d70bc617cc57788151bb637dc52c462b9056) (ReplayFast.packedGroup 6 0x16ec20a8e130d021faa012c0250efa080c542429d8bce0a7c3f441e9904a4fec75440338e320e52012c02500662b4a0cdc60f062d00ce4e78033040a2a12019c033033607a45424251886611ea0f4c555134208741f640cb8176032c01741df886e4d720edc1dd06f64c82019c033060e2bba019c3090b9e1f1c0cd83f107de185c01981e912a223bc0e28a85040a0a740ed82510aee153c1a481df0a9626a214eca85040a173c1f783f10f8e066c30b830903d2254447781c5006614340ee92cd053a16741c1865b16da153c2bd855083d300cc30e85cf03d207740b3839b0fba1dcc75282af14d229c470a857b14cd0abe0f481670b9e18740ee839b0fba1dcc752850d006607f4102859d16da38541a9429d8f0a081454641e98066187454281fd040a076c26382511bb607a452d425193ee077c4c641e98aee376c528854b13c5076e55889f3153e152c2bb8aa28067186c30e86170b9e1f1c1f583f107de076c2d481e911de22fc25480a3006507a612886170c3a186c2d485cf0a921b5c0ed8493038a07a41578af5038a07a430e829d009e02e41b7879313ed0dbe2e7861d06de1f7430d8ddb0a2a29640b28e5a855f288c51789d90aee152c51241e982e207a41028a1884a3185c30e861b0b52173c2a486db0f8e15d41f583f107de094405184a9117e231447783710fba1dcc95c8af507d63ca415781651caa145406a8ab4855f0abc55c42518c2e187430d85a90b9e076c019d2cd2276168415792cd14460edc0ec8a6d02c607f4128820513ee10c41ef80328b53173c2a486d703b6124c3e383eb07e20fbc4a8895911de23140e284a901464b3489d85a1053a17fc2d489f68bff0fac3e98a590ef21c3478e429da59a055414e45a1957e296c2d08a2e853b44ec96681c50b9e0a742d489d913c616861db91150b4116a61ef93210aa90a769668a2313ee0edc14e93b903b209bc0b185288b430fac1f887791bb6148698d852086a7264c2bd89848613066c18483528aab2b142bb8ab886a72b141a9857b0aee204c30d855503fa08142ce81db03d22a542188a23018604820f4c17103ba4b344bb89d906fa0dec05e80b303d1167654f89f31312166e3f281dc8aab29b4534817103b628621a9cac50af615dc1a98551040a07ec2cd855513d1166e444816714d91556562857b0aee0d4c2a882050176032c2ba8529157207740b38a6706f642ec9cf45518862261420581dd1b264b34704897f06f602ec2da850303fa00bc8a2897086a703140ef835303fa4b3453641df8a6e03142f681de86a74b341a9454f8b9e1f1c1f883ef12a223bc0e289f90a9e03144c9820514e1153e2f6888914e208144c981df9b26055c0ef454987d60fc41f784a7118a25641b887de8863264c2bb898c86a727e42bb89f68613204c2fb85cf0f8e071c1f883ef061207740b892cd1d4a0dec1cd838301461dcc99087dd12a223bc0e283530fdd0c260cd8575157215f41848191264208741df84310a9210b453382051309152640985f70ade1e6c3fd896312a6376c4bd8205149112be04b81b91de6010c0174431a64606440b2913b012606e404b808915350c26184885b14110c262ba83f30692204c2fb85cf0f8e0fc41f788ef06110fce0b280932276100c0ca808503710d260e28a0886132544157cddb14b1094610281fd131a27dc10ec3f32646058c0ab80e683b71b841a4400781f6001a0cdc19b139e0c243be82af158a076c40985f710b62824990837b03ba1e8c2e783eb07de29b43fb8a492276131c051821d0d5229a210ec97f09d229a20edc21d0a6e173c40985f70f920fc41f783f303b607140fe88ef12a209441cd83b70fbe28643708a6884a3204c1f981db0b9e0fbc1f885f70f920714420896322821c3c47788fb0c42254429b927303b216bc0618aa904a2138483a8a1c83b714dc2e7881303b6076405180c30fdd076e29b83b303b6278c3fb89f687e706449909323019e0e141bd80ed24e6507c201421d902617dc3f987c9029612bc029816708621fdc10e81c502ca055c1f989e2895f052c25786d1086112be3e9802507d608744188f28886329b40fe816302ae27dc1f9c0e726450abe54283090efa273c0cd820503fa0abc56489930b3627e2157c5f70f920fac1f98a0d12e248a41839255029627dc09e89f30aaa3c2415784e10b1e3e0a1f9c19126424c8c1c2837b07e648a40679273134a02f42d6814901cd0fce0b181570a2108761f883ef0baa08741f583f10baa146a184c19b06110fb60fe8a088697209487386eb0de61e1a184caf50efa0c240fe8a8486130c24504940b1341076e2f485cf282e076c05187ee86130c2454243179012203439288368613009410281f91582152c4fe42af8b9a0fac1f782af260e12a2157c3eb07e2230c46983f28337273c3be834b03360abc1849229134217d41f583f107da052c0b1816702ae0c5c54f851b119e23642a881790a8607ec4f943098696066c4d082af09d248a40a581672546028c2d48ab8855f0c24257877d134217d421883eb07de081453484e9055e07142a48621096223f450c88c1076e45cc254454993d2203c409881d151a1ea453e42af8bea1f1c38282af11fa1e6c31081fb0a9d12be184816502ce009425789991566294c53b87f7101e205456d863b13fa07142fe8548895f)) (q (ReplayFast.packedGroup 6 0x56c83543ad875a336a379c6f31aa9247630489198de2101a15ccec109820ae44044911811e16540e044bf882612fa486c0f1080d209630780f725811fae9898d0080a30eec2f7911100a11d6648686f2825b2444045812c8de70b5c65244799d520dec13bc8250e4a09dc3ac86f30fd509a60e4914f07be214c06d8e1904d10466412811908f1245e3798796922b0b941658cd8922703c4017491190be1a5c1c38187031a14a41c890ac921f0bb41b193f2921b3a5c0fa8be8916720d4459412d8d2e03d40c3818d072204b2485c3b708ee0d3c06181d904de055c480c02f01e204b247bc1d9029641ca47ac085005d23cea0581f518ad239e0ac8169005d238e95192290d16237e042933691bb17bc94483071167439c4598dce84df09bc856451f8d8e498218ec31d0a3d088e111802e866b1a5c07a833511b313749e0915691af0e4447b813691ab20a420290770e4a446426e934f0ebe03c449e48cda2664392461c6fb09b522fe3508e290d8909ce1bf8273183122ee7098fb90ec1131626292ae917303d4099430f861e4ed245bd1e7245e1164803431fa362413424f91c885130a2418f48af838e0edc3604805900a34e23b2c61507cd1a9e33a876083d30eec2f788250e4a07a495791190eca1314350875e83c3078459f42698d4e09a242ec27310b922b61c6837f064522a65e38d10914b1c843af408781e2021a444cb7d183521ee36f8d5c810f021c09a4873995e206c641486b97fe1b8462e48619f1e2d7242ec3d5265d08d62738c5a81df03a4077802e8003000411a485b901e4afc3bec6150efa3c944118dbe909f087c600484d81ee1ca48a3401b81ee006a421c0f70e520d22416c133026a010c06c44ad8b9a231c45284ac903b39747c148178dbe2ef23c7c5390eb90e961e887c9074914fe3c7853e9027464c12591c08fc31b6c36f8c028dd31ba42b4477f8eaa1f820a1c019028513ae0b184ea89230ed43bf423b8cfe08ea012c067004909de412849083c309dc08481e08e771d1c39d45018f9e14023f6c7851c1d1a6e3968d588ae3178c3d9446988d215c2012c69b00490c461dd831087870f0c1e383c5181511e64128033076a1fb423c85ad0fd61bcc26286531cc520164108d988fdb0ed423c87ec8fff344c8728c748e930b3c614466f858a2cda1d5c26b07550a9615291828cc30e4409943ab8756070c1768748892344643d6866e84ef09dc65f82e118c909de16a82c71901065693f8387032a1982116c49104ed07861748a7905ba31aa028c22d00a201340f0423584da08d2022c047008a0c7c7bc47f9a86a0012133c267049a467a282c745248d0d263af875d09b219cc21684350d890c06282856e85ef0c0485f4235846a0bdc041839885ef0bdc11b83488fef1f2c2f388ec8fdf19cc9e147e58b564ec2211c38d0292108a3d1d1c1049e45ea364c6470d91141628287bc81a7141406946e990c215aa0ccc1990dd1034e3d880d28e6f4f2414d46bb8d76098c3d1472f8e5e1cdc129825f22451cde39b91708417190c10547e1a6c2218a39fc73b246e1cfc920473b8e761d1491c47d7897612023e2d07f25a11e8e1258fca8f272d6c4108b8a8cdf00cc329828f0e3e19ba3c5c46308ae3f923c3cb5b10462e1a3c2c787104620846de472d8f0a208c40d88211b81046639681188f0f356c40e8d608f0b1e1440988171ab91e166af881d1ac91df66b188171ab51dae305926c8ed316b470245a18b42317a39cc5cf0ba22f4238cc5d10b962f2a382d35b11c514f62748d9a891b01249c1429f8bce1234247829f02d614f2264c4c90ab51bc60e593908dd711fc23d867708391b063e6826d0f891aee7ed824d22f51aa6475867704b916862d08c488d270ba41688c068d0b0ba41688cdc833f067c0cc802e8cb733cc6b087791a89190627091e48c2f185c368403b8b5a00ea31dcb471bb62de2313cb7917161de45a34617a0e23a922ffd2ef041e1aec8eb45bb878e0f44a1b407f8ed201fa0cac5af25ad062e0ca818a819302e406445a99a7634cc6ed8cea8b431de4608459d89c236d20c5c18b005d153e2a7859d0b4207f459245a196b616760fd82050a9e30aa2c0c2051855153e2a7834f0aab4c841c29323032203ec2bf84eb22c9153e9a28b1716b510c639c912287c7069ca16433d87b60f8a16cc02108710326064802e85171bfc378828e82c32dfc16c8b7f02c2353419e81ff0a9d0586854816105162dfc2188d4c86a30d443b6939c867b4d2485440f987b609b41db834f067a1ffc07c852925f249fa19ec18702ae0cf219cc33912c90a2e1ac834f00421ca4081828b228d15462cb90b88a9f07e45cc45498bc60d3c1db835924e6007c27541619b5205846a6434f876e0d3a1f7c0b90b5a15fc294814887d733fc3bc8d9e87bb0fac1f740bb87ba1a12003c6111b2617b400393ed0176198228ac6db0dba32521f8c715162a0fc225bc7cf25c912a60a4802e88630ba46d54025804a16021f8c02511e50fbe01288f487db009449843eb804a210a1cdc52511150e566ef907f25a50dc62ea87790fc10dbe4148ea886a708fc85b932684d338b413442d985b2327a1a4c4f10ed502568a19289227605942d680b90a5202541c281490afd02ee05d85288287100c0a143179c16134c25b430987b21edc0cd42af8772) (q (ReplayFast.packedGroup 6 0x23c4263858105f644ec11a807f180209e405180bb21ca1b844ad84ad09c205d47c140bb820225e424a88f1098e160411a807f04f2185462583f31f0605bc1fe80bb0b3203548fc40bb85fa151405d83d087e70bec24a84c702eb05d42c783f284f304042c0897911e244ec11a807f098e125438481011802310c30a883701460bf428090e50dc2256c25684e7017630a416282788a0331744bd86df248d01fe280807f12f24a242d785ab0b020bec26384950202317c621810105fa43944a8895f21c609e43b882c5182501fe4bc88f10b02040403f82358aea0fcc4f6407f92f2125430a88330b020bec263810100fe314c60089770c4208d4621497b98ba139c622497982023e1a4bacb9b040630a247ac12328424b3c06c47ff840208145e5458185fa1454080858116491e9e3d38b0f04062d7a3d3c201040a2f4a19cc33916f9153e3d08bc48a2b4d2404a4501980204060fe810103c607ec4bc851516b6153c17d87a70a0215140bac72501aa44640ba875c8a0307f44bc85010a29153e0fe89790a2a0bf464180bb04f20b246ad450185fa02ec2804515820223c40f187a712f207f42fc81fb05fa25fc17d898107a6145413c87710a9e22a43fd896312a61ffc4bd8d448a2b25e4080897f130225d417d8615106223c40f187a703fa1c2403f88a90f7e14540098d4318f61b746a3407fa276024c47a83f30806163c0da86c71f0605bc03f45158e120f4c2fc88a90f7e1fec009896312a61ffc4bd8d4f0a2a352a4c0c1fd1ac525fe0fe8d0e92fb101c86a802e92f705f406d4979892a04024bbc8fb11fa257c4a9897721ca305c61e8b7d188d25de60e8c6316fa31424bad25f25110bee1b582fa92e74d246154971993e15dc64e496fa5d224ec352847e8adf4ba42b7893a92d70bbc86b885d11cd02ee30a80bb16dd21760e6885c8af715ec2bb8d7092d317445e7456f8d5e15ba4b3c4070981253e224921a92930f6c6e8426784ce4a8232cc07b127517962f789090cb10c06180856a897f179424380f101d6101c25f802e926f316c4118c2a920b04d40998085080d23d60498165227602cc05e8403031602140db481d811623d23d7c65d037d1dc61e880950a0207f462745019a9a0f4628081fd0a020f443b881f7179e1ebc04986152512125489d85af07ce100c392843720751ebe3d781190f8b07ec3c947af83f618623b8c5010bf21ebc13c809503ee07ec5e7854f876605940ec87711a72153c5ad8c8307e615d42c7881c8ee312545ae8bd505863212280c50104f202541018b9d076605940ec87710a9f030c2a74771858a30022f6c5ed0ee203143e247af8f5e02540fb81fd0f4e2f3a437cc2b1042317a3d7c0951856390c3d3c7a7098e05ca1e8c09507a21ebc62d81fd1ab51ebe30a87ed10461eba1e8c09507a224140fe8c4f120a24dc0fe82030c2a20dc4378b9c926f241410181fd092a2e72482cd4d0f5e185441b8ee310df0ecc478863d012644ec1f980bd0806163c20b80851f061b1c03fc43700fd1ebe24a8ee28edf03ac26b4501812a30aa248c60922c50f460b0854f03c10bee17783b302ca44ec1ba892684f3025460481fd198102562808095198109a63b782fa812b02542808cf2831b05fc472883c812b06341ef885f04d214045ad8095268509a60c6850104f208c430a854b179e184c1ef8495076636ec13442798f5e0632118c20116b506362808279031a358a0c7cd4d0af634ba0c6c18f01ea217ca0a8697070a0dec3df88a91172061c0c691290cc20f4430f82311a210f460bc88a90f7e0f442fb86150ff625944248d4d10b235140b6849110de20c40d6924d0c36496a13cc50116b608045e7809504f10456092811520564e4c85547ff8ffe3422208c411128120d63d08b4a8a0320d42808203178215fe07a861110be1a5c1bd8187031a100c0a181950afd1fd640d8d068f1b031c37e8fdf0fe90ed61da878c8a0324dc41a890504062ee2208c721090e140429c84a308224d620c7c3d705de0dac0c749479036080c5fa4937926e04b441a4937906a241410182c5175d04bea0a80f50c221a5c0c3818d025d2416944913b017a02cc076412fa6f2101c9f3812f278120d649b820516811e363c6890526ce20d249ec8211a0924de49b8205168d24e6021936c926f2d3c10280950cdd09a60cd8837274609a2429c82117e5036e3d08b7d16ce2162056c0c70dfa02b43fa409d83921f341ef80db10a6453c04e93b8922b031409944a9811606bc25443d9901e0f6475487ec8617376c3bc81510615193600291270c990ea60c493d684ab0ea43bc85d504aa13f42bc90dc920342b448042558ef239a2123c2471f8245b412a912086bf1e2c48a426180ee13620d0c37d06bd048e00c80150341027604e8122848f091c12482611fa5091e8ce8247203d24ce499893704be09148cd4937a2d2094c88f4933a39a44bc124917e8f1724cc3c588b69267114422e845f1fd124c68038b9508963fd248ad42b200914ee0348354859f245465e82cf1aa50aee07b853b05751d6604282518b1e0942379cd550de61d642cfc12d18ad0c660df8319037103b629485ad0b5607b40f5838501da039c2cf8148925f062c97f4869818e21a2493d397036d084639482109243508406c816b1df103a6074936e8def0df437b415b85ea) (ReplayFast.packedGroup 6 0x2f40c581b90d161d64219841d0d7a11fa03bc07712dd05be1858c48820331844448c4e80ff05bc03f8c82817735141fe8d2e80ff05bc03f80bb01f7343c615407f82de040407d80bb00fe18541d087d3081a1b841f98251011e163c1da870d0cb6102c30d83bf2486492c3ab87d7026d102e1da865b0e1a163c047840b24a64964253875702ae2c1409b847f00f2100a128cf8304a2104ca144251a1ca2564462895b118e1b8412884e1096212b42fc80a3259a308a1f9c40d074205bc07d80bb00fe12bc25f8a9907e512fe04784c687e701fc05d80fb02de0e843e387d30b9e1034872895112ae234c1f984af0962023c6158d4d038a12fc263c1671162165448881b906ea0db225fc65b1a8a13f434744af87e63e0c0c78e5c894f163c04781c10372065c1b6441382ce22c405e861688171c2441b83d124ae1624205440d82de040469c43a182de0e846b080fb24524a8c043868a88171c3432d926a874302ec7c1816f020234e46b0816f01f60c1c91492a30296028c1d08d4487e717d42fc8c2487a31b8443d43cf861220c20b7c1fd05ae05ba1dac1670da20ed4458840d0166062a1e6c25b04b2401a1dfc709106e49aa1dac1670b1213fc0ee88b1037606e41be80b3010a12a2128c4e10b9a0ff42ce85a5094d04f691492a30d160214183813d04a10e862e684e107fa15f41da88fd0c4216942d183a0876b230446885a687571de46cc43a7858a30221d2d2a324521a2c042847b00f22c1219fc60b067e1f340e385891d4a1b4496f841326d2122c497433f87760292080c33f074a343c08083a5817603f419fc2bf01f50cde3bc8ddb2636148a15fc63d06fe14dc0ab8d93018a2db48568901011217b214fc3d3079e33120edc0eb01e212fc0b5840b0b2a140c9614175a46e479c252905e82b706240ad416f81763002080c0bb185503ee05d8efc819f033c60681f71775036e0bb81cb1155033e0fe8203172102ee08083df0c261f3405d81c900fe033c158877b01b6076c2f48dbb229e4514966853524ea38a407d804f26d615042de863f0b0a50f2067c0cf26920782080c0bb0202033c0b0858909fe06440ef807f264603ec0b5819d06da06ea08ac4ff0b120a7c3fb410182ea04040b780db01764b3418385450c2a20c499987bf057e08144548114857f15143df861510620814454924c82eb04040b780db019e02ec0ee837b060e1844999851503da05d40bc8b4b03af0bb41b18336833707b417683630e3905d65a8886122662d22080c101040a358a080c0cf16722d7c162810082df001c06dc0db0402033c7e64101a6922d0a06dc0d5019f502c06780db281a344206dc0cf040602ec2cd940d1789033e05d94150b36036c06782031a99033e0678bcc81b7036c08087c9079a2df44b1816f03864d2404a82ed074e0de4660826b190505be06d80bb0b362f3a080cd6301b7036c3d08b7d12ca226c9a480950e2223e206dc2030176166c5fa40cf84062f9a05dc0bb019e195c2a5800702de036c0b085f5269236946c4817512b6231ca118101033618842748b2f058a2d4a0cdc971058e0cfa0bad0e5193905be05d80cf000e4ee40bc8e8507be152c32b807f2692025406d81610aee17d42e5861503361e6c42c88db11c221244a9889d11fe376c310816f16ba13a42d4416f840a23e45a640cf81b6033c5bc816f058e32720b7c0cf2692036c080cb79040a32e2067c0db017601fc080816f269205d40eb8161032206742aa8163019e010c1b681b684f300640b184af019d075e04a933303ae09e42748d991bb625444af8b7d1a3d09e62bb85f70b96188437788fb12be2df469341d796962df44b189531bb62e2a0bac0bb01b605bc331932325460eec2f78c19013648a40ab937d0f96072403f86150c22150c48485e503ae22cc6e787530481040606d810102ea3b245af8c87058e33120bac16f01b605842fa8577269202540ba8b8d1b8614f437741758176036c0b7810102c215dc914937d0cc6055c2a18b5f034e068c593410181b64d24102810082df001c05d410196720b145a140db8afe02ee05d810102ea036a080c1010a9602ec9a480db0402080c5bf8577012a054427e823916522d7459d82b116b1040605d810102de05d6100820316a5040605d810101b6080c100807f0f4e2ca45a28b510f9218449a48dbb16762d242dd83aa81b7035405dd40b01b605d410180bb282a34fa05dc1750406036c6a481c300fe33b49a4940d1972342c05d8f8082eb036c5e58ba726920b145d940db82022a840ba820300fe036c13c87c9057e4d2442f9415281a0efc69a8c7d19760eac68642bf812a3b24677427981b650546a840db838617d42bb84fd1ac61f2428a8151281a1a5c0bc80db1a1231d45bb887510f221dc47788d311fa0afc31042358a9e2fd20bad40d269205d4a0a8bcd17520b145da41758d2e05e45fa80db17422ec41628bc2820304bc08082011f9905be3ff8b08820304bc06acb0d040a2f3a05dcc7b074a342a03fc07f0b920bf494480bb01aa02540b940d580fe1724944943f017701fc2e492890b9a17445ef82fd0176025406a807f0b924a244b440d580fe17249448e90817701fc9a488250b924a242e585d10b9e185405d81fd0e320ed439c40bb973e0ed45cb407f85fa14540808979098e310c0808979092a)))) (q (q (ReplayFast.packedGroup 6 0x32c3ea821d170e0b4c5a040cb8066315c0cf821c80e34b340ee816702b6032c0c981b900e2068210eccc1059a2d6a102c5d50ef2126424d852106e1080e36e86db18f108062f183b724e6052c93c8d390db609540fec5711a5d07ee06a803327e907a60fc8c5e80ff01fc0f48c0903f22d020fbc03319b507a6165807e83c7315c0cfc1f901a905f60198da081ab00cc5c2407f80fe49e406a80510232321466182c716b90466415866680ff00cc17e811902fa355c5ae85e3187600cc6ab8d3b1a8e15c4698835309ca01fa0bed0df00a104665ad8d5b05aa330206ad27903c102560198db680ff196c38683f480a33554019c095006612b410180d500fe014204ac119039e025208cc119179e07ec03f8c2a828703dc304840d090e2464099400184da0f5425b929f046e00042788296823300cc2568b5a81fb067c2b640fb87620dac42e84a705de143c86b82228023144c008873103ed01fe01980c900fd02560198bcf095a08c2028c05101fa03ea028c4ad006704640288033126e216c04a41198232078c24a817c823304640a1417d823205f20f1c765023304640f18051185505f601987f519e501460fd805102fa07a20fbc3510581014602887c482fb12540fb817c83d300cc0288b4683c700cc4078ecd012900ce30a803303c6104a0ecc09b12110656352835a819307640ab84eb032a007c06441d9869e14d41c283b703b20fbc93941958c22058c0ab84eb0a2206520f1c1e3038e00cc17e8051101e185430c83e7040a07ec2f78dcf21ce18dc18392a30cf61e5c04d87670c2230aa0f1c0330287014430c82010285063e9a48c6082fb01445864173a64615540c8827882872f3c40d8bf4827b08d45f340e3906a2e32019c033101e18543f680e302861b3c100813c828700cc49b81fb01c504f65f68823179d038e02887868067203c3d480e300660bf4028880f0c1e44640b98dcf06220c1c9ad4119901e1ea402880fc81c70144407879303f607a2067c3fd097d02763e487c71b85021e9ad938c80a3027440d808700a236bc10181fd17ea0874630409d810e185420983e700a2353404e85eb0f961b4c243840d123902760288d4d013a5054771409d8c3e1874028808707f2353430a83e7101e373c8738307027a4a8c91487730dae351405d80a302960c72043c087019e208c30a809d0fda080c92a8bec810f033c411809d101e18543f6808700a236ac2a581e2819f033c04e86150fda49540288d4d0a963b8a067c09d00a235342a586150fda203c0438ee2813b0274028880f019e080c0fe8479189e1b3c5f340cf813a20840288dad0a96063a052c18b22ce00ba04ec051101e027405282af0ed604641a580ce814b203c1588d4d0ed6102a04ec80f02860abc04e8033014a1c9c37c837b0d4e038a04ec2fd101e050c0568277077a124404e817c84ef0bf44078143015a320c157860b0c3e031431e837b06fe4ffc40484890e3e1eb419f84a30572196c3269243050a418a0a1c2fd0c3e1874407940b0e4a3aa41bd82af04ee4b6c437880503ee12440ee81430cb61c346a2829d07b2105c1fa42af80a2353214ec58f2465078e0fe8974821b0df46164051821a01440f188231036080c0fe897528162fc20f1c0511d6e043449b810d0c2a502c209410d83c601444a3810d05fa01445e784b1012a0f6c42f410d83c601444a3810c844f10cc6b1410d83c6203c1a0810d0bce18e430f8cf310e6203c10f8005044e449c321864505390436028810d179e04bc258410d821a023c0288bcf286612c2086c05103c62f3c6a284fd0a8a2a641fc8719068218542cc8d2f055e21cc0868cf2855f351469783fd09c2203c15791e4874b14a40f540cf812a033a086c15107fa04345bb43418c2a078c1f341118e52084407b8110856324f467941e98f5221ba0f1c1e303fa078c0fb8051179d078e0f1805105623e1a0f1c05109224d8c0bec1f710dd0146028880f02fa4954043ce9711b9014625581e303d205f440790e70bde18e46e7867b07760e940e385450c2a0c1c24a92a3245201443cb935b01321a2c10b808507c20dd404385990d8a06fc1a0857b0ac512ae0f484ab103615fc63044ab8afe30aa18ec31d095507a60f4817d8f0a18540be83e6897f1de4432417d857e05f21eccd2f104235fa0bec17d0afe063e0fe886e82fb20142e6880f0c2a063c25f83d90afe183c39291191a2221bc3cd8d61038a05f42fa87c71a8a13f442c88db11c2210444184830796037426d44bf91e212fa0c7c8050a8a203c30a818f07b23aa488c8e2906f607742cc84151a5e02ec32043a5901e4afc1d285450e5a11ae10880f70e521364582894a874b15143be880f042203dc39484d90ebe252c2358467074913a60dd81bf010a05aa273c0a3026d131e400856c896307dca0e44af84de244a256c4ad121601fa256cefd025a01fa19bc5d5066d0ce63d08338894f0dac4b5430f871a0c3a248c853179d10ce2a288a886a351b41a844138efa4c5214fc3c5053d0bee5ea82fa881b03c4248440b85fa1dc2134c14704d109be05a826e86a30e341a842178f9e085a1f9cfbb00090efe2ba878a806b00d461c432f865e0a0c81e432f865e457a1d0c7af03810c2e0478b05026e025c06c804b009e06e4788812282df213c0b74251811e163c5828137012e) (ReplayFast.packedGroup 6 0xff428d88cf12be0404610801b1811085e62d81f517d9080601981fd0de6085c100422380661e94379421796e632ac1698c6c840330040fa8bae83fb00cc86f86f283f72004116865283d300040b0929b033701c402882e300660b5c599417186be0efc0b888b708aa47ca0b8c46122b90466019870d08da475207cc0330fd5033e0198d7a819724b413092c88193182c26340b98eae1cda038c0710153178c0008c6f02c101c601980c90195001e40a8b7c8003001c9a48033000249a403880a903f23552054c03303f6309a038c00124d200cc0fd8b568003001c0008cf3168e4d24111402d89fa175406740018002203c892823480230044016881f102a36fa016cd5b1022358a008cdbd1b8620646b04001846a001c0088783000200b403880a901724d242a2810112c6254c16e8ddb180205c462440b996962e3408c8b2481531e0c05480b901f2317c69381198c0e0f6c0cd40f9867a40c40f440b997160cf459240a99b860cf46304071800e1e0c100402d800208d400880070f06358c6888b7d12c6254c5ad82270a8a1efc2f1802d1ac2376c61d8d44805b178c1dd9031245204644158e3104610006003823500221e0c61783d5005a02a407c80b918c22c942fd80011bb631240b880711802439462140018f0631841e3895112be1ff4387800103d30b7460040b983f208d42f18c3b133a001c11a83d5005a03e40f483c50bfa07143c1809d16f218ec27e87790baa25444ab895f11de234c3fe90d30d9a1e743cf81fd01722dc20fec5e30ae24bf45b48575192d07a63c1827681f330bc07c40718b26059c2f180708153001c11a801107aa00b42f18b5b187630bc61581c50f06358c1e985fb013a2a046b0865b1a8a13f42ea8ddb12a2255c4ac895f11de234c46287fd0ff61c3c366879d0f3e000464180a91a7202e639a82a10ae24d4c38a83150aea24a428c83ff07d902a637080a91dce07f2000c1c7076e3a6c05c800080e342e403885b516f500b62f181c707760c1c8188119105609cc10b8dcf122e439a008c007002200b40f4934904a907a601681e90fa620bc00882351ab634446b18b7d12c6254c9ed94491a7107a60168011046a07a41348b8b05d236f2134c007067a095615c820183f22d2c4878b8c83d300b40088235000e35846888d63067a0bb4615836527e500b611a85e3248a481c01640f983d22e2a016c2350c0a491400885e3000e00b4100825501f24d2415840f9964a03e413c4255852e17f40e287c70f9a071c27e85d51bb6254447784830b8e09a445781f904f1080611a8011248a00b43e386050bc6001c0e38d4509fa17546ed895112e621fc68881c50bfa0f2c47780dd0906137a016c0071ac22e2c0fc934918bd004611a8c2f00220ae417282ae802308d40088255005a1f4c386882f0cb6356c6a2820119061b7493594490e1109562f18254805b00b411a8c2f053a0ae659282b185d2316a14ec02d053a0abe0fc8b86853b0b94016429783f22de213bc1f9171900b600882350bc600b412ac3070b2620bc42a402d8022001c11a8d611ab62d6c6b187cb077648a40a58157053a30bc6158d4509fa17f40e283d50bc615140e3826d24f212dc69c850b0ba600b44678571017618ac697402d8f9223bc2418212802308d4016801104ee08d4617825503f2316a12ac23504ee0a5c00892450e1a095461782af03f231243bc8c2f0dba001c232870909ea310a157c1f91801004611a8d5b04ee001c008829d85c2320a14bc277046a491461781e9046a49146b0427784ee2d6c13ccb3705be2e1a016c593005909de11a8255800e00462a281c7076e0d641a786c10042004211bc0331a4508d60198051000e03540fc8db283c700cc652419f8066315a003c007033e49a40f18cb0846318bc0d8865083c7067c00381e305a249a45a3422383f230420f1c19f000e49a4679419f8066336c019818701aa03249b841878066032e0f1805080ff00cc6804007800e088c0cf807f24ee164c6694007833e0c3403f819f0a1a032c3bc823105fa1f4c3868007044630bc11a4007985e4ee48a78f4b030e001c2888163264e4e4c02684fa846b376c4a88ce121d232d2111c22304620b44337422380fe067c11185e30d323512111c07f033e30bc2a280cb0446089c3df82fd0fa614343868779249204a45ad4223985e0bf48a783df1e960324003853502c64c9c9c9804d044608d46a282c5193908d62c9836d0381088e3e982fd0a1a1de438684fa833f00cc66d805105a20352065c0cb19be01fc11180cb033e08d43428cc0844700cc66d80cb833e0b44111807f0196358411ac82b0fe1032e06582228463032403f4223833e0b44028421d80660b9a0cfc07f01aa181c2f1819f17160eec91481192062141c71883e2833f0354065c07f0a92078203fc231046a302403f8c4902e2088a03fc231033e31842fd807f043a205406585e3078613f43bc85d51bb625444ab895f11a61ff438785710c064bf461c85750a3214741fe814b1886395c9934235964a08c610e81f9043a2d0411881710cdd08c603f821d033e2e3440a85fd038a032c3e382fd0c762de44a8895709fa1de42ea895f11a623bc2b886032282120c5b4870f0af2160c902851c833f032c3ea819e84470b1c600419f8446067c349821c8447067c0fc821c833f)) (q (ReplayFast.packedGroup 6 0x152c0c8883f081e1e020b9c479091205cc991854b185e50540c8860d25fa0f0411c826b0bc21b2495984910ace0db413b4491a6420dec1c28c2f032206e43768b01064e0db2244c60d0f6911e6a0a839e82330f9c4188118837b42dc20b804903790b2624482c908f112261af81e288f34d240fb447580a240945e7446d88ca111c8094465882610cc22e84451ff110ce230845f129d00463e68011007d104e4988b9508c61134907406f8b5a01ba14fd1590f825012124d0bd03a24112107d181049209a2048c29f0bfe083c048440b9f3a3e842298fa287ff128424e9043206e091482343f9a356470c24f904a84c3098447543f58ab61b9a1f7cd831a3a1e846c643ed8d8e05c21f1c11b251611fa1efc6810d850f665f38d4d03ea313a1e4c3c91a71085e10b8d5a853f17fc14f8455087a3fe214fcfe90892476a073c0e72859079e14f81e687a741fc20b89070e350f2662181f517bd05ee2d7817a878f006c32d43c58bbe18cc76085b721010f0e2d78d74878300ec63743bf8b264d321c5c5e10cc90b8617282db85b60aba0ecc73503b20b8219ac04f05550b86174940b06be04bc34d883305c21c24001851e83b3505434b81d9035650ca113c8a9044e3542169c0cf1a5e0b4c09842398c5e20e431441d9866a4bf20d3c3fd047104c65b9860703921cd4a0583c10a1a217c34b812f282a04b445c857f070a0dec1c583bf066a4bf40d381ad026200b466041318262076419143c196e61cac66943bf8f86165c41d43a182560e8210fc1e3043e01fa1dec64326050eee2ef837687672e9436e8be0875b1f845fd86dd18890e4e4358c4087032eb440b8bdc8207040c041c03101060e4c1c080590dae2c2a08fcf91023e40221d3c00102c10e7e02880d5033607fc102416585de00040b283b311e212540b0850f2836065c4ff835b036e163c49a439d85d220da1ccc4a312cd0de633b867d0ec10dc602882cb03ed0cfe1d883990b721c4c05f833e86d3086406a4365a6e64f041204363a352092c8c4435f921604b418e435982ba4e321a8c73b0e7e1d043a6925c869f229c3ad434b8b1213a21a0c93b02fd0cfe1be9032867b06a425442d19e0a3a32147c2b9051e07d4168431d80a20c56102831183ea067a186c08f010a207404993c0847b021411e4301818e1bf426042fd88ea0124a0242cfa82a006a019c033059d0ba601986f285cf00cc23640038066000a170c03312050b7e0198ce485bb00cc1e042d5806631a2168c03317d50b1e01984f8858300cc6a042098066082215cc0331aad0ad60198d36856300cc67842af806631fa151c03309ed0a760198cbc852f00cc6d8428f8066316213cc033195109dea0981be84e7422c0f290f884d70c043908e4c84bf097c129912084d346748b68245239d09862c8815484ab025c09593d881fb1edc07e42398e6a138c36f870923d108d63e787d1051d054e1bd8152845b01cc21c421980664fe2102c03317d108063998281050640d20b7c94b015b132c2ad409da5fa03dc8ab92bd160a04d404293c0803700cc00d802d17d236a447980331b721bcc1f381f518ae02740978d90813b00cc3798db7119a0b141d68d22805b015492280550036502c116827b281618141cf802d046a02740fa8c5f18b6207c3da816e813b181488b87b503ea317c621887d189100b65e08bf3015a18144149077222e1ed43a1857517be2f940168bd680ab006c02a8be703ea313c5b982c519ad015600d8055013a1c2c5b982c505be33720ebc2c51961027602a8b73185e006c1cf809d0e5608040e181d71a0e370c6708d291b4e09ac1b182ed079208620ebc01b00aa2dcc100872b040a181c0eb880f0e860cd431641d796e6181c61781d7217215d411c82c504d2337a11ccd27056a34820ebcc2f0d2e05e40eb8d1f1a4e21f46904205985e223c6828ce7119a04bc67d4201858a2ee2056c2df17d9015600d8055015a11ac0fa82df18b505be1b4816e815b07d41d34055803601541728bec80ab0b142358bb88037080401980ad00362fa44798db8803702b4130801b16e6502c1698ce08037006c056826104ee09cc056820504c209dc12a8605103e1ed40fa8c4902a213f46ed823912b601544258f8316ea023c2734277975e2fd416990b517710986056826104ee502c0968cae8433225410c427784aa07d446a8c5a84c32fb446a8bf4840b02b45e08d0703ea502c6084201993e2f9c0fa812d189d02b61728033015a2fa465281f50b3d02b60568bc104c231ca056c01b015a327c5d78cad040207d46004201902a30bc3038b7318ee1ed413440ad840204b41168c55015a04b4102881518be07d45f9420588d608141658bb8840b17ec3e4827303ea176c0e18c491886054427e8ddb12a2256c477884b040a2dd2139c1f518bd09a60e1839d078e1f241b182ed0f422df4607896312ca334c1bc889b054508065f6812d03fb07d462d401b83fa080400d8bc104c304b411ac1f51821006e00d823517ea04b412ac1f518c108d601992450de5006e01986f30bc204b461d801a84630e4409b401b803608b662781f517cd006e01986f30bc2085c40c87b325fa15d4116823104da03dc00d92b7026a451c04281b103563dbc9e08391070a4dcc0a4423183ea0b4c5dc422d90d21fcc6248b9d188630e40a884fd0bae) (q (ReplayFast.packedGroup 6 0xc23883cf00060ba43c483e7033a06bc0cc808506d601440cf81f5040a11dc23f88e5043e1c34173917488ff100c458447180060dac028801b08ee0a1e16b81e2843b0a1c3fc842b07be4624121913c8007086406a835f0432035422c80f703524d24174808f033e2134001821d0d8e20dc85381e5221d116616a8050887743c4877842b088a0f7c87990ed27ba43aa163c43b058d033e22c80ce88c71adc067445b88b6033a22bc457019d118627280ce88bf13bc067445588aa033a229c453019d117622f80ce889f113c067444d889a033a225c44b019d112622480ce888f111c0674445888a033a221c443019d110622080ce887f10fc067443d887a033a210c421019d114623180ce885f1184067442b88ba033a07ec60b01f901ae34e806a875b11c41d6416585f60592200c12b12710be617c912c839f1f2c0e743b5821202a21c5d02d05d10bf633b82fc868b0e2c1a2413182620b2211ac05308325014295888b007e14bc4078d2d043a08d439089410c961d7a128c3b504a102be0d580ae87fb08d431f406b80d610ac119430390520c0a1f6cd9b102a36621efc451019d0b5616b82cb05a9049609290a1021e401a092c1251f2d0eb62c98fb887270eb41c9429f8c620a7a1e4d35301a90f1604884d30ebd0f0635183b9815a10e21aac3c1019d05c60b88481019d05060a080bf21a90c3e1f680ce82eb138c0674141828205d4099428b803a07bc35d417585d235bc0ba87e3028204dc21892fd095e50ec81883b90f960c3c3d981b50d8e0a2c268816f028e0c8c9e7817e85170ba46b7903108621ecc0a081370d8e033c97e81b5035631bc18781750fc6491425780f701e222e4a1d83df04de40941dc87cb05160f843df8489044e006c19cc8ad0b710a2e174860320620ee437182f5096a4f3c89685bd052a0a2c26a83870d564342187c2e9028204dc21881b125f905d61748141026e491421892fd07be21a481883b90f961b0c14d838d0362409445c83c9026e0a6481288b925fa4bdc09086c7019e054c25780f701e250ec0ba83f903564594034835506ce1efc009822703ea04f20bad2fd061e05d41e2833903a21d145f643c5878a414482484d107fa1d141f285271a850c3e250849d20aa0994823415189423b120a0c2e908621ecc0a0812b02a20f7c17480f5204a40c4363809109a60d4410b414182820ba41dc81510d8609bc21892fd026a1ecc63788df103a06ac187836586ca05220a0c2e9086210bc17484310772054436183df04de40c43e580f1095e04ac200814125fa134429880910f66239c382442fa5fa06c409a415185220544217441d8a2e2efa0a8c6d700b20f7c174860304de21a4812903108620ee43e587b318de1ed420e8d6f11be1f8c0178bf7003633cc23a80cf1a8a34e405d815109c6430a217c29105d209bc812903108620ee42178c6f1ade1f8c46f802f17ee11f600d8d5a8687033c1a189450e2d10ce6b782e8885f1b5c02c83df05d240c421887cb083b4bf43d981b1026a1b1c2578e2501210f7e174860310d20ee41ef842f0dfe1e5420e442f87720ba443483df0c061b0c3ca93e887bf4e0c1ef8418868b0ba41a24427886217841a2421d843a10cc06a441385fa12f420e440f81c62dfa141c28320720a0482d428384fe0a0c8a4440b97162e3440a8b5a87830f0496e8fd70892468a1e2d05720be1104828438388fe104c067436986f250121b0c3f9208e1274824409188fa02440674345892a0da207fc3fd019d03ee07f80fa825b14943b440cd890e1f2c29987010772454c1bb80cd25d60f4a067cd2f019e0d147c18b73199604b41628c90868b033c5b481ff01522f5a1a1c40b0686430c23090c48687116c22a90ca8673129425090c283af0c944aa418383ae0d1403d939518e2060c79a42d38e9a4982167c419084e105a13bd45d1649075e0c181d7130606a423f8277019e3e0c1699277081d08be36b8bee83af0d144c181a908fe09dc1178179019e18bc1b081d684ef260c0d4841283af203c6be80cf1aee346c41483391b01073e3e68276838b20ac1a141a7839e196c2d084ab17820714173902518e6075c17381a70bc631bc23541c58b4212ac0f48bc0834f0b9c32d81cf0b420b3c31381c5034e07d45e041a78bc62d8463985e319f6340c67e90850b2e33dc1a981a6838b0b9c32d81cf0b420b3c31381c51a06341467e85d50bbe31bc00d80c50c7a14dc5b0908507d6071c6c9838318e6165c27e85fd078a1b744508623090610ba167c10903d207fc5e041cf839e2f042bf81e8839f073c32d81ff059e189a255c1f50cb511b66818dbd0ef2368a232c07911ce2fba19fc401067d025610c809484db09b474e8948812b09ac04a443385d21fb20b2c36b02c90cf6042833c8827104c232843308da3fda254cdbf182a3492253c79917e5125e32384968937165c090808f074204d2218c5e105d1099e1338b2b0862090c36a4225844a4dec023813684b7095c12d91a88427177c2438212890b1d4c38443dd890a0f7210cc10903d2086224cc6a325b100463e580108923177447644898912124491e843d24011246223844123dd122690b91e108a6489223cd34f26fd103e5b48bd703fe34ba1e0d1a52366110c7ed427787ce00fa135c2e901a905cea0a81730b1a0e7a0b9c17308f2) (ReplayFast.packedGroup 6 0x44c20b1c11b0dd105460b18214810304ac26984c10eb60d446ca8081000609940a84081a3f6020491b429785c20a5a252c4a50a02488421e92368a03114c2209210894b47ec8ee844723d1117e22f84611b2902a6054849982e606a2142d1ed20c612941428c9a892b46948df80cf1fb50d961b291ec877f0efc80543eb87d63f2a21dc50123e110de814920b088648b21fcc3f923ca3f9422691d687f30fe4067844324190fe67fa843f2009085610a91e887d7461c221918c877f0fe48f54365a01a033c9194215a422110c804416382c610f42248fea82c7477422a8ffa816702cc39a8437224a238c41740b39b5649a40b183bf06ca178c1f580b30f6636b441580871b9d02ce2b880c5016608542f18b61026a02441e2807909a610e44158498842b178c5b0881d02ae48a410a43eb8bc60d9406287b301f50d962f18b61254608566b082d71941058e93485e316c21f4c1b2815702c6059c1f5870d042a0314059868b103a04d421d80790b2e104e23d83830cee104a1b2c3bf0bc649cc1be932701661f4c93483eb0e1a1254095881d011e02149a681ab06c90af61bf837b1ede0af443383a8892b14dc2f18b610f6610ee09a80fb058601e42698499087108560b38157026e0484099806d103a06c4167821501f6125221bc43705ca353221bc7d51b55109e21782db1f72493a1dacf43085e3d7a114cd450e6a3bac69c83b502ea03fc11443f98886115490943eda02a112490e43d188864412123c65b0e1a091a1dacd5b19061b7c69c4209878e091a006c1e5001a221410443b3876610f42248ff28767400c22a91e285870b0c90a900d088647b2154c95b10960aa45e741bda14607940de4399a46e115480d439388a6116c804438188aa48f21bccd6119061b8469c43618fc62d5218ac0ff18850b6e22a845d23e90b269d4832902ba1b1206dc07901d6132c473802f02ae036a161c2c323be11247f742c388aa0ed2101c203072509ce60081f51905080e0fa820282a30fe40a8836084070e045d786df076507ce6b0820319021b741e88d94837b48c4908942f221906760ce91f9246a115480c419d833a47c422e8ff2833b0f7c067901082db0fb469c40fb847e041409b4033806617742ef84270b5616b42c68c2f06d6024c0cb880b0ad606f407d81bf103a18bc13780eb105e4af497a85af0b56438c08d8b0302da0674139908908ae42320cec24b04ca421a0b6c1e50876093c12590fa81f700cc6178165035100ce0b28205006603540f9819c80670b0c213880b106200cc21a80fb0ebe1d7433986c481f70b0c0198427101620c407d819706d605940b6811b06b505b621b84350126109c3d8855d0a720de41cc85f102da14fa161c427101620c40cb8093006605942d585ad0ae615ac3dc87b10b1217c4251878f081a0de41cc40fba4be00ce0b28297059216c414b803301f60c5416d42b588863f820cec19d033d0abe16080ff05690a7614e82c3055d143e0288e850629143646f850d004e03ac482450d91ce14340c485c3103a04da286c36b05de249c1bd853a8a0747048d2844123651406808844324310f0603c83c085a71d1c16944f9a5a22cd498b813689ef00fc37844f585fe4332277cbcb01fe2f22275c6c90d8913a69c08ce889cf099485044e580863aea271cff1087a4002270d1ef242e110c80743b59ffe10f4806433d84320ed427082cd076a0cf2270c10928b9137e07f91ee817702ec69c44dd8c060edc9e08b64876f180c9bc8b1926510b8e94683b6859b0b8c9a482cd1981131e11381ff027912fe6f183271a5912f630092de876f252c1ad4233911a08ca168c1b503560b42061c3b700e22d8406185c911ed12de26e937e896323a44f882b3254d00062f18001191e0582256cb71166e1b845c544ab964a1184621447187be3f7207dc3d501f50c9e33b88628453479c77791e8805b163401641f9870e4f440a941f18ce24bf20d7c8290e85023686281d120a9000e001808d064e06a6a2e833d04ed034e0f880ff163900f632d85a103f2189a001c471064e000c0d481b5035e023c04580850452034c3d2806f079e2074167803d078e04143868495892a12ac8f6843f246512ae222843d23ed125690f91df07be485201ec5dd00791206223844123d911de301876e859f4f0423b4211a3fe0f7c92840d38452000c0d480d306da1edc8ad40d388e2023c00181af01160b3c11481a9036a31bc317806f22b645642f083cf11221c341b6882f103a034c10880eb04de1374472877f0a7212143434229800606a40da82290902024c40e862f22b6200423bc0eb257907f62318bed03fa1222114c003035206d4114847685070fcc1978445050512262318d5a85370ec414d4477810a023c23b422986d60214045808f08e2000c0d481b5035e0b3c2b78093103a4bf431780eb04de456c26e86c925ea08a410e4481810a023c00181a9036a11de97e806f1d1a207407588d888e3000c0da9352879f3a3425a836c867b2e740ff8c2a864f000c05481af0bc649cc1be9327036a02cc037833c811b06bc0da81a900060f3c0d781b50352000c30381ed07b6011c0468049185e38741bd838508e20c9c23b84270c5111de97e85dd06b20872238c003185e0db21e7c60703da0e1497e941f0a85000e001839e8333125c070400385d2))))) (q (q (q (ReplayFast.packedGroup 6 0x142014c02900a1039e0738050853f0a7c028417b82f60142037c06f00a10f0e1e18050847308e402844138f6a014202ac05500a1027604e805086a70d4c028440d8f660142202c55100a10dbe1b78050872b0e5402843f78faa014215bc2b700a10f9e938805087a717cc02843b5a17201421cfd28100a102be0578050873b1c8c028439ba1be01421c6c6ed00a10e26a2480508047008c02843879bc601421c0cd2d00a10dfe6e3805086e349a4028436398de01421afd24500a10d5e2028050869b40c4028434ba22e01421a4d07700a10cde8428050863b4af40284315a64e0142184c94300a10bee8ac805085eb1e5402842efa5a60142176d2a700a10bae300805085d3188c02842e78b0e0142170c59300a10b762c6805085ab180c02842d38bba0142160c59700a10ae64158050856320a402842af904e014214bc60700a10a3e3178050850f18b402842798c520142139c62500a109c62f1805084d7178402842698bbe0142133c0512172023c3da826707be115c12f920e84cf03ec8eb842b23b6097e028862f25ea4d420dcc1bb000606e202ec05d0282082a10fc2d30a0a48fa10cc45d249d083e9a98050840b08540398204823301442438119041d085602881cf26a60394969820502564f046f1420f80a245642ef87c1254e130c09d907e840b01442ef92d1025649c2072c0510bbe180c1029271025603941cd84f8840b0144301807308d2133c1cd42018402081480784532041081622d8380840348047f8842f23dd07de223844f201d078e6e187a11a4d077e09d809083bb377c02841d7894e069a0e7c051007e203c17541cda5fa01420b5d06f00a1059e9bf805082cb4404900854d23b5056e87f91050882442a07cd34d00a1035622f80f916e1014610c80d506be014414b407f8416359a028c051043203541af821901aa0dc40b2884d0432035403f850f02b607740b3847f06fe41b20b2c16505ae09e20b2c21904d61fcc41880d502d6067c0b281cf0639067e3b0875f026a04dc26983c5070612ec2ca894c82d71fcc0cf81f5040a086413580d502d60bec41883e7039e0734173890b026e02f4942870d043e45d20e7c21901aa05ac17d826b010a0bb40ad84032599073610c80d5026e04d40ad80f10805067e0b2819e82d7086406a835f02d6086406a884d08b1061e4a28015055505ae10c80d506be0a5a0b2d34906e1050e09d8bd8827f50cc0d58696827701241434131887a3ea208dcea1014104662ef937f101e121c301840d0f8213dc2034107968204c466e40f982ea117c5c340a9841e097c13440a5a47647b422b9232804f029405480a50b1a18240cb87b500de4d4c8ad835701f61edc07c811b004e000c0b88b93017309c400e845d07be3ed41218fc680670b741b240278c1202942c6819718de456c3db80f90f7200cc037835711be00a43da862f02e606fc4ff808b02ee009c09f80b881f30f0c8718238817310c49a980fb005214ec08d837b070e08e407c80d90172041c08ac7a3022a10ac22991a6822b0d8c1ef91ca820f1c341f2824b04ca196c8ce40f986f6046c218935301f604cc0fc84d3044a03e43ab818c81f31c343ad86c5015602b41f9820107ca0f7c32d873d114502b61398bae81570cbc1fb8c9a814b03e4056835f061202944188843052d029605580f9020e000c05680850612065c29d8387022a42b405b80a4822b000c0cb834b103a024c17640a5815603e4056830906be0a5c41881070116021409583492556045404d80a501b104560cb80ab00060d6c07c8107015a021429d8389039e0c2430484d70aca4a3401989ff05da059c0fb4107800602b4042835f0c120e3417782f5103a123c07590ad0806135c14b90e3023607da07cc2e9015b05cc0c340ab82e6061c1af82e9022a0c241f388310b1202ac1b5870d073e0b9c814829704ce09644218b2322e902ae08a830907ce20c40e7858902e6065c0c380ab021a03e41778033116a075c1c48135015a0a9207cc3090b1203e2055c115061220c41f38197036e052c2c485750aba02ac08c821507ca0fec15882c1066e0ae2055c1150aba0c2441883e702e6061c0cb81b7039e16240198165020e0a3c05581430a1902ae102896d02760ecc0f180ab0d1a0f941574115822a0e7c1af8051052e210c16a4115832e0b8427f93bd0a8e077c3dc8831022a06e40e6816a8623118c23642ed800603e607c811885c30e7c174839d00fe20c20cac6c501c2065216fc45d088a0f7c7f142dd88ba0f7c7f742c5858a0b747a384511bcd0b7622e842b1bdd0b161da8dea856b01241e942a5876610ea11bc82b046d0a7606a8c2f16490a1e027813684fb2d4407f8b5284a30a6459b42378bc213120fbc50f01f20f9c41881f7054a423a061c3e50185085638682e7086d078e8de82b52361066e0f28315189105f63ad8d9480ff0d7c03f846b08b1030e1f491bc812b04dc05e813503721a2c03c841280ff025406182050336014403f81f7216a0a1a03fc07f018608145ea82c503c5030e0288215062101fe7ab836d042a0c743e982e705be1c340f4817d0746030c03f417d82fa364c29b891524f2055c077829c82fb094415780fb2359030e16e823702fa0bb43e9870d05ce0fa40618ef50f8e376c4a88957069a225c13e81e2842b502c1cf420f841e) (ReplayFast.packedGroup 6 0x22c04283290ac211bc2788e7d0dc61acc1c2871301d24fda0fcc085022a17149f5890b103a198400d809f04364642073c08b010a06c40da82e10dae016415c82b10cf621149c5870d1cd605743c8828910a20ec4716835b05a2213407383e083d70a540f58453087a488a0f5d1df088e47fa0cdc4472201044e7d58fa708a63eb200fc01f0235003e08d800f003f0b84709400f803e046c1749155001e066c0a087030cfe09bc11c8091022604cc26c93730086024446f81b5036210a40bf4113803e046c1749155001e066c0a087030cfe08e4089419b803e046c007823901220ba48aa87090e0e19fc08984590266123c02188e301b1044e048805d01ee06d411e817e801f007c08d82e922aa03540898eef0e121c1c048867f000a066c33193930362003c937905f04fe2eba0cdc1130e121f9c08d801f05d209cc22c81eb091e097a089c11b003e07e417481eb09b24bd417080d504ea066c84990ff03ca044c592419b888244140cd909884eb442c85091e703ca312407f811316e107e606a801f02360ba4363809100da458437a84e505ba0b841d381b5000a09d419481f9052a0c4417b90cb23ce49bc20e4295a476120490a41f98fce0a540fc81ed25f5003e1678441218e003c82b42cfa0a2003c8614253a42e48f422091ee8493242c9148708803f046c174801f0416017435686b10d4610d41af80d5049207b41eb82e11c2607a4103923d232e080412981b5238d092600f805d02d108ee3a091fc803f046c174823b05ba07a421c801f002a01e4124429f80f20ee211dc11b04e61b5c407803f00b20a7c11d8134853f03c41dc423b805208b208dc11b0d8e046c1678171012604540398439041609ac0e6411b84760b3c3ab82b90ea60a7c049821d00e600a40f484390836057418e80a503520b3431385670006046a11dc03b047208ea167c48d053e384c169833700de0d8214fc7570475097e60c81a8849f07ac0d44249874a06a211dc171043a384a0fcc37b03f108e63ab86c684571d5c1474093812613720fdc3f905be0fe40fd8fe7087a3fda114c91b0df604d210ec2d3039908465ec82fd00a60702103c4c7081d07ee1fc844908aa47620c8c2ff034d062e16e820e82d307a40d4402985ba116c1758029093102e617b84f481570a640554093817210ac04940b9817211141ef91da8173479c21f920e81271374225845723ad0226013842d0111009e04486a30d8a022416e82eb004e000c03993a900524582013c089004e0b7433b92e90cf202e2044c45b05ba0bac037856b03220224101813b0351022617582dd00de15a41478169031602249d486c900060ac423d830e81130bac16e806f0ad20a3c0498115040e0ac40fd86c7011211ea103c2fb05d60b74037856906c609ac34886a102d2062c3de876d0d8a11ec001832906460ec44b0416983160b74175816900de0a3c2b5856903461a84101847b0d8e0ac427542038cee0a7a0c5c2dd032e01bc9ae40a5814a0844215845323ed058e24a816308aa11c20b1cfd708ba469a0acc70d0cb600ce1b28033202e11548fb411585ba0a3c1b1826b04d2062c1b182fb02b204540b982eb05ba058c0b8418b8eae01fa0acc15900060e3416e82eb02c700a422d81a882b30b741b1826905f6056470993e102b20bec1b1867d04d2384c16e828f00de0bac2338757112615a20acc2dd051e0d8c134826b02e21d5c339820b1e221afa08ac05320f103260908097026902d610181f280770b54014c08f04be01bc05a816301920ed420980fb0052000c0458085007610e41678643103a04540ac82288077023c12f806f016a058c064813309a609e42d983b5082603ec014828f0006022c042802702e604540d1821d007615b411c821701d61eb4401835111ce081c11d416392964adc0b14115822a0f94132824b04922f3a01dc0c9011e097c05a8133069209e41da841301f6022c04281b9031600ec4a58439059e190c47382288317023c045808506ba009c2b780eb11ce08aa064c0b5026601bc12f808f0116246c35180eb004e062c363856d069213aa05ac28f011e13a497a808f010a097c27493c1004e0a3c037808b016a062c2b680c9061a4ba41da841301f608ae36482298456087205ac25f011e021427493c1004e4ba400183a1264609e413583b5082603ec014828f016a12141148755049e0de4056c2d7015908a61da84e9016a097c04780852782009c974800307424c8c20980290451093e1728265049e45fa172d24f23f60f7c91b4229851e000c97a818d042e118c172822889d3000c1d0831c84cf13a46a1425f84ce0ed4047841301f6097c26e44e981fe365226ec4dd23ca476422391f289bb13749068441245d137621e84532435099e1da808f04ce1114225843f082603ec12f91e683a3074427740518a0e014211bc23700a10eee1dd8050899f4ac402844c59a2e0142059c0b300a100b601680508003000402841af835e01420f8c1f100a112c62588050897f12fc02844bd983e014225bc4bd00a1126e25b80508923137402843b7876e014223bc47700a111fe2748050859f0b3c02843ad875a014223cc9f100a111b683e805086070c0c028445fa6a2014222dd29b00a107160e2805088b34ca4028443b89220142109c21300a110de24d8050886311e4028426184c2)) (q (ReplayFast.packedGroup 6 0xfc264410b8e6a0b0436341058e9e087a069c00905fa034c10f874f01cb1d2c91b40d385820414407803f002d033e082801782320392004c7470582002438692ed06a21d1400b81b50356076488585a103ca204c0c090a08013050439a82c1036a1b1c47287470011005e3a3923a8017034c067815100163ee45ec804f03b9002e00b800b089211341709230802f002c06980cf02a2029c9088f3908ba0fb429282130759002e06980cf02a2029c7fd8df5201211141f6800b002e0e7c0a1401785d2050c09b813b0a4a12e4155400b819e0544069800b002e409c19382b6802f002c0678ffb201211141f68df501a605440538017101e002c1348ec1050d005e0278bd9025a084a005c0cf02a2034c7fd9009088a0fb443682ab1f72013c7c88015002e3e940af811f0015034e06780d31ff64024223901a81a7034c21784492441034e91b844f2421033e067810b07260e62067c10b07f60eec0c380d305a6033c80483df202a09cc094810b20120f7c80a893f1f5e043c7cc84d30eba1b1a087c0dd03ca4fb462480ff026a2dc2067c10b030e034c13585af05aa033c22a923104e6491c16e86fb0452230c36390a30e4a043c20541879bea11547a640d38216073449f83fb0776029c1e080d320123ebc7cc93ed03ca04d4255416d82da118420540d3814e07341e0810b08aa428c49f857507f60eec16a86a3083e4fb40de810f05ba104c09a83a701a5042e05381d703f2061c085826905aa121c0ee83bb009e07dc1c0820b17b223b497a88c283ef07dc1dd410b83ae042c0c3cf6d1e2e19dc325410b821607e48f482db05ba07e48f481d723f61bec84b8945002a008416d893f2206150c11481e50955042e16a81f903ae029c085818708763ee491b845d03be109a0c3c0a70b16061c16992370b8e1174292924e8217132c0fc81d703be042c105c219246d042e01188eb0556013c14c810b166e0cbc22e83f283f3075c7f5901b0cee07e420a841905a600544a282e7039907e633b8df5014e121c0ee8213009e501429284b70df612fa0ebc1d71fd607e480a842b201107e60ef81f90aae37d4053821283f337d435a80a703f2252c47587aa83af075c2178451246210bc05381df1e9a082c2ab82128417029c0ef8f4d03f307ac292821283ef0b8416e81eb83ba084c02794050c8e190c16c850a83bf0b8416e858a83af10bc8f441c588e604120c6c073042905be22391e082b3432422390ce82af07dc800842f242d046e270811589c6115422491e081ef0c9433c8090804f3fec1408fb680470b540138023076a03ea07ac2431f6d02d632182d5046900ce1698269047d009e01980270d8d02c60589187019e3f2a058c3df08ba3f1a013c027006700ec0b84027871600ec0fd8229043a02c422d802702e600cc0ac85a103ea075a058c1c5043a009c38640af85c204dc09a8097028209ac3e580fb012201e4057922901b2006402682dd12961b9c9d084d0815f01e404b814100961a2c06c40818102136409a807305d2136c099809b008600bc120800f015e036416e81b1035610e40a48e8d0846190c1be80b0815f020426c8135251a06c40ab408185d203ac07b80af022a020426a85bd016a20740da81ab0d8e12d474693f7031902d617080fb03bd020605780f504e6203c01f808109a2071c05a80588103045405780eb01e209cc007880f007e170463383c1053e05bc1a886431b2a046c00c841902ae036409b8081036a25841ff800882af0ba4139882f222649ca08dc273101e00fc2e080f109960b841fa4115815e06c407580f1026e012c017815701b102be07880f5001e03a405782dd05c2105c363890b001e0d440488d951296368c07f81fd1fd209348c440e9921604ac14c82610d8e0d446ca82e103622fb40fe8da301fe0232057c01911ad003e007804501d208e4057938302360174a1781ab012103a60579383008a003c08d81ab01d202bc007811b035601149c181de815f0114007811b05c206ac70980af022a077e3638090822b0b8470981ab01d30b74a17893f1256082c100835f027d02be022800f0236017411c942f03bd01163ab800f0236045417081ab035a384c048801f929620f2007c11b05d2003c3ab82b90ea6007c08a82e1013e02bc0da804501d104fe1d380a9040d0446103920924c6114c92440e9836206d41d382e101d2252c580817e81d307ac12786f5065200f40bf81ed26660f6c9fb40458e1a39ac0ae8045045a5112057c00f0236045404f801f0eae0244057894b036620f2057c1150eae0e9c15881b7015e0dac073c7bf040e0802057c115074e0db4054d3330351027e08d82e1001e045436b805905720ac43ab82e904e6203c01f809f129604fc08888df0872106c0ae86ad121609bc0548137026a08c405f82930522036c5fb82088153242c17081b50362022c1ad83e1015e4f3c1e380a8815f0ec419c409f82360b840078115003e1d4c15c82b10eae203c01f8091036a06c404580e703d6027c32d832908de1b8c19187bf05e603a204fc085036206d408a86d700b20ae415882e904e607e43df849704361eec05786550b8a2074330809f07f9086e20d86af12161bdc371801a83f302140d881b505c204543a982b90eae0ba413981f901d200b49e7890b062a49cc0bf841b0256100c15e823c81d3) (q (ReplayFast.packedGroup 6 0x4dc0e78087012203042e180db036d033e016800d003a0b8416e82c10c8e190c0678137026a067c13982b1092e037c04384a306ed037e07d867d0b8642cc3ad40cf8c8600b4006801d004e0b040e782e105ba06c40d5822d019e00d4053826501be1a0c12d913c81bf191c8ff80c30cfe1d6c3b0886705720434371865a8187095c89e40a7a352111c8d14035872e0f9422391a8805b0074006802705c20b741608143006a06c40d581950cea4ea433c803f011a00b40b583f703320432046c65b227e095c8d6403f84d60ae4324403585820b7411482e1028600740138041007e065407b8034807f0b841608143004e0b74114801d008204dc09a809703260624017804d006b098c12b8fb4801b0b04363801d05c20b04006832501f604ec483907f002e04dc09a803f018a02dc2e180a7036e4cac57e88e6802f0b8416080fb039e005a006d3330656007401382dd0582042406181b103560b8c006812b062a07f48d4808d07ca2f3a006c00d088e00d487e81e5212100368d49101212a0f940f287490019030e16e82c100b302444a592c6803b0b8416e82c1036a04d402c80fb003a030c363836b012202bc03c84d305aa020421c806500ba002405340c3803a0b84160805901f606d409a82dd0d8e0244057807909a60b54040843900ba1ab401f8201100e12a202dc79b0606089a00ec2c1036a0b8402c80fb05ba021c114801d06e20dac06183b307d2037c339875101c20c0c02d40df8016133c1ac88bd0585030e15887bf022a089c09e82cb03ea030c627934919ad030e06187a1031e3382061ccb52692306a043c1350122067c2698067801e1d6a00ec2e10582016407d81ad036a0b7411480870586019c005801d076613141f488bc80cf0db400786730766038436283e90d4a196c0d0846c80b306d409b80c1018e0b841608059064a25741dd4059836a04dc06381b30a6e09a409a80270582073c17082dd00ce1b5c4a6805901861b1c048807909a613443738389053e051c94183bd0fce0c8405384630475030e03386d700b20b040da8137129a0b7437c80ad04521d4415b40ad869606d409b80c7036614dc13481350582073c17082dd0122252c03c84d1025e319c10080ad06d6006c1234067836a04dc06081b30a6e04d417082dd05820eec5ec803f00ce006c053819f0eb60ae40c08246814f0b7423e4067858206d409b80c105c2501432f8bd9018e06cc29b81ad039e0b741b58c051c52221c03385c103d6029c056834b042d02b60568226814f055c810825922dd019e0da8135026e06b4746890c80b7089c08a402787f6016c1dd80c305820b74170805b00ce114c21e83fb004e02440da80df2369009e06182c105ba0b8402d806708aa10f407280ef026e1d1c6ca810503663e7c01383fb01ee01345c981ef278e1b1408a82c306d61a7c28b830307dd009e08281b3058210f402d82dd05c2019c06180ef08aa0fec0138c9b0282242c053835917dd041606182c1087a016c16e82e100ce03bc22a80df1fb103be0da81ab01de39dc87b8257049643641c790ec81df06d40d882dd0216191c3218675275219e40828d1f058206d4363808b035606c404282e105ba03bc0cc835f07ee0f1c8dc8257229503be084835b021a4efc0b5823705420f5400d83c7001a0ea4077909c820b0cac08b8e290209042e16081b503561b1407081950d4a347c082c10506620cb48c741058a5a45e2072c2c1001606d48db80df87ca34e2061c2c105ba0b8402d8067087a127424f80ff0016416c0d5812b22124fb484d81e51891019e22983fb0452252c46f83bb278210e43ad83510c9e190c6ca82bb093a03fc8cd80df24b9016e160845308aa0fec0e782dd02121b5c02c805b092609a40618137026a0394114894b00f24f0421c84d11f9e101c80e86890d5a0a9c0a287410402044c151833300ce08cc46440e58582030c02d83fb012208e41c440c380b60b041fd82dd0409016e1608453087a0b8416e800f018605d424f80ff01ca02146d180f500b605ec82c812b08b103d648d93c10ebd0396160800f07f60b7409a80e5045201e421c83c500b903961fd82c101221b1c16083fb001e0244069c7510861030e160800f08a611541fd82dd018604dc09a80d304520b0421e84550ce60acc3628fb70d4a090c7e440c38582003c16e81b501ca030c11688a500b9030e21e80c281cb0b0400782dd0452016e02d84308187030c69c40d3878a408c3a78d94814f04d4160800900161274053809109a60eec0be40a78582002c24e802d003a05ec23c8d3880cb09c41434041808210f422a8fd880833f5c22491a2803b0b0409a801d05ba1bea00ec2c1028604d497a800b0012007421e84491fda1b2c34a80411f6a083433686c7010e0ae4161865b04ae090c1658fd71f8e0fc471d8763022901069e38136803b050c09b801d1fc609649e39136803b050c09b92f5001619ac22a849d1ffa1b1c15c870d058600741a780271f6e01940208923124a2264423840904421de41d58857195900763528fc9278e03d2004c2c10012007401fc74700150076004810b06a204d4269809105820c940858351001204d40c0801c80131cd4160800901a6041436380a7094a0d440728073278200fc923410581a6002405382c1021612941a880732782041401fc80f04e6) (ReplayFast.packedGroup 6 0x34e46a687c70eea0dc427e85d50eee03fc5e78fe523ae3c0c02f8421286603c40538c2b11ce002c2fe83430db21f6c0a7814d07b9015e021877300d600f400682e100664544061826b05720d341a2846d1b9e1fa41b9801b19e60754a108005060a0d0a021c06b05c200cc8a8804107360b0c1708358807b030c1d38041006601ac170803507360eb406b80a700ae010c02689bf067a00f41b7840b0549015e9a083b6808300cc03582e1018608a44a283a7002a1b940688bd9016500ce0e7806b05c2030c019804100ae02a40ef40578082030c01981cf00d60b8402b8135033e021c0758079057209cc17480c1077625f421c80db0396193c1098559036e0acc0564057808200cc061804f874e06a4999812701cd010601981cf00d60b840618043045a01cc649805903d2124412a8269013500ce03582e10186020c03480570066013ca028357092e010402780c3074e06ac045c1a91d764fb202bc0c3074e02440d5805702c206a42a6933327721efc045406980d600340348091036a06ac095802700ae4fb41f28c2b03ca139a034c06b001a0b8409d823f064a0da43c68005057201a41e6408380d60b84041800d241e033c19282ac819f00349078091036a0994013408380d6030c1d38083012206ac0d4933327721efc103808b8116094a041c0c300d60b84019894d009e241ca02832506ae125c3b080c305c20ae409f8037244a48ac8a681b1036a05641948191237501ae0618023074e033c035804301a60edc036808304a9034e06780d30126083c11f40d380d6010c0698bd901be09a411587e504f1037e03580430186008c1d380de81a701ac02180c300460e9c06980df8dca095424840d3804601ac067847f00da020e04182d5082101ae06180cf01a60e0c035828e81a707ec19a8382819f030c01183a7041e008c3728439128a190c695817104aa010c24840c385ba116c0b980c3004606a2061c2c1016f02dc01481c1085a0e0c23d8053040502de16080b703e102e606b804b0192036205bc0030582065c9f0808981120db2059c6fd077502a64a582d5064a227c00c40a7801e034a01ec3a701ae0ac49c0813f2682046c025804d0f7e06145f79333007a0b0a035d2f500d5022e0b0813f0115026e03993c108d207dc96883870dfa1002046c2dd05820b8409f91c723de0cf41f2827c8117022c223843d02c9022e8f0845324490076194801d13220bc41c84055862a0b0417080fb001a0b743868055078e47b486681d120c501ee746881c80d306c429b82c105ba022c04281ab036a0b8409580b7080e01ec2df8e8d05a216f4284837b09620af403482c902fd01ee09581b5001a0b8416e870d078e089407791c4806b0e2497a82b6803309a40f5833b20fe00d400c801507e901ae24382d511860ada02ec0b302c1015e0ad805d00ae43f2033c0b9288500b601690ff07a23eaa016c02d0892115487e405d88a610f4883405ba1863e8422190c680af066c0ad4041827e00da018c2d509a9007e16e801f00620e9c054403782ae48f481084492449007e16e801e806b12cc709401f806a007c1708037082e41fc0ee403785c2007c0d68041006e06ac00a8487064a1054321893b04b9010600f81ab05c209a420b8415002a190c0d6893b0d5100de00f81cf035a06ac17083251522097403d893b0c9e190c2ac94050b8e0a5c0914035803e06ac1708325009e501432181ad0cb20972018c01f03560b8409b804f280a191c2ac823f026a073c03a80370425007e0d581ad0122157c00f402d82623e9a013c503014e10f422991b4803b0c8c19483b11321003616082dd05c2009c00e800d005a050c1148035006206c40d58117117e015c02083e521ea468c8bb82cb06661534035404180821a7c02d4057828646bc1f280410d42092c8c540418d8a4e3433c803f27520232018c01d006a0b0416e802d04520b840a1800d004e04d402083e5006222fc08a403180b6015ca298030806b0b04363802c80633f1c2249184805b003400e82e1058200b40428031064a4c5c3218340806300b404282dd058200c401a8059831a4f0403380f4806b0074018800d004e0b74160803500b20ac47ad40598f7e089c0b79200806300b40d581b1003a009c16e82c10062016409584c100ba12943a38d9509424154223904e80bb0b0416e8027003a00b40d881ab0062016409584c1010a252c11693c10d2e190c074896102fd016616082dd004e0074006802d03560214099805d00b24f0416a84db0936020404d814111c620b202cd3ed014e00d402c405d85ba0b041024031806204cc159825b00c501662448367212a0794880403182560c54018800f00ba08b401a869703fa356c3a7920280630c540c682ed014e16f4245881d02923a341c293cf110e07f4061402d803a009c16082dd00b20b04170801d001a04d407286431c6a20f2006c02d003a003401382e105ba0b0406780e501be06c40d582e3014e00c42d685af096a11dc40e403185820b7417080e501be06ac17181b105aa022c04280e5039e0a1c07b80450eb600c4095810505f24dcc6b5813910390416276886722720d6a018c287026600c426681810b8e30c41ad40f78602258407b82ed0b7a122c25a881c81ef04ac077c25700c5037e17082c1033e0ba413980de81cb04eca0240df826a)))) (q (q (ReplayFast.packedGroup 6 0x71c0fe4005800e0b04002800d01aa004416e800f002a0e241f382b7186220044388103042500560078005001a07a400382c101aa004400082e105ba1ab40018439042601e40e4812504ed003e16e8005001a001c16080d500220004170800f027e08047ba8015006d003e002800d277205a2004c13f062e05a2002c2c10002001416e9007129609348c9400585820b840008091064a0f34002400183560002001cc67004244aa000c00103d2000c0d440018002001c01d808f001a021416e82e1036a1b1c00b8215013e00241ae93c105c602041a882af1b46365425484de80130004047803b05ba021410a809f000e06d4363801705d206c4170800d004e0f9413291e704ce00241b884ef24de04ac26b9373091e01ea001c69727da0a5c0f6837b277200040038003031610141d3800f08020094170882f056a0bba012c20f0005003e001829727720724000840504d2001c066882e80074fb414b81ed06f6000c13880711c61000e14b8c8927da07b40008003003a001c007825502a6078200ec26b0819000e0038001277220ba000c007000200ec047800d036206d400b83890056000c0ec8d5a800710cc003839f0056000c138837116c20924386865b03e6490a001c0070d8e00ac0fe80bb23cd000600081a9052e0a1c999837f2772000c0148269000e0a3c16081c50f7e0354046401585aa0062009c2d305c20732005c4370045001e0098007003a002a009c007059a002a003c0070186058401a80c300ba0f62005c0070582073400382c1001600ec5828437002a00941b5837101ba0a3c407806f024203241a480c304d211ac01a830b017e1bac03c802f11ce0f3c0bc801312a221fc4af803d0201004e019800b002a009400382c104d210dc1b58371051e030c235803506160ec409080bf04f60d241f0803b019200b42e485b1160a01dc3df880f07161cd40d28075095e0cfc5fb80990ee64fa479781e300260a2c16388cb123e18d424e918b049a3fc2019c00700160b041348437002a00941b58371051e030c235803506162c1406e880f06920e2c01d8d6100661dcc18c8179007e254474c8474807f21fc4af8c13007b17f40f34035858200eca194033800e002c21b8015004a0dac06182c10692089c1c58d6100760324090828f04d211ac01685c9160a0dc405180dd101e0c2c5e7803312c622046098d3d07963452019c3af10ee254c0e98995029608ba016c2690b660dac1b8804d01b203b41f080f2804b001c09082c107162c1401d80c30e1a00941388269078e11ac1f184fb278e05540b84025881a001a00ac00705aa0bd2005c39b1716030c1d38b5b09e600545ad800b0736001c061829d102a17ec3f983a316e217641d3840f21a6258c4a987dd0fbe439436b8b3705962c9414b82f50c4e09b45a04015800e06bc5c6400b800e0b041e44007802a001c005828f005a000c0fd83830eae0e7408e88eb004900b60038015018600cc001802c80670a3c37d92f5063900b6061800702e2083c10e858a804b008c1418250802b001c011800b0186009400a802d12960b541e982ef00a205b401a891b0d4600cc0b186c5016211741ef8679048a3ed201ac02305de05b44a583a702e22c04397800f12660ffc5b88bdf03fe34e2019c2ef12361a8c0ce86c5001e19e4055402d802a00ca012c0c3000e008c147806f05720054012802d037612f40508047000a00cc84f891b02ba02941948067034d00ce003828f01264bd422f402d80464584039806d061100960fd8171037e01f44a240158186001c01183a7002a014c0198025005a06fa019c00707860a3c005821105561d5c971402d87060b1405a909e804b014c01181a30115005601181c100920282003c00b01860b84003800d026e000c0d88315002a0c949cc80050652019c00d8cf2802b002c003813703620c54001800d002a009401383e5179e099493740258736002c00382e1001a04dc00181b1004a1b1434f80e1060600541ac802d0eae10c2016c1370362130402a8329115a0a6c4c84025862a030c33c87ef0cea00fc33993a9000a0f1c26082852485001e19e800707d22d6a003c0c300160cf41d382e116f2009400381670186002c19e83a705c22de40128007002a09a45b888bb054a2d6c0da83e5063d001e5a58b0d0386175c5bf84fd0aea203c15c82b104e60ba45c58b5b171a038c00385fb0352258c4b289530d7221246c784830aa61b5c2618179095a054c0f64025867a030c1d3933304ed00760618109074e06a200ac0c3001600540398137074e01e403e93ed0351005600580c3128a005402c8136802b030c4a293c108721ab418182d5002a0b841d3801d040206d40d581b105c60e6c0ae81a9022207b41c2837b0646189c32d81a703fe129a00ec0c3278210e43568303027d005606182e1001611a42c58395002a25140e780a8801701ac17080c3006600f4006800b036a06c4042839b02560d6400e831b00c6019c0d382572389002e0198041006a015c021806b05c200cc8a88041007a04d400680c300be0fa41f282a506aa0ac402292f5001606cc1df866900b61b2c012890b06e202f494281a7060a0012012c1ad005a003417083c706d60664723811b07d60a9c012405f80ae010c01e8135012e01ac00682e10066454402080a30186358432d8d451502) (ReplayFast.packedGroup 4 0x140dc804b00060c64473831300f211ec37584bb04d21c6c19b40038002008c0908005037200240a5803b012a0a3c40780a30036000c36b840d0b9209ac1e38d6105521f62001c001000a06e401d8023012a0484025817703960a3c01c806f0006084c05c40038012000401d8023000a025400d800b03720a34090804b051e04d40038141018e26fc19b882f0e1a0f1c37585ab0d46134c4068003068e13ea001c001013a00ec0038d5b0196000a004c001016e008a002c001001600140cb8088800b000414783c3000e001497394090d4600c2002c00100460074000800b000a0dac1b88023024200ec09a865d000e0cdc134803500fe048c47a8bef0dd619e45904005800200ec0058183004604841b693c706ea103427d826b078d000e0019195049a4032001c7470e824992000c0010582001c363801e80030b0400386c700020b04003800500060244004800d026e031409781fc801b000c00082c105ba07a40d49333277204fc3df80368013000416082e105ba0d4c20b8415027606a499993b91c5204fc0ab400380020b0416e800303be013c00182d505820b740028001000e02bc34b88df2782020403281fc8007001416080070022000417082dd05aa003400c82130006080400482c1000e001434b82bf03f9003616080070392)) (q (ReplayFast.packedGroup 2 0x20bc134815527d2002400580fd084a0822005c001000e001419b826900120db400540098002008c090803b026a000c1c1817100c2004c07c80c901b24fa40aa84bb08c9001600082228007000401d8023019201bc09a8121000e000c16981db066e0c1c0a089208007000401d8023019204d40058121000e) (q (ReplayFast.packedGroup 1 0x2002c00500062c3400181f51649001600181e88003000413c4003800200ec09a80230242000c1c1817100c2004c07c80c900de0a3c0038005066e) (ReplayFast.packedGroup 0 0xc002800104e20b340d4400580062d6c003800526920b2c083400185aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33842 : (runProg 6 (evenMask 217) (s33842,get4 s33842 0) p33842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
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
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h76 h80 h88 h96 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3242,Z6854,(R u1 Z3 1)⟩,⟨(R u16 Z792 16),Z4238,Z7757,(R u16 Z792 16)⟩,⟨Z1733,(R (R Z5219 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u109 Z2409 109),Z6026,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z141,Z3462,Z7091,Z141⟩,⟨(R u24 Z1108 24),(R (R (R Z4541 u60 60) u96 96) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1870 u104 104),(R Z5460 u96 96),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2556 113),Z6276,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3761,Z7356,(R u103 Z344 103)⟩,⟨Z1322,Z4754,Z1322,Z1322⟩,⟨(R u109 Z2115 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,Z6536,Z2780,Z2780⟩⟩,⟨⟨(R Z534 u12 12),(R Z4008 u96 96),Z7585,(R Z534 u12 12)⟩,⟨(R u93 Z1487 93),Z4893,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5787 u60 60) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2972 u60 60),Z6682,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3280,Z6872,(R u65 Z25 65)⟩,⟨Z908,Z4336,Z7782,Z908⟩,⟨Z1773,(R Z5259 u96 96),Z1773,Z1773⟩,⟨Z2456,Z6074,Z2456,Z2456⟩⟩,⟨⟨Z244,Z3591,(R Z7146 u104 104),Z244⟩,⟨Z1148,Z4596,Z1148,Z1148⟩,⟨Z1940,Z5497,Z1940,Z1940⟩,⟨(R u113 Z2603 113),Z6378,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3813,Z7498,(R u24 Z369 24)⟩,⟨Z1355,Z4779,Z1355,Z1355⟩,⟨Z2161,(R (R Z5690 u60 60) u124 124),Z2161,Z2161⟩,⟨(R u103 Z2819 103),Z6560,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z564,(R (R Z4039 u60 60) u124 124),Z7625,Z564⟩,⟨(R u29 Z1503 29),Z5090,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2301 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3018,(R Z6756 u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3323,Z6956,(R u1 Z45 1)⟩,⟨Z988,(R (R Z4410 u60 60) u124 124),(R Z7808 u104 104),Z988⟩,⟨Z1821,Z5281,Z1821,Z1821⟩,⟨(R u49 Z2505 49),(R Z6140 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z3672,Z7248,Z286⟩,⟨Z1200,Z4675,Z1200,Z1200⟩,⟨(R Z1973 u104 104),(R (R (R Z5539 u60 60) u96 96) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6418 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3853,Z7530,(R u65 Z441 65)⟩,⟨Z1391,(R (R Z4823 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2187,(R Z5733 u96 96),Z2187,Z2187⟩,⟨(R u24 Z2850 24),Z6600,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4167,(R Z7706 u104 104),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2324 109),Z5871,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3049 u124 124),Z6803,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,(R Z7011 u104 104),(R u1 Z99 1)⟩,⟨(R u20 Z1005 20),(R (R Z4502 u60 60) u124 124),Z7836,(R u20 Z1005 20)⟩,⟨Z1837,(R (R Z5311 u60 60) u124 124),Z1837,Z1837⟩,⟨Z2522,Z6208,Z2522,Z2522⟩⟩,⟨⟨(R Z322 u39 39),Z3724,Z7315,(R Z322 u39 39)⟩,⟨(R u24 Z1217 24),(R (R Z4710 u60 60) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2041,(R (R Z5585 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2754,Z6500,Z2754,Z2754⟩⟩,⟨⟨Z495,Z3881,Z7548,Z495⟩,⟨Z1413,Z4861,Z1413,Z1413⟩,⟨Z2225,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2225,Z2225⟩,⟨(R (R Z2892 u88 88) u104 104),Z6632,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z722,Z4202,Z7739,Z722⟩,⟨(R Z1604 u96 96),Z5163,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2358 109),Z5992,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,Z6838,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3260,(R Z6858 u104 104),(R u1 Z9 1)⟩,⟨(R u16 (R Z802 u12 12) 16),(R (R Z4243 u60 60) u124 124),Z7766,(R u16 (R Z802 u12 12) 16)⟩,⟨Z1737,(R (R Z5232 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6038,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3472,Z7118,(R u76 Z176 76)⟩,⟨Z1128,(R Z4547 u96 96),Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z5464,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,Z6350,Z2575,Z2575⟩⟩,⟨⟨Z353,Z3767,Z7365,Z353⟩,⟨Z1330,Z4761,Z1330,Z1330⟩,⟨(R u109 Z2128 109),(R Z5654 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2784,Z6541,Z2784,Z2784⟩⟩,⟨⟨(R u76 Z541 76),Z4015,Z7591,(R u76 Z541 76)⟩,⟨(R u93 Z1491 93),Z4900,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u76 Z2272 76),(R (R Z5799 u60 60) u124 124),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z2989,Z6708,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3298,Z6882,(R u65 Z29 65)⟩,⟨(R Z932 u84 84),Z4356,Z7789,(R Z932 u84 84)⟩,⟨Z1789,(R Z5264 u96 96),Z1789,Z1789⟩,⟨(R (R Z2483 u80 80) u104 104),Z6082,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z263,Z3632,Z7165,Z263⟩,⟨(R u24 Z1158 24),(R (R Z4611 u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1946,Z5502,Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z6386,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z3820,(R Z7514 u104 104),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1359,(R Z4802 u96 96),Z1359,Z1359⟩,⟨Z2170,(R (R Z5706 u60 60) u124 124),Z2170,Z2170⟩,⟨(R u103 Z2823 103),Z6565,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z599 76),Z4047,Z7691,(R u76 Z599 76)⟩,⟨(R u29 Z1507 29),Z5096,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3024 u60 60),Z6770,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3333,(R Z6984 u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z993 20),(R Z4427 u96 96),(R Z7815 u104 104),(R u20 Z993 20)⟩,⟨Z1825,(R (R Z5295 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2509 113),Z6152,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3689,Z7263,Z290⟩,⟨(R u24 Z1205 24),Z4687,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2015 103),Z5544,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6426,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z455,Z3857,Z7534,Z455⟩,⟨Z1396,(R Z4838 u96 96),Z1396,Z1396⟩,⟨Z2198,(R Z5737 u96 96),Z2198,Z2198⟩,⟨Z2857,(R Z6608 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4175,(R Z7711 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5139 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2329,Z5956,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6809,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3417,Z7022,(R u1 Z103 1)⟩,⟨(R u20 Z1009 20),(R Z4519 u96 96),Z7846,(R u20 Z1009 20)⟩,⟨Z1848,Z5426,Z1848,Z1848⟩,⟨(R u49 Z2527 49),Z6218,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z329,Z3729,Z7319,Z329⟩,⟨(R u24 Z1221 24),Z4716,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2045,(R Z5598 u96 96),Z2045,Z2045⟩,⟨Z2760,Z6508,Z2760,Z2760⟩⟩,⟨⟨(R u76 Z499 76),Z3978,Z7552,(R u76 Z499 76)⟩,⟨(R u20 Z1424 20),(R (R Z4865 u60 60) u124 124),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2236,Z5757,Z2236,Z2236⟩,⟨(R u113 Z2928 113),Z6652,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4211 u96 96),(R Z7743 u104 104),(R Z771 u80 80)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R (R Z5184 u60 60) u124 124),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u109 Z2362 109),(R Z6000 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3205,Z6842,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3266,(R Z6862 u104 104),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4252,(R Z7771 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z5244 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6052,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3506,Z7128,(R Z190 u84 84)⟩,⟨Z1140,Z4553,Z1140,Z1140⟩,⟨(R u109 Z1917 109),(R (R Z5470 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2579 49),Z6362,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3793,Z7390,(R u24 Z359 24)⟩,⟨Z1344,Z4770,Z1344,Z1344⟩,⟨Z2150,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2150,Z2150⟩,⟨Z2796,Z6546,Z2796,Z2796⟩⟩,⟨⟨(R u76 Z545 76),Z4025,(R Z7605 u104 104),(R u76 Z545 76)⟩,⟨(R u93 Z1495 93),Z5060,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2279,(R (R Z5808 u60 60) u124 124),Z2279,Z2279⟩,⟨(R Z2993 u124 124),Z6726,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3313 u96 96) u124 124),Z6918,Z35⟩,⟨(R u20 Z941 20),Z4368,(R Z7798 u104 104),(R u20 Z941 20)⟩,⟨(R u103 Z1798 103),Z5270,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6094,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z270,Z3639,Z7204,Z270⟩,⟨Z1190,Z4619,Z1190,Z1190⟩,⟨Z1950,(R (R Z5518 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z6396,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3824,Z7519,(R (R Z402 u88 88) u104 104)⟩,⟨Z1370,Z4807,Z1370,Z1370⟩,⟨Z2178,(R Z5715 u96 96),Z2178,Z2178⟩,⟨(R u103 Z2833 103),(R Z6572 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z606 76),Z4134,Z7696,(R u76 Z606 76)⟩,⟨(R u93 Z1531 93),Z5103,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2316 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,Z6793,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R Z6993 u104 104),(R u65 Z69 65)⟩,⟨(R u20 Z997 20),Z4447,Z7820,(R u20 Z997 20)⟩,⟨Z1829,Z5301,Z1829,Z1829⟩,⟨(R u113 Z2513 113),Z6184,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z294,Z3708,Z7285,Z294⟩,⟨(R u24 Z1209 24),(R (R Z4698 u60 60) u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2021 103),Z5568,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2714 113),Z6434,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z3873,(R Z7540 u104 104),Z478⟩,⟨Z1404,(R Z4850 u96 96),Z1404,Z1404⟩,⟨Z2211,(R Z5742 u96 96),Z2211,Z2211⟩,⟨Z2867,(R Z6616 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4180 u60 60) u124 124),Z7722,(R u16 Z682 16)⟩,⟨(R u29 Z1568 29),(R Z5146 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2333 45),Z5966,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6813,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3427,Z7082,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R Z4531 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z5436,Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z6240,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3735,Z7325,(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),(R (R Z4724 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2050,(R Z5603 u96 96),Z2050,Z2050⟩,⟨Z2769,Z6516,Z2769,Z2769⟩⟩,⟨⟨Z503,Z3983,Z7556,Z503⟩,⟨(R u29 Z1472 29),(R (R Z4873 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2240,(R (R Z5771 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2942,Z6660,Z2942,Z2942⟩⟩,⟨⟨Z776,Z4216,(R Z7747 u104 104),Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5189,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2381,Z6008,Z2381,Z2381⟩,⟨Z3209,Z6846,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3273,Z6868,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4327 u96 96),(R Z7775 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,Z5253,Z1761,Z1761⟩,⟨Z2452,Z6066,Z2452,Z2452⟩⟩,⟨⟨(R u65 Z226 65),Z3570,(R Z7137 u104 104),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),Z4572,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1931,Z5477,Z1931,Z1931⟩,⟨(R u49 Z2589 49),(R Z6370 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3799,(R Z7493 u104 104),(R u24 Z365 24)⟩,⟨Z1349,Z4774,Z1349,Z1349⟩,⟨Z2157,Z5668,Z2157,Z2157⟩,⟨Z2815,Z6554,Z2815,Z2815⟩⟩,⟨⟨Z554,Z4031,Z7612,Z554⟩,⟨(R u93 Z1499 93),Z5067,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2289 u124 124),(R (R Z5814 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z2998 u124 124),Z6743,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,Z6950,(R u1 Z39 1)⟩,⟨(R Z983 u84 84),(R Z4380 u96 96),(R Z7804 u104 104),(R Z983 u84 84)⟩,⟨Z1815,(R (R Z5274 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2495 49),Z6126,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z281,Z3647,Z7208,Z281⟩,⟨(R Z1196 u88 88),(R (R Z4663 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,(R Z5535 u96 96),Z1968,Z1968⟩,⟨(R Z2649 u60 60),Z6408,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z406,Z3847,(R Z7523 u104 104),Z406⟩,⟨Z1384,Z4812,Z1384,Z1384⟩,⟨Z2183,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2183,Z2183⟩,⟨Z2843,Z6584,Z2843,Z2843⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4151,Z7702,(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3045,(R Z6798 u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3373,Z7003,(R u1 Z89 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4459 u60 60) u124 124),Z7831,(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1833,Z5305,Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z6196,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z298,Z3716,Z7311,Z298⟩,⟨(R u24 (R u20 Z1213 20) 24),Z4704,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5577,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2742,Z6444,Z2742,Z2742⟩⟩,⟨⟨(R u76 Z488 76),Z3877,(R Z7544 u104 104),(R u76 Z488 76)⟩,⟨Z1409,(R Z4855 u96 96),Z1409,Z1409⟩,⟨Z2219,(R Z5746 u96 96),Z2219,Z2219⟩,⟨(R Z2887 u104 104),(R Z6624 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z718 u80 80),Z4195,Z7734,(R Z718 u80 80)⟩,⟨(R u93 Z1592 93),Z5158,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2337 45),Z5980,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3179,Z6830,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3454,(R Z7087 u104 104),(R u65 Z127 65)⟩,⟨Z1091,(R Z4536 u96 96),Z1091,Z1091⟩,⟨(R Z1865 u104 104),(R Z5455 u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2552 113),(R Z6262 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3756,Z7346,Z340⟩,⟨(R u93 Z1299 93),Z4731,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u39 39),Z5621,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2774,Z6530,Z2774,Z2774⟩⟩,⟨⟨Z512,Z3994,Z7579,Z512⟩,⟨(R u29 Z1483 29),(R (R Z4886 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2244,Z5779,Z2244,Z2244⟩,⟨Z2965,Z6670,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z785 16),Z4231,Z7753,(R u16 Z785 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5211 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2386 45),Z6016,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3229,Z6850,Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3244,Z6855,(R u1 Z4 1)⟩,⟨(R u16 Z793 16),Z4239,Z7758,(R u16 Z793 16)⟩,⟨Z1734,Z5220,Z1734,Z1734⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6028,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3467,Z7092,(R Z163 u12 12)⟩,⟨(R u24 Z1111 24),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1871,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z6284,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3762,Z7357,(R u103 Z345 103)⟩,⟨Z1323,(R Z4757 u96 96),Z1323,Z1323⟩,⟨(R u109 Z2116 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,(R Z6537 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z536 u12 12),Z4009,Z7587,(R Z536 u12 12)⟩,⟨(R u93 Z1488 93),Z4894,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5796,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2978,Z6684,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3284,Z6873,(R u65 Z26 65)⟩,⟨Z926,Z4343,Z7784,Z926⟩,⟨(R Z1786 u39 39),(R Z5261 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2467,Z6076,Z2467,Z2467⟩⟩,⟨⟨Z247,Z3595,(R Z7147 u104 104),Z247⟩,⟨(R u24 Z1149 24),Z4599,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1941,Z5499,Z1941,Z1941⟩,⟨(R u113 Z2604 113),Z6380,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z3816,Z7500,(R u24 (R u16 Z370 16) 24)⟩,⟨Z1356,Z4780,Z1356,Z1356⟩,⟨Z2162,(R (R Z5699 u60 60) u124 124),Z2162,Z2162⟩,⟨Z2820,Z6561,Z2820,Z2820⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4040 u60 60) u124 124),Z7688,(R u76 Z593 76)⟩,⟨(R u29 Z1504 29),(R Z5091 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2302 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3021 u60 60),Z6758,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,Z6961,(R u65 Z62 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z4411 u60 60) u124 124),(R Z7809 u104 104),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1822,(R (R Z5282 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z6146,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3674,(R Z7249 u104 104),Z287⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R Z4682 u60 60) u124 124),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R Z1974 u104 104),(R Z5540 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2677 u84 84),(R Z6420 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R Z7531 u104 104),(R u65 Z446 65)⟩,⟨Z1393,Z4825,Z1393,Z1393⟩,⟨Z2188,(R Z5734 u96 96),Z2188,Z2188⟩,⟨Z2852,(R Z6602 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4170,(R Z7707 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5127 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2325 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3050 u124 124),Z6805,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3386,(R Z7013 u104 104),(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4503 u60 60) u124 124),Z7840,(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1838,Z5312,Z1838,Z1838⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3725,Z7316,(R Z323 u39 39)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z4711 u60 60) u124 124),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2042,Z5589,Z2042,Z2042⟩,⟨Z2756,(R Z6502 u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u76 Z496 76),Z3882,Z7549,(R u76 Z496 76)⟩,⟨Z1414,Z4862,Z1414,Z1414⟩,⟨Z2229,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2229,Z2229⟩,⟨(R u49 Z2895 49),Z6636,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,Z4203,Z7740,Z724⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5172,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u109 Z2359 109),Z5994,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3195,Z6839,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3261,(R Z6859 u104 104),(R u1 Z11 1)⟩,⟨(R u16 (R Z803 u12 12) 16),(R (R Z4244 u60 60) u124 124),Z7767,(R u16 (R Z803 u12 12) 16)⟩,⟨Z1749,Z5234,Z1749,Z1749⟩,⟨(R u109 Z2420 109),Z6046,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3496,Z7121,(R u76 Z178 76)⟩,⟨Z1131,(R Z4548 u96 96),Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z5467,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),Z6352,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3769,(R Z7371 u104 104),(R u24 Z356 24)⟩,⟨Z1333,Z4763,Z1333,Z1333⟩,⟨Z2133,(R Z5656 u96 96),Z2133,Z2133⟩,⟨Z2785,Z6542,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z542 76),Z4016,Z7595,(R u76 Z542 76)⟩,⟨(R u93 Z1492 93),(R (R Z4901 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2273,Z5800,Z2273,Z2273⟩,⟨Z2990,Z6712,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3304,Z6883,(R u65 Z30 65)⟩,⟨(R Z933 u84 84),(R (R Z4358 u60 60) u124 124),Z7794,(R Z933 u84 84)⟩,⟨(R Z1791 u39 39),(R (R (R Z5265 u60 60) u96 96) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2484 u80 80),Z6084,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z267,Z3633,Z7172,Z267⟩,⟨Z1167,(R (R Z4612 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1947,(R (R Z5503 u60 60) u124 124),Z1947,Z1947⟩,⟨(R u113 Z2614 113),Z6388,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z3821,Z7515,Z380⟩,⟨Z1360,Z4803,Z1360,Z1360⟩,⟨Z2171,(R Z5711 u96 96),Z2171,Z2171⟩,⟨(R u103 Z2829 103),Z6566,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z600 76),Z4048,Z7692,(R u76 Z600 76)⟩,⟨(R u29 Z1508 29),Z5097,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2313 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3025,(R Z6771 u104 104),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,Z6987,(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R Z4428 u96 96),(R Z7816 u104 104),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1826,Z5296,Z1826,Z1826⟩,⟨(R u113 Z2510 113),Z6160,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3690,(R Z7266 u104 104),Z291⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4691,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u103 Z2016 103),(R (R Z5548 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2682 49),Z6428,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3861,Z7536,Z459⟩,⟨Z1400,(R (R Z4846 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2199,(R Z5739 u96 96),Z2199,Z2199⟩,⟨(R u24 Z2858 24),(R Z6610 u104 104),(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4176,Z7712,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5141 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2330 45),Z5958,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6810 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,Z7029,(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R Z4520 u96 96),Z7847,(R u29 Z1044 29)⟩,⟨Z1852,Z5427,Z1852,Z1852⟩,⟨(R u49 Z2528 49),Z6226,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3730,Z7322,(R u103 Z330 103)⟩,⟨(R u24 Z1225 24),Z4720,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2046,(R Z5599 u96 96),Z2046,Z2046⟩,⟨Z2762,Z6510,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z500 76),Z3980,Z7553,(R u76 Z500 76)⟩,⟨(R u76 Z1442 76),Z4869,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2237,Z5760,Z2237,Z2237⟩,⟨(R u113 Z2933 113),Z6654,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4212 u96 96),(R Z7744 u104 104),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5185,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2363 109),Z6002,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,Z6843,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3267,Z6863,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4314,(R Z7772 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R Z5247 u96 96),Z1756,Z1756⟩,⟨(R u109 Z2424 109),Z6058,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z194,Z3550,(R Z7129 u104 104),Z194⟩,⟨Z1141,Z4556,Z1141,Z1141⟩,⟨Z1924,Z5474,Z1924,Z1924⟩,⟨(R u49 Z2586 49),Z6364,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z3794,Z7490,(R u24 (R u16 Z361 16) 24)⟩,⟨Z1345,Z4771,Z1345,Z1345⟩,⟨Z2151,(R Z5661 u96 96),Z2151,Z2151⟩,⟨Z2809,Z6548,Z2809,Z2809⟩⟩,⟨⟨(R u76 Z546 76),Z4027,(R Z7606 u104 104),(R u76 Z546 76)⟩,⟨(R u93 Z1496 93),(R Z5062 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u76 Z2281 76),Z5809,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z2994 u124 124),(R Z6740 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3314 u96 96),Z6946,(R u1 Z36 1)⟩,⟨Z962,Z4370,(R Z7800 u104 104),Z962⟩,⟨Z1800,Z5271,Z1800,Z1800⟩,⟨(R u49 Z2490 49),Z6098,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z275,Z3642,Z7205,Z275⟩,⟨Z1192,Z4655,Z1192,Z1192⟩,⟨Z1956,(R Z5521 u96 96),Z1956,Z1956⟩,⟨Z2626,Z6398,Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3825,Z7520,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1380,Z4808,Z1380,Z1380⟩,⟨Z2179,(R Z5718 u96 96),Z2179,Z2179⟩,⟨Z2835,Z6576,Z2835,Z2835⟩⟩,⟨⟨(R u76 Z607 76),(R Z4146 u96 96),(R Z7697 u104 104),(R u76 Z607 76)⟩,⟨(R u93 Z1532 93),Z5108,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),Z5864,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3042,Z6795,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,Z6994,(R u65 Z70 65)⟩,⟨(R u20 Z998 20),Z4451,Z7824,(R u20 Z998 20)⟩,⟨Z1830,Z5302,Z1830,Z1830⟩,⟨(R u113 Z2514 113),Z6190,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z295,Z3710,Z7307,Z295⟩,⟨(R u24 Z1210 24),(R (R Z4699 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2022 103),(R (R Z5569 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2720 113),Z6436,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3874,(R Z7541 u104 104),(R Z481 u12 12)⟩,⟨Z1406,(R Z4852 u96 96),Z1406,Z1406⟩,⟨Z2212,(R Z5743 u96 96),Z2212,Z2212⟩,⟨Z2868,(R Z6618 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z696,Z4184,Z7725,Z696⟩,⟨(R u29 Z1569 29),(R Z5147 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2334 45),Z5974,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,Z6815,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3430,Z7084,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R Z4532 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,(R (R Z5440 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z6254,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z334,Z3737,Z7326,Z334⟩,⟨(R u93 Z1287 93),(R (R Z4726 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2052 u39 39),(R (R (R Z5605 u60 60) u96 96) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2771,Z6518,Z2771,Z2771⟩⟩,⟨⟨Z504,Z3984,Z7559,Z504⟩,⟨(R u29 Z1473 29),Z4874,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z5774,Z2241,Z2241⟩,⟨Z2946,Z6664,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z779 16),Z4219,Z7748,(R u16 Z779 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5190 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,Z6010,Z2382,Z2382⟩,⟨Z3211,Z6847,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3274,Z6869,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4328 u96 96),Z7776,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,(R (R Z5255 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u16 Z2453 16),Z6068,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,Z7140,(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),(R (R Z4579 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,(R (R Z5478 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u49 Z2590 49),(R Z6372 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z366,Z3800,Z7494,Z366⟩,⟨Z1352,Z4775,Z1352,Z1352⟩,⟨Z2158,(R (R Z5669 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u103 Z2816 103),Z6556,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z555,Z4036,Z7618,Z555⟩,⟨Z1500,Z5069,Z1500,Z1500⟩,⟨(R u45 Z2297 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,Z6746,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R Z6951 u104 104),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),Z4396,(R Z7805 u104 104),(R Z984 u84 84)⟩,⟨Z1818,Z5276,Z1818,Z1818⟩,⟨(R u49 Z2496 49),Z6130,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z282,Z3649,Z7209,Z282⟩,⟨(R Z1197 u88 88),Z4667,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(R Z5536 u96 96),Z1969,Z1969⟩,⟨Z2660,Z6410,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),Z3848,Z7524,(R u1 Z408 1)⟩,⟨Z1385,(R Z4815 u96 96),Z1385,Z1385⟩,⟨Z2184,(R Z5723 u96 96),Z2184,Z2184⟩,⟨(R u24 Z2844 24),Z6588,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4156,Z7703,(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1536 93),(R Z5116 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2321 109),Z5868,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3046 u124 124),Z6799,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3375,Z7004,(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4467,Z7832,(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1834,(R (R Z5307 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2518 113),(R Z6201 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z299,Z3718,(R Z7312 u104 104),Z299⟩,⟨(R u24 (R u20 Z1214 20) 24),Z4707,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5578 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2748,Z6448,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z489 76),Z3878,(R Z7545 u104 104),(R u76 Z489 76)⟩,⟨Z1410,(R (R (R Z4856 u60 60) u96 96) u124 124),Z1410,Z1410⟩,⟨Z2220,(R (R (R Z5747 u60 60) u96 96) u124 124),Z2220,Z2220⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6626 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z719 u80 80),Z4196,Z7735,(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),Z5160,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2339 45),Z5986,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3180,(R Z6831 u104 104),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z7088,(R u65 Z128 65)⟩,⟨Z1095,(R Z4538 u96 96),Z1095,Z1095⟩,⟨(R Z1866 u104 104),(R Z5457 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2553 113),(R Z6264 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3758,Z7347,(R u103 Z341 103)⟩,⟨Z1304,Z4732,Z1304,Z1304⟩,⟨Z2056,(R (R Z5622 u60 60) u124 124),Z2056,Z2056⟩,⟨Z2775,Z6532,Z2775,Z2775⟩⟩,⟨⟨Z528,Z3999,(R Z7580 u104 104),Z528⟩,⟨(R u93 Z1484 93),Z4889,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,(R (R Z5780 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z2967 u60 60),Z6672,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z786 16),Z4234,Z7754,(R u16 Z786 16)⟩,⟨Z1712,Z5213,Z1712,Z1712⟩,⟨(R u45 Z2394 45),Z6020,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3234,Z6851,Z3234,Z3234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3245,(R Z6856 u104 104),(R u1 Z5 1)⟩,⟨(R u16 Z797 16),Z4240,Z7760,(R u16 Z797 16)⟩,⟨Z1735,(R Z5224 u96 96),Z1735,Z1735⟩,⟨(R u109 Z2411 109),Z6030,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3469,Z7093,(R u76 Z172 76)⟩,⟨Z1114,(R (R (R Z4543 u60 60) u96 96) u124 124),Z1114,Z1114⟩,⟨(R u45 Z1880 45),(R Z5462 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2558 113),Z6286,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3763,(R Z7362 u104 104),(R u103 Z346 103)⟩,⟨Z1327,Z4758,Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,(R Z6538 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z537 u12 12),Z4011,Z7588,(R Z537 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z4895 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5797,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2979,Z6692,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3292,Z6876,(R u65 Z27 65)⟩,⟨(R Z930 u84 84),Z4347,Z7785,(R Z930 u84 84)⟩,⟨(R Z1787 u39 39),(R Z5262 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2473,Z6078,Z2473,Z2473⟩⟩,⟨⟨Z255,Z3613,(R Z7150 u104 104),Z255⟩,⟨(R u24 Z1154 24),Z4603,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1943,(R (R Z5500 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6382,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3817,Z7512,(R u16 Z371 16)⟩,⟨Z1357,(R (R Z4781 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2164,(R (R Z5702 u60 60) u124 124),Z2164,Z2164⟩,⟨(R u103 Z2821 103),Z6562,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u76 Z594 76),Z4043,(R Z7689 u104 104),(R u76 Z594 76)⟩,⟨(R u29 Z1505 29),Z5093,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3022 u60 60),Z6759,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,Z6965,(R u65 Z63 65)⟩,⟨(R u20 Z991 20),Z4414,(R Z7810 u104 104),(R u20 Z991 20)⟩,⟨Z1823,Z5283,Z1823,Z1823⟩,⟨(R u113 Z2507 113),Z6148,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3675,Z7251,Z288⟩,⟨(R u24 Z1203 24),(R (R Z4683 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1975,(R Z5541 u96 96),Z1975,Z1975⟩,⟨(R (R Z2678 u84 84) u124 124),Z6422,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3855,Z7532,(R u65 Z447 65)⟩,⟨Z1394,(R Z4827 u96 96),Z1394,Z1394⟩,⟨Z2189,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2189,Z2189⟩,⟨(R u24 Z2853 24),(R Z6604 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4172,(R Z7709 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2326 109),(R Z5922 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,Z6807,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3390,(R Z7015 u104 104),(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4507,Z7843,(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1846,(R Z5420 u96 96),Z1846,Z1846⟩,⟨(R u49 Z2524 49),Z6212,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3726,Z7317,(R Z325 u39 39)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z4712 u60 60) u124 124),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2043,Z5593,Z2043,Z2043⟩,⟨Z2757,(R Z6504 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u76 Z497 76),Z3883,Z7550,(R u76 Z497 76)⟩,⟨(R u20 Z1415 20),Z4863,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2232,(R Z5752 u96 96),Z2232,Z2232⟩,⟨(R u113 Z2921 113),Z6640,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z729 16),Z4206,(R Z7741 u104 104),(R u16 Z729 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z5175 u60 60) u124 124),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u109 Z2360 109),Z5996,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3198,(R Z6840 u104 104),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3263,(R Z6860 u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4247,(R Z7769 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,(R Z5236 u96 96),Z1753,Z1753⟩,⟨(R u109 Z2421 109),Z6048,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3498,Z7122,(R u76 Z182 76)⟩,⟨Z1138,(R Z4551 u96 96),Z1138,Z1138⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5468,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2577 49),Z6358,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z357,Z3773,(R Z7372 u104 104),Z357⟩,⟨Z1335,(R (R Z4765 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2136,(R Z5657 u96 96),Z2136,Z2136⟩,⟨Z2786,Z6543,Z2786,Z2786⟩⟩,⟨⟨(R u76 Z543 76),Z4023,(R Z7597 u104 104),(R u76 Z543 76)⟩,⟨(R u93 Z1493 93),(R (R Z4902 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u76 Z2275 76),Z5801,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2991,Z6713,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3311 u124 124),Z6887,(R u65 Z31 65)⟩,⟨Z934,Z4364,Z7795,Z934⟩,⟨(R u103 Z1796 103),(R Z5267 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6086,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z268,Z3635,Z7174,Z268⟩,⟨Z1186,Z4615,Z1186,Z1186⟩,⟨Z1948,(R (R Z5506 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2615 113),Z6392,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3822,Z7516,(R (R Z400 u80 80) u88 88)⟩,⟨Z1368,Z4804,Z1368,Z1368⟩,⟨Z2176,(R Z5712 u96 96),Z2176,Z2176⟩,⟨(R u103 Z2830 103),Z6568,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z601 76),Z4124,Z7694,(R u76 Z601 76)⟩,⟨(R u29 Z1509 29),Z5098,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3037,Z6773,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,Z6991,(R u65 Z67 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4435,(R Z7817 u104 104),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1827,Z5298,Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z6178,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3691,(R Z7269 u104 104),Z292⟩,⟨(R u24 (R u20 Z1207 20) 24),Z4694,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R u103 Z2019 103),Z5552,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2693 49),Z6430,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z466,Z3866,Z7537,Z466⟩,⟨Z1401,Z4847,Z1401,Z1401⟩,⟨Z2209,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2209,Z2209⟩,⟨(R u24 Z2859 24),(R Z6612 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4178 u60 60) u124 124),Z7718,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5142 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z5960,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6811,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3422,Z7039,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4527 u96 96),Z7848,(R u93 Z1070 93)⟩,⟨Z1853,(R (R Z5428 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z6232,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z331,Z3732,Z7323,Z331⟩,⟨(R u29 Z1255 29),(R (R Z4722 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,(R Z5601 u96 96),Z2047,Z2047⟩,⟨Z2763,Z6512,Z2763,Z2763⟩⟩,⟨⟨(R u76 Z501 76),Z3981,Z7554,(R u76 Z501 76)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),Z4870,(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨Z2238,Z5768,Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6656,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4213,(R Z7745 u104 104),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5187 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2364 109),Z6004,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3207,Z6844,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3268,Z6864,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4319,(R Z7773 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,Z5248,Z1759,Z1759⟩,⟨Z2435,Z6062,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3563,Z7131,(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z4563,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1925,Z5475,Z1925,Z1925⟩,⟨(R u49 Z2587 49),Z6366,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3795,Z7491,(R u16 Z362 16)⟩,⟨Z1347,Z4772,Z1347,Z1347⟩,⟨Z2152,(R Z5662 u96 96),Z2152,Z2152⟩,⟨(R Z2810 u39 39),Z6550,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z547 76),Z4028,(R Z7609 u104 104),(R u76 Z547 76)⟩,⟨(R u93 Z1497 93),Z5064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u76 Z2283 76),(R (R Z5811 u60 60) u124 124),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z2995 u124 124),Z6741,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3315 u96 96) u124 124),Z6948,(R u1 Z37 1)⟩,⟨Z979,Z4374,(R Z7802 u104 104),Z979⟩,⟨(R u103 Z1808 103),Z5272,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2491 49),Z6114,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z276,Z3644,Z7206,Z276⟩,⟨Z1193,Z4659,Z1193,Z1193⟩,⟨Z1957,(R (R Z5529 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2628,Z6400,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3830,Z7521,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1382,Z4809,Z1382,Z1382⟩,⟨Z2180,(R Z5719 u96 96),Z2180,Z2180⟩,⟨Z2840,Z6578,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z611 76),(R Z4147 u96 96),Z7699,(R u76 Z611 76)⟩,⟨(R u93 Z1533 93),Z5109,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2318 109),Z5865,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,Z6796,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,Z6995,(R u65 Z71 65)⟩,⟨(R u20 Z999 20),Z4455,Z7825,(R u20 Z999 20)⟩,⟨Z1831,Z5303,Z1831,Z1831⟩,⟨(R u113 Z2515 113),Z6193,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3712,Z7309,Z296⟩,⟨(R u24 Z1211 24),(R (R Z4700 u60 60) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5571,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2731,Z6438,Z2731,Z2731⟩⟩,⟨⟨(R Z483 u12 12),Z3875,(R Z7542 u104 104),(R Z483 u12 12)⟩,⟨Z1407,(R Z4853 u96 96),Z1407,Z1407⟩,⟨Z2215,(R (R (R Z5744 u60 60) u96 96) u124 124),Z2215,Z2215⟩,⟨Z2871,(R Z6620 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z714,Z4187,Z7731,Z714⟩,⟨(R u93 Z1590 93),Z5148,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2335 45),Z5976,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3169,Z6817,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,Z7085,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R Z4534 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R Z5443 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2550 113),Z6256,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3738,Z7343,(R u103 Z335 103)⟩,⟨(R u93 Z1292 93),(R (R Z4727 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u39 39),Z5608,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2772,Z6521,Z2772,Z2772⟩⟩,⟨⟨Z505,Z3990,Z7565,Z505⟩,⟨(R u29 Z1475 29),Z4875,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2242,Z5775,Z2242,Z2242⟩,⟨Z2952,Z6666,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z780 16),Z4220,Z7749,(R u16 Z780 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5191 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),Z6012,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3216,(R Z6848 u104 104),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3278,Z6870,(R u65 Z23 65)⟩,⟨Z883,Z4331,Z7777,Z883⟩,⟨Z1763,Z5256,Z1763,Z1763⟩,⟨(R u16 Z2454 16),(R Z6070 u104 104),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,Z7142,(R u65 Z232 65)⟩,⟨Z1146,(R (R Z4580 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1936,(R (R Z5491 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u49 Z2591 49),Z6374,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z3810,Z7495,(R u24 (R u16 Z367 16) 24)⟩,⟨Z1353,Z4777,Z1353,Z1353⟩,⟨Z2159,Z5673,Z2159,Z2159⟩,⟨Z2817,Z6557,Z2817,Z2817⟩⟩,⟨⟨Z557,(R (R Z4037 u60 60) u124 124),Z7620,Z557⟩,⟨(R u29 Z1501 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),Z5839,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,Z6754,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,Z6952,(R u1 Z42 1)⟩,⟨(R Z985 u84 84),Z4402,(R Z7806 u104 104),(R Z985 u84 84)⟩,⟨Z1819,Z5279,Z1819,Z1819⟩,⟨(R u49 Z2498 49),Z6131,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z284,Z3651,Z7221,Z284⟩,⟨(R Z1198 u88 88),Z4668,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1971 u104 104),(R Z5537 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2666,Z6412,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z434 65),Z3850,Z7525,(R u65 Z434 65)⟩,⟨Z1388,Z4817,Z1388,Z1388⟩,⟨Z2185,(R Z5724 u96 96),Z2185,Z2185⟩,⟨Z2846,Z6592,Z2846,Z2846⟩⟩,⟨⟨(R u76 Z615 76),Z4163,Z7704,(R u76 Z615 76)⟩,⟨(R Z1552 u96 96),Z5117,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2322 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3047 u124 124),Z6800,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R Z7009 u104 104),(R u1 Z91 1)⟩,⟨(R u20 Z1003 20),Z4487,Z7833,(R u20 Z1003 20)⟩,⟨Z1835,Z5308,Z1835,Z1835⟩,⟨(R u113 Z2519 113),(R Z6202 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3719,Z7313,Z300⟩,⟨(R u24 Z1215 24),Z4708,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5581 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2749,Z6494,Z2749,Z2749⟩⟩,⟨⟨Z491,Z3879,Z7546,Z491⟩,⟨Z1411,(R Z4857 u96 96),Z1411,Z1411⟩,⟨Z2223,(R Z5748 u96 96),Z2223,Z2223⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6628 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z720 u80 80),Z4198,Z7736,(R Z720 u80 80)⟩,⟨(R u93 Z1594 93),Z5161,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2356 109),Z5988,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3181,Z6832,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z7089,(R u65 Z129 65)⟩,⟨(R u24 Z1096 24),(R Z4539 u96 96),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1867 u104 104),(R Z5458 u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2554 113),Z6270,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3759,Z7353,(R u103 Z342 103)⟩,⟨Z1307,Z4751,Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,Z6534,Z2776,Z2776⟩⟩,⟨⟨Z531,(R Z4006 u96 96),Z7582,Z531⟩,⟨(R u93 Z1485 93),Z4890,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2253,(R (R Z5783 u60 60) u124 124),Z2253,Z2253⟩,⟨(R Z2969 u60 60),Z6676,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z787 16),Z4235,Z7755,(R u16 Z787 16)⟩,⟨Z1723,Z5217,Z1723,Z1723⟩,⟨(R u45 Z2395 45),Z6022,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3235,Z6852,Z3235,Z3235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3258,(R Z6857 u104 104),(R u1 Z6 1)⟩,⟨(R u16 (R Z799 u12 12) 16),(R (R Z4242 u60 60) u124 124),Z7761,(R u16 (R Z799 u12 12) 16)⟩,⟨Z1736,Z5231,Z1736,Z1736⟩,⟨(R u109 Z2412 109),Z6032,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z174,Z3471,Z7101,Z174⟩,⟨Z1127,(R (R (R Z4544 u60 60) u96 96) u124 124),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5463 u96 96),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2574,Z6292,Z2574,Z2574⟩⟩,⟨⟨Z347,Z3765,Z7364,Z347⟩,⟨Z1329,Z4759,Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,(R Z6540 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u76 Z539 76),Z4012,(R Z7589 u104 104),(R u76 Z539 76)⟩,⟨(R u93 Z1490 93),(R (R Z4898 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2269,Z5798,Z2269,Z2269⟩,⟨Z2982,Z6694,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3293,Z6877,(R u65 Z28 65)⟩,⟨(R Z931 u84 84),Z4351,Z7786,(R Z931 u84 84)⟩,⟨(R Z1788 u39 39),(R Z5263 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2482 u104 104),Z6080,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z262,Z3620,Z7162,Z262⟩,⟨(R u24 Z1155 24),Z4608,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1945,Z5501,Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6384,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3818,Z7513,(R u24 Z372 24)⟩,⟨Z1358,Z4799,Z1358,Z1358⟩,⟨Z2165,(R (R Z5705 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2822,Z6564,Z2822,Z2822⟩⟩,⟨⟨(R u76 Z595 76),Z4044,Z7690,(R u76 Z595 76)⟩,⟨(R u29 Z1506 29),Z5095,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2306 45),(R (R Z5851 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3023 u60 60),Z6769,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,Z6982,(R u65 Z64 65)⟩,⟨(R u20 Z992 20),Z4420,(R Z7811 u104 104),(R u20 Z992 20)⟩,⟨Z1824,Z5284,Z1824,Z1824⟩,⟨(R u113 Z2508 113),Z6150,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3677,(R Z7257 u104 104),Z289⟩,⟨(R u24 Z1204 24),(R (R Z4684 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1976 u104 104),Z5542,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6424,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3856,Z7533,(R u65 Z452 65)⟩,⟨Z1395,(R (R Z4835 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2197,(R Z5736 u96 96),Z2197,Z2197⟩,⟨(R u24 Z2856 24),(R Z6606 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4174,(R Z7710 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5138 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2328 109),Z5954,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6808,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3413,Z7017,(R u1 Z102 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z4515 u96 96),Z7844,(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1847,Z5422,Z1847,Z1847⟩,⟨(R u49 Z2525 49),Z6216,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z328,Z3727,Z7318,Z328⟩,⟨(R u24 (R u20 Z1220 20) 24),Z4715,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2044,(R (R Z5595 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2758,Z6506,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z498 76),Z3885,Z7551,(R u76 Z498 76)⟩,⟨(R u20 Z1418 20),Z4864,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2235,Z5754,Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z6644,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z750,(R Z4210 u96 96),(R Z7742 u104 104),Z750⟩,⟨(R u24 Z1624 24),(R (R Z5180 u60 60) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u109 Z2361 109),(R Z5998 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3199,Z6841,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3264,(R Z6861 u104 104),(R u1 Z13 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4248,(R Z7770 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z5237,Z1754,Z1754⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6050,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u76 Z185 76),Z3505,Z7127,(R u76 Z185 76)⟩,⟨Z1139,(R Z4552 u96 96),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5469,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2578 49),Z6360,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3774,Z7387,(R u16 Z358 16)⟩,⟨Z1342,Z4767,Z1342,Z1342⟩,⟨Z2138,(R Z5658 u96 96),Z2138,Z2138⟩,⟨Z2787,Z6544,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z544 76),Z4024,Z7603,(R u76 Z544 76)⟩,⟨(R u93 Z1494 93),Z5058,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u76 Z2277 76),Z5807,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z2992,(R Z6723 u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3312 u96 96) u124 124),(R Z6893 u104 104),(R u65 Z34 65)⟩,⟨Z936,Z4367,(R Z7797 u104 104),Z936⟩,⟨(R u103 Z1797 103),Z5268,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6092,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z269,Z3637,Z7202,Z269⟩,⟨Z1187,Z4616,Z1187,Z1187⟩,⟨Z1949,(R (R Z5507 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2616 113),Z6394,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3823,Z7517,(R (R Z401 u80 80) u104 104)⟩,⟨Z1369,Z4806,Z1369,Z1369⟩,⟨Z2177,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2177,Z2177⟩,⟨(R u103 Z2832 103),(R Z6570 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z605 76),Z4132,Z7695,(R u76 Z605 76)⟩,⟨(R u29 Z1510 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,Z6774,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,Z6992,(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4442,Z7818,(R u24 (R u20 Z996 20) 24)⟩,⟨Z1828,(R (R Z5300 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z6182,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3707,(R Z7270 u104 104),Z293⟩,⟨(R u24 (R u20 Z1208 20) 24),Z4696,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u103 Z2020 103),Z5555,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2708 113),Z6432,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,Z3868,(R Z7539 u104 104),Z477⟩,⟨Z1402,(R Z4849 u96 96),Z1402,Z1402⟩,⟨Z2210,(R Z5741 u96 96),Z2210,Z2210⟩,⟨(R u24 Z2860 24),(R Z6614 u104 104),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨Z671,(R (R Z4179 u60 60) u124 124),Z7720,Z671⟩,⟨(R u29 Z1567 29),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2332 45),Z5962,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6812,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3424,Z7054,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z4528 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z5434,Z1854,Z1854⟩,⟨(R u49 Z2530 49),Z6238,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z332,Z3733,(R Z7324 u104 104),Z332⟩,⟨(R u93 Z1281 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2049,(R Z5602 u96 96),Z2049,Z2049⟩,⟨Z2764,Z6514,Z2764,Z2764⟩⟩,⟨⟨Z502,Z3982,Z7555,Z502⟩,⟨(R u29 Z1471 29),Z4872,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2239,Z5770,Z2239,Z2239⟩,⟨(R u113 Z2939 113),Z6658,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z774 u80 80),Z4215,(R Z7746 u104 104),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5188,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2365 109),Z6006,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3208,Z6845,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3272,Z6866,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4320,(R Z7774 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1760,Z5249,Z1760,Z1760⟩,⟨(R u16 Z2442 16),Z6064,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3566,Z7132,(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z4566,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1930,Z5476,Z1930,Z1930⟩,⟨(R u49 Z2588 49),Z6368,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3797,Z7492,(R u24 Z363 24)⟩,⟨Z1348,(R Z4773 u96 96),Z1348,Z1348⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨(R Z2811 u39 39),Z6552,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u76 Z548 76),Z4030,(R Z7610 u104 104),(R u76 Z548 76)⟩,⟨(R u93 Z1498 93),Z5066,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u76 Z2286 76),Z5812,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z2996 u124 124),Z6742,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3316 u96 96) u124 124),Z6949,(R u1 Z38 1)⟩,⟨Z980,(R Z4378 u96 96),(R Z7803 u104 104),Z980⟩,⟨(R u103 Z1809 103),Z5273,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2492 49),Z6120,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z277,Z3645,(R Z7207 u104 104),Z277⟩,⟨(R Z1195 u88 88),(R (R Z4662 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,(R Z5533 u96 96),Z1967,Z1967⟩,⟨(R u20 Z2647 20),Z6406,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3843,Z7522,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1383,(R (R Z4810 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2182,(R Z5720 u96 96),Z2182,Z2182⟩,⟨Z2841,Z6580,Z2841,Z2841⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4148 u96 96),Z7700,(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1534 93),Z5111,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2319 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3044,Z6797,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z88,Z3372,(R Z7001 u104 104),Z88⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4458 u60 60) u124 124),Z7826,(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1832,(R (R Z5304 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z6194,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z297,Z3715,Z7310,Z297⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4703,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5574 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2734,Z6440,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z486 76),Z3876,(R Z7543 u104 104),(R u76 Z486 76)⟩,⟨Z1408,(R Z4854 u96 96),Z1408,Z1408⟩,⟨Z2217,(R Z5745 u96 96),Z2217,Z2217⟩,⟨Z2877,(R Z6622 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z715,Z4188,(R Z7733 u104 104),Z715⟩,⟨(R u93 Z1591 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2336 45),Z5978,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3176,Z6829,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,Z7086,(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R Z4535 u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1864,(R (R Z5451 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z6258,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3739,Z7344,(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),(R (R Z4728 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2054 u39 39),(R (R Z5614 u60 60) u124 124),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2773,Z6524,Z2773,Z2773⟩⟩,⟨⟨Z510,Z3991,Z7578,Z510⟩,⟨(R u29 Z1477 29),Z4885,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,(R (R Z5776 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2963,Z6668,Z2963,Z2963⟩⟩,⟨⟨(R u16 Z781 16),Z4227,Z7751,(R u16 Z781 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5208,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2385 45),Z6014,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3228,Z6849,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3279,Z6871,(R u65 Z24 65)⟩,⟨(R u20 Z894 20),Z4334,Z7779,(R u20 Z894 20)⟩,⟨Z1765,(R Z5258 u96 96),Z1765,Z1765⟩,⟨(R u16 Z2455 16),(R Z6072 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,(R Z7145 u104 104),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z4595,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,(R (R Z5496 u60 60) u124 124),Z1937,Z1937⟩,⟨(R u113 Z2602 113),Z6376,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3811,Z7496,(R u16 Z368 16)⟩,⟨Z1354,Z4778,Z1354,Z1354⟩,⟨Z2160,(R (R Z5677 u60 60) u124 124),Z2160,Z2160⟩,⟨Z2818,Z6558,Z2818,Z2818⟩⟩,⟨⟨Z558,(R (R Z4038 u60 60) u124 124),Z7622,Z558⟩,⟨(R u29 Z1502 29),Z5071,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2299 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3016,Z6755,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,Z6953,(R u1 Z44 1)⟩,⟨(R Z986 u84 84),Z4403,(R Z7807 u104 104),(R Z986 u84 84)⟩,⟨Z1820,Z5280,Z1820,Z1820⟩,⟨(R u49 Z2499 49),Z6132,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z285,Z3671,(R Z7240 u104 104),Z285⟩,⟨(R Z1199 u88 88),Z4671,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1972 u104 104),(R Z5538 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2675 u124 124),Z6416,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3852,Z7528,(R u65 Z440 65)⟩,⟨Z1390,Z4822,Z1390,Z1390⟩,⟨Z2186,(R Z5732 u96 96),Z2186,Z2186⟩,⟨(R u24 Z2847 24),Z6596,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4164,(R Z7705 u104 104),(R (R u76 Z616 76) u80 80)⟩,⟨Z1553,Z5120,Z1553,Z1553⟩,⟨(R u109 Z2323 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3048 u124 124),Z6801,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,(R Z7010 u104 104),(R u1 Z92 1)⟩,⟨(R u20 Z1004 20),Z4495,Z7835,(R u20 Z1004 20)⟩,⟨Z1836,(R (R Z5310 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u113 Z2521 113),(R Z6204 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z321,Z3722,Z7314,Z321⟩,⟨(R u24 Z1216 24),(R (R Z4709 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2029 103),(R (R Z5584 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2750,Z6496,Z2750,Z2750⟩⟩,⟨⟨Z492,Z3880,Z7547,Z492⟩,⟨Z1412,(R Z4858 u96 96),Z1412,Z1412⟩,⟨Z2224,(R Z5749 u96 96),Z2224,Z2224⟩,⟨(R (R Z2891 u88 88) u104 104),Z6630,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z721 u80 80),Z4200,Z7738,(R Z721 u80 80)⟩,⟨(R u93 Z1595 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2357 109),Z5990,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3182,Z6833,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z7090,(R u65 Z130 65)⟩,⟨(R u24 Z1107 24),(R Z4540 u96 96),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1869 u104 104),(R Z5459 u96 96),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2555 113),Z6272,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3760,(R Z7354 u104 104),Z343⟩,⟨Z1321,Z4753,Z1321,Z1321⟩,⟨(R u109 Z2110 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2778,Z6535,Z2778,Z2778⟩⟩,⟨⟨(R Z533 u12 12),(R Z4007 u96 96),Z7583,(R Z533 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z4891 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2264 u12 12),(R (R Z5786 u60 60) u124 124),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z2970 u60 60),Z6680,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z791 16),Z4236,Z7756,(R u16 Z791 16)⟩,⟨Z1726,Z5218,Z1726,Z1726⟩,⟨(R u45 Z2398 45),Z6024,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,Z6853,Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33842 ok33842)
