import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s35238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513900345131196) (lf 57349) (lf 57349)) (node (lf 6510092317) (lf 138551887888451) (lf 6510092317) (lf 6510092317)) (node (lf 516139) (lf 1135023667752697940) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 6124994647185017716744) (lf 15101305037) (lf 15101305037))) (node (node (lf 1188963496369373188) (lf 3244301) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101716168335497) (lf 105564659515436) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362575929) (lf 1071941932861472780) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 9076626836764408348708) (lf 7315693605) (lf 7315693605))) (node (node (lf 7748434236364146507923) (lf 3408193) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452239) (lf 6641530511643681980440) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162629) (lf 1130531059885998102) (lf 59928820162629) (lf 59928820162629)) (lf 13429788191944845590572)) (node (node (lf 31337759301653) (lf 3441021) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772698647) (lf 9372080983420424912926) (lf 31339772698647) (lf 31339772698647)) (node (lf 990909030104334484) (lf 1071957876786708536) (lf 990909030104334484) (lf 990909030104334484)) (lf 16443662517))) (node (node (node (lf 1335435) (lf 9445881521099734106302) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 112160387203096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2056363) (lf 138005219033115) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 9445777875628221857800) (lf 1040479) (lf 1040479))) (node (node (lf 900812294652502148) (lf 3522845) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7181017131) (lf 138550143057966) (lf 7181017131) (lf 7181017131)) (node (lf 11953940565911115702338) (lf 882790748645785614) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986815079) (lf 8707691956389057855526) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321931657349) (lf 3457357) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1130504672546062372) (lf 130306155323533) (lf 130306155323533)) (lf 9298226494919463764140)) (node (node (lf 84122774184073) (lf 13087522846) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 963880282695057448) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068487) (lf 1107993270875504708) (lf 135804653068487) (lf 135804653068487)) (lf 13798700558169410289718))) (node (node (node (lf 10000343173) (lf 17249067201) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 117658213859356) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559197) (lf 1130511267736879112) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 7674584203072756809742) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9887797121271134789636) (lf 3375405) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11068532857727317475340) (lf 123157516910646) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12027736550504384708614) (lf 738675560972320788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 9445795916415010439224) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638464533) (lf 6715398554930970476572) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407054862) (lf 1130537657895387172) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1958121)) (node (node (lf 1269907) (lf 14228676692) (lf 1269907) (lf 1269907)) (node (lf 35737953558581) (lf 9298113870836938735660) (lf 35737953558581) (lf 35737953558581)) (node (lf 189122443116568) (lf 1130534362313244752) (lf 189122443116568) (lf 189122443116568)) (lf 16577896681))) (node (node (node (lf 4764852231) (lf 3260675) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 139648580960286) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341879) (lf 1130481581190922252) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 9445480644649884631060) (lf 1990887) (lf 1990887))) (node (node (lf 96217938911371) (lf 3408183) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 116561923440716) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 1098963531162615828) (lf 128106595131529) (lf 128106595131529)) (lf 15638241449)) (node (node (lf 118207768879239) (lf 3424627) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973625493) (lf 7527028273677414498334) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 1130533259983028262) (lf 16309215443) (lf 16309215443)) (lf 16443662547)) (node (node (lf 86441664369572064459407374) (lf 954855485616750627) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288719529) (lf 9298113876334496874550) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 1130537662727225452) (lf 1728667) (lf 1728667)) (lf 1024123)))) (node (node (node (node (lf 548871) (lf 2089087) (lf 548871) (lf 548871)) (node (lf 1297089473536049176) (lf 963886874261880867) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1548467) (lf 1144052857240010876) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 7674584199774221926408) (lf 16980353237) (lf 16980353237))) (node (node (lf 1188972293469052932) (lf 3178773) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11342749833) (lf 117659287601196) (lf 11342749833) (lf 11342749833)) (node (lf 12953559225) (lf 1107970729880502284) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 8707755005684329529380) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3178821) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959233624260750) (lf 6641539518842936737816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 1130534358420930582) (lf 59928551661581) (lf 59928551661581)) (lf 15906726061)) (node (node (lf 31337759301641) (lf 3359103) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424633258023) (lf 8264925063722461151272) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653250196) (lf 1153022668266995739) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16443547861))) (node (node (node (lf 1089541) (lf 2105473) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 138548666662936) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575925) (lf 1130481580922486792) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 8559955859918876213260) (lf 17114603743) (lf 17114603743))) (node (node (lf 5033287691) (lf 3522847) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 13423247412) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 1044920335231418382) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 9445669805729839185958) (lf 7449927751) (lf 7449927751))) (node (node (lf 117108257235077) (lf 3457359) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170899) (lf 963880281621315608) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1130512369127571492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449960495)) (node (node (lf 828746454143238280) (lf 13087637548) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669463) (lf 7822338313941447966760) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 1044943975603830854) (lf 999917328870719638) (lf 999917328870719638)) (lf 16577880247))) (node (node (node (lf 11074117765) (lf 17249050817) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 92369580261406) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091061) (lf 1130517864806744072) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 8781397854696597929998) (lf 942181) (lf 942181))) (node (node (lf 112710479093893) (lf 3506477) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234469) (lf 112163071557696) (lf 11611234469) (lf 11611234469)) (node (lf 963880284776317062) (lf 828747553519894548) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 9076861042636729712710) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 3178857) (lf 47832447049751) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 900818891990007836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 1153059504323035172) (lf 6510223437) (lf 6510223437)) (lf 17248919785)) (node (node (lf 4093878293) (lf 15033983072) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558553) (lf 963880283097710638) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 1062977065811017832) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577798329))) (node (node (node (lf 9597689991) (lf 3326211) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 100066832859176) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 1130493675819008012) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 9445471638550141501462) (lf 1925315) (lf 1925315))) (node (node (lf 95667109314694) (lf 3522871) (lf 95667109314694) (lf 95667109314694)) (node (lf 61026049777679) (lf 139651667968076) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 1153059503249293332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449976939)) (node (node (lf 100615985488007) (lf 3162487) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702859460773) (lf 7084324430306089467934) (lf 134702859460773) (lf 134702859460773)) (node (lf 5704933445) (lf 1130538757541249062) (lf 5704933445) (lf 5704933445)) (lf 9224480056519836713138)) (node (node (lf 999886538786652302) (lf 1008898686447255592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12416639145) (lf 1144024269400817728) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 1130538762238869612) (lf 1810525) (lf 1810525)) (lf 2089211)))) (node (node (node (node (lf 1204357) (lf 115457138711704186634747966) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 86871619387416) (lf 352291) (lf 352291)) (node (lf 1564851) (lf 9372081013107238862932) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 7305658325498614562824) (lf 16980353181) (lf 16980353181))) (node (node (lf 110511187370117) (lf 3162391) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447385737) (lf 98967723868206) (lf 128104447385737) (lf 128104447385737)) (node (lf 581699) (lf 698140415144149006) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9002947946860493013028) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371656237074) (lf 3293509) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953444521) (lf 7084306412609045069848) (lf 12953444521) (lf 12953444521)) (node (lf 100344827939109294114947084) (lf 1130538756467507222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980484325)) (node (node (lf 204821) (lf 3473791) (lf 204821) (lf 204821)) (node (lf 93694038668630720082395158) (lf 900819992306958376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376054855) (lf 1130517868833275972) (lf 6376054855) (lf 6376054855)) (lf 9298262528114529304756))) (node (node (node (lf 4630585349) (lf 70926889394241) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 94568469331996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 1130485978969063432) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 9445480640251838119948) (lf 17114587295) (lf 17114587295))) (node (node (lf 11476787339) (lf 3260709) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 123157382692916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111478853765) (lf 1071941932995690510) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 9445795906519405789222) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136348821) (lf 3277145) (lf 117110136348821) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 8265096191712208519192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 1130517866685792292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040943791)) (node (node (lf 101165338640520) (lf 12215148598) (lf 101165338640520) (lf 101165338640520)) (node (lf 135801968320663) (lf 9371909852132142661672) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1130534361642156102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781975))) (node (node (node (lf 13221798021) (lf 2105569) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 100066161770526) (lf 127005875364007) (lf 127005875364007)) (node (lf 9298023808193998979228) (lf 1130533257969762312) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843843) (lf 9445561706144642564110) (lf 843843) (lf 843843))) (node (node (lf 918828891447050372) (lf 3506479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12684992677) (lf 138551351017536) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614661) (lf 1130512368053829652) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760168) (lf 9076870070726705397868) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 84023517546408279848181766) (lf 3309929) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93091568025198314593222676) (lf 900819991501651996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206729) (lf 1130511269750145062) (lf 15101206729) (lf 15101206729)) (lf 2105577)) (node (node (lf 846763051944411276) (lf 17047249022) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 31339638497305) (lf 963880283500363828) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056413) (lf 1099005862830047336) (lf 2056413) (lf 2056413)) (lf 17248886969))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 116559507521576) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819292335) (lf 882790748511567884) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 9076861016248450646038) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1204243) (lf 3309881) (lf 1204243) (lf 1204243)) (node (lf 11142328850567594852366) (lf 139652204838996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630859) (lf 1130494776001740822) (lf 630859) (lf 630859)) (lf 16040943819)) (node (node (lf 6715326495144419672198) (lf 3309943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 7822239229252087496734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433429) (lf 891813891691561016) (lf 7852433429) (lf 7852433429)) (lf 68727329169461)) (node (node (lf 2080612377) (lf 109963242799139) (lf 2080612377) (lf 2080612377)) (node (lf 101716973658265) (lf 8265105220901695832128) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 1153052356893474926) (lf 6510321693) (lf 6510321693)) (lf 70926889558125)))) (node (node (node (node (lf 1204359) (lf 141304358887615) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 98966247473176) (lf 1400995) (lf 1400995)) (node (lf 1466539) (lf 138002668584987) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 8560117987306438590472) (lf 6510338079) (lf 6510338079))) (node (node (lf 900803497552822404) (lf 3391773) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128105521160329) (lf 112161863598126) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728707) (lf 747682759824424974) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 9076861023945032040484) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190675) (lf 3260743) (lf 99516071190675) (lf 99516071190675)) (node (lf 1417385) (lf 8264898033328603856920) (lf 1417385) (lf 1417385)) (node (lf 112713566560397) (lf 747687706351681572) (lf 112713566560397) (lf 112713566560397)) (lf 16980484269)) (node (node (lf 3825410057) (lf 13087473688) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730989123407757334) (lf 900825489865179176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667543) (lf 1130533261996294212) (lf 7986667543) (lf 7986667543)) (lf 69826975031351))) (node (node (node (lf 2483200005) (lf 141304359002305) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 105563585773596) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107757) (lf 1130494775062216712) (lf 8389107757) (lf 8389107757)) (node (lf 1056865) (lf 9076861010750892507148) (lf 1056865) (lf 1056865))) (node (node (lf 42333143932939) (lf 3211559) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538124849165) (lf 13423263798) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412634141899923931268) (lf 1152999578523361294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 9445669815625443835960) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230218758660702340) (lf 3440987) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864371) (lf 900812294920142876) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449698375) (lf 1130533259848810532) (lf 7449698375) (lf 7449698375)) (lf 1144045712696983726)) (node (node (lf 253979) (lf 1638595) (lf 253979) (lf 253979)) (node (lf 9076626847213796245654) (lf 900818893063749676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510256153) (lf 1044949473161969744) (lf 6510256153) (lf 6510256153)) (lf 140204310192311))) (node (node (node (lf 2617319431) (lf 3162371) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 116558836432926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592287) (lf 1130537656016338952) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 6125057704176870785044) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3424565) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 14362935382) (lf 15906218125) (lf 15906218125)) (node (lf 114912455614601) (lf 1062934734143586324) (lf 114912455614601) (lf 114912455614601)) (lf 15638257865)) (node (node (lf 87421443301511) (lf 3162479) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322573477) (lf 963880281889751068) (lf 134702322573477) (lf 134702322573477)) (node (lf 7718232147) (lf 1130517866820010022) (lf 7718232147) (lf 7718232147)) (lf 7986913395)) (node (node (lf 8117414155484147122316) (lf 819747502097350696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288719541) (lf 900825490804703286) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 1153059508886437992) (lf 2056415) (lf 2056415)) (lf 135256306679992))) (node (node (node (lf 13355901063) (lf 3260681) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325167) (lf 1044920335097200652) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 9445480653445977653284) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3473723) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 138553498501216) (lf 12819226791) (lf 12819226791)) (node (lf 1053954476615417994) (lf 891797948437413910) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 68726792478797)) (node (node (lf 7896026205551489900678) (lf 3219847) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 7896161313535881281566) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1044936279022436408) (lf 134705007206597) (lf 134705007206597)) (lf 13724904574675183108148)) (node (node (lf 6509813785) (lf 109964048228416) (lf 6509813785) (lf 6509813785)) (node (lf 12953526425) (lf 954875284611039308) (lf 12953526425) (lf 12953526425)) (node (lf 8389369933) (lf 1153059509825962102) (lf 8389369933) (lf 8389369933)) (lf 114852675792889672121417788))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345000124) (lf 155653) (lf 155653)) (node (lf 6510092313) (lf 138551888470140) (lf 6510092313) (lf 6510092313)) (node (lf 417835) (lf 1135024767264325718) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 7305586267904576503816) (lf 16980386013) (lf 16980386013))) (node (node (lf 1188972292462395396) (lf 3162383) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128105521160359) (lf 13423181868) (lf 128105521160359) (lf 128105521160359)) (node (lf 8657575993) (lf 1130534357749841932) (lf 8657575993) (lf 8657575993)) (node (lf 7852564549) (lf 9445561718239270469668) (lf 7852564549) (lf 7852564549))) (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (node (lf 131403384971407) (lf 7084252369413516525592) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 1062934734277804054) (lf 44535388872717) (lf 44535388872717)) (lf 13429720636300764741676)) (node (node (lf 1677910037) (lf 3473789) (lf 1677910037) (lf 1677910037)) (node (lf 65424767508519) (lf 900814494748737576) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 1130534360702631992) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980549861))) (node (node (node (lf 1597579) (lf 9445881521099733975230) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 116558433779736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056347) (lf 698134917183275016) (lf 2056347) (lf 2056347)) (node (lf 778271) (lf 9076861008551869251592) (lf 778271) (lf 778271))) (node (node (lf 1138699) (lf 3359007) (lf 1138699) (lf 1138699)) (node (lf 7181033515) (lf 139649654702126) (lf 7181033515) (lf 7181033515)) (node (lf 11953868503918561476612) (lf 1130511268139532302) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 9445561719338782097446) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339658901) (lf 3490125) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 7896071238244798824472) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 882795697320525860) (lf 130306960629957) (lf 130306960629957)) (lf 1957999)) (node (node (lf 101715094462613) (lf 11275624488) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 1008916278968844328) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1130538759554515012) (lf 122609976533143) (lf 122609976533143)) (lf 13798732086115580952630))) (node (node (node (lf 11074084997) (lf 141304358772929) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 123155772080156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980123837) (lf 891797947497889800) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668560) (lf 8781388847497343172622) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95118293049483) (lf 3391789) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865973856059404) (lf 138550679928886) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127008023060679) (lf 1130493676355878932) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 9445804923614265196600) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (node (lf 64325255864357) (lf 900815593455075356) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407022094) (lf 1130538757407031332) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 17248936145)) (node (node (lf 1269899) (lf 14362632278) (lf 1269899) (lf 1269899)) (node (lf 31339772813353) (lf 7084369475098456277038) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 1130537660848177232) (lf 761931) (lf 761931)) (lf 16577896633))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 94569274638376) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228243487) (lf 698139315498287116) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 9445561709443177447444) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911367) (lf 3424567) (lf 96217938911367) (lf 96217938911367)) (node (lf 25841409253391) (lf 117661435084876) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 1130537656821645332) (lf 128107132035209) (lf 128107132035209)) (lf 1908937)) (node (node (lf 118209782161559) (lf 3195253) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025317) (lf 8264898036627138740254) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1130534359494672422) (lf 14430134419) (lf 14430134419)) (lf 16443662515)) (node (node (lf 105014031999119) (lf 954870334661230632) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288719513) (lf 9372080996614564446262) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 1108015258624950299) (lf 2056395) (lf 2056395)) (lf 1040507)))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023792239) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297089473536032792) (lf 963886881576763476) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1548459) (lf 8265096220299510841420) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 8560027915313891016712) (lf 14832803997) (lf 14832803997))) (node (node (lf 92919001325703) (lf 3195157) (lf 92919001325703) (lf 92919001325703)) (node (lf 15637749925) (lf 123156845821996) (lf 15637749925) (lf 15637749925)) (node (lf 17248559289) (lf 1153059502712422412) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 8560226089090658467876) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801187861) (lf 3195205) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745468585) (lf 6715326495137909162008) (lf 11745468585) (lf 11745468585)) (node (lf 100344827939109294114947140) (lf 1098963531296833558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639757)) (node (node (lf 1677910025) (lf 3383707) (lf 1677910025) (lf 1677910025)) (node (lf 34638307581975) (lf 900818892795314216) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1153022670079524920) (lf 1761367) (lf 1761367)) (lf 16443547829))) (node (node (node (lf 872488965) (lf 70927023841377) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575917) (lf 698139315229851656) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 6789140486433576091660) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 3244321) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 112162266251316) (lf 11745452171) (lf 11745452171)) (node (lf 117111747322053) (lf 1130531059349127182) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 8707908129171172032550) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136316053) (lf 3244369) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308936883) (lf 1008916277895102488) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 936838887815544859) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735087)) (node (node (lf 84122707067016) (lf 11678277678) (lf 84122707067016) (lf 84122707067016)) (node (lf 100617327796375) (lf 7896161319033439420456) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 1130531063107223622) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114783975))) (node (node (node (lf 13221601413) (lf 17249050849) (lf 13221601413) (lf 13221601413)) (node (lf 127005338443943) (lf 94568603549726) (lf 127005338443943) (lf 127005338443943)) (node (lf 12684992669) (lf 1044920334828765192) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 9445480641351349747726) (lf 827459) (lf 827459))) (node (node (lf 112711552966797) (lf 3359023) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234445) (lf 116561118134336) (lf 11611234445) (lf 11611234445)) (node (lf 1035937878814244998) (lf 1130504671472320532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 197919140266084) (lf 9076861048134287851600) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 84022336846697872777953286) (lf 3211625) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337380) (lf 7527082315773431414812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 184724396580940) (lf 828753601303609382) (lf 184724396580940) (lf 184724396580940)) (lf 1941737)) (node (node (lf 6241361941) (lf 16912769148) (lf 6241361941) (lf 6241361941)) (node (lf 31339772715033) (lf 1008916279371497518) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037)) (lf 17248985321))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 105564391079976) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575599) (lf 747682759690207244) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 7305658333195195957270) (lf 1925283) (lf 1925283))) (node (node (lf 95668115988618) (lf 3178809) (lf 95668115988618) (lf 95668115988618)) (node (lf 11142112669538808283150) (lf 117661971955796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044945627757707400) (lf 738675561106538518) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7449960491)) (node (node (lf 118208171532423) (lf 3211639) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322458773) (lf 8264916051025648255006) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820741) (lf 1153059504457252902) (lf 6241820741) (lf 6241820741)) (lf 2007157)) (node (node (lf 999903581552459926) (lf 109964250415148) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416639129) (lf 7896161332227578953792) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 1153059509154873452) (lf 6510321749) (lf 6510321749)) (lf 2056435)))) (node (node (node (node (lf 1335429) (lf 115457138711704186634616894) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 92369177608216) (lf 417827) (lf 417827)) (node (lf 1564843) (lf 9372081019704308629600) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 8560036922513145774088) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261111941) (lf 3277079) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524425) (lf 100067235512366) (lf 12416524425) (lf 12416524425)) (node (lf 1614019) (lf 1130485979371716622) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 9076734923155465437220) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840614172431630340) (lf 3342661) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1433769) (lf 900812294651707416) (lf 1433769) (lf 1433769)) (node (lf 100344827939109294114897932) (lf 1153003976569085974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906676941)) (node (node (lf 31337759285257) (lf 3506559) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 7527091329569755938856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054807) (lf 1044942876092203076) (lf 6376054807) (lf 6376054807)) (lf 2023543))) (node (node (node (lf 1409392645) (lf 17249067261) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 95667980976156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094074909) (lf 738675560167014408) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 9445561705045130936332) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3309861) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 1130534357884059662) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040927463) (lf 9445615772429915291704) (lf 16040927463) (lf 16040927463))) (node (node (lf 6641530511650192507012) (lf 3342681) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 9372080980121890029592) (lf 1482805) (lf 1482805)) (node (lf 7449747527) (lf 1044925283906158628) (lf 7449747527) (lf 7449747527)) (lf 17114718439)) (node (node (lf 101165338624136) (lf 12886237248) (lf 101165338624136) (lf 101165338624136)) (node (lf 7010591510958326464662) (lf 9371954888128416448552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 1130537660177088582) (lf 6510272597) (lf 6510272597)) (lf 16577781943))) (node (node (node (lf 1105927) (lf 2105537) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 105563719991326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564735) (lf 1071941932593037320) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 8781695092272004923406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828892453707914) (lf 3522863) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11611185293) (lf 139650862661696) (lf 11611185293) (lf 11611185293)) (node (lf 128106595147973) (lf 1130517865612050452) (lf 128106595147973) (lf 128106595147973)) (node (lf 197919140266024) (lf 9076897092324469669996) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 87421443301523) (lf 3342697) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740197) (lf 9297978754052024352796) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 891803996086911014) (lf 123159329734856) (lf 123159329734856)) (lf 1908945)) (node (node (lf 990878240020267148) (lf 963856087935901724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11511025036863824265240) (lf 1008916279774150708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810587) (lf 1130537662458789992) (lf 1810587) (lf 1810587)) (lf 140753999134952))) (node (node (node (lf 11208351879) (lf 3178761) (lf 11208351879) (lf 11208351879)) (node (lf 11342766245) (lf 117659019165736) (lf 11342766245) (lf 11342766245)) (node (lf 12819292319) (lf 1130511268005314572) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 6789149506826970382372) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 11142328850567594819598) (lf 123159664394326) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772262603) (lf 1130504671606538262) (lf 15772262603) (lf 15772262603)) (lf 16040943787)) (node (node (lf 7895918115861830975622) (lf 3342711) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 8264961087021922041886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 1130512370469748792) (lf 64327135043605) (lf 64327135043605)) (lf 13724936101522781798484)) (node (node (lf 4362330141) (lf 109963243708468) (lf 4362330141) (lf 4362330141)) (node (lf 12416622761) (lf 9298167925027583557696) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 1153059509289091182) (lf 6241820749) (lf 6241820749)) (lf 68727329366077)))) (node (node (node (node (lf 1335431) (lf 140204310388959) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 1466523) (lf 129752774959212) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 8707691939896383438856) (lf 778327) (lf 778327))) (node (node (lf 900812293645844612) (lf 3440925) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8560118005452542083208) (lf 116559910174766) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 1130494775464869902) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 9445831934216913190948) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235091) (lf 3293511) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581229) (lf 900818891721572376) (lf 1581229) (lf 1581229)) (node (lf 130306155323589) (lf 1130494776941264932) (lf 130306155323589) (lf 130306155323589)) (lf 15906480301)) (node (node (lf 204809) (lf 10940022812) (lf 204809) (lf 204809)) (node (lf 93696104730988573316399126) (lf 7822284270745919422504) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003799) (lf 1130534361507938372) (lf 65426781003799) (lf 65426781003799)) (lf 13798732086116386390102))) (node (node (node (lf 4630683653) (lf 2105599) (lf 4630683653) (lf 4630683653)) (node (lf 30239724199943) (lf 13423050780) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389107741) (lf 828747552714588168) (lf 8389107741) (lf 8389107741)) (node (lf 8657838161) (lf 9445795892225754628108) (lf 8657838161) (lf 8657838161))) (node (node (lf 42334217674763) (lf 3260711) (lf 42334217674763) (lf 42334217674763)) (node (lf 59926403915789) (lf 112162400469046) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670170696942895236) (lf 1153059502846640142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 8707908139066776682552) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230220957683957892) (lf 3473755) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 7527028272577902870556) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449665551) (lf 1071946881670430756) (lf 7449665551) (lf 7449665551)) (lf 16040960233)) (node (node (lf 221203) (lf 13691543628) (lf 221203) (lf 221203)) (node (lf 9076653869361651826838) (lf 9371765739143089799212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 189122443133012) (lf 1130531063778312272) (lf 189122443133012) (lf 189122443133012)) (lf 135805189939383))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 117658348077086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523358271) (lf 1107970729612066824) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 6789140490831622602772) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750411) (lf 3473717) (lf 25840603750411) (lf 25840603750411)) (node (lf 103915460010125) (lf 15034024032) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 1130533258775068692) (lf 128106595147913) (lf 128106595147913)) (lf 15638257865)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573461) (lf 1008916278163537948) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 1044926383417786406) (lf 14430150867) (lf 14430150867)) (lf 7986896947)) (node (node (lf 1302559) (lf 109962438402088) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 963880283634581558) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826971) (lf 1071986464089030764) (lf 1826971) (lf 1826971)) (lf 140753999036600))) (node (node (node (lf 13356032135) (lf 3293449) (lf 13356032135) (lf 13356032135)) (node (lf 12416524455) (lf 95669054717996) (lf 12416524455) (lf 12416524455)) (node (lf 17114325151) (lf 1130531059214909452) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 7674674287159932289060) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161191059) (lf 3506491) (lf 14161191059) (lf 14161191059)) (node (lf 11745419407) (lf 139653010145376) (lf 11745419407) (lf 11745419407)) (node (lf 1679437) (lf 1130512368188047382) (lf 1679437) (lf 1679437)) (lf 68726792478765)) (node (node (lf 7896026205551422750854) (lf 3375485) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772796967) (lf 8265096195010743402526) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 1130531062167699512) (lf 121510330671253) (lf 121510330671253)) (lf 13724936101521842143284)) (node (node (lf 6510092319) (lf 112163609403468) (lf 6510092319) (lf 6510092319)) (node (lf 12416524441) (lf 1144026468960944204) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 6051171642093026263048) (lf 6241755165) (lf 6241755165)) (lf 114852565098911132447113276))))) (node (node (node (node (node (lf 286725) (lf 9445872513899808129212) (lf 286725) (lf 286725)) (node (lf 1297071879068287000) (lf 139651399532611) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 94905178124558540946620442) (lf 1144031966519083094) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 6125057697579801018376) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740061028098481635332) (lf 3424531) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 112161729380396) (lf 128104447402121) (lf 128104447402121)) (node (lf 11806492703664705601592) (lf 1098963530625744908) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 7674728330355460833316) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004497941) (lf 3522881) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 900805697581842456) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 1130533258909286422) (lf 59928820162573) (lf 59928820162573)) (lf 16980484331)) (node (node (lf 1677910025) (lf 3506557) (lf 1677910025) (lf 1677910025)) (node (lf 65424767508503) (lf 7822194198753371848744) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098995421161226388) (lf 1130537659237564472) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980549845))) (node (node (node (lf 1597587) (lf 9445881521099197104318) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 117657945423896) (lf 99517145063557) (lf 99517145063557)) (node (lf 9224227824150015983770) (lf 1130480481410842632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 8781289767206029213708) (lf 8523603999) (lf 8523603999))) (node (node (lf 1006739467) (lf 3408159) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 100067638165556) (lf 11745468587) (lf 11745468587)) (node (lf 11953940561512599404548) (lf 1130512367651176462) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 9445615762534310641702) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525703317) (lf 3359055) (lf 117108525703317) (lf 117108525703317)) (node (lf 7717969971) (lf 8265006119719660945432) (lf 7717969971) (lf 7717969971)) (node (lf 130305886822541) (lf 1130511269615927332) (lf 130305886822541) (lf 130305886822541)) (lf 8523735147)) (node (node (lf 101715094462601) (lf 13087604776) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 1135017068535447592) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1153059506470518852) (lf 135804116066455) (lf 135804116066455)) (lf 17114783987))) (node (node (node (lf 13221568645) (lf 2105597) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 138548935098396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058221) (lf 1130512367248523272) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652176) (lf 9445471634152094990350) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112710479093899) (lf 3440941) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238057828838834188) (lf 139650191573046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118210990497927) (lf 747682760227078164) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 9445831945212029468728) (lf 15503777959) (lf 15503777959))) (node (node (lf 30238650327059) (lf 3162467) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864341) (lf 9297942725255005323292) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879004368910) (lf 1153011673150554139) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 2105583)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (node (lf 31339772813337) (lf 8264961095818015064110) (lf 31339772813337) (lf 31339772813337)) (node (lf 761883) (lf 1130538760359821392) (lf 761883) (lf 761883)) (lf 17249001705))) (node (node (node (lf 4764917767) (lf 3293443) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 95668786282536) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341871) (lf 1130484879725854732) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 9076861015148939018260) (lf 1892515) (lf 1892515))) (node (node (lf 783713206178758790) (lf 3473719) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049810471) (lf 123158993305676) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249747652) (lf 1107970730417373204) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1908905)) (node (node (lf 100615985488019) (lf 3277173) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025301) (lf 9297915704756752678942) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 1098969578946330662) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880275)) (node (node (lf 122606218043535) (lf 963862685005709347) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953526455) (lf 954873085050912832) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 1108015261108060268) (lf 1663131) (lf 1663131)) (lf 1007731)))) (node (node (node (node (lf 1106053) (lf 69826975227999) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 1144031961552699427) (lf 303139) (lf 303139)) (node (lf 1548443) (lf 9298113888429124780108) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 9445471630853560107016) (lf 16980353229) (lf 16980353229))) (node (node (lf 110511187370119) (lf 3277077) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168319113) (lf 138550008840236) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231151800) (lf 698139315632504846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 8707800041680603316260) (lf 15638241477) (lf 15638241477))) (node (node (lf 83417800140907063963435012) (lf 3227973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953444525) (lf 7895918115857467949080) (lf 12953444525) (lf 12953444525)) (node (lf 100344237589254090412032012) (lf 1130537656955863062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127639725)) (node (node (lf 3825410071) (lf 3408255) (lf 3825410071) (lf 3825410071)) (node (lf 65425170161703) (lf 7527082322370501181480) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839151175) (lf 1153059505665212472) (lf 5839151175) (lf 5839151175)) (lf 16443416757))) (node (node (node (lf 1409359877) (lf 70927023841345) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 86871887822876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575901) (lf 1130484879457419272) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 7674584201973245181964) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476770955) (lf 3178789) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 116560312827956) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 1062934733740933134) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 9445777892120896274470) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626117) (lf 3178841) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 1144024266716463128) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 936838892849070116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13503584176538450182190)) (node (node (lf 101165338640532) (lf 12080930868) (lf 101165338640532) (lf 101165338640532)) (node (lf 135801968418967) (lf 9298113868637915480104) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 1062958374113345606) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114783959))) (node (node (node (lf 11074183301) (lf 17249050817) (lf 11074183301) (lf 11074183301)) (node (lf 127005875314855) (lf 95668115193886) (lf 127005875314855) (lf 127005875314855)) (node (lf 16980091053) (lf 1130531058946473992) (lf 16980091053) (lf 16980091053)) (node (lf 827427) (lf 8781478919489890746382) (lf 827427) (lf 827427))) (node (node (lf 774704907278172292) (lf 3408175) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 95119232770189) (lf 117660629778496) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466154191170060422) (lf 882790749048438804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059760168) (lf 9445831958406169002064) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 84023517438318590189256710) (lf 3228009) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 7822230220953321111580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 1130504672680280102) (lf 14027432137) (lf 14027432137)) (lf 2105581)) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542185) (lf 9298113871936450363438) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 1071984265065775208) (lf 1810643) (lf 1810643)) (lf 17248985273))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 13423149096) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575583) (lf 1130494775330652172) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 9445480645749396258838) (lf 1990851) (lf 1990851))) (node (node (lf 95668115988614) (lf 3211577) (lf 95668115988614) (lf 95668115988614)) (node (lf 11142328850567594852390) (lf 123159530176596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044949476249747592) (lf 1130493676490096662) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040960235)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 9371720695450234617886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433477) (lf 882806692436803640) (lf 7852433477) (lf 7852433477)) (lf 68727329415253)) (node (node (lf 999903581552459918) (lf 963864884028997667) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288703129) (lf 8265096213702441074752) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 1130537662861443182) (lf 6510321741) (lf 6510321741)) (lf 2056427)))) (node (node (node (node (lf 1597573) (lf 115457138711704186097745982) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 137997836312584) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 8707610875103090622472) (lf 794719) (lf 794719))) (node (node (lf 110512261243017) (lf 3326231) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637881001) (lf 105564793733166) (lf 15637881001) (lf 15637881001)) (node (lf 1630403) (lf 738675560569667598) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 9445669804630327558180) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840616371656237060) (lf 3162439) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1581231) (lf 7527028270378879615000) (lf 1581231) (lf 1581231)) (node (lf 114912724082885) (lf 1153059503383511062) (lf 114912724082885) (lf 114912724082885)) (lf 15906676909)) (node (node (lf 1677893641) (lf 3539327) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407855638) (lf 7896026211044618059816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 1130531062973005892) (lf 7986667591) (lf 7986667591)) (lf 69826975260727))) (node (node (node (lf 2483134469) (lf 17249067261) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 98966515908636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 1130493675550572552) (lf 8389107765) (lf 8389107765)) (node (lf 8657838161) (lf 9445669791436188024844) (lf 8657838161) (lf 8657838161))) (node (node (lf 7453250302387237781643) (lf 3326245) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 139650057355316) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289221) (lf 1098963530759962638) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577798375) (lf 9445624779629170049080) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822122132367603810436) (lf 3359067) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638579237) (lf 6198817663272125448220) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436399631) (lf 1130531060825522212) (lf 5436399631) (lf 5436399631)) (lf 16040911023)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 9372080988917983051816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167513) (lf 1130538759688732742) (lf 5839167513) (lf 5839167513)) (lf 16577650871))) (node (node (node (lf 1006706695) (lf 17248821441) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 13423067166) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 8781713106670514438158) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3375413) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15906218149) (lf 13691846732) (lf 15906218149) (lf 15906218149)) (node (lf 110514274869385) (lf 1044920335634071572) (lf 110514274869385) (lf 110514274869385)) (node (lf 197919140249640) (lf 9445840980998586548332) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 100615582834835) (lf 3195245) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 9371765730346996776988) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (lf 2105553)) (node (node (lf 990895282651873428) (lf 963857187447529502) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11511056563710617518104) (lf 1135017069340753972) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1827027) (lf 1108013062084804712) (lf 1827027) (lf 1827027)) (lf 1153056760913526968))) (node (node (node (lf 13355835527) (lf 3211529) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 123156577386536) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325175) (lf 1130512367516958732) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 7674593222366639472676) (lf 7315726437) (lf 7315726437))) (node (node (lf 82814444134824463330082835) (lf 3391803) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 138552827412566) (lf 11745452199) (lf 11745452199)) (node (lf 13758980235) (lf 882790749182656534) (lf 13758980235) (lf 13758980235)) (lf 9224444023324234301610)) (node (node (lf 7896026205551489900690) (lf 3449251) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857884217955877012) (lf 9297978755151535980574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 936849887965347896) (lf 134704470319301) (lf 134704470319301)) (lf 13724936101522781798452)) (node (node (lf 6509813789) (lf 954862087988478004) (lf 6509813789) (lf 6509813789)) (node (lf 12416622745) (lf 9371954901322555981888) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 1130538762775740532) (lf 8389369941) (lf 8389369941)) (lf 114852675792889672658419772)))) (node (node (node (node (lf 1597575) (lf 140204310388927) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 2056371) (lf 138004682096667) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 9445561702846107680776) (lf 8523604055) (lf 8523604055))) (node (node (lf 7379454317793297612932) (lf 3473693) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 55531042086981) (lf 828747553117241358) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 7674674288259443916838) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3342663) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581225) (lf 7822230218754297856024) (lf 1581225) (lf 1581225)) (node (lf 114912724033677) (lf 828752495148040219) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590605)) (node (node (lf 466969) (lf 13087506460) (lf 466969) (lf 466969)) (node (lf 101717107957927) (lf 918844286421270568) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1098986071620747332) (lf 65426780905495) (lf 65426780905495)) (lf 13798732086116386390070))) (node (node (node (lf 4630814725) (lf 17249067233) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 112160655638556) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 1130504670667014152) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 9445408583757311688718) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42334217805837) (lf 3309863) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 116560447045686) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8412670172895966150788) (lf 698140415546802196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 9445777902016500924472) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957885309060) (lf 3490139) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64324987412517) (lf 9297915703657241051164) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920488879407054918) (lf 1130534359360454692) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1958125)) (node (node (lf 1286299) (lf 13690830915) (lf 1286299) (lf 1286299)) (node (lf 9076653868811560468630) (lf 918844286689706028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 189121772027928) (lf 1062963871671484496) (lf 189121772027928) (lf 189121772027928)) (lf 9372058511608756486326))) (node (node (node (lf 1543626759) (lf 3195139) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 123155906297886) (lf 1384489) (lf 1384489)) (node (lf 4228309039) (lf 1130538755527983112) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 7674584206371291693076) (lf 1876131) (lf 1876131))) (node (node (lf 3154370575) (lf 3506485) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 16913072252) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 1071941933398343700) (lf 128107132035269) (lf 128107132035269)) (lf 15638257833)) (node (node (lf 118208171548823) (lf 3342703) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 7822338307344378200092) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 1130531060959739942) (lf 16309199059) (lf 16309199059)) (lf 111830139851395719213236274)) (node (node (lf 2080563215) (lf 109964250382376) (lf 2080563215) (lf 2080563215)) (node (lf 101717107974297) (lf 1008916279908368438) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 1130534364192292972) (lf 1728715) (lf 1728715)) (lf 140753864818872))) (node (node (node (lf 1122313) (lf 3326217) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 98967589650476) (lf 11342766217) (lf 11342766217)) (node (lf 9371810785588483047582) (lf 1062934733606715404) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852630117) (lf 8560118002699601379364) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013723795) (lf 3350935) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 139654889193596) (lf 16040452263) (lf 16040452263)) (node (lf 59928551710789) (lf 1130517865746268182) (lf 59928551710789) (lf 59928551710789)) (lf 68726792233005)) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 65424767508531) (lf 9371900839435329765406) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470204565) (lf 1062950677531951160) (lf 134704470204565) (lf 134704470204565)) (lf 16980549875)) (node (node (lf 4362313753) (lf 117661167280214) (lf 4362313753) (lf 4362313753)) (node (lf 499755) (lf 963886881912307796) (lf 499755) (lf 499755)) (node (lf 8389369885) (lf 6124958618387998687240) (lf 8389369885) (lf 8389369885)) (lf 139104664395965))))) (node (node (node (node (node (lf 155655) (lf 9335178535360133824700) (lf 155655) (lf 155655)) (node (lf 1297089471254331416) (lf 139651400097918) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1564861) (lf 1135030264822464608) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 6789140484234552836104) (lf 14832804045) (lf 14832804045))) (node (node (lf 1188972293469052934) (lf 3522835) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12416524453) (lf 116559775957036) (lf 12416524453) (lf 12416524453)) (node (lf 12953575609) (lf 1130537656284774412) (lf 12953575609) (lf 12953575609)) (node (lf 6778560549) (lf 7674737337554715590692) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 7526974227183351070744) (lf 131404458745999) (lf 131404458745999)) (node (lf 59929625468997) (lf 1071941933532561430) (lf 59929625468997) (lf 59929625468997)) (lf 15906726093)) (node (node (lf 204823) (lf 3539325) (lf 204823) (lf 204823)) (node (lf 30239992635415) (lf 900815594260381736) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 1130538758749208632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549813))) (node (node (node (lf 7158066364012550996100) (lf 9408965512754617893054) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 123155503644696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 698136016694919176) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 7231790286609372577804) (lf 15101321431) (lf 15101321431))) (node (node (lf 2885804043) (lf 3490079) (lf 2885804043) (lf 2885804043)) (node (lf 11611234443) (lf 105565196386356) (lf 11611234443) (lf 11611234443)) (node (lf 11953940565910645915652) (lf 1130517865209397262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986864231) (lf 8560226090190170095654) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190661) (lf 3408207) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 954873082366558232) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 891802896575283236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826438324271)) (node (node (lf 101715094446217) (lf 11544059948) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 1144024267790204968) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 1130517868967493702) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577880279))) (node (node (node (lf 10000375941) (lf 17249050849) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 139648446742556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685058205) (lf 936833943771676680) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 6789149494732342476814) (lf 843877) (lf 843877))) (node (node (lf 95118293049477) (lf 3457325) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856010252) (lf 13423345728) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035945575462789314) (lf 1130494775867523092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266164902) (lf 9076861041537218084932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47832446984211) (lf 3195235) (lf 47832446984211) (lf 47832446984211)) (node (lf 64324987297813) (lf 9371729701549977747484) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 1153011674963247140) (lf 1712209) (lf 1712209)) (lf 1958097)) (node (node (lf 1946329101) (lf 15033720928) (lf 1946329101) (lf 1946329101)) (node (lf 35737953558569) (lf 9371765740242601426990) (lf 35737953558569) (lf 35737953558569)) (node (lf 778267) (lf 1153059507275825232) (lf 778267) (lf 778267)) (lf 17249001657))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 98967321215016) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523341855) (lf 738675560435449868) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 7674584207470803320854) (lf 1990891) (lf 1990891))) (node (node (lf 86871016292486) (lf 3506487) (lf 86871016292486) (lf 86871016292486)) (node (lf 34637770711055) (lf 138552156323916) (lf 34637770711055) (lf 34637770711055)) (node (lf 936859236700815496) (lf 1130538756333289492) (lf 936859236700815496) (lf 936859236700815496)) (lf 15638012073)) (node (node (lf 118208171532435) (lf 3309941) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996881045) (lf 9371702681051725103134) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1130537658029604902) (lf 1744981) (lf 1744981)) (lf 16577880243)) (node (node (lf 855771350710796430) (lf 963877533915988008) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107875993) (lf 1008916280579457088) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956932425629850) (lf 1108015258960576620) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072827)))) (node (node (node (node (lf 1138821) (lf 69826975227967) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 85772107743256) (lf 319523) (lf 319523)) (node (lf 2056381) (lf 9372081008709192351820) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 6789149491433807593480) (lf 14832738461) (lf 14832738461))) (node (node (lf 92919001325701) (lf 3293461) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160357) (lf 139649520484396) (lf 128105521160357) (lf 128105521160357)) (node (lf 565315) (lf 1130484879860072462) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 8781587017975575740452) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980732527781374738436) (lf 3260741) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433773) (lf 6641584554839210524696) (lf 1433773) (lf 1433773)) (node (lf 100344827885064449117683724) (lf 1107970730551590934) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 130307900154029)) (node (node (lf 1677893641) (lf 3441023) (lf 1677893641) (lf 1677893641)) (node (lf 65424633159703) (lf 7822230227550390878248) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839151127) (lf 1130512371275055172) (lf 5839151127) (lf 5839151127)) (lf 139104664330421))) (node (node (node (lf 2483101701) (lf 70927023611969) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 92369446043676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389140541) (lf 698140414741495816) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 9445471633052583362572) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624254603) (lf 3195173) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 117659824472116) (lf 15771984011) (lf 15771984011)) (node (lf 125908377215173) (lf 1130533258372415502) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 9076861025044543668262) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670533) (lf 3211609) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308953267) (lf 7822338305145354944536) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 936838890701586468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718443)) (node (node (lf 828746454143238280) (lf 13087703092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 9371900844932887904296) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553853078) (lf 1130533262130511942) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114783927))) (node (node (node (lf 13221666949) (lf 141304224555201) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 98966650126366) (lf 100617059360903) (lf 100617059360903)) (node (lf 16980091037) (lf 1062934733338279944) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 9076626824669780443150) (lf 942183) (lf 942183))) (node (node (lf 918820095354028164) (lf 3457327) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 1130511268542185492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760168) (lf 9076861061328427384936) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 84023517546404981246148614) (lf 3260777) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 9371756723147742019612) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101206733) (lf 882796796832153638) (lf 15101206733) (lf 15101206733)) (lf 1941713)) (node (node (lf 103914386137229) (lf 17046986878) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953542169) (lf 900819993112264756) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 1130534363923857512) (lf 1810635) (lf 1810635)) (lf 16443580601))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 112161460944936) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114341567) (lf 1130504670935449612) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 9445561710542689075222) (lf 1990819) (lf 1990819))) (node (node (lf 783713206178758790) (lf 3277113) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11142328842320922066958) (lf 138552693194836) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044949476249731208) (lf 747682760361295894) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906726059)) (node (node (lf 118209782145159) (lf 3277175) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424759972) (lf 8264925058224903012382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704818709) (lf 1130511270958104632) (lf 5704818709) (lf 5704818709)) (lf 68727329415221)) (node (node (lf 8191210140077751713934) (lf 109964250431534) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526453) (lf 9298113881832055013440) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 1130538762373087342) (lf 8389402717) (lf 8389402717)) (lf 2072701)))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 95667712540696) (lf 1368227) (lf 1368227)) (node (lf 2056383) (lf 137998775836694) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 9445480638052814864392) (lf 8523620447) (lf 8523620447))) (node (node (lf 756688309476966532) (lf 3375389) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15637749897) (lf 13423198254) (lf 15637749897) (lf 15637749897)) (node (lf 1663171) (lf 1130493675953225742) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 9445777891021384646692) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321931657363) (lf 3211591) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953428137) (lf 7895963151853741735960) (lf 12953428137) (lf 12953428137)) (node (lf 130305886871749) (lf 747687708499165220) (lf 130305886871749) (lf 130305886871749)) (lf 16980484301)) (node (node (lf 3825410069) (lf 10939990040) (lf 3825410069) (lf 3825410069)) (node (lf 93696104703966975552176150) (lf 9371765736944066543656) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839052823) (lf 1062957274601717828) (lf 5839052823) (lf 5839052823)) (lf 69826975162423))) (node (node (node (lf 4630618117) (lf 141304359002337) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 4094009373) (lf 747682759421771784) (lf 4094009373) (lf 4094009373)) (node (lf 794705) (lf 8781713105571002810380) (lf 794705) (lf 794705))) (node (node (lf 1155085) (lf 3162407) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 105565330604086) (lf 59926403964941) (lf 59926403964941)) (node (lf 7822338331541218279556) (lf 1130537656418992142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 8560226100085774745656) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957885309074) (lf 3391835) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638579221) (lf 6346391615862070296604) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449747471) (lf 1062939682415673380) (lf 7449747471) (lf 7449747471)) (lf 17114718383)) (node (node (lf 237595) (lf 1638563) (lf 237595) (lf 237595)) (node (lf 9076653869361651925142) (lf 8264925065921484406828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272537) (lf 1153059506604736582) (lf 6510272537) (lf 6510272537)) (lf 135805995245751))) (node (node (node (lf 1543577607) (lf 17248821441) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 112160789856286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362592303) (lf 1098963530357309448) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 9076861011850404134926) (lf 1925349) (lf 1925349))) (node (node (lf 918828892453707908) (lf 3391797) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12684992653) (lf 14228717652) (lf 12684992653) (lf 12684992653)) (node (lf 128107132035271) (lf 1130531059751780372) (lf 128107132035271) (lf 128107132035271)) (lf 1908967)) (node (node (lf 118207768879251) (lf 3244397) (lf 118207768879251) (lf 118207768879251)) (node (lf 99517816152213) (lf 9298023790048298139676) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 936839992360697894) (lf 5839167571) (lf 5839167571)) (lf 1153052362330144976)) (node (node (lf 990895282651873420) (lf 963877533244899358) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11511056563710483300376) (lf 1144024268595511348) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827019) (lf 1130538761970434152) (lf 1827019) (lf 1827019)) (lf 140753999134904))) (node (node (node (lf 11208417415) (lf 3227913) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 138549740404776) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819226783) (lf 1130517865075179532) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 8560036937906308562980) (lf 7852597349) (lf 7852597349))) (node (node (lf 10134659219) (lf 3440955) (lf 10134659219) (lf 10134659219)) (node (lf 11745452175) (lf 139652339056726) (lf 11745452175) (lf 11745452175)) (node (lf 15772246155) (lf 1130511268676403222) (lf 15772246155) (lf 15772246155)) (lf 1941613)) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 963880282023968798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1130517868027969592) (lf 117112149942421) (lf 117112149942421)) (lf 13724936101522781667380)) (node (node (lf 4362330137) (lf 109963377926198) (lf 4362330137) (lf 4362330137)) (node (lf 12953526441) (lf 9372081002112122585152) (lf 12953526441) (lf 12953526441)) (node (lf 6241820701) (lf 1153059509691744372) (lf 6241820701) (lf 6241820701)) (lf 114852675792889672658288700)))) (node (node (node (node (lf 1204363) (lf 9445881521099734106334) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 13423018008) (lf 29140078370853) (lf 29140078370853)) (node (lf 1400987) (lf 138005084799003) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 8707908112678497615880) (lf 6376054815) (lf 6376054815))) (node (node (lf 900812294652502150) (lf 3490077) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3154485291) (lf 123156980039726) (lf 3154485291) (lf 3154485291)) (node (lf 46734412128261) (lf 1130504671069667342) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 8560118003799113007142) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670547) (lf 3391821) (lf 117108525670547) (lf 117108525670547)) (node (lf 105564794618024) (lf 900825488791437336) (lf 105564794618024) (lf 105564794618024)) (node (lf 121510062301325) (lf 828752501791981604) (lf 121510062301325) (lf 121510062301325)) (lf 139104127590573)) (node (node (lf 3825410057) (lf 10940039198) (lf 3825410057) (lf 3825410057)) (node (lf 101717107957911) (lf 954873083440300072) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1130537660042870852) (lf 118211661586583) (lf 118211661586583)) (lf 13798732086116386258998))) (node (node (node (lf 9463472261) (lf 17249067201) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 116558702215196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559213) (lf 882790748243132424) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 6789140487533087719438) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9887797121270128132100) (lf 3326247) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11068532865973856059428) (lf 117659958689846) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1630279) (lf 1130485979774369812) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 9076861034940148318264) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 3539291) (lf 1237015) (lf 1237015)) (node (lf 64324987412501) (lf 9371702679952213475356) (lf 64324987412501) (lf 64324987412501)) (node (lf 12322848423588385046542) (lf 1098968479434702884) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16040927441)) (node (node (lf 1302683) (lf 14228414548) (lf 1302683) (lf 1302683)) (node (lf 1515577) (lf 1144024268058640428) (lf 1515577) (lf 1515577)) (node (lf 189122443132952) (lf 1130533262801600592) (lf 189122443132952) (lf 189122443132952)) (lf 17249001717))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 138549069316126) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228309023) (lf 1153059502443986952) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 9445471637450629873684) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879698046982) (lf 3359031) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707709974640019669132) (lf 17047289982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455598217) (lf 1130534358286712852) (lf 114912455598217) (lf 114912455598217)) (lf 1908965)) (node (node (lf 100615582834823) (lf 3482023) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447573) (lf 9298077833243826683932) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 1062940781927301158) (lf 14295916691) (lf 14295916691)) (lf 16577896691)) (node (node (lf 34636696838159) (lf 918841537642201128) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416639157) (lf 1144024268729729078) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 1099008061853302892) (lf 2056403) (lf 2056403)) (lf 2056315))) (node (node (node (lf 9740061028098481635332) (lf 3195149) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15637749927) (lf 100067101294636) (lf 15637749927) (lf 15637749927)) (node (lf 1581121) (lf 1130533258238197772) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 8781478931584518651940) (lf 7315693637) (lf 7315693637))) (node (node (lf 14161207443) (lf 3375425) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 5829873772398985314328) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 1044920335768289302) (lf 42336231399437) (lf 42336231399437)) (lf 13429788191944845590604)) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638441930791) (lf 9371954882630858309662) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 1130533261190987832) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443662549)) (node (node (lf 6509797401) (lf 117661167542358) (lf 6509797401) (lf 6509797401)) (node (lf 516147) (lf 1008922878186094676) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 6789041405042750504968) (lf 15101305045) (lf 15101305045)) (lf 9445872513900345131228))))))
set_option maxRecDepth 524288 in
private def p35238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeee360806f09990ee61dc84110775412601f9002a08f01740ee814c9f5708347d55045841e40ea821c20f0706099c1228fcf0da5410639c883b104540fe008800d02e140f6107826504863f4c042503b8d4a018c12244c7892a131a0c0c20f01e606041c08245029e40e645d903792b6224a1bbc07509950dce1bb840906e53cd603d8f34a06b057431785aaa0670494305858292d7194c3cd894712f225aa818c5d10b9611d44114179807e025c00b80d082eb05e400c817490cf1ebc433479d8d4219dc3ac86cb129225dc4b4879ca05f0854024822ca05b03dc099502b8aa24042814c01f018a3bfa813c2c3204b260c463c95f118d408e0e980f71dfd408635186d0a03f1efc74a501d853e0bc280dc69b046940662bb85e6a02f02ac066501588e611dc12d501388e20eca808c8510c853bbe17887e31ddd403e47e8952a01b1d143ee4221841a00d415d8220a01703dc09c500982620dc2803c0ab01d1401605580e4a00702ac06850018156009a7ffcf13084a1d9c1984fbf864610147df897a9fe3047c7f84ffd842e3fee361825a9ff32154321464581d20a9c05582de8c8719142e586429fef0e547fac98f11c725d44714ff389261a5c25e860b0afa3b6a7f8c60b1db5075e0de81d6819f02ac0674fef838606f40674fed8aba1da27f5c9171fd325e44b14fe78156039a7f2c219054e009a7f1ca11141e07d45134fe1838e290a7efc38304893f7600d86709fb7124403384c092cb256c4b24fd9864e10927ebc2170d7e19c27eac2451fa73bc443948af810622bc7e8c97910e93f3e77889489f9b020c7e5c91512ee21ca7e4ca2f03ea29227e3cd850682338a7e2c04509751d9633887eb0eca179a7e1c04f09753f0620288ff1f7f262c4794fbd88ae12127ddc42f0fe93ee624784a49c4f00d401e8e269f6f25dc48a4fb587062e427d9c20d04411fd63f087f49f6301ac04c4faf838e28ba3b0c7eb0ec13eb6247867909492cc60c8856f16611d863b085e69f570d0433d803904453ea633c86d091d70f4c45b897711d5143627885ed0a19035e318847b1049034e069800f01ad3bde2398ef69f4b181c25585288f731fa431687b91045170e21c86fd0ff107ae0df81ea8a2718a47d2450f8a1e170c2894fa78fce18243c288069f4b1fa4421880588de2092146c60d100904f63f38803100a1d7c3488670826f04dc008813c81430854021869906c60a34119409f8142003404f485f80d6027a42ec00b10be21727d0c0791f413e8e3f487a5104617543b44f5d801200047ae4fa1892a16947cfc6c1099d3e7623c88269f37085c1d2828304b13e662de8f979eb621e27cac67b04413e4e10b827b074a0962447c3eb0fb5219e23a88208af3219c44745758aea15e42f34f918d7209627c7c2170d7209fc12b48638d3e1b4a42dc8eb11de216c4318969129e3e363d086490da13d7e00480011ebd3e2e3c687d89f130c9c1da4f87809e04e27c2c04f0afa04e27c1c977129123b643189310b79001e003800111da0f4a7acc1bd1eb13e0607b8176904f1fa44134f7f92b623ba7bec493042a01440134f7b8ab6179a7bcc35906d21092476c113111623b27bbc5670b793dd62698f649ee71a4c29184bc9ee33dc43684f25800e0004792488b92f2222a4acc97712b1259e4338966996332cc65885e69ee33dac4a54f6f8d36014425c4f6d92822442792c1131e4a16f27b5c979115d3da62c585bc9ecf135c7b2c6b71ea93d8e2b78b26916b03e4212486b90d622d205ac1c301693d8617c82f508493d7e33c86d11e46129a7aec5bd1e4e129a7adc95b12613d662f3840f03b13d5e24a84c89eab12542654eed842e3bb27a9c4951ea53bb612c86b90d8a13aa494ceed12513d4e36284ca9ea31b0c12c4f4f842e096a7a6c0f702e1227e302889e9e97112c0ea4f49825e047c0134f47823604a401341d58c1607527a2c6070b013d0e24a84ce9e83125436284ce9e6306f47984f3f842e1b1412d488192da2202797c1bd1e5d24964c589249e7b243c79dc95b1119255e4b689569e4b3c944454f398fce201279bc97912153cd636282589e67255c4b6890c90db21b449448c392fe230a78fc1bd1e3d3cc63078f2f8882075a796c911128222ca795c6e709dd3ca62de8f2792163c964bc892e8197183c0654f1f8c223c7a410c7e910413c8e485897912953c860df81c301cd3c7e22781d69e3b23644ba89809e3721bc4c24f19931225ea78bc41906113c5606481d69e27086410d84249df31f8477c4efb88aa3bea44cc97f11313c4678384849e1f038c0f648d792fe235a786c4970932179a785c9b9136e009a784c327054a11142124f0792fa2402782c44702463b6a781c0dd14a93c0650f81fd14753bfe0eb81d3088e04e277ec2f108060e5277dc32307293be62fe87f69def06fc0ad81ea9deb1a5c25d4ef3915a3bc64bb88b681d703ac00b80ec920b2654242887190e22412469c87111a5251642d89450ca53bbe77388149ddb257c4c84eeb82be06c2774c2f11dcf2644467c95f119d232e4c588ca9dcb03dc0134ee3837e07b2770c55b0b0525f64bf897c9147262c4514edf9326229e4a188a69313262c4c44edd88120ed2065c1bd0196227e22581d690df21bc44f41d5837a04940ea4edb837a075276cc09503653b5e37a841f0bcd) (ReplayFast.packedGroup 6 0x42f6079856f029e16f444a90bb91fa24ca85bce671cf606347338e87216e39d473d83810d62019424885970982246c48c894112b622f44499091029e09740798e5d0082026a85cce5d1cf63a441b98345163542de35c8285042e096474390b71cce165c35c8285042e096412b847121362dde7338d2d1c82079c0ee8b76a16f1ed42d650b583223972836c58b0b2a41b40bb50b3806e03cc2b7881d838e043a40dc81d103607b2858c49309753e6e7cd84c0a15f182c0e950ad807615bc07984a7029e2424855c977112142a61c0824492d3149425e46a78926012c353464b8c961924323859d20a20e141afc91b12d21e8217bc2f708490d561af83550849429e8448f9b011142963a08e8e8113083c04447a387060e043d18e92a147242c2b78979125e1702850c6e90e05427e17081db2009426e17d8f8ea12b198c3328026a0f70b840744f9ba0f6246a353c525097119360cc8084839f3a2c0e78f9b2136193433e8e910f9e39ec1328e750d721a9c84a8e86a1371f043a58e910cfa3a32843c19b210b18e42df4fdf8a2e179a326c64d1f371d2c74648f18f4a19c2326c64d0c92191c33e867f1d223a143e087cf09263a4c73d819f010e21f443d88fd128224744b988bd0f3e3a1c26988f11cea01647ef48f1842e1ae4266858b11e21e823cfc05b2111073e745879f0e96073a7bac18b0d5a42824a3c58b099d194e4bc89470ca525a64a089708eeb085c12c41cf9d1a1dd424a86b7210e3a4c0e78e7504ca39ec3e887cf1d2a3a443ac87f1213e00c42b68fc50ee6259e4b3891092bb25dc4b441cf8eea421c74986b7092a3a3412e821704b2095c1bc84710d4e39ec7cd839d1cce16640e7909e8d4f1adc10b825d04ae0b84749819f210a0bec7478e4100aa1a9c7ba8e848d4f1a9c3748031010221d443e897911fa242c4ae8fc51d221f2c74a880b0e59421e35b849504ba1f2473d82651cea085c12c84a58f6a133a0e7c18b00ae34c4696848f0062020443a887312f225dc48588911f8a1294253814f1d2214242b3856f01e238b472e804706ca009c09d80ad039e10924b5cfc51fa202023bace8d1d0e12443ba869d0d721acc35a8e751d1e3a4c10782650dd239ec3e887cf1d2a3a442ca880b0eb225aa3bac05b04ba425473d87d10f921f3c8438e951d263a4473a86ad211216543ac87f1122e246c4bc894112c625c43b987750f42159c2b6857106660e3c7428e5d1cce013c84d509584ba099473a8217212a095a850c05b0922165c2608915123225dc4ad8873112641aa843c05b0922085c35c8f9b04b2399c1bc83a71d2641442ce8915123225dc4ad88731126062c835c0810006053a06ac01f01a93f0e107805901131abc7ef4087810e00040444f81874e09623cfc79f0e963a2a588c1a31f0123c61bc90868f3f3a2c746906b092a1e7c73a805911e239ec7e1887512f2258c3e887c90f9e3a547498e910eb21fc43b985670ada15c47428b111cb9426e0d1900a9f871adc24a8d311a5a021c041818b032a00a401890591cce397474284d30d1a12ec25c84cd0ab615ec28c85a30bcd23c602c86b7092a067c043887510f625e44a0890b12c622f44788fc307020e0c7338e930b4a426a7e1c20f092a09141e9864f0d5e3a4c3e287c11d2a3a443f883450ee639742b3856d1d0a2c46269868d1f851e8e2d28e668f3f1adc10b87a31cf63e6c1418e6704b2015c0c58379074e021c749887d0b3223f449989730b7e1e7c3e883eb07ca3a544178b108f47085c74687a304fe3cd284ec2ad08491e8e10b86b7092a0de43d18e6707560ebc84e909f9d0a134c265509d833e00c484e80891fa33f44485509d833e34c4696848f0062129c252856f0112159c2848e5d10f638b407b8941008e23c401383d3015a0ccc21281cf02751e8e1bc819f00ae021c43a887d10f621cc4bc88fd128225dc485893311e222441ea909d1d2616642df81fb02a11e7e3d1864f0f3d427635b84950f6a426e3e084cd1d22134c742909980623f1284bc1dd1c8141ae8358e8aa12b421417d90939d1e14ec7205091841e1ac4122508f8d723e6a7eac20f03120e047ea8086a11b03dc72e506ba11a1f24743805b1d26422448a897710e641aa846ce871cf6067c845805b010e21f447e891d21123a4c37387c51d2a190c31c8adaa1171b8c5364b1787d62c5a844c4910d5a165426050878dca0962842c2fd1f1d420e83c84c0a10311ec31881eaa0ff416c45f4fcf8d4a0e048228fcf20ed0b2e16b82cb084941f61b28138a0f7250445e5079923641c683886caa0ef19d43685073841e1ac42488e411a5a07b40cd8631010e21f443d88fd1282247445e84c1048614ec2ca82e120e541d603b8e7500f23a1c358806b1c1212440388e4102d6014c23b847b0336021c43e88fd123a130429d859520e73a3c74986678d761ef43338738a0e325044a8506f9f6e2522836c3a91d2541ae0cd8086a0d30b5c0e790169f8b123c341856d094d16be24a84d51f8916b62d685d50b5d419e03d8f52a0cb156c2d550638ebe1a5c33850618ade129a82ad05120aa053a77ac4931de9417e02b814f0006021282ec38f2089416e47e89530d994166017802b1c59415e24884c1029a415681b8918a0a7062c2cb8b28a0a31ab42ce84c0a09f408402d904d92a20214825c94110f5)) (q (ReplayFast.packedGroup 6 0x3f7a44ac9e9039e39ec4ff8e091cce225474989d90d8212540cf8f8521ce073c88290ff1d093e167048b17833e44224ecce7b039e1b2410b8e7505361e8c3da89d8841339ec4ff8e09039e27a472e90e110fa23f44a982090b4a43a2104c9e90b16382473d819f039e3974870887312ee224443d8941117a27fc7338895215208240798e931cea0de40a6821700f63fec17d909693ff38240cf81cf13d2162c3648e8709da1244351805b0982441448d89151d0a25044bb895110e61b4483b80850ce63a34353905893d338240e789e9162e403c74986a120e6068c07b89ff00f241d45888e7506f2083c02c8245117e23f44a98f8493ff41cc0e7900f1d261a8458b89e91c121b2474384ed00b642242ca891b13fe2e844a083e912a22c447d486d1219e00347428673217e3a42839d00f1d262c5c4f48e091cba41cc74390751cea016458b8e09201e3a4c72e90731d0e01e424a81cf21ba438283ac27b21ad41ce02d90891f964382807cb1713d238241d4900f1cba068c588817500a601e403b807120ea3a1c8398e74a01f27a458b8e09039e436c74386c100f21f0c7c98e911cea19dc35280590da2403c87050db832a00b40e7904f0cee436a58bce671c12062c4f48b171cea021c0e786a510fa21ec47e894112a622f4368905d0cee440674990db8f863a4258bce09031627a40e786c904f62c5c74384ed0b2e2e82868c49121b527a670481cf0d9239ec0cf90d1092a440473a829b0d4a01648858e930d8227a2885ce0900b2073c821c6a5208527a60e791051d0a27a4884c951220f250443d808693d3073c36890ff0cee3a443df8e950c8618e44f45105806241347d440079a6234b42b38007068a15d474848958b322252881c2fb200d4406868807b1e8140662bd9018a1ff073c36890770cee3a3474890630dda218c74750d19c1239ec0cf90d11d0d22561c2818921fa23f444a50fd8d4243aa87dc57321f3123c25350f7841e0912854c20f0d4a42a24b4c04b12d143d61d280772127424c12950f385c2401a868d0d121e323f443e8086a1df066404350d1839e1a8c86850ed80ee085c1d88ffaa1270bec17e909292d3124c0e786a3204241dc33989691d1943ae4a989731f19438e10b8f3521ae0de48718e6711fa062c44ac87d112a417a874ce930d421b4a873c6470da9439636981cea1c725cc4a981cf06f20e9c74986a11f19082602b90e10412431a7c2cfa90da23a1433b8e9106ca3e1286bc21721ad2c5e10b8f35074e3a4c2cc8b16a1c300b486650df8f9a3a5286ec87d11fa254c4318e8f0d7a133a86dc597098140060239000a1b3016486c82171ce9436602c80571cea399c86bc3a51e69435605785e6a1a721f447e90d192a61b4a867c67720413e063618f80a19b063c04250cb9e46408282dd05b10f9403e807887ca1933f4404250c781e6060c0a74e8b834e3a2a862c49500f2169426650c38d6e430624a806f099542fe2be84baa14b064c1a288ea92ab25e44aa506b8d0615cc3bc48eb84ca0e0c4758088910725dc4414fd5803e03ba745c041013923ce4c588f308090826449895b10f1073e74581cf00a6082403d807900de39d47338e091faa1f243e78e931d22062c1c786af0b321d643d0896f12e6256c47e8879112a41aa843c00301013f5603c806f00f639d47048e7b00a6399c1af86ab21490d7e1328fd48413073c0298e8b1d0e0824843806b00da399c73a86b10f921f3c7498e910b2e42243ac838f06bd044e07981830ade00ec08950879d16073c1048e871c121f443e48e951d261e7c2ca891512ee24b48434f75832a15c42de42099d0e12440298e7b041201ac03680691cce39d472083810d6206342cb84c11232256c44981dd02a1082673d8e8700a63824104819f1eea39d413290bb1cce01c474386b11c121244029808710fa21ec47e8941123a22f426090910b160de40ba907520e542ee2cb90be9eeb39ec029807700e6399c7208e870b2e38240cf8f751d261f1474a90c10006411c31c8895217616fa860c597033e020443e88fd12664212104ce091cf63a1c029817d036201dc0388e751c82083c13286b1214e3a4c3e28e950c72120c043887b10ee25044b688bd1156090c06e8208a17f124485f50558b3a0e1482a50bf84ca42fa7bac3851ee942fe3588f9b21730e0484850b79e7a42ca14cc0410131073e0e78e091d160a647c8c4950d6e136c2654b29842e3cd24b1c7b507711dce0d0809c8533073c7048e8b1d0e2ca414c87d10f921f3c74a8e931d221ab42ca87591f22399c0d2908f1cea019c8448917123624544bc894112ee242c4b18971125a1e6c85b809d09c23a14341856d0ee620ac2dd50b7805201147e28e849f231ab4248806520a2246c4a089710f420de41c78e75042e3e42594c6e31651162602080968b0b16142e6858896533a1c85b90c11cf62ca473a8297013a010472e819721721f0485f8e92a14f019c8534b299d0e085c14286b904b202741d8804500823a4c7428e5d0b2a15bc0cb8b271652156c2c085cb0b4d430673d817d034239748608e75217e3a4c3e287c11d2a190c74883730c720d1455850bf8d62019c2ca8383217e4222860c217050a1ae412c83b102c63a4c2ca86e315b142fe48d8915128225dc4b8892d0f4242143ac8e910f963a5285bc6e3216d) (ReplayFast.packedGroup 6 0x1b4140825a84b323f445f41818302073c74386a30922082435381a7034239ec73385970982246c4a088bd04b239d4325c26721510966104806d042e073c74386a30922060435381a11cce165c260891912b6224c13e864b0d86096412b837905f6425c0a8464b8412073c74381810d4e068473385970d461244260891b128225440d38e7b1d26192c36546a7839e3a1c104818100821a8c2488b5b1f0a399c2cb84c1123624544a0897712a224b42de85670526025c00c813906ca1a9a7c2cb5b039e3a1c104818100821a8c248806b01ee41b4260891512ee24b42de856702720fcc04b4b5b96b6073c74386a3092239ec1338f851cce165c7cd90a89f0b39ec74381cf16b6099c10481810d4601ac07b88b712ee252436948b7841e124445b8915048a13041bc8e958b1605da5adce75041201b45ad81809c1313d42964b5b80822c6613e80968f371d3416f41818f3639d40c08e5d1d0e08245ad8e67034a2c625adc1cf0d4612442cb84c1122a24644bb895b125a224c2de90c70ae20e3c8804b19839e3a1c0c08e5d04121b240358b191d261f0c748857105262d6c022809696b713942c28b2696331654844891512ee24b42de85711d222c3e3e690851d2925c6248803b0ae6129c4b4d0711221206e0bb801f01d11e6e0c08e5d039e3a1c351820900da0a0412d8e930b2a422448d8915123225044bb895b12a225c449688930b7a15c4748879b06f20e948638e668f370824140806d04b63a4c10b81cf04b21afc74790df10161b2c324879a8d4f3a4433b86ca897718b47ce41819d0e206c73a81cf1cf6099c8538e930d4612440c084c1123624544a0897712a224b486785bf203e3a420c0c1cf1cf6099c72e818109763a441b9834514cd12ee0e786a304ce1b4c0e78267129e256c49890a71d2641540e78267214e3a4c2d987bf0c8629d20c0c181039e39ec13390a71d26397476c84bb1d220dcc1a28aa8897708240e786a31cba414c742804509261a5c25d8567161e1a9c746896920ed2c3e72e8d2d1c5a42bc0e387bf1d2a190c31c8b5a92d3253c4ad893120a9206e7438181039e39ec72e86a30922082410b806d1036399c07985971c121304749891512321b0c4bb895b125a224c2de90c70ace15c42b783791d223a1412c86970926011404a84ba903708240368e87039e1a8c40d825d1ea23a4c2ca9089123625044a8897112d20de43d086490d9525a6104825d00da085c8498e869037082403681cf0d463e147a88e932112246c4a089510da5060673d8e5d039e1a8c8118e7504ce206c73385970301206e0e78e7b204639d413390a71d26206c4b487bf1d2a190c31c8b1892d339ec72e8e9106e60d14587481b839e1a8c72e8e7b204639d413390531d0a429c749881b12ee24b44a490cf1d2225a42b390558b82407e31c901e90370824035820f039e1a8c24888b7122a091412184c106f20b842c5817502ee007c40d80e91c81206e69680d90a763a3c40d8666a047073c73d8e5d0d461244104821700da408c74986c320aa399c2cb84c1123624644a0895b12a2224c863837904b2097487250559cba39ec8118e93041201b413e8f50a0a700ec7d48f231129408e2ca9089123624544a0897712a224b42de856f1d0a408c73380f31c11408e10480450ace01b404b89698412011424981cf0d4634b412e896920ee38b474681c71ee6408c507502984ce41fc044500f812e3f7e00780e89ea3085c1d88f509f0b09f41044e09892241524ecc27d1ce90be642e89168413073c704820904ba09c473d82f900b6436474342f9839e382410482691cea085c1388e7b04ba34b417c90d700f61b1479a8e6704ae0e8417d8e41031627640f381dd14212766104825d1c12073c1388e7b04d239d417c821707d63cd217cc1cf1d0e382410482691cea085c1388e7b04ba0be487a8e6685f338240c281cf1d0e1a8c2488e0905f2162c260891912b6224c48a897710e608241348e7513b201cc72080810006411a4ecc1cf1d0e1a8c2488e0905f2162c260891912b6224c10482691cea085c12e8f85000627627c2ce09039e3a1c351849105f2162c2608f81922a25dc5bbc87301010be60e78e091d0e08241348e75042e09c473d825d21ea073c7048e870d46124410482691cea399c17c80731c82062c2cb84c1122a25dc0ee8873210e415a17cce67039e3824743820904d239d410b82711cf60974364825b1d261674276905307d6094c17c82fb16ed27fe10b825904ae0e747b049e98c1e40a24ecc14f06f2424a12dc2171f01082670482091cea01640e782091cea1a9412d849513d238244ff8e5d1f0a399c2cf85a31fbe3a144ec887b92a2250443d8ffb8336021a7efc1cf033644127c2c2091cea073c35286d31c12062c88449ff9c12082473a81cf0d4a434c870420984b608244f4858b1c1209ec8714895891e19e4830425b93d2162c70481cf0d923a1c27684910d46016c260891b122a25044bb895110e6433c8708e911cba40847d486731d0a124c02790be841327a42c58e09039e39ec0cf89ff0412014c02c805700aa39d47338e41042e1b142d282fb1d26096c1bc90f121f9082673d89ff092a38240cf81cf13d2082444a859f0b4a168c74986a1220a3a1488489d9809e073c6988d2d0da241dc33986771d1a3a442be84bd1ee6))) (q (q (ReplayFast.packedGroup 6 0x60414081cf0d92025c02284e487b70604140820910be029a1c5c16d049203aa0c0c209000e3a1c0c0806713b10a6613e885e8503001c743818100ce39d40308e410412029c035828104ba0a62140c0071d0e06040338e75014e08240308e4100d60a0404a829985f603b610b80ed02b6094a140c209014e01ac0038e870302019c73a81cf0342397435190531d0a01140a641cb82a6009a0a6c27d0135001e0038209014e0534140819d1cf50726199902c829b029c0a6825d0412001c0be806b0322072a0a6c1cf0412053426a8e851cea1a94003817d014e01ac8298e5d008207240a58e7a83930674003414d9cea001c24a8209014e01ac26484cb0b3e168c33286550d7a3a3c0ce8e7b029a097474590b4829b073c352800702fa125410480a700d60e2c720814d1d0a3ea4829894b1cba25e402080f712160724013414d800e125410480a700d634b46988045097216bc30385e709ea06448468026800f053410480a700d63d4c0a68209014e01ac0e78e750d4a001c73d81a5094e0f6c7429053053239721edc209014e0694035804502950e2e10480a7034a073c352820f00d6017c1748243117e23f44a98fa91d0a0114149809c800f029c0a6820900d6073c73a86a504ce0f6c2678e75029a125410480a700d613243d181cf04ce0e2c0538209034239740a6849500d613240ab84cb0caa19942d180450b5e12e401384f5000d133e73a814d092a0824053806b09921e8c0e782670b163e8474986a5011222fc47e90ea894f082405381a500d634b412e809d1d16011401f8e5d1d0a38b42b781c7164e42bc58243db813201140208e8520a639721c5c38b1d0909160d2829310bd053610480a7048a39d41408e7b07b6068407b80410d8a05340e784d51d0a19e424a806b1f42133c749858b0d42129c368885b129e0f4c4ad833312623ddc09c44a784120f6c053806b008206842c442818502435a1edc209048a39d436281cf09aa3a1424a80a700d639742b78e8d121625e44978946848b073c352814d041213547428679014e0e2c7d08e93048a010407b84a707b6162c7ae85670ada04e4748833306ca39ec133885b07a50f6e05380f7041201040a681cf09aa3a1433c806b02ee025c12e86d11ebe253c2b3895b027223bc19983db07a639ea253c2090082029c1c581cf0cf201ac2c481ec848b073c352820909aa3a1433c83bb1cb907b6352820f20fe09120a6c1cf041213547428495014e01ac6968379029a39d410b86c516523cfc12e809501263e842678e930b461a848298e5d01ee3d34013901501c207b20a6c20909aa3a140e780a71f423a4c1c583831cf61a941bc867900d6129c72e804101ee2c442c5858f0da2253c4ad89310b7a159c2b6814c8b1f0824053806b0082162612e8096894f082426a8e85039e1a94252c679077725a4746438b839e1a9405382090342069472e8e7b021f099c82940a78412029c733810f00ba39040328e870d8a0e1e036821704fa0bec12b410f821e1292123c7b50fb1043e7338187039e399c08780a7041201b40328e870d8a1a9c74985990d423d5426a8e850cf23d74365856d129e3a444ad8931161d043e73381871cce082405386a71d261664140821703023cd41bc806d021e3dcc26a8e85217a072e2c48e5c821f029c1048281042e060479a837900da1b143538e931cce16640e781a71cba3bfc74284d51ea9029e73381870412399c73a8893021e397402080a700c60604037814a8393082402081cf0cf2123c00f80ab1c5a00dc2538fc50ace053683e8e9082970a4c04b410f80c6060410480a700de08241498973012d029e0e78063030208241dd84d51d0a123c03784950d4a083c6978d2b034e3974079856f1d1a00ec4888909121e25044bb895b117a2164448888d001642cc08780a31c5a072c0e480a71c8205340a5838f1f3e3a4a0a5c063041e091c84f814a829b162c0a681db01cd02a60378f42814f018c0ee90470152029c0a585930b1e0e1c1c58f858b9210147c2893c9f07018c10790c7207240ea1ddc2090776069c72e897300c606040378293013525ce1048045007e25cc74290b71c5925ce10481cf0052011444a8e8487770824031818100de0eec1c78e930d823d521ddc06303020eec104806f039e1a947b9825d208a22fc47e895312e63d540e786c11f1a3a4a7b9c1810776082403781cf1d16027472e80451d0a3bfe24786792159224e7338e7500c612921ddc49507760822252ce670302125410481cf1cf606342528e75041e1a941338381207622fc47e893312a63ea43688e850ce613542d785670b7a0eee2c5859907763a4a252c209030201bc3628f55039e085c0c086c5041201bc13e825705fa3a3c34f82fb1c823cd41bc8e671cf6063426a8e850cf21294749859903ba0544449895b129e1b2a252c21703021b14104806f04fa3cd424a84a4928f251c2de4e8d8076225248ac6bd1ea906060c090b504123e6c73381cf030205f4696804101ee245433986770cea19e47488e8d1d0a15f42498135097a3dcc2928efe922b3e6c73380f7041201ac0e78e87122a06040be86a3092222dc1338e7b20da420a45bc6a3116e3e0c8104f9b830e0602784c4711e113e164a188fa922b39d448a82091cba0104036818102fa2c625adc333027124560c881808d4f) (ReplayFast.packedGroup 6 0x26c2568e990cf60b5c763849309aa3b2435186cf12923edc7a790551d5e39c410b82fb20b2094a16bc4ad1d3201a425b82d71d9641ec84b8eaf0d3a0e1a256c069007e026c25b82d71d9602ac16980d10462195425683871d8e41ec75744b7815600fc034825d096e025c74c82d3205e034406690918246111c28fc60f1db50b5e055803f00d20b5c12e8097096e3a64169902f01a2033409184470a3e3b6a25bc06904c6424216bc0ab00d2421c768869f007e424c04d82891d32425c7638493039e147432e9049019e12dc01382d71fe1425e01e867b0d9e252c79b8f6b1f723ecc27d82b32091424e055806909b2137c7648ec71e2a3d3c848d1031d5d3c5633c8f14a11f069c75f508d8342414c7325087860203a2842c2891d32420e33d86d0a0f71a9483d80971f52252c4a48f371de23a3473281a703423afc7ca8e70a0fb0c04803507b807e3d7e82b8e3882973b2c7638f5f0296024c01f90739c7214ac2818a6e82973b2c7638f5f1cae017c33c86a502963afc77f90530da20e04732894b1ce2068479b8f6b01ee25fc71c8f7305123a645adc03d21f2088c2b38b5a8297395c76582930296069431b8e7114ea07746988a489ebf097413182671d323afc0218f5f1cca069c04b50718d4a09a4121506d90ea21cc7b58ef104463ecc12190f708620cec14f845d10d2418e47083948a63016413490e08a5714ac2e785309df73bc47a78825003e3bea830c6b100ce083c2488ef11f6e3d3c41284c10146051c42c501f8076407a7a7c6b100ce3bc483d8242860b0c1435f8f4e92df0c144b75059804e0594072505793b225fa7cdc6791f35415603290d0a05b1d647e287a111ea243a167c2cf0ddf1bbc8165051918e2212823c32706d940f63618256855b0ab4338503b8b321e8281cc6f3205b02b415850298a023eb2811c56f030616f27e7cfcf2035407e2b784a2a03718dc0c385bea02b11d42124fed8cf21b2a7e7cf5b12313eae30185929f3f289c6988a109f3b19d43654f9b92d225fa1cfc39f02ed3e56031864a9f270d942bf4f8d92961b2a7afc63703223d7a7b9c03f012d3dbe235848c9ebf428c7464f538d7a3d0a7a8c5710b813cfe79b894b0c8d3cd623d86311dc53c9e79384a09e2b25248104f0f92a2191a77fc67903d93bee1bc81769df319dc368497f806e25fa77ac68321f13b5e20383bc9d27175c3204b0b83ba2c2a748c4411db53a3e23681e69d172ae40a48ad89d0f0ca40804285850a3a16036809a9cf70cb40804e758c1e074a733c5810bba14a272ec27d00da25ca477c8ef121939061c08ab89c5b01942cb86a309822464713cf5b0c6e16fa36ac3eb07711b4e25c84b70d2e160a323c6d50c8e1b4a698c62b03d134be4a486ca829b01b40a64d2d8afa3bd24adc06f12b534ae142809a964f18c40f74b0f89ea02d2582cd271a52179a005d037001527fe2818fb893b33c8c7d4498b9f5219e401d894b1e6e43e24bfc5031f591d7e3ee875f0fb525e63158ee292ef0de43de49758c0a074a4b9c2fd12df1afc12b496d8cf240824b0cf3b0015257e36284cc92b71adc2664953830642b2076c07101d9251e13d89fe9287019482b494180b240f249fc6a5205123ae02c88ea927b0644859493b80ce42ea49cc2671f9d24de3f68ed6839f124c0e7493580e60532498c069029524ae02c90a49247124c83149218922414248fc0672171246e1068f948b871f842e1450d8a921432488c60f1e291fee3f087fa8447083411141cd836e0732250c48f0941128e24784a28953123c254490b87823bea0f0c1b903c108fe107823e898312442604243841e090a120c20f0481241e23b8f0e90231f8c40848178fc6205a409c7e310251fde3f087f68ff31f843fc48158fc6205207ac90701e923a648388e89153241c45448a1920e2282448c943112123f64a1892290bf23f442f487d91fa21f2432c94110c923ee4a0891a91f3257c490475d92ea1d72430c97510c123664ba88d8911b25fc446486992fe21a247bc97f123d224e4c5889291bf262c46f48f592b625ba477c96d125522ae4b688aa90ff25e443f485992ee21623aec9610eb9172649f85c8917f24e42e4489f92761722449c9350b91224649e85c8911b24dc2e4440591f61012443c8f70809221647c840490d323d420240f5910e03d2430c88501e9002e430800a90b32164005486590ca002a42fc8690015216e0de90ae904b019c8484377892a0dda411c21520351a063f58fec84431a04110481f8072389a146c7e70519201e1368faa900b1fa4402480380ee3e4a400c1bd113d04060e081008ed31fac3b442b184320ac23ffc7e9103d1ee63f488228f471fa44124257842e095a12ac21704a913e624b84f883a306f40e841d3837a074a0ecc1bd03b108d610a823484670854119422f842a08ba118c2150461094e10b8252896f124c25b44bd892612f237ac7ed0de916be3f388028b471f9c40045938fce1ffa266c49509990cc610d83308acb12642b2422d842a08b20f4c1bf03d107be0df81ee83cf06fc0f3458f8fce201a2c4c43b1df112e624984b8899f01dc7a844cb8d824312264c077211d129e039909a87b711d43dc40d78fd2035a140c07b1e7d08262498f6e839f147425c41818832104c1da40a7804e198c12b400787b6001c10480a700d6)) (q (ReplayFast.packedGroup 6 0x2ca41bc806d0176399401a8e57014a00cc0c184d912be026c04f858b008a010c0be81631d8e3a64738848f041a0174079800b029d060e01a8e571d960b5c0a5c0351cae052c767818309c6136c4ba44a385a608c20c1c18300d6192c04d824500863afc74c825f14d9060e0a58ecf1ce2128c05d8e65030603cc01a8e570d622c662cb81dd1285052e32580bb1cca00d43528b1904ce098c75f8e990142010c769857102963b245ca8e71030638b682a859711db23b448c42f981e6029401982f8972b01ac0d28096829701bc04d84d509b2052a17cc49105f2415258cc6a50c9600d472b80bb1cca2c6474c804320a63b1c34d823105a60b4471c8e6503a23eba58cc6a500be19ec36889491de2090c1748ed10e8a1d1c76a86430c7229d24bac5791d912586021822c92a71d4c765493d8076123c07989610225207629d8ec88c9702ec732825d052e0a4c1448ecf1d7e3a64352867b1ee112de0368b188177010401a8e57017639c403581a101ee12dc7648061012e097414b827d05123b3c7578e990cf622da2bcc5351d9512de03580350132025c26a84db09b209f4767814b1d5d02ee05d8ecb096e1d4c76744b7896e3b242cb813f0b5a02ec76586a320aa23ec4a88ad909be3fb476344b781763b2c01a8e5700ba010403784d90136097414b827d05260a247678eaf1d7e3a641c084ad8cf607b205dc0bb1d9e00d472b853509473b240378f9085af3abc72e85371da102ee31b80351cae151c0ee8187027e01047cf81a71d7e14d476480bb0b160b5c13e8095096e3aba16bc06f006a026c26a814b1e823aba05dc06f006a395c0ee818700ba406c4968ef12156192c0a88eaf06f209f43628774806b01a401a825d01763b1c0228f150136025c76784df09aa3c2c7658ec905ae39940d08e710b2e3f3c82a42d780d200d412e80bb1d8e3c5476782d71c72011404d84d51d92137c76584a31ce216b42cb81030c6e071c57989751481128e034803504ba02ec7638f151d9e011404b81a51d7e099c75780ed85f603b205dc03504ba01a405d84ad1d7e20747578953012e069c0d28e651ce2128c48b8579121e3cec49e8e3905ae3b3c26d8ec90d6241522bcc4ad1d7e01a401a825d12a6025c0d38e650ade00ec74690f91d9e1a1c2bc8e98894712b475f8069006a09744a98097034a39c40d38e651e6e222c251893d1c71254e40e8eaf017600d4034800f00863a641318ecf09b6138c7648ecb0a6603a41808ed0903b12b475f803504ba01a4253838705f63b3c36282530cf23b241bc83a51ce2403c032848f034e39942cb8952895b00d412e80691bd237942568e99008615e476782671d5e0e1c17d865504a608c4119832705a20b24212847301d515e6034803504ba010c04b80bb0936136c271868f1d923b2c118823305a60ccc71c852b0a0615e473281a11ce216b42cb8ae28af300dc0be856f203e12a6254890e817700d412e8069013600a40218041007e3a647328e390d0e02ec75f84ad84da097c76784a71d5d02ee1228e710ade24f479e90f8806b00d476380bb05123a6414b8ecf05ae38e4149827d095900d605d82891d320a5c767867b1e160a4c75f827d1d5e01a401a809509aa3b24842806703da25241c08f4f1ce2007c45b4035808a02ec1448e99052e3b3c16b8e39006a19ec1498ebf04fa3abc03480990af2399469681a11da639c41a1806304463bcc325457981760a4c75f82971d9e0a2474c867b1e163dc205dc069172a39947168ecf094e3abc78a8ec7007615bc40e800f008600fc74c8e390d0e3d7c04f817d01763afc1a08223116212a679d81c7022902ee343856f0076123c10782451ce203cc031893d111215e479d88591166243c7d980bb09513d7e03484db21f241ec7644f15808a138404d4e2d85ae38e47858b951cca01a48298ec7008a026c26f8ecb038e18dc517897514e92e5603480410136025c0be81a1103a39c476384df09aa13847658ec91c5a3b3a40ec0692126207476784a7052e3abc04d84db09c63b2478a80ab1e9e24242518e65034239c42d68597211e0efc1dc83811729128e01d856f094643e427d868720920b4c74c4f159d96126c839481d903a3c2e34e86a5070e3aba40ec2d7103a3d7c765481d9e163b2403484d9103a418404d4f0ba1261a8c78a8fb720aa4234738481d85ae38e401b909302fa03c47858e651d1a15bc4878f3b10393c2e33c9093034e03dc75f8e710da225247db90551d92136449a8f0b1d5d424e034809701320a5c13e8ecf1d5e0b5c83086a51c72007c842894b12923cdc7a7897f1d921364765507b9e9e2422830c2d71c7209f475786a520c23b2c4bf8f3712964212830c2d71c7209f414982891d3200d433d8eaf1d7e01a483d84d9012a3b240338f1520c222dc738507b8cf61a9404c8f0b1cca3dc67b888069e17068473880631c830e0477f44ad806a19ec75786a51d7e415c7d48ecb1296252479b8f6b1f7243e44038fb30446159c73280bd06660104256801f027202540d08e71096f0ee472044ad808201a47a78ec909b20264785811714750b5e01f80ab096e0b5c13e829305123abc74c86a5095a425c76344ad8cf61a9475f80690d9e252c4a4894f1ed63d3c7bf88071d92399426a8d2d01323b4c0be81a106860f4c1c08e7085af12dc055803f00d2) (q (ReplayFast.packedGroup 6 0x53c757800b1c46395c28a8ecf0d4a09a4869904b12a2441228ace5712ea43fc346814b016e013c85884b90af6444434690ff009e12e47a88ec91cae14542bc4f518d1a43fc0a586b3009e134c85885771ea2175c7b284c700f216aa7a8d0ff0d1a013c26990b10af63d440a580b722231cfc296510f805a060a886c0490461442e3e584831da9206640c847ca1ff39940058e2321fe3afc0c9814f1d5e09940168e5700aa01fc825895102961d043238ecea213053c757800b1c46099472b8055048608fc35883811d9239c426b8feca1ff002c7118e65005a053c75790ff1d9e09a4352853110ea412c79b8951112a3b1c882c6d1220319cc33d86771d323b4c02890c4a17f1a6c85f50ff8e82052a87ec04d21452d6e3438b5aa1f718bc771497589a613744ba50f5801a08ca878c00b1c4600c42b390f88ec71d8c19850eb9efe0f4a31ac6730d361a6431a8ec6a1d3013434c836b0465439601590e4a1cf1a6c02884bca1cb3c3c04150618d4600bc1d0c67b1fcd0e7632b82b10849053e0a586bf0016388c6f48de505fa053c12e825704aa005c00687411d9e09c41378ebf1d320e841ce9061084a0b24871c6f30561053e0a5814f21bf1d04767414f9cae3c3c0058e2300aa434c71c814f1d3200bc041414f82960bf435f800b1c4637a46f2827305a6012412b8231029e01dc34d8ebf1ce23b1c0c490dd8062021286dcec90a6a1d1c7654f0fa0963c3a86cd04b12a24082869c02b1ff70154041495381ee0d8409c414b92a6052a13ac27521ad052e0a58ed180163fec71149539da2254c767869f0296434a862c28706c608ca85fc051216142f602b802b2173254485bd04b010541a6015869f1fcd416e7918fb89fcf416c04142f78092125410a80750156009c07c8de91bca3f9c074847720d20bda85ac2e920e142ce0bf8084a15f0a1c8428ebe839f1a3426e81ce9a5b013c69641cf8096073a856c5f30aae227e28888f9113d42ae4ff8ec6a1531a347a850a58016388c014802f005a3a6473290a3851e1a3c84fc3610465425e1a1909ea11b1f2c76a4fed80f23d924a9cfed12a541ce3438fb89fdb3b447f6827f1d5e0a2c74c800b1c4641cc71c802b0296425c40e85332119427e3428222a1370d045c550978016388c8398e390056422c0a58ed1010621d479b89ff212e3b1a4ffc68713fd425e26985331d91424e27986f4a11f0c9c1db508d9d92395c35b8376a117002c711805900aa3abc2538e56a0e73b447f6827f1d5e1aac0058e2300b20a2c74c802f052a3afc0a5881d1cae41cc842808510e63bc47b38e7100e2401a842c00b0332388a839c00b1c460b840cc8940a0370e045c84fed8296422a7b0c6851ec12076355805905d2020c16bcfd30485052e768814b103a3b3c014800d0016388c16b8eaf04c2099474c8ebf00a201347638e6505ae3abc0058e2300b2065404088751e6e3e467e28f618f9e3b4a4a3c00b032a388a16bc4a71cae14ec16b8ec8903b00a4006800f0016388c134826f1d5e3a64028804d1d8e399440e8ec90a76395c17d80e8903b19e40058e2304de3a641388ebf04d23abc12e8de91bca3fb486b86c51cae39c44a3805502fe0b441ae8081045e21d434c8f370c6b43ec769414b9da2207471c800b1c4618d47b08ecf02963a64130826b1d5e3afc26481851ce1052e12e800b1c4637a46f2868f04663e44738814b1d5e099480d8ebe829701dc0a5501b8016388c7cfc361032a39927c8c00b1c4606240bf8ebf06c239927b0c00b1c4609746f48de504d209c41378eaf1d7e3a647c89061128e1954119823106a60b247b084250742094a31ac00b1c4600ac12e8de91bca3e7c76486351cae0154040887510fe406c767826904e209bc7578ebf1d3201ec362894720c30b441ae822ca037002c71180a520363a641308eaf00f60b5e29b82d6a037002c711802b04ba1a3c11882b3017e13ec7a88ec70a06254a7a8c4d3097118d60058e23005609747f68ecf0ea63b2c2538eaf04c201641328e9901023afc347887904663d6c1b083631cca3b4c3e88ed50c6a3d427f6c07504ba002c71182691d5e0bec7d7c6c504ad3e7e12e800b1c4637a46f285331d9614ec72b87531d9e09a4138826f1d5e3afc74c807305f6094c12b839d07421954119823106ba0b24212481d8016388c7cf8e9904c23abc1378ecf04d63afc12e881d080e002c71184a71cae132473886b903ce06140ee8faf0eea0fac508481d894e1ae47688de91bca20744a34fcf801606147114faf9da2129c40ece5700f620727cfc25d0016388c7e78ebf1f3e3abc1348fae9f9f09740058e2304e23ebe76782d310d53e7e12e8de91bca053a7c8c07b00e63b2429d8e56829f053c1698231205e195432b8353128e3d8400b825505620e84212414f86ba053a7b8c03b0682088a7b3c063070243da7afc6990465192e01e864b04453c2e2e585aa9de7055c080409d80d6069404e486b8d1e08c2325cf6b1296408216dc03d0d0e060c1a0891310d6088a16bcf671d95060e2b790f8829f0b6c116414b8d721a3c3ba825704663c2411840358d3608ca005c14b1d5e397476880351cae002c40e40bb808a137c04d40338d3608c2005c14b1d5e3974768827d00da02ec732800b1c7200fc04d84d509b63b1c767869f0949002e0a58eaf04fa) (ReplayFast.packedGroup 6 0x42141ea808483cb03dc0a580d5029e3abc358800b1c46016406d8de91bca3bc47db8825048613041bc82e10b1605ec0f181e5084a1bcc82042e38016388c06d82e306b20da4732804d21d20d8476982330cee0d7a1b4c35905c6052c06a814f1d5e1ac40058e2300b2036c016808510ea21cc778824305c20da41b18ed30cee413a1b4c00b1c4600b479b8635030a03547ef823286b30b8c0a580d5029e3abc35881850016388c02c80db1bd2379475f8205090239940168085128221d4439904b05c23cdc4458ef11f6e254431a882509820de42c58ef91da6145433c8ec700a208cc118833306b20da42bd801f09fe078c0bd457b8016388c01680d51bd237940778f7d03c603c4086c425021a0b340e38e388a2b036c0058e2305c608142408e65005a413a27fc00f01623de41194481830a036c06a800b1c4643a407b8ed30cee413c1eac03100563b1c71c80ab1ef90b8e0058e2305c6066475f42e38016388c7cf817d1f9e39c417189471cc90b8e0c2800b1c46052c06a814f1d5e016406d804d01ee08cc33988b6830b002c71180d500e239c40c282e286bf1a6c76382ff8062413a171c00b1c46035403a8ec90296053c75786b100e239c406d8087041721cc103cfb720a908160a580d5029e3abc3588e710016388c02c835f1d7d036e06a814b04ba053c06d8eae829f01cc4b740db8296002c711826921bd03560058e23029e3abc87f80d504c215ec0268e9881ab002c7118e5700aa145476380310106412c4a8820501aa3ea476740d58016388c72b80550a2a3b1c018808301aa21d479b80da840b03540058e231cae015428a8ec70062020c43a8f37029e3abc3528ecf01b7002c71180311f2103560058e231cae015428a8ec70062020c4398ef1029e3abc0a582ff01aa0f5406d82051dc6081487f80f71cae052c317817700f2436a06dd0ff07aa03dc09f8ebf0016388c72b80550a2a3b1c018808310ea3cdc0a78eaf02fa3f1476991111ea243c427f874306fe0dec06d800b1c46395c02a85151d8e00c40418877115621d479b8fc51da6444487f80f721e23d4427f814f1d5e412c4a887cb1d9e21e47ad88731de21ac411e8ec9221201e47658637040e16fc0ed858b02f5036e0a78eaf0a2a3b1c0058e231cae01540188083209625443e58ecf10ea3cdc7e28ed3222243e42b48877115621cc778848f21fe040c1078de31bce090c17180db0c72423206dc2070416036c24088608f971a947d447438016388c72b80550a2a3b1c0a78eaf02963bfc86f43d5801606c475f814f1d5e39c41c0800b1c46062406a8e5703ce2c2a06acebf0016388c0a78eaf01aa06643a183d51ce20e0450d43d59cae052c86d80d50016388c75f81990e8643fc07b8e5700aa14547638031010621e47ad807902ee162c1ea85be8e87002c7118e5700aa14547638031010621cc778814f1d5e052c17fc37921ee1a9486f40d5801606c40be80d51d7e002c7118e5700aa14547638031010621dc45588751e6e43fc0a78eaf01ee3f1476991111ea243c41ea84ff0416081c24181db1daa0bfc1bc8eff0f963b3a27fd0ff038a3b4409d42ff8296082c2418ed505fe20621eac4ff0295035675f800b1c46395c02a85151d8e00c404188771156052c23f819907aa114c06a81c5041613fe31b86391d961d0c76a4205a1fe03dc0058e231cae015428a8ec70062020c4398fb7029e3abc0b8817500f2162c76486b1098103560058e231cae015428a8ec70062020c43a8f3701aa3f1476940d588fe43fc7a880d51d32013434c90e9062e08d206acf510016388c72b80550a2a3b1c018808310ea3cdc88890f91f7217cc87f90f1033221dc4558f6b1bc6379c7d9822308620cd406a8205041618640ee8e7101ee04ec02385691c7213fc15a8f8481ab0acc7a8800b1c46145476380311cae015404188751e6e44447dc84fb21fe43c476880bd0276035471c4f51a222002c7118e5700aa14547638031010621d47b590ff06663d42768c00b1c46145476380311cae015404188751e6e3ee47b590ff009a011c74c8e39017a3eca1ead0ff1da203dc09f800b1c463afc0cc847f1cae015428a8ec70062020c43c8f7f10ea3cdc0a58fc51da6444487c83d5220211043a2848ca223145476390ff0d0e19e474c8ecf220b0a2c8745101829e3abc1bd837f0a2a3b1c2b485670016388c72b80550062020c43c8f7f10ea3dac24790ff0206083c6f18de707ae0ccc09d804d008e3a6471c8fb3056a0ae40528861910e218442e4f5184460dac74c4ed19d7e053c7578e571ce20ee40f3838103ba294228ad0ff009e15ec28a42e78cf600bc352805510ea21cc7b58ef11236088c83890f7064610c417182e712eb23cc46082c28af743fc0a78eaf0016388c130826504d23a6475f90a31d9d1456768814f1d5e002c7118e5700aa21cc8258ef112a2145476786a512ea43dc880857b1d7d145643c8f5b0a2a38e487f804f1cae052c0058e230d661a340e78ecb0a6a3b2426990b10ace3d9426380790b1639c40c585bc92eb412c4a8814f1d5e15e635286d08a2b053c757800b1c46145476786a51cae09a486988731de2015487b904b12a215ec2bc8ebe8af7053c75786a50016388c13490ff009e0e0473886d101ee19cc33d86771d323b4c1b5857d046a439c065813a8af3))))) (q (q (q (ReplayFast.packedGroup 6 0x8ba3e5c6051e5d1d0e3a1827104da099c6fd837f1bf91d0e6ff826f04d238fc723837f845e08b432a800d04ad0da630281d6857311a41f1848c85070a0c15c806700ca380215cc2831c22018c701428380ae016402d8e6a82a3016435880851f9613020a5c1970ade00ec79490f8821b285c06e8a1081ff1a3c021823081e3136c4ad40d5807a425c7968fc48017052c06a80f102a20f5407f8ec900161ac413f8eae8017002c73880db829603541ea80ff1d92054407880db094e0a540868eaf1d7e21cc778891e8017002c3e58743029603541ea80ff1d920ae40a880f101b603643918de31bce01c4086887510e63dac7788fb3044610c4253829520fa3abc75f8e39104a090c19a82b506fe0d7a005c00b1cca1f2c1ea86870d0a3b1c6968ed2821b1d0c0a880f1052a0da475f400b8f961d0c0a580d507aa03fc76482b902a203c406d800b1c46378c6f388191d7e0a0c75786b1021a218483690cc90c3206475f87cb1ec20542086c14b01aa0f5407f8ec901e2054440c8ebf05063abc35887430572036c005810d1c4520663e587430572054406d800b1c460d040c9808510ea21e47b58f7f212e3b4c88583d68f970544078828b1d311d0e0a580d507aa03fc764815101e2002c7118029005e00c4016802b214a3a647638e651c723afc10a8279092602ac757893b1ce21bce0388ee48c6b1ac412143d582a21b9c07843698572036c0058e23210a021217bc5571f090ae6845815181e2002c71181511d320ae402c82731d5d0ae60a88e991d9e002c71182b91cca00b41b442b985723b240a88e9901e2036c0058e2305ee38e401583d5209642bc04243d587aa3b3a17bc1511d320bdc06a44ff81f20cc215ccecf0016388c35184ff005200c4016802b1d8e399471c86350016388c06d895120960ae4043463582a23a6434d8ecf01b63be4769836b05a608d22bdd04b12a23be228ad10711790c16039830489ff3b3c0a88e9906d30da482583d592a20f52240c0711faa05ea1eac0db0c8d0ae60a882b91d310da606d800b1c46021415cd0af01e1054676780db01aa03640a587230016388c6f18de7005e0544764805b057201cc75783a306d202121d1c67b005e21d44398f6b1de2246c111907108620a7c0c2436981aa01c47e78e708573002c7118ecf02a23b24351805b01b603541b48e3907463abc15c88ad11663bc47db904b104a1304043858b02fa050c77d8e708747002c71180db01e209ec75f90ef0cf6036c86c436981aa41f40a5415181aa052c03a815106d10e2e31781ea82a3002c711802f01e2036c0a888b32096021c8428ebf04f63abc02c808282a3002c71180f101b60ae4757827b1d7e054443c90ee82a303c413d8ebf01aa052c03a830506f20c0435e8f430b16002c711838b01d640dc73881db00ae06240a842b99d9e002c711802f01b6246c15a82b90cf6088c0a580d501b21c8c6f18de700b2061485b88bc830b1a9402c9071090243da078c0db01aa03640a587230016388c6f18de7029e3abc02c80f11d3200bc0c28075010621d44398f6b1de20e8c8038e3907aa3b3c352867b123641c487b822305720ad4240c32308ba0d7a1eac14b01aa06141d18075200e38e40058e23029e3abc02c80db01e23a64017808310ea3cdc07f84d709a642ac76543a382960c0406a4369a0fa38e21b3c45d053e0d7e43488cd05e10c1e358802f00b2020c43a88731e6e3dac7788fb71f7243e47d98223104a090c26084f10aae15ac218832308ba0a7c30d8f84830b3b240a590df01aa03c474c814b029e3abc0058e2300b2036c83040ff80ea2452078c0ff1cca43a4769800b1c46052c06a814f1d5e01640788ec9030a24541838ecf0cee1a9402680db0da2252c79b90991d8e1a6c11983610fb10c1e02680db0016388c26990a31d8e3afc171c031033e08168648fc481ff06140788ec902961af406a8f430b16002c711814f1d5e016406d802d01fe3b1c4a380850ade3e620f2c02d21c23f4444a40ff830a03c4764814b0d7a03547a1858b122a002c711814f1d5e016406d84d11d9606548708e2710f103c60c2814b01aa053c757800b1c4637a46f282e31d9e1a3c0f28e65005a03c407f82051ce20d7c1a9836306ba3b4c183823106ce0d6476384931fca10940f183a307ea05c21b3c00b1c4600b402c80db122621f486643078016388c01680db01aa003c02883071d8d0d7e078800b1c460794732802d05c63b3c3478185029603540a78eaf01b608cc00780511d8e1f3c7698307a0f60d62102c00b1c460794732802d029603540a78eaf0d62016406d810c81ff03c40058e2303ca399401682e31d9e1a3c0a586b301aa053c75786b1030a085402c80db1bd23794008823306a60d8c1ae80ff1ce204360bf820b010903fe012801f01fe1da433886f3084a0c1c0f180ee81e3002c71181e51cca00b41718ecf0d1e052c06a814f1d5e1ac40c2805901b637a46f28ebf040a064c042894110ea0b84445835f003e004407880fd01de08cc11881e306661114086435f829603540a78eaf0d62002c711805903ca399401680db1d7e064c04288731f6e13042c58ef1104a0de41028185036605da1acc5731de907961718ecf0d1e052c35981850016388c06a814f1d5e016406d804d214608cc75f820506ae0d9c07b81e510e6) (ReplayFast.packedGroup 6 0x3f44563508b8c22422a290c6110a413a2e2158e8aa273184422788450b5d44be36487d8a24f184422788451e71445e34c82349ca71844729511188f244063d6862d0f7142b6092885a9e3b111c88b4e8b853e0b0a045c51301162b1a742c55711251d0e12483b88b871cdc742408b94aa144c3a1808b0c0a421456f408b94aa022c54190110a8e18943f186050372153c4288ad50c7e256c27885d515b23a2c56e882d0dfa17e42e1897b1306224c47c85570a162b5c24d8f03824a1602745c44f1e3e075479c80b715ae1bdc85645698ad2224a742c4790f4539563028f049ca7048c2904e25908e190a290c44f1db50a362278f1f0a420a324b7c0dd0e560bc23a1ca3b03e62b1a289cf1d07f2022c52a8f1d12de389442b843d063a0c5489f8a6d0c861d1c3a980eb0a261d0c56f4e25863a29b489f8f1d011629544b78e25225e2ae2712c3791e3a022c52a896f1c4a3954729829f1505395623788432245394e11c8a5508c63c0c1758e5311a2229c52a8adf1d1618940f04e5394aa022c78e896f15be44048934e4d8c064442712c08b14aa3c744b78e251c9311bc8954e258116295478e913912de0c7418a885707f244ac32184530a9e1d1c3a7875301d6034c3ed86230f262b7c89f872b01ba1d0c72a8e251dd20adc5c1474381ba1cac7298e4d04ce09b43a18e491c86010c7424ee98e563ba440b51398116295478e896f063a181476d811702421f2c1fc885512b6190c15c854f01a2005c04d8ed382f606c24b7ced308822a0c18e81b9227202dc78f81d11e62048c536913f1552118c14f821f086225bc56e8ad511821bf415f5139863a44f476d8611037244fc231913908722b7289cca6d03a20fe489c8aa910a6448c2088ecf06da1e2c8865139a27e0a7c89c513d863a06e40918a6d155244fc218829f227944fe18a8a96a27b0fe489c84532277214c2465139843e0af4460896f90a644e415c8add15721f844b751398882184478f884d1db602dc15c91290206048c55c86f721be2aa289bc6c304a944d62b18100a2670fe4898c849091944be234912aa25b02f471d512b87f2215424650c187f24302894c4431e71449e313862508ce0bc446888cf114e26440f0911f102e04fc41487930c7e44962e685aa9dbf189423387991dbd448e21e83ed091944860398252a23f119c3128814a23b18a431f511b91b20d2a88cc46f1072123288bc12303a1445634a8230a22710dc4a387711142261c8465111909e3ce2885c29f12e944267fa88169dbf052440b8edf03c14406391872b0a262b7a87fc8f311820afa878c3ef091943be03b8252a1bf10c419183c3043e0d2446282c6a1b71a5411750d98f5e1ee278eca5521b2110450f81f11475221611c845f0372221c44288e3119e3c7286cc8531c460c5452a808b063a2a0c50f8a97157229b4231829f028208e4781862305d6078445388d0a19b214c711433b86760732864c54f0c853c6e8468f1b03994306220848c9193232443781cca16f110c4268dfaa15f1c5c14650ab8e56205a852c2c7118a0d42851c609088621346f4508d8dfa17e43fd508b889e3ce2842c629107a18fa83dc5f90b8541b622781d4918b236446250418ee237fa809c83b0e6e219a7eac48507fe0d327e7c42b0585144627885109f97093c80947098e2a1c243384f9f88b6204a7b0c3cd1f79022e0458a549e5b10d43b887f69da310fc4248ed081170c6c0458ac696931134796408b83e6022c51d4b1f8d2642c2448c8911309022e0f9844b1fa2181472b8edb1faa048c7cf808b15720c8c1e08fce811707cc58f8fd11cae3f5422586051db6048c7a58ad71f3e032c4db89b91ec211640af8fcb0642395c0af8ad50be610a40d8808b00da29b41d983cd08ea2b7c7968add105a2d227e5cf9f036241040458a6c9f3f1dac7e58f9f15b941061e68fcf9f9e3cb456e4fd183f62b6a732c42f16933c443fb4b1f9cca07ec56d8e651cae39940f98b1f1fa20c8c7ea83f516913f5622586051db6048c5544fd187ea39940f98fd114762b742258f2c9fa30efc7e58fcf94762aa422580cb1e96181476d8ad515ae040c2f98dff105220b431f862915bd3f2e51d8aa91e961dc456b4f9f889a211c30185ae9f333fd44094f9189e2142a7c2c12b0b053de63028f60906f18a441b863e9ec3200476d80470186045c0134dff886a37fc3fb4f2d8c063cb2794c697097139ae4bd89250a812c7e18d8e6b163e395c1f58ab8963f3ca458f4f518abe0402796c84b1d313ca61f58bd89e3b0e440ee82ea9ce3188c7384ef5811606c2772c43f1dab0fe42464ed395b607d451d4ed19e3e184416c8f389d9f048c1b84ecb8ab616a2764c8131fea0e4a763c23907253afe27885409d5f04ac1b848e5919e239274cc7191e7139c606e81e09cd707dc732c31b158d395e52a81f7143d391e3158ef69c7f409415f4e39864608e44428e27919e0bb2711c46907ca1232708c6c1098d380e31084f11251380639588149bff3c741a64929902a24a42a04dfd816e07324c9c1311db523f647e89929bf71e1c2d74de98f0a16ba6f3c6051d21378e3cc88129617215449d496f864623ca4adc6270c7d251e21885f3017a250608581cc927717fc31f49158d824302455c8fd1309225634c822e90ef260c47c851090c3013411648198d1e)) (q (ReplayFast.packedGroup 6 0x5f40e48222847b063c66c80b91b7a458c26f8c4f09ba3724137867b09a236b40e081bd0afa04d40be904e831f02e46de916309be313c26e8dc904de19ec2688dad032a413a06dc0db18f905fe7908cac81b7012c28e8fee818300fc04d40b9818232b411f817f017231f402580db09aa01bc8d541479bbe1f046f240db82fe124c05c8c7d0096036c16b8d5f189e063c0608cad00aa051c69b802f183606d4041881d05ce08f46ed40db8182036a16bc1c10386085c03d802682ff0304656817f047d063e12e814705ae34da0bfc5470ba617942938d97018232b40a38d37017231f40bf8fef056600fc6278055031e097416bc26104de09ac6af8dc9110635f20c7c687007a22bc7d940c1831e06fc060828f860203aa060c0c11b59063e05c8c7d0a8e05fc0e181bf00ea0c3c072417f8bca06f42e981c301a603340258526828f02e463e8049037a070c16980cc81b708fc65640c18a66376a05cc0db195a02e40778d5e817319446278059046e0e8c01580db195a02e412e8265234e35f487e8cd9018201d40388dad1a0605fc04088731f6e24843e48de481830e8c87e8cd90d1e1944627802b0382070c7be8d970a06071c0c7808110ea3cdc43f83590182377c159915c81730e8c10a8651189e036c65685470bca174c05b852d038206f40e184a71b9202e47be828b1b2e140c4ef8b3b004e013416b40b98056016404188731f6e3bc443a8237041e17942e980b70a5a06f40df807500e236b468190bb09221ac441284c1051e05240a38b61166a02e442e44a78ca2313c0158059010621d479b83a301b632b42a385e50ba602dc29681c103861b244bf8d971efa082403a84ec87471944627802b01b6306c0da8d37094e3724137867b13fe357c02c90690746020a4ffc0db195a03be17d80ee894f036c65689ff094e357a4ffcd3713fe365c3288c4f04c2194462780590056036c65681bf010621cc7788fb7011606fc2698dad0d62209486884c104860de4681858b05c212024ffc651189e00ac06d8cad13fe244c253887d1abe016413080828ca3036c6f88cac81bf07040e1918481b7151c2f285d3016e14b40e081c3014a036c62780df1abe14dc29a8ddb1b5a125435e806f0ca23d546cb84db006e140c6e4897f121a220405f82b314de26ec0134a6f837a010c8d48a6e8ca301bc022918d09aa197425c40df81b6313c72e80de85af071c66c40db81be19446be80db005607040de82d704ba09cc13f90d31a6e372443a867b1e6e3dac11189ff212e201c1998d971bbe3364027857d0275220e26486b90bb6178403d919e8ca3036c06f827b05af0bf48d1823f8a6a36b206dc23f01b5037e29b8dda81b7434c7e980a500aa357c29b8ddb05ae340c01590d310ea21cc8258f3701be254406d9045047b1d046e440db8a8e17942e980b70a5a0e0411e838f1afa036c3e48dc912fe365c32890831a6d19462e985e1050e014434d90e707ab431411983610b050b5e6af823f05ae151c2ed85d3037e037431e863714b90b5e02a85371bb614d46d680791f421af47aa83d50d5e0b5c869423fa34e14dc3a08dda81bf083c4418ef1048608fc06f8651028a21628d5d0951ea946a61318d36a34f357c1348dc891df23bc7dc51a58cea09a436740ef838606fc03980eea3371d3c3a685d30bb619048cac1bd037e466c8ca4fe194ba07c45214df180d23c8266ec5fd08761fe2640cc81037a14dc6f88cdd0c763f828d1c07b1f5d320629b8c80a343176c2f0907580f61b1483a919f9e86467612d85aa9a7734ec1378dcca337466c51681fb1485466e10081f314b946560df81bd232942ee6af8d031b5a42ec6be4689803600743598688a333062c2cb8150a32f06f40df899d134207cc4da51958a262b3a8c9cd3b0a7632528b6c693008a137c8b64a0b8b2e282a8c8c3eb02c6463e3da83b6a31b07040e18493008a009a8c5c8330b5d462629a8c94a30f2b5451d80bd150529be0498a2f14de02f45315185842a010c01351838efa16ba8c0c77d0ed145fe3e485aa8d131a2420d85e10dda19c43e787c90ed145f61ef8370a29701348a5517b802a19c27e6c05b1f9a1e7a4e2c9c50b662702830c05b20c145e602d84c0a2ef07040de804d026945d61b5813aa2e7124c24a84ea9f2707040de85d30bc204d47c98132a2e316ac7a1516f8d421b422bdc57b010545b628d84b8a2d7016c135864ca2d3099432650958382070c84a4bfb90162fea8b3c65f0e4145962ca8150a20f441c1105163837e022a8b0c5091f71441e88388b2987f30fc0288045186530fe61f80431a4540fe1d2903ea2bf1ae412b48ed8b2a23b4844515d86c608ba389c7070e2619c28adc499092a16a28acc845089e184489e8f390efa4522481c8e312051bc63f686f10bcd455e30580b30156179c20781d6a2ab3c7c0238520a2a708041018a0ea2a3059c0b58026a29f185c3f181b70be222328a6c55b0b01452e1b591168a2317b428851498e221c14338514788e618bc0b681ea9fe73c7c308844f1db6011c25e8ff30e22163a8a2c47302b6079a8a1c62f02ba07a28a0c62f02ba07aa89fc4650e563bba72bc47302d2079a1fec0c903b10b1e2ee85d70b550b0616383fd0581144e51c81f514a5022e0458e570a262b1a89ec44f0b5d3f462fc88772119022e2898a550116) (ReplayFast.packedGroup 6 0x18f2173c1c3037e0bec072423d847a09b46548da90a76373211ec5e50bb6174c2f091931609079620a840d01be1d34246417f81be06fc0bf808b00da085c8c68d6d0bb6174c0f284951e82136416b863d1aea010404886371992453459841e59cba36046b8823d05f6079211ec06d1cba36040e181bf01ca079629d8c9c8393068404b417f81be097420d81470e9635e20b9c69505ba08c20a5cd3304be356a0a3c14704da099c68b41479a3e098c6a540df84ba06fc0b981c901be022c10b81c10386024484a80270eea0f8c8cb40df82e606942ed85e1028e037c8bf80f081bf07240a3849502e606fc06f84d90115037e06f81c10bb6174c0e181bf0c7a022c0488027138e18dc17c414783923c843a581c902e606940d3817d04ba458c04881e522da036c2f285db0ba617840a38ceb192a34cc5828cc11a2e03cc0ee85970d4a250a0a3c5e10ba616042ed85a905ce051c6ad8cef1aa6331435180f31631051e0df817f028e098c0a58cff0ade07742cb8b7883cb07040e184e51efa08f20e4c173037e02340454173874609740e081bf083605cc675806b02e20f948cd4173874609742ed85d3038606fc2688f730e9e1d3439e874b233619040b98315094e072404b80e503ca010464082e689a30e8c034806d00de01ac6488cef19f2098c67f86890a76341a253c25d0bb6178467f8263233a33ba0b9c25d038206fc0b98cff04c633bc72e8d071e8233e4268825305f6129a268ce5d1a0e33e42688387094d134667c8d07038606fc12880e5094f14ec648441b8086036a1d1c3a30e9e176c2e9863c8747061c183c1bf037a3f8a17cc1e5000d08f611e81e505ce14d40bf8d5285cf32a41318c98847b176c2f285d30bc2001c8c48b0483cb355c1318db882ff36a41318d268297348c1318d92828f33541318cc081b70b5488a40b9837e02e46de916301b6365c0a58d37007a1a1c0a38c4f09c613646e48dad0d4605fc12e826304da357c6be81c91a06415448b8f370306336402081a71f2507260d2903f172905fe8b180b91b7a051c62784d91b5a138c6e480db1b2e052c69b86872196458c05c8dbd028e313c26c8dad09c6372406d8d97029634dc343803d038206f487c81830ace3364020813b0666192a0a3c17f1b5a016c06d8d97029634dc01e81c91a06062c040916300fa05fc06d84eb1b5a365c43a88731e6e3edc84c879f028d07268b1807d02fe036c2758dad1b2e052c69b8687007a306c0da81c9060e3f346af8de504fe133a0e4c14b1a6e09841358d5f099235f20bfc0db1b2e052c69b803d22c602e46de84d71b9209bc0bf81c9033602120e4c1c919b2052c69b80b91b7a458c26b8dc904de01f406d8d970d0e00f40de887520963cdc7b58951213243e4111916f1bbe159c1998de5026e3e843e181b08393052c69b80b91b7a458c26b8dc904de036c6cb81e502ff014c02a817e8297036c6cb9163017236f40a5800d0052010c0268c4f19b207246d684d71b920654746891310fa14c404080871abe015412e8faf05f632b20e4c14b0086313c02d804d19b200a40ca80810296458c02184bf01b613ac6cb804d19b215bc627819500b600a443a8f3706b208f46ef414b829637240e4910522c6052c6e480b91b7a135c6d684e3189e016c0e48cd9032a036c6cb856f047b1f04476800a839302e46de9163029637242718c4f09ae36b402d80db1b2e1a3c206841b1bbe426448489131f6e21f43cf8de503923364870825d04661f241b841c9a2c602e46de84d71b5a138c62780db1b2e377c84c89091f6e1e7c6f2891310fa243c7ad856d0bc2174c2bf805b006243f48bb8d7d02fa45a404285bd1abe09742cb82e68297085406d8d9722c602e46de81c10bb6174c2f081c30392313c26c8dad0296377c2bf856d047a45dc04681a1004e340c8ad8a0a847b02e46de91630392313c0a580db1b2e13646d686a30cf208540e0840d0836070c0df8cd90076060c829890904ba3edc82a8d0300d6009c32d823306e206941ef81708297458c05c8dbd0392313c26c8dad0d46036c6cb8679014235f411e8cd920a6052c12e82670b2a165c6af8de505cf133c681423d838206f4874836b012a04ca0e4c0db1b2e19e43648215038206f40e18031039236b424a82d7004e469c029807903ca340c66c818b010a21d479b90f92132159c8ba8dde8393036c03e86c922c612fc275418f8d32431206dc0b91b7a036c05c8dbd22c613446d684df189e016c26e8dc90d4607042ed85d30bc2070c0c78d371efa014434d81c919b208f48d3827100e601dc6be8cad1a0616a4862859705f2377c2c18571141108f605c8dbd22c6137c62781c919b206540c78d370d3601440e181c11efa00ac2688dad00b613746e486a3037e0214439904b1de23edc4a8917920aa433c2c58d031bbe01dc6af882506f243140d981748393063c69b8051017236f48b184df189e00ac2688dad00b613746e481c1037a08f40e48085209625448678ddf047f15f48ba41c98d36014405c8dbd22c6137c62784dd1b92097413881c9046508f602880b91b7a458c26f8c4f038206f40be819f026607261b08d7c831f02e46de916309be313c015818f19b2013c05c8dbd22c6137c627802b031e336426e8dc904de19ec2688dad037a08f46ef90cf129642f48278f6b1a06))) (q (q (ReplayFast.packedGroup 6 0x111c804481b8ae6262a20fc4f518a5106642e87af10350ab620c840b083e0ab264cc41908160dba64ac0e1004d0cae19587688837106c1ac4c9186de0dc4646c04d046112ee3d684ba99130ca40134c858f161f52621c12b1885320608e802698fb012c2774c6b9db631ac0eb42ad9e260ab42124c7988b211545b94c71809221aa635c04701a1318e0eb8edb008e400a62dc1730ce2008c0744c57892612542724c5383d63b8c03880e8903718c423d885d03d63b8c3d680711035313e00f8176815313bc05484e4989701b41294c478956149a621c4ab0b090d4e1a98424904f18c423d8826987f04c40ec49d38c16274a61dc2a9212530de23984249867231c74544a38092128a4c9c447132530be095858498571e4c3ec438b88ee0e2a613c6711836308e12883b48edb1db43294c1b8f521ecc3384b79888e3b6a398c7310e6a19c25bbc6a523492d860de915696b701648b4464b8d0e192a4f4c00f13d1250e3c68942966b1a7c7ce46858cee45ba11ec68504792cc62219132964f156c78145118a92144258fc4471d9d1f961379060873f016485a41838076060a0ddc0fd073d03d60dd80f48ebb1f943ae493d8c4a24f2490c4611241178622485e0963301cc881414b8406052a586c03d20e518d6033863495ff1a648ae4a6f8bea3cb2506c44322310d6601d8358941710e484649938c16264a41bc603106d28262368978922306f44884907837e241a1d2c44103a90d6e1ad83a48067014401949ff88863932148c611227903fe14880fe92bf01ec4af482380a2208a4f6c46d2281275e315863e93ab075c8aa80d093a73b6c0eb80ab1e91259e09781d892870c9c098917c927b119c409478f889204ac3c78370924318746f148f18c5211d43dc48af88963de2444c8411009220e39b887f9076035a42fc62b10ae190242ec63108f61ee242cc4f10be61722344c5cb0baa19463c68f848bcb056c23983b28bc31e1c2d14531888611b489945239dc6022a28dc7ad0fad145e30781d689bf11e439b882089af1eac47844d588f618c406b87b90e6623c2268c47b164d12a63958bc8894f145c29185e6882b00c41ccc679209e1a8c33c90210062252c4a48f371f6e43e42da9178872f0e641ff8396881b00bc33d904e874b03e43b143a380b241c217cc67912d24262173cf371ed62d6a16bc4e1218509e61338efe84b701ac07b81a102ed07c60f881f9148508f61a3822283cb41fc12141df870207b20dac5351961067601e86871f6505fe13c80b882e700747ee414b837a06fc10081fb15fd05160ca8f6282271a1c7b840f381e628640838a3481e7042c0848a0e817301240b9405d81721d2c02e40ef809a036a06fc05101b5017605c80df04ba07040df814b02fe087434a80db05aa0134024915d001a00a4028822f066601740778c3f189630ac62b8679030615bc4878f3b1eb62594089906b185e1d6462d83a902e205ec0be8f6881df03cc66a8c791ba203bc6c940f384d231ac6628d651a9e03be84c81950ade12a202ec0b902fe1a5412e82d5045e0ccc0a5915d01b60144026858500520034024821d01be176c20a85e1033a03bc12d8973104e16ac02e81b501e6323465a8ca1028a42620daccf5197a343c0f28d0a81e703cc2cc8dd51b42339433c910f028b3cf408940f3836a06f40df80f30422084c4f689d313aa283421b81df0fc643fa079c14519ca03cc644414580aa16140df823d19aa33846668c630d4242642b6902d091e02944898b79028a217a11ec0f3190a31c40f2d0990eb2106a079c18b00aa029449e8d9d1eea3e5c040405d8bb617842d58029187e30ac6118c2f184e316c24781130ade03cc052805d0b322224504885882ff052c06f825d03ca05fc0778c27047a0674617825b18b616642ed85e10b56085c0e081c3037e07740c38b0d13ae06ac01383eb009e3bb4045423d81be07940bf80ef00f61d3c253417f84ba052c06f81e5033a08f40bf82d700f636a4039840d0a761cf469d42d784ba052c06f81e5033a08f40bf8d33005e062c02b85db0bc2096c6ea85ab16ee3edc3cf8f411b5106760e085db0bc206fc03b84cf074a435c2d3817a82ff09bc06f81e5029609740bf800d12e634ec0ce91a11a4d067629d82e7192905fe02b826f01be07940a5817f033a33040ca802d092617942ed85d30bc20b5c58286a31f0241520cec6930926085c2f281c10bb6174c2f081c3009e0b5c0138b0500ee1a8c675818b0b2e415448c8f5b1eee2c7c25e851b09d905fe0f2825d0bb6178483a81bf09d6022a0a5c0df033a05fc0a583a282ff30ec0bf8c4a833b037c12e80db0e9e067412e800d12e603bc17c419d833a312c61b826718750be617c84d509a235d41388db889ab36041388dcc89a314dc65482711939129e6238c430a6a309a17ccc47184e14dc62941e585f20794625441b92ce41aa206cca904de325211eccff04de33aa0cec19d04790e8e6bc826f1a3d052e138814a85f30be46ad82611a650be6134826f1a2d08f66bc82691a95079661b82631865067613882651ab505fe13682711865052e625826b1a65037e06f9162828f058c0d640df82fe097420d80df033a051c3a5814a833b05fc2ed85d303ca125426c82d70c7a02440ce830683cb3974036817f04ba106c0f282e70bb6174c8ca823d09c6) (ReplayFast.packedGroup 6 0x11046f1847b0c6207ac1d48dcd1e6a035c0de87e901fa109418182cb03a24404588519384720bbc472839686bf0c8c1af4f71801e3dc28c6c1a503d5462e82d8d7ca313010c04b40e5803e0064072518584be001a8bdc173004603920c7c18f0d3245ea7fac71f0f06168a07ec0fd0ecf1d9c1984f8188c21e647c08ff51d8d25062198940a3070fec0d849378a42045c49b9144928317dc4a050a5843e42928bfc431064625d2852c431214945f606c91449a5f34bc24251778d221e42899c60f024244ca482c90512413c1e21783c114de3c1c7de489194de155c4484ee79dce0bba757c78d1d5d45b60a48da0a2d3058403481b0866f00fc0d44335836e0cd419b81cc92cf182c22580c712cd458e2308f80a2bb18bc8324fd3912a436c817882310c23f4a8adc89521b6168a8abc0b71e3d44f617d9144a26f10a41a651338192074a49bd15519291bc60ad81ac8b8f1bc449b439393121f8c2e38392a26310bc3fc51198f4e446288dc7a70f621c226d6cfe31b5944663d887128ecb1b043b2441f8bae107a88ac29f086221a2377c4350ff50f86290915502710c5e8458291089e1f9c0de846d1bc63c7c29083e106b60c4418b86ee867b230c434833d057d44362e287f8a21311348c15105889a1092881c021003603927b4c40306423da417550fd803e006407450e3878a0e5286cc83f1c45434e191834aa1a31184884839aa1971dc42fa81091bfd43161e283489f0318747c050c38f6a1f6a6f4c6091bd13fde20183211fed42f60a18da0a1770cb41db50b58e2e164a84ec7991215221e88d88868e3b183438e50958f0a1f5a38ec71d211b1e0c2c950518d6e19c2707c409076d35b63c28592912f11cc707433786820cdc82882bc866b10c419a42f1919e0bc2376c83b1ad90c0e18186ec866b225c44e88f3118e0cd27fbc3b5046e0bb219ac403066a0af26d0c4610f323fdc49042f5908233d2179d14502b636842f2418185ea0602177c2f308020bba83fc7b502c6258c8d185ac8a57153429550759e8a17747d250738f121f72838c5fd02164102835c26f1d7900d60288034a0d3226c46c8348a0c301a4074505b8022006404b50458f1219c281fc3c31d4540960248f5e9bf711246fd500f8092011c1b64de5889237942465009906a33d23bdc44907de44c23bbc77b0c921dda7f7c42b057d35d67f18d7501a13f8e00b800d01a13f7601f814c9fa7181c29785dd0b0d3e4e7c9804306d93f360918f631e39143e28788ab20f5385e1338e169f6731643f88c509f5f14d47284b0f855603145874f978ab63d162558f448fab1b5c3ea47f5a04a1fd27c9c36d1e7a08c27c2d02505893e063cc88168f030c9c3c58781184d3df63f6909c9ef7156c30384ab0afd05960b48165004d3de6023804906e53dde224878723153dd63038f7a9ee711ec65a4f71801a03a26f2cde505211bb605890e2827b18440de908b027a1bb406b43fd8c1e111c1fe4f69846e0eca640c993088e06f43079091122227a46408b789abf11cc6af498b8f1a262a796c78d0c163cb27b1cf3d221a0db2685c76b1a153d0623a90d89e7b0db434c83709e77111c096837300920742799c439058640943fd4c37864e30da796c1311dc1101645384049e430dbc34a8c909dd3188477446ef8dde1092112c127044905c60388170872711744c488df072623ca784c29f05793bfe237884122453bf637187dc9ddb14045864e1388da3b8a707c62f02da07ba6d0cda1076d38167078e0504da384a767c733104139362ef85d10b013806284905a9be3231c15e4de586ca14823eac6c30fa924a6310892885b3184478f82d90b1d25364ab894c827b1f9c42e80d70c621aec09e4de388da123216ec2dd06dd377e00b82529bb7175c06180b48ac31b5c3ed432b8ac21e9c3c0832a9bab17445bc4dd1864e0eca6e6c1eb00e23b8a6e4c445025a031c0e84dbd92f626244904db9a00e079a6d6c03f0131353e6a78e169b5336346ec826d1a913686361807304ad36764c689209b2f01a48074d939d46385c1358e789b033b9c40b4d7d80d605da6bcc46f091935d600881769ae301b43ba4d6d8f5e21726b2c56d1d65357e3da816d076d356e09f81ea987f182c61f4d2f91fe262468347978f2a1e5c4a28d2e9aaf00341294d53a26e0a0412980770b59353e70682631c41348e1938ceb1e121fac6914d4b865203dc1b64d3b8c62035c42e81eb1dc61c8c3c9813f01b23bf2178c0d905e134de21787f69a671e1c89c45c78b8e204a408c845215d0e4e1c988109a4f0db416981d09a470c9c78484710fda309a68fc15d0359345e3c6812b06e5343e42287190bc1135606b872f09a904f6786813c844b08941b94d0b843a0dba683c6211c01340e23d8631197904560348071035504460b084c50b59000e08a8003022133fe2e685dd0a5d33e6095832919b1322610d8c8899eb1cdc06b4cef827e0eda664c29f19910aa63f682a9084933ae222822b0f160dba0e5c15903953396034809a99c320ec4334cd982a63d4266ac1b3035a01ac04d4ccd8ab640ca664c32111e50e4e20182e5072532560718c9487fb04b41fe4cc5843a0db265ecf1d196b3b8c0558c528e2b111438a822b05bd32c603b8256995b18c477b4ca99e661c0a650c11d025a009a295c4ab0a55327601985849317)) (q (ReplayFast.packedGroup 6 0x62428a402985120a0c145825d00520e046188b1710c500a612e869d21ee3bc44a488bd209622ec7bf86550516218c18c828904ba191c626818907a6021419980290469218e68088631a1135962898a5d159e07cc5214b1b8d8216943de49339ab2019c6d3492f8d7a1ce2496c6bb0e7123be3f687eb042a124c34d86708cfb19f42b68501094121e635186a51aa91f1633c86771b3d152e280867f11de152a13bc06d008609dc04d4773a0f2415209ac135224604ea2d0c82f1f3d15de42983ef1edd146622081d089bb165435687a089a70d8481741e58d4a0792263c1eb0115129e315846d03d50dce018867f21f10b5e8d48a74850b0d8c81241cf80d601043b9417f9b26099412f8e0c81e315c45c740818f8a1f2407880811c3a0b5c75a86df0f823b142708d65008a0a1475186b102fe39bc716817d052e027a0bfc0f10f8a1f240408e1d00d61b9478a40818f8a1f244978e6f0316015c0e78e33005602043e287c9125e39bc0bf8eb50b2e062c07887c11d8a1b7c43988791f6e3d6c7ed90550b7a3a8c3548d651d8613743738eb9029e3eba0e7c7c50f9205fc75a80f1039e3ae47d787c50f9203c44978e6f02fe3ad42cb818b0f823b1436f86e31aca061c49689331f6e21f47ed9055010e3a8c354825d029e3b0a0bfc7c50f9205fc3e286b50f821f2436f80f1125e134c03e8e6f03160dcc8548547163642c46c58d8d094e14642639018894f03c436f84d30f8a1f043e4807d125e39bc0c5837321621ad48548b1b0aee181c6c58d8d1ca2129c263c5a1098d394636f86b50a5a38447b284f30f4e05ca58dc07d1cde062c1b990b10c0e3b8426343739d8a013c0288373035e398c7418347163535962b385712162013c731492f81e21f243e2892f1d6a134c265492f81e21f243e087c51d8a1b7c49785670ae2398c02786e3216124be3e287c900b603c46b2893310fa066c4978e33039e3ae429a85331ca23b0c038907c9acb1f143e4819b0b8218dc0bf4c7185a600ca497c02b0101061e0c585970b7903c63e287c91d661f0476280f11c3a4264489887d0062061c737818b00ae020226dc2d318e1061e3e287c90ea63ae407881871f42139a0c3c4cb030d03c63e287c10f9235947598ec501e205fe3a98eb881e305fc2c580f1030f3ad429987411d8505fe34181871d6a05fc31b85ba82ff1a0c497892d1e6e3edc2508fc51fb61404281803d1d463b04719817f1d05061e26d84cb0e9639bc7608501030e3c9a7edc6b11fb535966b28ec4a3f3110488151f78bba173c2bf4f279e4e16f28fac6070afd3b360038ecd06863ae28f9c95f0f6a2ca28f8c4430b4547be1fc88531df947b6007800d0122467a85ec3232179471642491288b1f1e1c2c751c38be217ac51f91c5238647ae38b91e4a3d3110c42690aea3cf0f04242447988f220828f2c8451ad945ae36d84e48e171c2c84941e188ce078287ac25504a6195487a42d9889a0b62781c60b1e051036137840c9feb00bc8b549e9837a27a2740c44d1fe90fc622f8e80844b0fc411251e38882378a66cc11b19b1341e2328d069287111c4a150598bfe275a11ec039047906161348184916f019c45b4e3988ba38e277dc0711df53756038905886a706f41b08dd506a52f0e2308bc2978f116c22b8455178d4786696836ca3bf10e43fb4c9d82561e3464e8d16a3bb300c2d98c009a2f0fd468b40a7842e029a194c1190651476e34b84bca3b341ec540447d88fa109200bc017001a03328ebc6c50ce1475602584b8a3a7287c2db8ad8a3a3133c2d342af855e1bd22c7c4490b1d473e2088ee2a39b1044203836ea397007c00880d0a393266410189b4a38f18442c740b1816210928e2c5ef0be2291261fc447187d07c631981f0a38717c42f68a3ca38307fc4ce4c37837e30da822d045143d32866508edaa37f1a543904f799ef2400a8deca1d237716e456543298ac60ca28d3d1a7149546e63088f1f015627527ccc68b0d1e0dba1cdcf9907352fae8dc8b210b6e2faa8dcc5b90b662c8a8dbc5f10bda17ac5ae41f183e228440ff8a2c83e307c40fa8a0ea36b29840fc8a2aa36728442dc8a58a363284c0fc8a489913111c644837106de085465051afa1da169a8d6c4b9002619c2779c6fd053e3cca194c3291de5459e32a916696bf17bc2f885ed16bd40562f785ed15cd3a7e5638201147539f65358e77840228ba70cc5091779382e037804301350d760218ce486a70d741a94e078fd20c9c80a4e059c163864703826304de381270cce0b04e2099c7024e079c0e09a47394e0b9c16386412f826b1c09386674f82611c31382e73e8e7704ca382a8a9d153147207fc50e51ab82ba16a26e8c07100e63742289c513040207ec51651a994d607ec52451a7a0f6297a763c45d1d8d46968d281f90406294a8d2ca1103f62872822c5b915ad313e00b8c4e9fa31bf421c8fd09d03187c0a481e08eff1dfc8224d6d8c1235b273fce7f10163a025bfc45b08b22dfa8d0c8c3057d0bb614f82eca33f3d1c0d9519b9e321fe28cbc32322290ee60af824f077145ee817886103a123164628348964f182c59351038c16075a6bcc4411af105c6881917b0ce103f607e842481cb03940b84fff86063ffa8cac60b0b0104f623d81bd0fd2113c789813c875b031c09081d081fb0eb407e4b1190ba) (q (ReplayFast.packedGroup 6 0x89e29d8cab00b2335c870887303663bea0a8c131006205445ad88751e6e08a46e5867f044e443c8a58cd684531fb43f382d50e42452c27d901f19ad05466e9803104ba426402c8150844f00c402c825d05a631ec2848fb902a3244c43e864c82630164144825d0fd61fa432a86950d3208a434d82271b96374c6ca8031046a36ac358813121ee0de43de858b033e054211acd951ba6016412e87eb0fd2132c2d287bd06f204c487b86ab1b9e1d1c2774131806222e445e8f3720960d641b9808519ae159c0be900a81eb00ac14486e51899028e3f687eb092a4142015c08700520a2412e8417083a00ac11a8c3918821a9433c80a3188a03d4000805f18523e841da8c5d07061b341448c5d0cf21a9412e87eb0fce252c4a48f371de2257412082e10972162c3d0875920a6316487c8c2d0d3204c225cc0790cf20a2420785d1200e075c074912f001e007c62790f90366159c8ba42ff89f60a2e02482d3200503d614480a3188a1a9412e87eb0fd203d44a48ef1011243dc62e8379163503d633c86a504ba1b32051c28904ba25b433c8067127e317424786a5041e305409f87df0fd2252c4a489511e6e3bc47db824321ee1304170837906f6162c30d866718aa14ec29c87291852194c03890071e9e156461280a3006e219487c8fb90be6216445f80f506b21d7211ac08704ba2c5c323420b83324372098c56706d61e42016c7ed0bc6108c2ec85d11b46363c24a87648057021c105823505fe00b412e828b026200ac7878b5a8903067c82742ff805a15f425e4131826223bc3f386750cee321c6f082d30a4a459a098c25d010e1b241058235005a0a2c01487dd0632208c07b84bf0d360144364828904ba178c2e8874d0eaa13b485f84b9025604c42968017116d0a2e477828b005631b416988232296359c86789491f6e1e7c6b486bb1ac614ec2998c9b1ab214747bc428b833e120482782d50cee452c6b3402d80b609740168cc71e1e4382016c19f00b623bc12e82ff051600b466990a719ce1aec2998cde85ff067c47780510a2a00b417f82d30a3a429c8018ce7191e1aec29d8cde8a2b016c14544bd897e1a6c02886c9051212f485f854d09d912066b0819f0cea413a17fc02b005a3192145d04d0c8d08d61058289010e00a461c8067051223bc34e86c904ba103c2ec84170ba2429c62e86bb18aa14ec3238c29129201c47788fb7104a090c260837905c2162c29990070902312462981d71df6007c0d98235047f1d543ee423580a208fa105c69b09260a2436480870fda178c21185d90ba208541058c39188a1d9462e8383046a44bc477869d0512097418c874d1046452c6288333185a41dc0cb90eb129d08d62ec869b042a124c2e887ed0bc6108c3b287da841723bc12e87e7046a082c6aa8daf00b20b548b3852521ca31d2105c235010e1b2434d84930fda178c21185d90ba208543b2820b0e9a1f6a105cd610416002a11ac25d010e2c5c477869d20ed021e144825d187a08d46b780871ae621ec47786b70c8e35ea043c2351ade23bc04386dd1af5021e11a8d6f11de1a741448c3d1a9a0164014825d010e35dc323894912a23bc482582430a6a0b8464f8071200e31bc0158082810f021c5bb874f1afd021e02c894912a23edc82584c10b161d1c6c1853b193e3bec0be8086846b353411a8d730dca35ec33c8289187a1ac4018805904ba3f9a11ac7ed0fd6085424a82351af61a3c82842359a9a08540148289187a016411a8d870d5e09747d480310507016485c4235892a09743f685e30fd6108c2ec85d10fd2169436087650f7a19cc370837903da35ea014c28904ba0a2c0148c3d1a9a35ec67980590d4a08d46c382831ade3ea44a8904b03164372141c289187a0a2c6bd86a500b209743f685e3084617642e8821509261a6c3b28d73050625244a88ef11f6e412c41284c10286021a141c289187a0a2c6bd86a504ba0bfc6c2828305aa41dc6bf42ff8d4a3be2141c5d9042a124c2e887ed0bc6108c34d87651ae6452c665802d233108d61448029187a353402c8cf3051635ec12e905d117a3bc4825894906321a146c2914b199600b48594205805619d48b04029851609740148205046a357468080591f86062445e904b050643746ca4283851635740c4831910460ccc47542358052081412e83190c8e25244a789511de23dfc8258fc319e2015c1c2818907a6437419988231aa1082e02c9042840b0a2c1448c4d187230c412e905d1de2252445d88f507061a943668649207500a6145828904ba00a41028c4d187230c462e86a51f2a1b0477888ef12923ea46204205892a1fb42f184230bb2174410a820b19e235a402b81890d821d9447786991aa208146b3420b84161b0411a8dd68417016424a87ed0fd6085447786710ce61a6414186a500b2077c3688cf71a1a082c4a542839a0236546e98189040b00c4102420b9e6e4262014c28b083a105c1d9828904ba00a447782830a2a082c6268c391c823102105c51505fe082a28ac7eb0fd234046888cfb19ee21e43de858b098241bc4b642ff8702062417f891f1f2a36aa17fc7eb0fd222ec45e90372096417c042858b00621ef46d1420b9aba33c46aa8d51031219e417f40298512097434e8029187233c46aa820b0312021a014c2890516097401486bb1bae317411acd111f2a) (ReplayFast.packedGroup 6 0x15fc09886a301da1d4c25f8029082a021c0c38b9f09d6010c1dd8195219e25248298fb720aa2e5465f41958d4606520c3c56d0ade31641dd8ce2810f04c407684150d46021c2b6856f18b2338c3b98fa91a1a081c4a4408782621f142ef85d10afe1a8c0768753097e00a420787e7083a2e7c4f08bad09d6010c0c3877306e208cc5c78695010e06568298ce2810f1a8c24890cf0ede252c4a49053128a3cdc0438cda830f1fa45d787e7175a1a8c25f87df0bb2177c2d48bab0b2a165c2c8858d1a1a305c77c894b0fba3cdc41484a10bf213c4446898d1f3e214c5cd413181da1d4c25f80290bb217442ef8d95026215fc6e9856d173e13ac26e81870ee616a468085971755061e6bd8dd3081e107466b814586e20d145c741318ea600a43f587e70d3243a4726879106660d8c34140ed8ea612fc01487eb0fce03b427581311b2a313402d81870d3243a47268cd70f2205140ca856f06c606bc4768d7b1bae09942678d5c830f1d4c0988d9501da313401884bf09d600a42e887e70bbe15fc6e9856d21323004484890f12263edc7ad887d0f3e061c6eb8d01099e35745ad8d7b0f8e23aa098c6a301da00a40988c4104d235443a3874f1b36366459a89491f6e1e7c82a8da3099e33da098c1310d461d4c25f80ed09d600a43f587e706e6081425bc69921d20dae1b18e4d0f2108163a786a301da08146f082f918a108162ef85d10afe1d4c07684bf09d61a8c102836b0e5231621b5c7e70ada30043f882f906d508162ef85d10afe1d4c25f84eb0fce1d1c1028c590ada3004252cfb306d508162528ded166a252c79b82050a76321c58c8cb6894b1a8c17c4373987a1d3c3ae837305f236121b9c0290bc6174434c90e909463934665852f094a31ba098c6a30ea612fc07684eb0052178c2e8827104ce310461c83730e9e04c434c90e909463934616852f184a12962b7850917f104c662083bf18b215b40c68c31099e1f62076c7530052010c098869921d202847af823106661a0c0768679094a332c1338cc70e9e39741698cdb19be319459a80371c0103b60148753008604c487480a11ebe0ccc34186a31ade12f41338d511cba12dc6cd8b3512923edc82a853b19ee03b465144a580521d4c021813121d202847af83330d061a8c25246839c9a365466b8d7b0ade23d46eb87bf0d0523d60cb85951e4a23b2341cd7b081e176420b85d11bb2123431f863909062fb2098c753081e174420e85df0afe04c46ca8dd30ada13746bd86831a021dcc1b88cd7068a2ab23b9c06b00521c0e0d091888d0735ec2b6818d0d621aa46ae8e5d1b9d137634183bb19ae060c4878f5b127e34042cb90228263177c2e8857f008600a435187c50262367c26e90551a1a2e5409886a30bbe17442bf87c51b3e137482a8d0d008600a46c282671ace133c3a78e5d1bc212dc3818dec89bb245c47d8f3712a2060c67183bb1b0a099c6b3874f1cba378459a8dec877700a448f41318f8a1a8c3b984dd0f8a177c2e8857f008600a4207841d02620eec47a806b12a6353404b81a106e23b6c663822d068a0b4c5a681c718d9254e03580430052178c20785d1083a099c6b7874f1afe025c0d0837119963b6c11682d30a5e31bc28481c716b923d6678826719e50eee3518043005223d449f891f077632fa49fc04300522e5247acb9519ed04c62b6857119ee35446678267034204c46b745258eaa1f4a26ec7c50d4600a40368525127e415448c88f512a615b42b88da3199e1d6426e8379070a35c46b786550ed9254e0218029162e38b249fc7c50a4a01b40218029127e2e546888cf70ada254c58bc17d012d254e2ca8f5d11d924fe3e285250ea61f62381c7c5008600a4207841d166a14ec374894b12aa24fc0d08371046608b432a82b305a60e1c3818c610a12328a49fc417083a0edc64982fb1895149635180290d86133c49f90551cba0e1c292493f8d4641e20c6c18d1c5924be77887ed0fd61fa44ee8ba70ce21b0c35d8d511b361cac31a492b974a2e7c3b88b8a923f010c1b081a720b604e2475cdd90fe222fe3a78dca9177176420b84c69173252c59a487b8f2a194a43ccba70aa22eca432c7471b35218e033893e8edb013484f475d9afe09c4628448184e200c4240472984d2359a37cc2651f851b866d290991bed1b3636d86708d5f00a42f185d10a5202e4293464d83e23f8451341f7a34a289c56781f714b919268a98a27159e07f452145a58a3a08222becca50a6e36c22acc533196514e63a98daa8a4b342429d8c928a3b00a42f185d101be31c4296451581be36fa25ec74f1b3112e61c1819707a50dce3a78c5086d71d5462f4287842a1a3c051427389de3d5211ac031205108a63f687eb092a475a113c9550eda1bfa014c273005105463f587e90d860ec43de4029850e00a2098c04d12a503d679f9098810f1be4250402b8fda1fa449740298052021c01580f50dca35740988dd70452014418c822702a2335a114c1311b2a0c64018825d1bae3f0c45e904b00b2089c66b81930109089e8a587d882a3064c49588eb1ba60ccc88b413182a2365447786bb1b9e176409882150ba21fb42f1842309261d946d582270fba14cc3aa8dba844f05446ca88ef0d76373c2ec8131042a17443f685e30846124c3b28dab0f620a2412e87eb0fce089c1b5857d0f21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31240ca8206817f021c3578107029e0b546dd81311b7e1a8c33c896906e5026e1598107010e053c16a8dbb0cf236fc04d8dc10dd20b4c102409b829e021c04d80a585a631da04dc14f010e36fc159810705aa36ec33c80db097e00a43f687e9006e14241b9890d046622046ac82691892026c65380a5017d028633c80290fda1fa434c8131094636fc63b850906e624344ab8353056642846e082331ab209a413380a086a71a64014823115fe010c6bb82711891028662480a11aed0b5604386af02621a3c0a78107010e12fc01487ed0fd608546df82d50ce21ad435c8dc512660d4c26d8c7686bb14ec65343538cfe0dcc4848fb721110b560a780871b7e1d046e086e9020e19fc3478029002a21ac15984a3040b31dc28481b599520dca0a7c14f0e8206d40a780db010e1abc25f80290fda1fa411982050a6a0b541458c6d04d2026c61242d58052108420b8c9b18c2099c1698c9f205e0d4c069420598f6012416990030a6a32aa0dac14f020e1fb43f48535040a08cc0da8dcb1956357433f83730602019c4848fb70e721aec147d0891bad06d60da810684670bf435f8738840b021c0d7c6af0261053e08380870d5e00a43f687e7042a14cc0a78ddd01721a543908c830a0606bc6e781b58d463e6a0d7c7eb02f21b5c38441798dc627ea0a7c533020e19fc280814f18aa00c47dc8f37129605e401887511be618ec2a541799b9e1a8c7ce414f8a66178c2ec85d10bbe05e40da814f1b9d05e601487ed0fd6085434780ff0a6a32cc1878c5b0db20d720a7c6c9010e12fc014809a828b0b4c103822d1e0a034a083c0871b22041c0a287411b2904c63f687e70261026e021806909ca026a0a2c0871b22036c01485d9082e14cc29a8d9b1946053c6a8826704d235bc62080431262463414740ef8e72366a06dc08701b61abc3f687e701de04c46cc40ef810e036c6c886af00521f9c0778ba5173a1bf42828b8305a631ca077c0ef0465041e2998d9a81df1a3c0148215020d036e04386af00521fb43f5821501de051434780db0a0212745ce40db828a1a3c06d8103010e00a410a81791c9a1fac3f387910f821f3c1998dc51aee15bc47a417982061fb43f585d10bbe161c6e183d70ae6278c366414581de036c01d8103010e1abc01485d10bbe051434c858702f21a8c0d7881b1b8506be8148f2312d905e66dd8dd30a0215cc5d4414581de036c01d80870d5e12fc01484a3028a36ec28084e51739051633f86a30d9e252c79b902906e631da077c0870d5e1fb43f380ef1b7e04c634a8130820f1fb43f5810681df036c0818087097e00a43f687eb042a393407786990ade2e7c4f18144820f1b5c37189dd0ce103be06d81031c9a021c25f802901de1b24272856f173d03be06d81031c9a021c35784bf0052041c0778573173e278c272839900521fb43f5821501721a543668c7a820f040c014840f0ba202dc28181d917522cec2b9810b020e374c5c68b1507ea06ba098c2d50e41036e01485d10bbe04c4874857f01b503be0148de10172321a06dc0290262013404386af097e0814077817918ee127c2748b9d0a12036c6df449f805243a46e1804d0fda1fac10a868f093e36fc284849d07ad127e01480da893b277c36641798052021c05c81791b7d0f5e2b68b9e82f3021c35784bf00521f9c25182d30d1e13a45d28b9d0dfa2e0a077c2050262013404386af005203bc63b82d3045a05e40cac12301a503be1028087026203bc6df850903290f4e37184e486e700dc8b040ef805203ba102c131032a1404281837304090e6634780290fda1fac10a8de1073219c435985331bb90e662b689e286e700a434784a318fe1cec2998c82840b140c2808029040a08cc5cf849d093e0dcc1e98c7b073230921e9c029017235fc6e5848118a10dce01485d9082e073c2634233810e12fc272420785a605e2102c02921d2021c25f87e70eda0d8434a8de11256247c27441af9b0a00a44ef87ed0fd6105c20e82150d1e19c435c86b5076a359c6fa83831725065601480870d5e277c5ce84bf0fda1fac10a84e50d1e1b32098c0870d5e12fc0148cd3030e2e7472681311752139c2b680a119c5061e01485010a06336c05c8c648263021c25f8029081e1f9c20e82151c9a04c434c868f1e7a338c272892a826312fc3f687eb0bb2177c09885a719ce16544f38ba1028b45ac338413199a61fb43f5853319be1aec33889dd01db1b8c62b408780521fac3f387e901da04c435180870d3243a4726879106660d8c0a28679082a3ea48298949129e332c6168ef11f6e3dfc0219055197e061c67384cf198e019c0f682431fb60de4170858b0cce337c39588790b662eba0c3c6a320aa32fc03584bf09221fb43f585d90fd2177c3c9859510c6169c4f38bb113ca331c7eb809719be05f4392879707a5051604386990fd61f9c01490e91c9a1e441b1840f01da333c6b78197066604c435185d11db61d3c6cc9077129e3dfc7ad83d7090639dc6d285bf0f7e16546d1408782621a8c0768753097e00a43f585d10fce1fa42ef82150afe1f140438d9f0da225244a78fb71efe415467b81450ae2333c3b984eb188224ac3cf917906660d846d1858b0b6a35bc49783d30caa25da0a2cd9f0bbe17442bf8029081e10745cf84eb00861dcc6678b95028a35ba043c5df0ba2) (ReplayFast.packedGroup 6 0x15b4671891f0425033e0248495000a00a43f687eb042a313462a8c410d7a19c434c8c59019e3e744a58f370cf9033e62686a5187202fe03d8972809300140248c4d18821a7c0678c25017e25fa067c0050a8e1abc14585371851015605580cf012e009c08b8eda8093012434f867500de010c00286e90a8e1abc01480550caa1a6407a8d9f166a252c4a78f5b012e05f429b8ca3070e0a2c6a88c73041e14147a1858b0b7a26f411340f580aa1a64024869f040a001407a85df0ba215fc28086750086151c3578029083a255479b90a112fe3a341598c8719c608b410383bb163e034a07ac10f0cf902fe79b820480ab0124021802904620b4c021802904620acc33a800500aa31cc2828b35129a428202ac043005208c4159869f0cea001428090a112aa0812024c043000a1ba40148d950cfe1404024823109460acc0da8c7a80931a646e980051b2a140439186f70a8e1abc2e885df0afe1d5c2b68851005b18dc6054005810e00140168055017e36ac0248c4c817f0a1c62284e30e7e041c6d84055805a001404380550a71028634e86b30d6a1ae46d88db51aaa1ba43ac820f1289015601682871b2a03d40508d7b04ca3574143802923460bec6558055042a08a434c8dd31af600c40cf896a814300140508287005a02fc6e786e91b2a19fc01482111ba642642b6890d121e255c4b287551bb21fc437f87010eee14241598333205e31ea07ac02d050e365400280a1005203d41088dd31b2a17443f385df0afe15b45d687f10eaa376207ac0310cfe0a1c0148d7b01ea357402c8b5b05c621d46e98f370d3243a41b98183094638a207ac2871af600a410a91a304520bec34c8cab1ba6015417140bf8e8e0012016c005005a21940168005017e03d20a7c06b039103d604380f500921d1c62a40bf805a001405f808701eb1d1c6d840bf805a001401480bf04221d1c6f680f51ac61a9417c40f596520e9c6f786a105f1036e134805903c902fe01680050e8e360c138849500521fb43f58215017e1a64874867119be1a7482940bf81ea37b2016c00501b6063c0a7869f0142065445c8f370416028433a8087042a084c13886cf12922544778904b017e367c34c8229005a1be46a840bf8cea0dcc0188fad09f609c40cf8e8d16b6437402a80bf190e0a2c65b40bf8052085434c90e9017d084e0148d6f1b0a3a348748cca8417001406d876b0d9208fa102c6751f19065605086751f1a310405086750dee00a479b8fe906e6309416984a3205e1a641998c590ada12943bb40db831e053c34f80a10cea00a40ca894b12923cdc778821101b608146208c5906e60d64612820b185908161088f37014219d40148205073e35446b3837306b231b4663820b85a6134a102c0a10e463cdc10982110cea00a4105827704d208141d142779aa2326c1b98075200e31b2109c6750842105c1708309074635441b9803118da0bfc7d6420b8cea359c10582e10745084601487eb0fce12da105cd9f196e0dcc03a9007190d081679b87e70fd21dac10287c70dc21fc43958bb4840b1dac3648524832b3e74050418f829e1a7c0508675010e363c622818f12d200a41b98c7505a60a148178db306c20d64668418f80621a7c33a8d7304e23ea44a589511e6e412c1b98fad18ea13ec1458ca500aa082a0a7c0a10cea021c01480491b1e2cd44a58f371fd20dcc7468c7519a20b4c874902f1b660ccc2b687770fe21d546db410f9e6e22e2083c0430e4600a4210841704ee33946aa8ca506120ba454b40498052012206dc0290bb2177c3628b2900f609d41d39170817f08a466340a1810e02843a78dae81430a1c45f874700521d3c6cc8ddd0d3e012462880310142366401480a51bc243a48298cda814b27647e240a18e9e00a40248c5100621fb43f582150eba09a46b086c51652200c0c78379074e34146f0800b0b3240b2024c4d91c1500163578005026236fa002c0491b22021c6d382871b7619e40028dc1014a2cd2002c049010e369c1438dbb000a35dc0838d910cf202943234005810e369c1438dbb0142370c02482b31b22306401487df017e3564594807b06f20e9c6e2800512e63702002c6a10eb219e424786e9166a1e744a58949101e20344aa8f370ca6257485087010422001410987a109fa141c3f982f721f102fe0438da7009236441438dbb0cf202fc052c94b1e6e0dcc05240bf8d4a1b2a050c0871b4e0a1c6dd84951b2200a43f687eb0fce085434c90e9045219c4669869d06d635640878d76809336440438da7050e36ec33c86af0052103c20e8215009231dc06d8dbf06e63cdc4a580a11b861a648748aff112a08a47c98d5916ee3122050cd910cf20dcc79b894b0ed602fc6bb8b351b820284083c27104ce312472e8d5881b71fb43f391be817f364428480bf0ed636442e887e70bbe15fc2b68c0c817f364433c83731e6e252c3f88dc70f8e371435086ca8093021c6d382871b7636440148049205e08c419986991b8602fc1b0809b19a502fe0438da7050e36ec014804904621a6405c8dbf0d5e0654050cdc31b2217443f385df0afe15b45d48b850dfa2eb204dc67906b2106c79b864f1f19021e01480870d5e036c083814f05aa36ec35186790142370c098809b017e31dc817819506c225c4669419580520124118902f081e10746bb8f3d04e2)) (q (ReplayFast.packedGroup 6 0x124c24c9194831b11ec8a0418788920dc20bcc883028b11ec6294131886a3c44537410f8c5e46aa083c5cb1ded03fe23483b281eb11b487840f18e8e035a077c99d1af22742073c6170b41037e00e802301ce421c06b40db90a2190c2a889b8819f18fc315808a817f1e443ee40b988da43ea050c62b0137181431f408788ee4502041c5cb1db501f621e85768093228442c40438a9a315a01dc17301d100d601f8c7c8063015c017818904d60212016c1a51af900a620381d0800b00f487c4003800a01240218049006200b46bb800511de1a7401480350666176420b841d0bbe000c6dd82870d6a1ae46d38dc50b4e0ed4499818d11da23d467e819f19a6096c6244003809200c40168d77000a23bc014803b21d2334c0cb80031b821af435f86bb1b4e24cc4768dc4800700c4024802d1aee00a401d90e919a6065c0028035066631c406f8c771b7e2cd44a5888b038e000a01dc049006200144778029006a0ccc6e186770076370403e8b350a2901f60188049000a23bc01480350666370c33b840f005a10741b886c91aee1a744a589491fd23edc3bc87591b8a1b043618da71ab224cc0c6826703da3f6c67e83790b16096c27685a4805b01240148005006a1a6c2e885df06c61db42c1802c80771af435f86bb1b4e24cc01d8dc48093020c0148005006a01243c6807c810701240148005006a1e3485f404980520014024869b0eda17442ef8583217e01f62a690e680ab1b0c3ec4051a0aa33ca024c753047d010e2b3802c80771d648448feb0ef100de29a8558806300ec2a3800511de169401884e1050e1acc622853318a900c62a385d90ba218f401b8029000a00d463885470a3a439c61f85a511de103c2ec8417083a00c42768eaf1f161ecc3d89189231601a40f7864c806f00142a3851d21ce00a401a869b09261fb42f184230bb2174410a80368077151c00288ef005200d434d84930fda178c21185d90ba2085403e85a50a3a1b6487384ed006f00c43b28f8a8063001434d8051005217442ef83d4805b1474873402b9b5614cc6e74005800a151c016807d006e0a1c01584ef20cd00ae01d8037050e00b403e80050a8e1abc0218d951aba00c433f8501041e01647dc8909122621f404182651af608446e980551b9e0124355802a80ab1f9c3a28ae70fe23762024ccab0a6e373a015cd950cfe123c2a380750056373c37489450eb2375c360827280570c040154043807600b400285470d5e00a43f687e90cea010c6a8826916ee036c4a482e11de201242828c7309460a2c32a8ca3073e03ba024c037050e00b403e80050a8e1abc01484ef1739010e002803b005a151c3578501046a3cdc4a58b77008609c46a682111f3a1a7c07a8d62808700b401d80051e7e08d201dc037050e125401687ed0fd608540788d991b9600c401d8ddd0d7a19c434c8de100863584352826900b215ea021c0f1006e00ec6ee8029017d00ee0788d99006e0a1c6e5869f005a085401d8d6104521a6417c8de0807703c4002803b1b32140c63f8037050e372c01680310a8e1abc134881d051632ba01dc02d00fa00dc14380050a8e13bc01b8287005a00142a386af00522e740988dcb04d2419c6b04037800a151c3578087006e04c46d74037810e363c01b8dab000a151c016807d09d21abc01487ed0fd2140411a8b9d1e6e09a44a58d5504662cd46d84037805a021c6c78031000a151c35782150d1e00dc6d7867f0a023ee4486895700860acc850803b1b61010e0438d8f000a00dc6d78501005a00c433f8fb912123bc4347848f00521fb43f58215103221ac00a86710d6a1ae40508db51aaa36cc37c83631ae500ee3f687eb0d6605e43384037810e0a1c6c7868f000a151c35780290fda1fac3f4821501721cec63a87491b62140c6db81790ce21ad436c8bfb1b6900b60168087050e311407f82b31b1e1a3c00285470d5e00a409884a31b5e31d433f850106e624344ab90a10e8236c2016c005010e00b46c78c4501e236bc01d8c75006e18dc2a5403b808600142a386af005217440a2402d800a151c357802d009200ec0988c508077015406780f1020e31fc10a87eb0fda12546ee86bd0ce21a646f0867900de010c00285470d5e00a44b9820705a6358411680d300760ccc091809b030d041e02a80cf01e219e4002897f1e6e252c03786cb0d4a043c6b040f1800a151c0d740cf892a1fb43f582151b32366c34a86bd0ce1015600285470d5e01540988d9880ab1a7c00286790d96252c79b897f00de010c24a85470d5e00a410a8131081e174463f80550a6e32ba024c02d000a151c35781311b9500b624a80050a8e1abc3f687eb0ba2177c10a8049019e03c46ca8dcf0a021af433886991ba615fc2b685470bb2174431e802c81e3041c6cd82150fd61fb424a86bd0ce21a646cf867500de00a42e885df0afe39746a886a50d96253c7ad818f1ade099c49c8cf70e0635bc207841d199e3cf41a280f0831f00141dd8ccf0c6e15c40c885c0821f0854114869900522ca43628f43048e00a42ec85df04ea4672083c0050a0200142a386af0bb2174431e863715c903d66b385d10fce177c2bf856d181a1d143f88d6a807708543f587ed092a1af433886990d4a00ec1df900c807708543f587ed092a1af43388699007625a47d6403b807625a401484a10ace) (ReplayFast.packedGroup 6 0xc1088d488313000c6a480891bb219ec03f807b1b1a02ec62f826b1bf21a8413f90671b6e1034810817d0312064c4a48d1519d23edc07b8e9522f109fe0448df91b1a000c6a480bb18be09ac6b5829b04ed09e66968ce8811302243eb8015011237e405d8c5f1b1a067c0018d4904d600bc3f687eb0d1609e433880a30d7236dc8b28d6a84f302246fc8d8d00fe085c6b5838313ed022600a8d8d000635243f687eb081e107435a86df0f8219c46fb836f068627ca03fc279011201fc6db895f082e10748c784cb0fb509e6044821700fe36dc1148d8d0006352405d8c5f04d600bc345868d1bee369484b88b31eda426203fc0150112085c3f687eb04f2376435c867104fe01fa13cc0031a9202ec62f8d8d04230664206408986f236340018d490176317c1358417083a35ac1da83b30996022203dcd8d0006352405d8c5f04d6105c20e807b06f208446b583b300f202266db8825011222f2108c5d9082e01cc291407f9b1a000c6a480bb18be09ac207841d0d163e646fb8343171501ee6c680bb18be17642ef807f00f601dc6db8d15031208446fc85b1070a16745ed421180f636dc62f80031a921fb43f586c302e61b7c2068dd880ff0054029801b1b1a1fb42f184230bb217446b5807f1bf208446db80790eca345436f87dd0d2e0e046ec82791b49084603f8df91ad636340018d490176317c13587ed0fd21ac410888bd0c6a3d9c1708d1500e232ec174892d1be508466c680031a9202ec62f8089a0963fd203fcd6b00a636340018d490176317c1358089117a23ec03f8079042236da03fcd8d0006352405d8c5f04d600bc6b58053011222f48258d15031201fa108c79f18bd053635d87eb0fd21ef42c584c0817708446c680031a92053412e8da904be35ac7ee806d0e9602ec118414d9b1a000c6a4840f083a0ac46b5827d029a0104674836d21350ac610882b10ea63762158cd8d0006352433d86a50da2252c4a48f6b1de2201c7ca8ce91a2a01ae020806b052f068404c425b929615e2108cd8d0006096c6d48dd90fb600546e387ed0fd60a5c6b582171fba39743618671191608446f986930d3e415c6d242978006352433d86a50da2252c4a48f6b1de2201c7ca8ce91a2a03dc03584cb034222dc6db425b802a36340018d490fda1fac20785d10fce10742ef829704b635ac12f89db04ee37e435a86710d163e643468df70afe24aa13bc417083a1e4c1da8fb484b73f743a58210834f000c6a481a71b1a36a4135825f18be35ac03680411a55069e12e80031a92069c62f826f04c237646b584c91175069e0d3809e846336946f580031a9210842f1840f0ba2322c16f852f05763862108cdeb1b8e000c6a484210bc6103c2e8852d19160b7c28282bb1779063e21d80bd1e3503b610f82c081b72fac5f68bf10b6a2c92053c1a50fb5005606d89c9031e03b4053801504b608444e2418f802a036c4e482d31339043e3b5913881db063c053c10f002a4722021c44d0e323e9a01dc9891a0d00962ce8df8802b0c6c00a804301b627248e08998804720ac83d401d9092178200ac2770086005400e80ed0a9a0264307803b0882196c012802305620c5418e80a70462269470283ef02723b6a158c75301d909de42980db139200ec02180150046034413b8441004a005407a81390a3100ee429803a8377353c130826f1d5900ee3058f2f037a00ec786804301b62724334801d00460c541588277088206f4236862f23c636e40dd842481bf09c41368e0c80870c74331801d0086037c12b913d0ee9037e02180df07c6179420482f790a60ae206fc04313da037c331866d0f7a0fe44dc828b90a61b8c3ed424790a6478a0e4c1a709d5010e06f80db13920a2c0e482470086036c4e4828b03920e944e689a90cb619b43c88015063a08c44d289c1135e087c3b888531d35091e00a8023048d0a1e237882081db03b44dc40df81b60a1a021c9d11056273201dc0db13921254249803b00860f4c33487e70cb61c8417b89eb140627ec37e8dbe8087036c4e4803b0ba2124c24b852700861fa450387e705f2280c2f786f713d610e43fc897b1312341c18a89ee80871d2c021403b8076214c24a80df0fce1fa406d89c906c20be41ac43618ea6007400a9173063a025c20784171da90d6665d8db70a7637ca1a9c5d9082e148a01dc6690cb6198c3368023062a00ea180c8510c81037e06f810f81b6272206fc0df092a124c24c89b504b6080c1008999133a3c0c08789c485ff34cc1f042f78a9227ea06fc0df05ed0be6501882b140d0bde334866305c70c5439c42d5a336447a169c2011369096e12d89b485672124711428b933a07d44d0428781be2722142c3e90e8509de4d081f9133103be237883f2181037e06f80ef04b509d605b851084e720c469b425b83f626820dac47b220105e638b908a81df008c0bc40df936a0c7406f801d002a025c0da89b881bf210440483f901de07d44d080df1e6907268f48611089e0722123d09101a23c7211fc78710920a4211ac47302b6423a119c78d185d063e092818e82f318c40bc42278e32449a109c717224d084624a8499021d0816308844f211642bc102420b889a1c642d14207889a3a62102c71913a9072601189d4836b1b8c8b941af8a5e1d3c2944197909a065638c9128832310f442980f4831f))) (q (q (ReplayFast.packedGroup 6 0x1f1c6a18c21005e088c48d808506464454470818b072902760188025006e1d1402f80630012096c05d80a50062009401b874500be0024352820f1ed6027432940bb804a00dc3a2803100be018c02b8009071a1a941df87e70fd22814500848b0da227e44a4842f090a3bc447f803b0745029601280370e8a00c402f806300ae00241c4838d0d4a0efc3ef87e70fd21d643ca86d118122e9c4a487cd07ee3bc460f8ded17d20e8c172842f1f82121204ec025006e1d14018805f00c6015c0048389071a0efc3ef87e70fd202746048ba709162fa4217848511fe24044be80a506322efa052c2a10df64434479409d8d4a000c3ef86d112922544778904b07461c9c1518d3d183a00bc111891b1ff610c40c2400980c6000c68d8d63041a19ec04e869f210600244a587c71ad2029432986e9017502963ac87cd1acd018e001826904de346a02bc05f0062009401b87450006015c69e8d630cf601640f6405780be00c4012800300ae016403184ad0f8e350a02bc0310d3e017c01b80250006346c0179083129625447b5904b1ff6027402b8cf1014a31b411080bb8e9a3582052c015006e326c012848b081e1744055808b14da2ae44db8ac707ce059478080471db502760018d1b005e1a7c1d040638d3e000c02c90f71de2252434284ad0f9a350202fc015013a00c401280370e8a0efc00187df189230e462a8c35182a122c10786a50cf6098c8418533129625246228f371ed63bc44ac805f185201d405280b7015602ec004800100c6088c48d8c310862132c62e814d04820b940bb82e1200a05b43a684cd18a219947768dd5009631020bbc7df0fd22f7c5ec880f0e4e121432988ff0eb623ca0a6c4310012083c11d838d0646053443d872c829b1bac37489748177000c61a82630d4a420c4a58f6b014a01d433d90f303c902960018c35184a08843a68c5080bf0ba402f81e4813b176420b80a4806300c42ec8417013a3134052c245098d02760188037000634d46ae82610139028e28282bb150902766dd85d90ba218f431b819b16560fec5d14089a22a240203fc0030cf619dc6a04037804a1d1401890670056419c13d8003006e001c6d38dc100fe09bc624807b06b901fe3f48ba70e5614ec5c382fb194d00de833827b006e01fc00185331a7a1f9462a407f8006178c2ec85d10fd2177c6228b051b6209bc5d3872b0a6e2e1c17d8ca4806f01ec01b857c80f701b449a82fb1fbd019e2e885df0da500ae0158dba80cb373c6dd8537195500c63e8802580063524018807b1b6e01fc6ec8089034e33a40328da50d0e060c4848fb7004a35ac0518fda804b00c403d8db700fe376404481a719d2000c6a480651b4a1a1c0c189091f6e019c62f856f0bbe17442c084c9014a1a9c68a802517f9019e1df879f010237e2032c01500f636dc03f8dd901120974018868d0f9237e435681a719d2000c6a487ed0fd617642ef85a70b2a01944fe89190ce240dc35c8d6b04c2019c62f8045013a34541c790c6811301fc6ec807b1b6e00c404480a38f9216546fc408980fe376403d8db7006202240518df30d52019448e8259014a35ac0338243052a1fa43958ba6814b17642ef84c90b5101967ed84c11ad601942648d148147005403f8dd900621fb43f586b3052a276c36f8670811301fc6ec8031052a2e8203fc07b1b6e124401880031a9208342ec87e90bbe19ec03f8df3011237e42d38595180a028c5d083e90e4a1e5c5ed40a3811201ec6db8df90b2a177c2ec85a70006352420785d1034e098c1378ce91ad6317c7ee8c8b03b2071c5ac40898062000c6a4808904c609bc6b586a718bd022603f8df300f636dc01886a30006352433d87c30da237dc4a589491ed63edc11e90550a7633a468a8cbb034603dc1d48071116e05dc6b5858b0d4e45e462f407f80f636dc3518031000635243f587e900fe35ac35f8089074e1a9c3e187bd18be37dc2c5826f22f241bc8674089802a1fac3f6807b1b6e01fc6b58fd70d7e085c3648031077e17643f385df1bf2169c2ca8c030fa61e2c3b5877f0d2e2f445fe8da50ad615bc6ff8ce90646069c5ed83e9174101fe0018d490cf6098c033807f1bf245bc837908880ff019c0018d4904c61a8c33d857903da25241bc8fb7029901ee0018d4900fe02246ec826300f5022603f81a719d200c40018d49081e174420e85df0d6e1f3c6fb8375068e02246d285870ae627d436f80a28113005467480031a9237dc1a3841d081e0dd43f687eb0ba2177c34686710b0615c44fa407f80fe37e42ec8417083a177c0448d150b5616644af8d6b077a0e3c5ed4089811201fc6fc80a51fda3762052c0031a923694343803d00621fac3f386a1014a414c7d48df719d2252c1b280f703463cdc1738005008e159c8bb8230811301fc04486c50d6e064c6b581890176317a0c9cdf91bb235ac68a8599071e3e0c13c87d2811301fc6fc80031a9217642ef80891bb219ec8b789491de2064c68a85ab20ba257c6b5419380fe022401880bb18be06244018d6a8313000c6a48df91bb219ec8b7802f050502ee018804505260272044c7ed0fd61a340b98f5480ff176420b84cb098d01ee8338d6a8063000c6a48d8d0176317c135807b00fe02246ec867b0312064c6db84cb1a2a015c01881df209635ac4a88ffd0da21a7c17e8df28327) (ReplayFast.packedGroup 6 0x360c1378c3d00f614ec64f4031800609b41388d3d186a01ec29d8c96805f40f41db82528003016c8338015000a016c10b802b0d92002400187ed0bc61fac2ec85d10bbe000458286a3005e00dc01c86c30ce2248c33980312042013c4a48fb720aa45e42608ced186a014c03090ed076203dc0d08c97192a3d3201cc0150bbe178c00185d90ba22c1401782170fda1fac3f485a7174230143ec86971fae19c469e824b095100de02d80010bbe178c00185d90ba22c14017800900560014364840f083a00dc3c985a717a247843ec4037802a016c00085df0bc6000c2ec85d1160a00bc01586a3092200240028217046e1fb43f5840f0fce1fa420e8d430d8619c449186730d260dbc8108d3913e22e2c5ea8bd717a2252431085a90f6a04fc8768bcf061611845dc839b0df60c944a2402f8006162c2ca85971a8605446764001802a0024015805b000a085c00187ed0fd6103c2ec87e9083a177c33d80370d2e34b4338836d0d3a1b0c36885a712963dac0008b8b17ae2f44111824d00722f3c3cc8ce680030054015867b0012016c3f587ed042e001401b86970ce21a74368894f1eb625247db894b1ed61f9c001841d081e34b41b687910ace177c2ec86c30b4e1dac3f4802f007a42242ca80011742301460185bb1236092c2f791df1792014601d897a807b35cc1a08cd0805f00bc6c34037802a00ac004805b000a085c36487ed0fd600dc34980550ce100de004802b0cf6016c36480371afe36bc6f086a320420d0c4a589491ed63edc3ec822320aa000468284c10b16054201bc015001200ac33d805b000a085c2ec8417007a00dc01886a32042013c4a5894912a23dac7db904b044241540288c6f19e601dc07b805680a30d0c7fa8d0d18b201dc14b403d80061074207800906de2aa2002c05b00560024012806300ca19ec0028d6f1b1e09b43519021129625244a88f6b1f6e412c40390551fea333c67b8c4104fa073a002c67b000a35cc351803d04ba09bc61e86cb0d46252c4a48f371f6e3a3482a8ccb039e33ca01ec6a30cf610548109053187a252c4a48ccb00ce3edc02840058cf609b406a807f010a10546d9808f007a19ec3f587e71e6e3dac00282230ace0ccc3c886911b5e40a43aa8da6810b19ec3f585d90fce177c6228c590c964084199894b1e6e3dac0028b0d033a159c3c886910f7e31442d38c5d0dfa1654601407f84da035433d807f1b660214047c94b22de1efc6da408585b60214668407f84da0b6c06a867b0c964084199894b1e6e00142b380851fba01fa042c5d9082e019c263407f8fd61f9c6718c650f220dcc3488cda80cf03dc0d0804105cd019600185e30bb217442ef8d25160a19e40018d210bb2105c263808b0a46120417d8c3504fa0a6477b8c4a80c7419c02d405f9e3224f202dc05f00561b24004800300b60a6c02c87e7174a0094428885317462e642f782011672018c5c5812304062c4a031c01500be00ac36480090006016c14d805913b6103c2ec84170ba210740318b91076603dc045852303ae37348004063866600ac36480090006016c14d87e900b22e9c22d87e7174a10bc02f810306460f046ff8c3d090a1dac49588ff0fb2049446f87931626062c485405f80561b24004800300b60a6c3f48059174e1f9c5d28025081e105c20e836d171600c43b587bf076a2e44230885110a62e8c5cc85ef0782399202dc0250006178c2ec85d10bbe1d343aa805b06320d4c02f80651eb214b4031918718d1018e2e885e3004a1d543a6805b06260c641a98009005601a402f80650a5a177c2ec8f590e8a018c352831d00b21f9c20e867b2106252c7b5863d00fe02640338581103e022c74f82230bca301c5f38bcb17ba3c1c5ff407f811e1922032c40f0ba200fc76d901680c7000c6a68d1b1ac2358c59a894b1ed6201c663805f80d622ea02dc009005629b402cc00300b60164690405b800609b41338d1a80b309b41318d4c805700943a8802a806f36cc1a18d728063000c0188d211a820d1466140319f8e0d0c1a38cca805f000c6a1834119cd00ae0128009006200bc6ae8003053635ec69a8c4d04d6105c20e82771bae00ac2658d010766406a015c0250eaa1d14015402f8bb2105c2638217189a01dc01784cb045235ec01b8d950d2e1f6201bc015033e000c69a826b0bb2105c16d80d519ae374c07b86911b96441c02c402f800634d4626802f1af609ac6d5805b006e05f4042887510e63dac7db90971ba61efc14740379af600dc626405998f6011c02bc0270156148a01bc199143d00c600480370062015c13e809e80af000c69a8d7b1aba097c7d880110082011466b8d950682044c45688b11de23edc7bf80571afa016425c8dd680b3162c2658fdb1b55015e6bd80031a6a357412f8417083a0de41da8825099636aa01bc02500121d546dd80031a6a35ec20785d90ba2107401881a106da335c31e83410c6e2f4a018c02500121d546dd80031a6a35ec2f1840f0bb2105c2e8841d03d61d343a28dcb00ca00c40208045007e0db466b8edb1b2a149c63d8341038e14045a540319b9636ec0018d350bc617440348ce506320c4c8028c7b0a5a028a004c0250eaa009401880090f9a01fa004c05f004a00dc3a2803100c6015c0048059077e000c3ef809d0af2252c4a489511ed63bc482583a308ba)) (q (ReplayFast.packedGroup 6 0x10f402c821b042a0dbc3b5801b133609644e5836d0206063c4dd831d13460c544d5866b0cca197410b866f091a11a4237846d1362273c4cf8171047201747258ea303ba05fc0a78e6c80bb20ac86489c680b305b418d80130042006c066899b134e0c744d183151356096424384890916016410f83ef135901664e5865d0cde085402c8f13037e176c02e8d4718ce267c3f881c703ea34fc66089c706ca088202cc217073208e41f289b0803705b418d89a7063a268c12c89cb037a11041a189cf003626b410f8059090e122c789838d10560c2a02cc16d0636269c18e89a3062a26ac00d89ad043e110410b8097136209142348059091a1d441c94097842e085411c83c31ce5006e4d182170026006c10a824b012e0fbc70286e3136d05b612c816d13560c4c10c89a28497111c091824b1e3908664e589b3085e086423b82771106273c147827906890a3e22d82db228226c44e183c7120905b64d9825902da09dc10c416d82da26cc372828e854718ac2a78300851f085c10a827905760fec14d8095136d05b60b6821984f20be20b6c25913660d1c4d189cb05c20c7c06589bb089606f433586650cba085c337821b054608643a587530dc60a3c000816d059611cc4d882391d623aa42808ea48433086416f83bf079a0f1c1cf89ad186e26c216fc42f05be3ef2151c259068e0b8418f844b0546272c06589bb0bf2086400d82150ea21e6c20689b108e636e40ad8851068910364e789a3068e26cc22b89cb085e0f1c7de8e6511fe24043b5898912fa21444e382bb01ce07543c989bf0fb229bc1fa89ac84ef09dc4e542df91fe2624170801b0042341c0748f35139d0a3e10c821508960b7a12cc259063a26cc0108279108a271c10082051335096612c8021051e06544cf899b03ea0c2a12cc27904b10c9623b832484b3271c4d982f90402266c12c8477044e0c7a026c033009a16121ffc82f15f90ebe59491d0875721444ad41e3908e3eaa072c3af07561092058d1cb07c1020e04181ea80e301c407280e903c602c21eec7a9065e0eda1ebc6090f0a21148f287110e0a16bc3e984090dae1a0401343d58dbe41ca1e9c5f909e217221ddc6fd0a1d0ec62a790108753113c8e343a7820607321d1c73310cd090641d8ce107d61ebc397873302261f5a0c2c83304821e140c2409d87be027214ac6070529063e2fd818e81eb10f407a43a1878a42f21cfc0031b5108f641a823c84df0fac137414f8082053a0e7c62f039d078631281e0810b104c042418b907a062a1cdc70f18750e660018d1a8727000c69a438d800635221c4c45d1a750cf6218833c866b10dc19a438787fe3da21c2c45d07250e0e1ff8ff680c311c40304381989e35d204ec47101390596223816480f70f7c03d437988ca3ba21bac3f51d5d0dce1f590c2810b1084042407f907601fa1b5c78519990d8e4198de886c31e1489c435d889e20d4857435988de20fc8804353996a42b21a3c9b3133609e410089c6868b0aec4d943438432086c3f4846f08490d0611c8e60864b1f9c882430b84f2271a17ec3c1064644da0cac84d23d2110c308819518d50a3e0df87e7051d0be64cf89c703f626ca174c3eb20fd0b9e415892085cb20ec42e42db842e086c1f585e485a71d1c32142c1878204c215dc9970406271a158c323219509ce2f78272854706fc15142ad8c2e2052151c7e908f63c4a150c5ef1056477a14cc72b01ba3b7a14bc98d1a0d0a562a68c46851f11b42218f1285071d3c321427f90a2028213dc13f1b4109de41689cf04ee3cd213cd02b136d03fe10b821b01fd09de00d8021110603a212ec1b90c460972137c16312c50976278889e84b7211c30189d684b306f43f3844f1e25092e0098021019a147c0684245837a11a42208f1284870c8c87142418f561e9401c91e4847b1c1411e87a30b96175c79c840b0de908f620384131e72173c37a423b811e3cd2118c2330412345a114c3271f95088e19383dd06e10886585879084231f842fa888c828b18c40a2420f907a0672106c627108e18fa0f6c05120f507960288a6e83971104302836903963b6a0efcee31b9a019a0e7c56302ce16aa0e5c4a7002a28220d3c33d0ddd06861fa81ac833f1bdc7d3403b807623fa0cec60522390246048808d0049066e2d785cb0ba61ee47898064808f1ed40b185ac802b02ac023801483333b8c20381d6832711348848e811e721c34013418b8f5e23c20c4c7610aea1e420c2cde923ca10242038fa310421ccc01c41838f5e223a00ac0150de505de00a91ec82db00548d64165802a32820a8c0151911053600a919e822700543bf40f7802a059206ac015039502ee00a9118814b005488d40a3802a24da04ec0150f01026600a8c80811f005464a4085802a0ab203fc01509a901ee00a8d2280cf00544e94065802a135a031c015115d018600a8c2680b700543984057802a306a02ac01522a1014e00a8f46807b00548ac4039802a452201bc0150e2500c600a8f48805700547f24027802a19c2012c015004d00267aa865f09f1001631687ad0ffd000600a800104ba001402d821700561b2400480250fda1fac01b87d90d86133c8f9867100721a4c3518745006233cc6c18d7f20aa41bc59a4037802a085c3f687eb0d2e08a47eb80370073000c6b9826d1a5100de00180311a42) (q (ReplayFast.packedGroup 6 0xf04242890112fa41ec1d88ae280bf2a2452d82f7159a07ec57984d7070221441f586430ea6153c3ed8ae30f26017c83d42f786360bdc55f83810972135c1fc8a890882214c18e848d14e610447e68aaf22f6136e10f83c31d050bde1c084b908820bda26bc4b90702296c415882d15e62b3472a87cb1ff20c5418d831d155e40bc3a38a9d01d62a24539821f0e56037472144b994b629040f98acd03ea12e457944d5951229043a7854f15c6034c37e912c897329047fc831506361d1c3a7854f153a2a2457180d30dfa02f43958e36892b1cac24a438194b628940fc834515e5062e1e0818a8497111c1b4860516f204b41258c63070234c2125c473049602ac4bc434ba22612e200ac521002a3c7a0acc1fb14b6080c51286311dee2afc4418a9d2102054c1008a410bde20c4217834b15120a7c04b8aaf1e0e0f045758fbd215a056448080b715c6230c37e8e8a869718c477b8abf1106420479a847b08963d2c575834b155e10863b88323078237fc0818cb503a10d2e6e48f1d01560352142c617105e07ec52d82011482080c51284cf155e11dc1428abf08420d2c575442183aa42b40928409016e33642108ae309a71bf483d84d1915614421a5c3c108b604c2142c47702b60fac1428aeb024a1bc2142c42f14de1dc44bd8981131223647cf8793050a0edc5398321043e0f341a544cf93263c748488aeb016e2b8c2a484f1077615b47e844cda28a132e06c913e812f3c7484880b7012e2b8a263c203144a080452081fb14b620bc7a58aeb098e079455744c781962b8c2328dc91e0a3c742e580c301aa07a4262c0d909831cac2a48e0285f3080c5128201148241b45758e53155e148408181fb14b620bc23280cb15c6341c395854909e20be44c6892911ae03648a2856d05fa2afa25ec74f1ff10d9631583648317062c55f44b995c618042a7885e827b20e409e439f9e6a18c423d87e9037e210418d888923c62c4467a830306aa0e7a026c22d112a013225bc11f1e8912d61878a9c85a720f416980d6895b1b0425644b181b2450a0cdc833033512b67a18fa100ea1342254c7af1e821754252903110ce1ccc3978039211a009a252c32f23010f8e19585e10f0e0fd41cdc0390f621f5a0cdc7e71eee178422487870b9a172c38887050336019420887690ffe1ccc01c423187ea08cc68b878d0d361f5c77e87dd00ca08c4372872f073600ca009c0130e221c14034c7b10f4e009a017c46d07c645140ad82b90352102418a831d00d200bc2f244a38e5e08f2250c97d1415123e236862f091e02e2210d133018a085406a8420893f057c10a41ef8c5e01540f7449d811e3b8a24cc833000a1af401e4215818a03240124159a1023cd40ac90ad22660854803440f83aa101c8a042f9931a23dc8ab850c851f182c0b5805500620be201bc54d006d045605581ab022a00fc01241898c5e264c2ad860b037a0a3c7708edb0b02074c3c48407081e12c40c481eb015e0152147c62f0ab6047c097849716c2015401284c5051d125e317855b0c1606f40f48ee30332015420b90d4892b0a7c0bf4493908a00f43d88560892318bc05c846d1e3e1484247c01503d5122e3d682e4890f057409181a0823b158c0b3811d1d0d12063998004884704940ea9133215a10240628cd901aa00942038421822a079a20ec477011e079a20dc44121991056018885a881b116c41683cf06150f5e220846d03bd061e1ef8186873f11ec3188cb50a310e5e11c83968733420478f8521002a3cd21c9c54f1ff10dde421819c86db21444eb43658c06213c31f436380a6009425a8580868f40d42d487b106ed0d16815808a868720b4683430b9e2241ea180cf1f23960bfa17cc4b122990b7e1938d5e8547180415142db8c56181432042cd8aa2389215dc4f500a50a3e3178eca830309241f4847103020c22143c97d04e509e616680d084ef3af471082651d59061e193818684c31c6441a908a806f12ac30381251e060774733855f0aba00dc06280910db213ba12cc6e30a9a13ba125c62b01ee07aa122c44f2371090637b8829211504ce01281330272030c881423b8896075a110c3232081086e2088f16843320fc143401380260f5a0c2c0130309085e0098240802b004c00a4091802602420c9c01303250856009823a83bf004c0ef41cb8026072a0bbc01302ed05960098164829b004c0a641138026044a07bc01301ed035600980d48177004c05d40a580260292051c01301450276009809c8133004c04c408f8026023a03fc01300fd01ee009807a80cf004c033406580260192030c01300c1016e009805a80af004c02b405580260152029c01300a500f6009803c8073004c01c4037802600da018c0130061018e0098062804f004c013402580260092095c12b03bb0a542ee8f44838f183485a41bb8aa2190a0c7c7ad104d05fe2328eee82e3113c1b1416d82fe3a8c74182611c3903fe12f8eac819b3af475182631d05025e37e902720f5017621c907b0dfa38fa02cc1bb1a9e39e41348e96804317fc31590590eaa18f200dc981130e23644388fd4802709644e582170026086c10a802102da0c5418e831b1356268c4d3801b1336033402c805d135a087c04b89b108d203fc1da885304f21ebc4e389cf105638bc74181c702fe053c72f405d82da214c0b6831b134e) (ReplayFast.packedGroup 6 0x112c8a3862f037e0cf41018a171442286c2f682f901b20d2c51587e908f60e648408dcd14520d3450c8071196a18542a484f103a20d5c32286f7226225ec49285410e46063a1a6c47b03be288c1cc842114510be68a38a1b089618bc77181e905f2104c0b3816b144608ec0129155018e372451481d114321dc40818323078237fa1a5c45701961314510433d889618bc50e833d15a611ec0ef91ba867b287419e80d9152a451c55b845d019620240e7433da28e2adc3178ee303d20be42098acb047601548aa8dc915a20ac4553423b818602d42e7823a85630f14158431781b2073a17cc967092d03a631c80e885df0bbc41883fe85df2b4c4158ad081d3029420780cb00ea1e4c8a1914705f2121c06c914108a606340e78317018603a48b487c70f860a4417743179e3e0bbe1778ac515462bc455a8f0715f90bbe30b8813132226544678871062e2a445528a6704721cac1774317885212141e68301878229a20e7ca9515a61304564407584aa450c0ae85ad039e40d403a85cd004a02ac11d42f984aa450c0ae862f07f6347c0d89169022e025401280ab047617342d489150b55029631980a508ee45041868648814b0c6418d9153228e450c06c818d1cfa02945198a39146e291c11c882f05f1029618d915322864504229840702ba063473e91470c5e080455b8a9515a608e430b8317014a0efc1fa8aa706460c04568882b20e22b2c83287931d910c0610582070f864492052c1ad22d20c043718efd0fb643a40528644862f06345698a952286036441482f8860306c40d6804119c90be63958ee71a0d003600c800d02710866032873304310bde4258204851b0a3432142db889a37a211ec83504790b662128763227108f639b823d0b86172c26f87ab0f4a0b6401c908c85773a0403241dd82060bf200bc52b052a077400b82ba85b3019423c42d386c20c02168c0c700490b2e2af84b685931c7c3868026858311dc152844b04aa020c20e808f01aa376c771408382a6045c041428590a64302060cfe301823b4a094c1290359096620e85d5022e39ea12ac44b0759091e1fc82468497095433086550f221f52121c2711c2d067616482d1084902a627286c1015105662558258827b25f43f091311f76171419e410f88ba090a04bc08f161d0226391887e80cf0c8c763405f81c6019a010c46f107e43c200ac05f0042022457b90811e6a0054520883715e6025c1008acc812f017c04b8a250a62008204bc08915ee008402f81ff0406290409e8acc8113017c010825b00421f9c02f81bf15e6022404b810f159a080417c8a41153a394c2908f1f05b211dc05181170ec60b2a087c159012f02245798021144a07fc1018a411da22b32044caf30042017c04b8159159a08045208e53155e02241e08abf228a084c1224089804205645668201148214840818e53155e2a24215845b0112121447f89011312235c0738793021e10ac02f835105fa0d3410f8abf064229cc0ad847307ce0eda0acc0210a62017a04bca8915e6008451281ff04062904566884900423c7c05b85210206017c236844f062e0a44845848d1bca29cc3b586f7077e429455740898042017c414863b105e2b3418e80f5088614c418d8a7322b62abc5128a89043e07fc0038a410e9e422a010c02115e640ac56c402181122b340108af502b22bdc26384b481130c6c010caf5033a2b340448af310a2017c04b82d31c8e008457b8abf15d620b422d824b1caa0b04557424b89aa190a04bca890872017c51281fd14820b6c2a7874715c6092c06b8aaf081a2bda044cacd151210e402f82030bde20c40ac8201144a2bdc520861708b6133c557828501122a7418f8751053e13341fd8abf07820c8c2428e6511fe1dac615838481132b340ac8af708b6185c1008a41040628944188a8908721f8402f8285153a0c7c14f84cd07f6025c55f8aaf07820c8c2428d890111067657a8a8900be0674579862b039621545858a4101ea2bac1a58aae833b2a240ce8a41036e07fc51283f900be11b421c87e1062a0c744298a9d14e6378c07a829f08122abc10f82f3157e08e41e18e390e4607cc06b882b15ed07ce75190f51d0506762208a8900be0c5418e8853153a29cc07a8e23155e2c448bd8abf043e2bdc11c882b1cf2062e890825300ee3a3a02fc05f14b6062c56681fb15e607cc52088470506422a0c5c31b1512017c221838114b606e442483f91662388c506845308d62afc57b8a9d03161f8c14f8af303ea29047298f1f21162abc05b86f722fd062e02f84bd13fd017e1c08a5b15ea017c57b819d05ee0ec456681fb03e611645798a411caa3d2c5578aeb031604c21d8c2f715ea017c57b838114b610fc7248af303ea12e217bcaf500be2bdc52d82f7159a07ec0f98af3041e290217bcaf51512017c57b846f0702296c077883f1482448c0fa82f7155d067602f8af7070220a40ce8acd08de3b941d8419d9052017c57b8a5b03f607cc579819d14810ec6544805f15ee0e041d884b981de29021d8c8290702017c57b846f22462abc52d81f505ef2bcc3148b0b210a2bac300911315c5017e1c08a5b08ce12e426b82f7159a07ec5798e55155e017c7a5806315d604c41df83c1079a2afc539815f1de9017e1c084b914b60bdc56681fb15e63954557842f09ae119c544805f157e))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c317800108ee3b8c06c81670022003c6e68071051e129423f9153142a28ac122861509e228a437e907b12f6260c4c4892511f2039c29f85110f2612fc05b85a7143e01ac20a85cd0dc60b240e944a5862a2872147c203051d125e215842914f90a3e1ed800102ce003c23b862f03d6120418a91bd051e2b1a240c633062a19221edc3db000102c622786111e3e45542908de9016110ce18a800087e72ad44158ab287b70c548d243d7a3b22b421e9c4711fb10ea624d8f90870325f4011425f843e397a022c0d904bd0006000835900890bb637e84d081d31174176404581d2011457440e9808a00041c08a21228e18bc0ff8a3d09220f5c5738ae11056064407442ed84720bb21cdc0dd02fd0bfe47e85108527036405240458002011417f8a17052612440fc8a4c85ff01140008293142e07e45268aa3154218bc8a383d710562a4c54d82b103222a42149ca1703fe28ca022c0010c66214c17f844321460e6c711807105a61934069831d08da01148ad83a9142a18e414943a9826e07fc5188a35145e03cc1d48a3685ff0f6c17f8a29105628aa17fc3db0002214c1e980f5228e01c417f8a29142a1f8414f843920f628ac50d8a19141e25ec2328323036e23ca1edc00107a601c40ff83db05fe0f8e523882b14890f6e00083d300e20bfc0ff800107a602e406c80a5148d0f4e1ed8a29236a20ac1e943db80e207e45308a5f1496008c41580508527283c50d8a13017a0a4a1e9c34d14210ea611c821f1cb10e6e3c3832b003a0fbc1cd439787960e5a1c4c4650fc6465a18bc31716bd0d5681c8354862f428c8db42ff888211b431783d71c263dc4801819103d6402c0e842bb95fa41ec54742af88223c82149c2391c6102d601580b485131f841e9425f8a92097a13ec8330575086632f821884ef0fec76c426d908a0f8a118c83b046108262148432839f20ec24041b58f5212920ccc8350951008621e8020831311ec1c4409386c20bfa02ac83b07b5004e00991e4800346940008203142e00041018a210002451c2458bc70406454c04981891456131402a4189905220bc41881b51665024e8a38092825b10ac7de40b19bf6472c09c4001a34a451c00080b122a606d48a38ad3075204b418b8054825b0bbc058d1a5228e454c049c0011e3e113c3088dfb1bd201c4058406b888e04b40e8400180020364414806b152a2adc22e883b039d01ae414820309aa285c51084c1107628aa000c75522a600048d240558c5e01c4771840700aa182c24b800f18d5015625a84b7237a080c50a8a17144200a60288022801315245644001908a00040c487510e8a1d34038831f0c5e21144148009051209f4149809304da07a4771805500d600a427191bc805302bc8e6400990523cac27690e7050246f414d83f309c50006038862f000236b401481e8800320a4000875100e20c7c31781bd208a182c0f4819902d6002410440af86561e2c013406b89ee0aba004c59f0bce02bc004402980d600a47714209905200040de855b0c1609dc2d385e70f8e1efc8fb82090535138e1018a17143628645148f071445138655180dd14c10cf6230833c808b448402244dd8e562a4a197c32f004d0ba61748d52808b225c6ef804484db130c36d826c867b119454942a78ece0cf213bc281235d09b63d886c684c7037c710425f8c2a3afa022c8971aae07ba020c0450082160207fc7dd09ca03fc276424f9d52461475c40ff808a476a066c0cd01fe099c1368e78848709dc1218e1d04d23a8a003c007049e09b412f8ea6849f3adc1318e9c81ff03fc74b41c1838222d205fc75f017d05be127816f12c502d601282d1016908ee153823a886710d42198b5689af1e2c36f87dc89ab115422b8a92899f341c51944cd8c2a13c42a4853e898f0fac0a34069a2ba1ec403440f18eaa03c21a3c2e90dca0dca192c15d0c5e0d1a180c2a50649029e05385ac80a7014c2c140f381e628fc51181051559064e0c9830114cd064e1e683c71549044e30887b10226064a137c04720ce09ba16fc3df05bd12ee2a48ae08973152451044b7945616e457844b5945216e457744b395962b445378aa688f311e459344998b9a3c2a23ccf29199908ae1158c990e2905ce3dd87b702e511ae27a80308487090c13b442188b60ea62328bc285933e1c02084ea82271e9c3df82c880d3156c0898069096647d2164c2c907510ece19683b282af05840ab42d181860b421c8c4131b9a00aa0b3c62f08ee3b8c0f58167011d0ca611c839080e318cc038832906363592206c239207d0ffe2ad86070ca10f9e27885690a150ca6187832887631cdc25d415782ae00921d6ca4d03f2285a1c0ca2103f2295a1abc1f9149d0d3623180dd09810d2e0ab811703590be66e482f8867b00ac2124329863618e403891a504aa0be403891a5089607540658227065218b43d6883b1e821ffc391833d03f629645268a4f14be3c1c528433d952a2b245688acb154e294c537861901ba15242788e6a86530ca456981fb14c10ca619481fb14b2293452781e514bd0ca654a8ad11596079455342f982460ca478e80c3004a05840d0418f8f5a12642d64071861e01c2074cabb05622aaa052c465098101c618d80a501d201c4414818f040620bc0da8a2a831f20a40c781b515a5063e404822705dd01c607480a50196) (ReplayFast.packedGroup 6 0x1fc36f831d01e2299c116800680e711b46f1840905e6062c0b68961019a1d4c127401188320042006d00b001a36e2008c02902562a9c18d802902562a9c429801123d202c4016ca1903fe28d2003c63b000d0046014812b154e11b40df807307ca0fdc0c5802d07e60fdc1f2885314ce027c0088058805b365c82d8e8f017200b2008c22d045e003c008865909120cc4150409f8dc62aa2039c12b07e604ac0148aa710a60c74533809f03160b7c0398e5685bf299c04f915f207a1f6a150c003073a08ba04fc16d12c2027c37180cc82db05b440c8242835312b47a98826825704ac0d483f500fe20ec26b41a9883204ae0c8802915a606a40148381025620a41fa82ef0f0e0b7a095c61705420054095844503d22adc3958799063216cc5358acb04721a241ba83210822356c868412b9a0e26344be8325108a2b441eb8cdd15921bdc2d98acb02562b1a192c3f50b662b2c3c682df9dfa2b1a150c3f5038a01c416f826d15a22a0455b872b1a0e26344c8897d119e337401182a101d21bdc564876b14d60ffc11291412286143c8e69017012a42fc67f83248703064451c812316f2172c22381d5090e00541fa80c7197a10447e685b304ee2f920d4c0290352064450e8191147212a479691ba85e309cc21942879ba2395a139c60f1d22123c0eb422b89e2453c2c6853c83db181c14a84ab0a5617742858586835300a40ff8191143905fe1c0898c828b0a7c17840298a72080401481451522394c51941458052080429c8145146a0e648368ab5155a1cac0bf822714f905fe4178617053e05fc06c819ba28615020a2cd0f1ca6080451881450336291a0a2c29f1ca60fd41008617105e08ac00a872b02fe03642d98a3f0f1e1a248e74029840214e40148a911466121c4c98015011316cc54d4029840214e40148071002a022451a8f4b0b662ab2044c20107ea031c04481a9148d02261008a45085e20c40f48a3700e2005423f8089063239f2044c3c70a3900a622b82010a7200a45598a7d146a20c40f68ab51e6a03640598aab20f625ec4658089203902ce84081531e6a063431887e9037e183c21181450166179c2b282318cb201fa0f6c29f156620c411881ed155508c630b8ab310621cac0bf80d9228600542d98423155900a629c83f5005208c48488f1d1e0a40542e58cb51e3a02dc848841108f62c7c57e8a8f15d21dac77942318402291c0c68015046208d62d98a3e805314e4100882f046a09cc0148f050b9620bc22381d51e3a048c1fa8cb508222c7c7e68d070ed609dc4c6828723b900a6100882f148a28c40148a3c84e7121c8a18293147908d64178617040211fc8488a4514620a7c11580151a0e26344be82730ed616cc51f8c431d3d08ae265914283d311141fa81bf08e60c9c11a8ceb0552015a0d4c63107ea01fc3c58f730455031e0918f1d16f2031c06185cb01aa07a483081a88ab32bc44908abc8a970fec18f453fa09206ca29cc47f0a72080c8a984e31a6628a229cc47f0a72080c8a984e31326451c2a08a228a7314e41018a1a8a731064271847f0406454c50b8a2b0a720f1c509853f053e0c6450a453f9062264c511853f0a8316cc00a453f8c2e01ac317809902d6132c0f44539885e20c429c80710a77147400a4539840620c450a8535807604b2271c203143103f60df87e908f6035c42e8f3501fa420219dc5fd0fc210c405e84e320f625ec4c288f310de0cea299c32308ba4454831452588c639c21b1c60706c5138e37e80bd1f0a41ea1c3d02f0a490ce60aa90ba834f10d43f0897d034d0c0e06c838684e31f8487f83390fea0afa134c4091dad0406204810081fb0c0c07e4267907e138a132c26904ca099c1388e1484cb3aac1328e1e84d33aec70d82691d41149e2938b6a89470fac17940658c1a211438b85930efa42bc203871d094601947678026865b0cb408d8f508a5f11944b7401d88861dec3c3801c8a2b0fac28a452d8c1a42da294ce271321149e10f8b628a4b208c86d852e8a470c948a1451f928e042c834424185fa0a7c46d88d7118e2404161824102590b261f591e50592425228ec45b120914560b181b08a1f05740d8450d878e464a093c8a507e1046608c81270049142e0818dfc8a1318141d54507944e40ac50f45058dfa141483d439b8c4a0e6a282cc331305140e7de88ff1196237c0c445018c363a1227ec90b143513e6312829f07371cac1cd433f867e25d2024c1b7128e155c02444f78c562c2a144c8a9051113d6081840289df102c1558c6a89d3239407444d19206242a224c83b09a102c676880b0855f17843c384491a1e0fbc3bd831d055d139e21e8e2286530c8c19444e388de1ebc71183e51c1d134619384750f5e0f7c26f828e898b0a7c1918431043e0ca48d088e0803b0abc00e427d894620d4103820b0b963a0413e877d0ffe1ccc01344199076220c20c44c188961302087c143021d0ca622e8328898311ec31881de896f20ec7a043d385560f4a201c429043e3fbc1a4c4030691061e3c3818686530f2c19444b583fe291a254c5b700290f661ec913a894b110c159448b8b6e01ac00a43db9242341c5a042d3a2aa402c29042c98e221c1402b428f8fb60edc1da86e50dae32c2035c001051e2882000c07100d620a400091110866454c16982ee80d70a3c25c83db0916)) (q (ReplayFast.packedGroup 6 0x3561f586f0812f44cc0808153012e0352080c477083a07ac08b80830baa040212cc2590a8227b456942638a222ba212cc243005e16cc00a9143010e451c122800715fa2a8c7838ac4848700bc307854113da450c8a0808721fa101c0eb82150a9645a211fcef702b609620bfc17f1241036e4658302805f00bc11f8cad04862a1c06d800704c606dc1008ae1157a2a6c565829f08ba14c419d8aee84c728fc121c11d047d036e11f82f52012036a11fc23f150e00bc51f8ae1017a2bc48db84bb09e2090c57780230dfa21da121c23f147e08042988aca847f08fc12185b31472093e4f68014848700bc00e847f03b628d451e8a31092e1f8c22d80d714660a7c1218a3706460f0478380a9025a291400a88ff108a450c0ae88cb070a23cc68980d9071e0baa121c2932289035e043854081530f0428e402f803a00bc0db8201015232b41218a87155a2b2c55e84370a620c8c57787e1195a2af479a80d9107e035c67a872306ce2a6a121c11d015300bc100801d047e2b2c23689ed15ae0fe4598854d10a61b8c8f7828b017e1a5c054423f840206dc00e85b3002a451c4f68087156e076c5408aa7152a08961c482968277451c00a402f947e00bc08ec18d0a81036e00e8451107603f2017ca3f003a036c08e9145062a3dc487e813b10a600ba08ec9ed23d200545238315000e0f6c4c6897d14de291206dc01d0b6600548a180871d3e3dc487e813b04ee0c7a058c3891b3900fe51181f914b1007600e85f10bd617b401f80b109162c1c4c98b2e816300740588993238502c601f801d0bd617bc8e1809f047e2bba01fc01d0bd23c148e1401d803a00fc04f806b002a122c1279152813f454c4c9833304da4694319811d002a036c1018242807f089401f90911e3a3c142e583f50666001c23b8ee32092027a01fc225132602c4199803f000203462d98a58807f089413590911e3a3f8c8e5812307ea00fc0bd81ac807f089478e909107ea048c13581b3007e034415590491e0a172c2e68447065606841898fcd075e104416f4225803a0ccc289800704c61e3464e82250541098e00e83330a26001c23b9141002a16cc5658201147d07be86b84c909d5076e523820115a50076199801d064904ae25a8a2a803b0ccc00e8033862a001a00ec0f1003a0fb421e80b10666008403e803310a6000418e91231c46162c20881ef0ed6098c4bd89890b662df44908b70803b064405883ed003a297a058c1db03ea07e40fd830702562c0c0588993069904ae095830903b60c1c0fd83551e3a02dc05884d315910d5618381fb150104ae183812b03f62b421a6c06b17d50cc6176802286130c24183c333060e0c9603e826c860f03c40ed81f103ea0ccc03e8033046a0002095c1fb03f2076c18383250162394c4c9806b164216cc0954325860e0c260ed8512860f0fbc00ec31d00390c1659b83a516d10bbe41d85c285bf0c243a284d700b509ae0918447037a0c9c238809d0445098e2c491df166d037e06f82631c39037e06f906b1d05037e13580df1d2d070e0e183d2858b3c7484891cb1fc605ea04fc0e101c6027a08cc11903590a8623b8cf90d121272144c6df0541059630789e902c907be64881ef03a2321204ecf7d013907be7cc8c90835301e40d4411d88ee04741fe808f161e07ba136c001000e16dc0f8824f9326090e2d98a2284670a2429241d18cb219543de41cf90a6139a000c001002902be42682ae800302bc01481d1039e07d427d80011dfe01c4119824301e20f8a121c43d09f600041f68eff03ea01c4119834d08c606e45238a8f02463c7414f80b7049d073e27d80011dfe0fb42f6843d0052001c03882330486297c53087e108ca20ac51681b70876292c8d3829f017a261443783a7039e41ea127cafd05761f840e7c4390dfa073a121c07109f603c4000423389f609b400041d1815e00a411981d103ea090c51e807101e1090e77f81f5212247a41f181f521223bfc0388a4709f228c20e8c23300d602bc21e8029000e18cc03891e903f219347988307142a28a43078edb03a228ac41584f8846702bc003823314ae0d64195807107da10f4848852d14be214c24684d7063a104420982e91f920a84127824285431b5c3a0874b04f3424c0134243848603346468f92849f20ac5304233815e10f4003863307de214c24684110c9a262c8d942318dca1f720e8c43d0fd211bc420862d100a0d5424640af815e00520e7c97b130623cc4638321198a0b12095c48b164502be0958029000e01ac13680af05de07440e781fb00d609b428980711e3a297c52580b70a09074603580af04da0bbc0e78a53015e0d3456941cf959207ec52b412b800e02c2057c32b10761eb40e780050e5e02bc01386df0fa502e641d80b881634694848851280532a44014800702560c6c09580f1016104ae52681fb152900ce68b8233063a00ca078c43d07ea048c142851908220c747b140b987ea073c28d80050e5e02ba058ca4d03ea28ca04fc119036501ce80780ad04f100a61d68007805206440038a908053001c0148a94800f04ac0148aa70636001a008c1bf04aa112c0418ef71ee60e440e88425046213fa003c011025600a45538073013e001c79a409f8a620fca039c011025600a4553885307f20c74533863700e5001e7b88cad1e6a20a406b830507f2) (q (ReplayFast.packedGroup 6 0x131a0c7c42b02c60574528417181ce053405880170a423c7c08180b7011605c40c78a6108b6075c04a918283af10ac524821f079a121448088c311ae068e1a482bc82e314840d18492829b005c00e8a4e822b07ec0a640e783f602c408a812510b602dc0a680e702e2005c52f82ed234d064e092827510b505fe1e6840282bb11548f3414d8036005c52b40e7802a045405881250036005c00e863303f6298483681d510b6295c5278a5f234e102420380b70dfa25ec4c185051312231c52682e701ce29443c983eb076a092407682d6822b005400b80d583f6034200dc01700362a0401bc1fb1495006e00d80b1002e007408a80d5006e053404580950a9a0fec372827709da06c408b80790429053656887e1154e183c85681d709662b2c204840712f616cc00a84310372464455b845f064623cc14f8313152900de00d811501aa007400b80b1226618cc16b814d016e03140ae803715950576553821f15a210c43b88a6f12f626044c1898911b2231c7848a950b6600541d88ad3127a1e4c0178ab702ab0f0c869414d954e087c56884310c1e42b473a81d709662b2c0818409080e26043b888d9069e0c8c55b91910a81045600d801714a5035610980b08037005c00e81fb149e02c41098a5f00360c4c52686e5022a07ec5378f0712f629444c48d0714c220ec0c1401b83f6005c058801d149e084c52f842b0c660b5c10f83cd003602dc06a811594b200de01b808a81ab10ac5378131130610046f8401ba15a39d452c81030ee2006c53740b1802e144a055c32307862212034c1550659016604a815880670f3427a402f87d60ee423883390049005e00b802f00660fe401a4033802e11ec318802f00660d4c00b80ab003a1144019802f00d243f402c82e48157005c0c2802e80d33cd400b405988f61fa40df82171ffe21fa01ac07f10760f52019c883002f005c1278033005e005c00a840f006a00242a48201147900d6019802f002e0054317815d20ca1e4c2ad85a9097e00d430b914301b2450404384531026264443685430e56133454c4033805e005c0198014806b005c017801513da103c0ed403382ba06fc303855b0c5e01a438384f30b8d005e058802f002e07542048cd9080e049485683a5003a00cc53e8a8101aa01640558a7e806702c40198035002d035e1e08da080b304540f34035805e41b480a81d5080e049485683a5003a035406b8059006a05dc2ea8ab903d602ae19183c104f5016656483d71b7a2ada01ad0ad024a09dc81786e301aa3f8c0ea840919b2109c0c9817f015641248018115029a012c01a81ef0eaa01640548a6882ff0754213840720da3b8c2ea90330ed6116c0548e65158505de092860b206616043c491d481af2aac559817f154902c60198017005e42b405b906d151e2ba415d8afd13061bf447c8262806700bc21180178c6e005c05880d7006502c60588017052502c65188017802e034c0178177036e07cc23690a307f2214c18a831d1bc6001c204825909460a6c05880bd0dfa38d43a78e3a81632aec0588a9883e705dc00b802f03b6080456480bd03e62b4417683d683e7479442286f70592091417f892082ef00bc00b801d02ee11b485183f910a60c5c11f8315063a378c00384090946062c14b81f308da0c5418e83f910a6378c20484a3084e47bc3b5822b0fed05de00e8017146a00bc51e8a4705422914011897b131224840bb8107146d0a8651c8431005e211416480a9146d07ce5a88b4314da087c0f9429796a62d142068b3c847f2d3c23683f910a60c5418e8de3168e2cfc204821f09462d540f9c3c3047207ca00bc017047e28c2149c201150108fe00e8a7d04022a0406bc3f910a6378c204846d062a0c7453d8a6305e6035c53f40178c6e007400b829323d211b40178607003a0fe44298315063a378c003840905e6062c14b81b70536001c01791c30c0e007420f823f070e26344be91df0ed61f743a98ecc85372b0c0588aa0852f05dc5198a2f146e263410f816d071225846a24293956a096623683f910a60c5418e8de3154629e420482f3158a035e0c5840c802f035c00b81da82ef248451b815b1dee0fac2ea8259099d005e017829314722b440bb801719b905de017897b131224840bb82448527470c0178201148a0a4c89880178dee005c74f4293840200bc4bd8989124228dc0bbcef7228a0fac74f85d702ee153480b8fa48503242c51b42598362010408d424584022ada121c0950dce0a6c14084ea8237107408d81ac845725ec4c483da8337184c115411d87863e0206bd1eb005f096401780d7023a32b40cd8245073e2af454d8acb086a090a122c399179a2f04218839f0489096608e801d155909165f7824317c1047608e80d684870f0441d85028337220c06b40b3812e02ca06bc02f0336001c06b8af1150e2a6c2328d070e56264446782471596090c80e84b10029090e2328431015240748be8abc8337035c0178097003a028c5788087002a2a1c5708aef004625ec4c481010ab1028e04b8477037e1f9c29086110146113c08b8c6b05560b6206bc2590486035c0cd85b3002a00bc8a19141080e318c2e680d9228e27b421080070c2e40d43c98813131a25f45378aa1014a2b9a0cdc02f048609140cd423f867a248426e82ac82033bdc0ad83eb047e172c090833703a5) (ReplayFast.packedGroup 6 0x1c199824f145201341d080cb1e62183c062800d1586341c5468e910062264439581451cad00d631c8a5f03f208cc514401f95a2004631c801f002209b402280351439011631c82c1002d00460088015042601aa008c26d000e18e40228ab70742004450e4045952a09b431c80350e56341c50e899104ae45144368045159109b631c80112349097e31c8a4f14220e84528401f9da2213400b801e832b000457e8a4715a6097c51581950099097e31c8ed1002d046e1f5811a825304dc50a8a1301e6097a08dc15b0252046a133c0e1161d08265658159158d06a6422801e83270d8451141398c720722086c15b0da903ee0218ad081ab27b40c9400d88da183c2208f311d222444006403584260132014c001145500461138016800318e401a801d061e18e401a801d088a00440868633000e00046b280fb01a200d4046810d0022001c3198639000235940918b790b9612dc729801d088a03ec0658613005207ec5648ad115962adc2ab8149040900d6008810d0c72035401a8139002e138c008810d154d04e6008800708f618c4065807108960b04026801503be16cc58e40d5946a080455340358022043455381fb149d0046008810d22a60354008810d0c72005c656883b110609f410483191cfa00d410083cd146e140c5194035821a03540c69081035200542d9803481ab0044086851280230044086863901aa46947a5801681f707548d240d5866618e406a862d0f5a01c403580170c1e20ec880840712223b6c805813901f616aa06ac26701aa0052133c10d0c72099c038801708324692133c2670023004420c4267821a005431c91a5002e098e7a5811484b3013450e401188f618c419987e90c72005c160801084af18e4065801680d718e40358071002d09161f28fd31d0505d631c80171429050e237883f1da9043618d831504b20d6400a8441063a093c420825716220434026860f012643641ab81750c7207e41228a51028639a2086c24f04ae286412c8441063a093c4208257162245ec8d880eb0c720434722821f1429096612c824f0831096612781f084af18e418d801c849f18e4119c31b002d08160dc823281e30c6c07841d98dba09220cad0a313d2065200fc01f040907461f58057184502fe05f81d10fb50566371854d02b212ac16584e500de08547d2846b20e9024e817886103b1007e00f809284930fac02b87da810706fc2258dcd04aa020c153406789d2019a122ca4b043e2922121c7af07ca11bc1338e2319623b7201ac07f0dbe11ec3188ac7159600d4257918d09d5019e1e180668307338439783a307d61ebc23a901303060a3c36f832e848310c410f83d106a108fe191829f043e08e41e18d19110d07d6218821f03e9055621881548457087c14f87e108ba0c8c1e190ff0fe2221a110ccef0a4908665b6821f16cd07d619183c30a3d07ce1e084291e3e148405b8103048105de0bb90ac83df02340eb81f5160100ee01d81b083371cac0cd8d0683af02340038b0883930c3c00b419b931a2644436819a836310a47b0411d86460472053c6db014d06762fa822082bb10a40ae4165932605920c9c44105e105c6001819c829b12e428340ff888209ca073c1bf060102c632a8218811b0ccc136400186660002026c17d0915006e2258d26802f013400b81f501cd005e026801b01620e9423f801703260c12026c04d03ea006c1fc80b1214605c402683a5003a470c51a8a4523de0a2c3b5879323be25ec4c0898911b224f45238217146e025418e8a2e809b006c18e8017003602c40b8801d009a0fe442986e30516292406680df0d86023418a8256812302447758024816302c454380b101fe06c400d81930882214c7118315063a006c1fc8a7b14fe298c2d983c30472053400a41b1803a29f20c9c1f5146105361748ea281ff02c4073c017149502c6058801b01ce11041fc801d155a214c18e8e2322f629c426d8abc81cf02c400b8a5903ea28fa058c0ff02e217ac00d8017003a0fe414591ef10a61b8c3b580bf0d2e1a640588441050a03bc18a82b908a6090c0e882e9019a29dc5328a67149229a43f084390fee0a7c0dc8fbe816305c400d91ef01fe214c00e83f90dc602fc34886570caa005c07385b3002a0d640a685eb087247bc3b587f712f626241fc828b0f2602c40c9893d03ea291a0c9ca2d2226295a073c0ff002e039a0a6c3590dc6214c2a682e30ead03fe0b8801b029a213484591e907f20a2c371803d0d821d3c07f418f99920eda0b8c0170115053600d91e901a6110c42983f9002e007405882b3063a3f248ad821f1d0638bc1e18a37017a2aea073ca5f03ea2912058ca4f03ea28d201bc2391cf1006e01b8a81029a039c01b801b01622b440b8818f15960494593885b093602dc00483ba831f005c00d803701ce053456886fd20f6260c47c897b0fc217b452981b90c3200241f3417181ce00dc0a68ad120f6260c47c86fd016215040c98aca82ab0a7c05540a78f62130c05384ea829b006c058801720da14847f9814d011600f424986e3098607220a6c0b120da00dc00a81158b662b2a073c03700362b2204ac431043e055201bc095002e00da04ac1fb02e2039c08a814d002e18cc52f91a70dfa26044c1898711b2231c438818f03ae0fec0d880950115075e21582d702ba0f342018a510206)))) (q (q (ReplayFast.packedGroup 6 0xa443b58ed108820ccc8aa831d045a0ae40dc801d80022a2c5608a75086208fa006c00d003a2b444258178803b0004006821317e500360038ad110120ccc308844f1e3e148400b8b4918d602b4004c84b21161c141488691089e1f9c0de803d0efa1b5c12484ff08f9001e0008007001203bc8f4839318250026000800d0002001c227835d17ea0da406282f6800f007400380091052007422082b9037a1f9c148908b1e3e14841ad82cf084a11bc25e80108013000430d80eb003a11041d2801f0012304c5c08c0f1822138442b81b909e217cc2ab8cb9057222340938be280130ddc004401f888203ac199858b037a1f9c78f852122aa045c426831d1da20a4484582b9045a3f8c167835b02f6109423784e11c8a38f400f81490431007e5dd821f172d007600b820f15a5005e0008ace8023000457d400d97e6083c5fb4009800203bc609400780022bf41bb8af88003001c004820303f611fc31c91531422003400a806b228e18bc04f8a1b14320f040008a1702ce099c48380c922aa39d420a8a290206067451140018012080c003863908fe003400a806b013e28640fd8a11228e286c1e08071142a000429a8a2a801b001c004820308fe454c0068a210b66288c0ac858b23a50036004847f000e454c10185b31446182c00e8a15002e28640088a2903f6284400680011456116c30b863906621bf483d80b712f626044c181d3131223644638103025e047c7cf82ad05ce05fc04787930e46286c0c08a12803b001c0048203002e28640fd8a11001a11dc0008a2b08fe454c0a5863908960a942d98a2312ce017c0ef81e70476176409f80f7084a286c19080d6802f003431c830f00390046004847f000e454c10181930666002423f800722a6113c30885210fce080c0fd8a11001a11dc2b383e101f20704073821309dd00362c58009000e080c0008a2b08b6185c0fd8a110c72075c50b8429001a28a40088a1501520a7c50d8473002e288c6838495131a03644be813d1dc6008c37b85d723a60a545104017800e00241018a17001a28a40fd81d7000228ac31c81e48023001c0048203142e07ec0eb808d000228ac30b8a1108fe454c31c844b019628840a6872b1a0e029427885b3131e264406c8a2311c621b430589671fe214f476d81330b2e165472b84fc801b0024101800703f6075c2148a17011a00045158617142211fc8a986391e3e113c05b800d142a02a414f8a1b08e6341c24a898d01b2230c0f38fcf033e0b4a006c00908fe001c1139152800f18e40e480090c72080423f800d000e004400f80291466341c4c6899512fa21c453781b1147e39f400b8a3d00b23a7a00bc0290c720024100801f002e01c400a8011001a001c5198d07131a25f42f78d370ed611fc4ca8871036239f437283fb0fb21e4c4c8886d131e238c39586130a92029427880d90a7a45142cb8280805318e400b8071002a3d2c044800d0c72005c0658f4b003e001c0048071002a184c0148ae1097600d43958d0709e203644c8914510da2af429e83230782165c6d04029801a18e400f801103ca001a00fc0090c72005c0388015040200045238f4b0b662bc2008c0090c72005c03880150402004452280430469004631c801700e200547a582270b662bba006c0090c72005c038801503f611fc3198d651e960342004c011001200340e28480802300340e2800903e2000409581ff036e18e40f78a17002200540389147142a089450d4011801200340ff8001038a04ac50b846503de02348a981f1002206dc31c85b31446214c18d831d142a284c14f821f067628847e9801f1d060f9450d818b006d007e006800903fe18e40e281ef002216cc51181b7000204ac50b846503e2454c18d8a15053e0cec510846d083e0c74509821f0b1610ec13886f7052a474a004c1390c72005c18d800d0c72005c0388015002210ec2f881c50002076c54a85b31596341c004898d0e3622644be85890ed607b474f40098c72003400081c503b6005c0388015159200240cd4011801a00440ff81c50c7228a40f89153088611b400f88490ef6428c1868311005a456c094401f83fe285c04681c522a607c423684430c72212425290a3091a286c09b80f307ee284c0c58340802318e400b831b0c72005c038801501f60452006c011003e00340148315141e0004026808d0c7204ac01681f1037e11b420f885306360c745188a2f043e0e3401f8015228e18bc7ba8a37056228fa01fca2f07a228c410f85b5074228fc1228a368053003400f9152801b003418a8044801b007c0088045001a00a406a84a880530004006804d088207e404685ef0c72293c5308a4d086a00a400a8d07131a25f453787f7007e1dac7bd808a805307e40008a61219a097a006c00d00a6051406a8015142e1cac20d831d14360474509400d828a00a4046800d0002056459641458052032c0ba8a171422051414f86390735051600091b4805300a40358015144216cc51191f9063602dc1988a1480a7023450c4045803e096402285b90411011600f8a1c806b000431c8af115360294570401f8c72005c18d801e806311dc0f381eb01c2038c2ea85cb00a5007e51c8639002e01c41318014802306540088a45032a004431c801f23d201341198a0e803f065451c80118022007c18a803501aa005431c8aa108ca) (ReplayFast.packedGroup 6 0x21c46838a9f00660574560404180022ac456083c1008100ce00083eb0626051c0198a74809b001c00a8611041a084c0008007002a0dac7f9805115b500d60928ccd0ab607548568f97009a10240628035034a44d41b187c300de16b2029c72306bd00260038015228600248a04051908a029c01e404da26606ac73a80c502ad01060008ab1159e2be45768c79026100fe0008ab115f22bb40ce8ac0806b182c092855b215a010423c834b035a058410a400d86360032016c00115622b3c56083c1005900361878007002a14240038015001a1ed43d68113089607540008ab1153e2b3c57c8afb15822bb44168f06801b001c00a807501d60032016c00115622b3c57c8afb15822bb4416819c801b001c00a82550476055c163844b09323b6c006811100ea022a00ec0011562007457c400d8242045c05a4007801a048c00383f5006a3c748488f050b9600a423b853f1dc500a601a800d07ea001c13581230b1600fa006c00d10a206ec30280ce801b007c00383150002005c016800d105a20a4014800715822bec187888305de0c4c26f8a8b14ba175453a87930292242c47088d7012a1dac3b8903315d900360008029002e00b421a800715820c8c1e0803515160134572809714ba05248b68afb1076137c3c9800c809b11541854029802e00b40038029105a00048098afa80530004003804d0626040400b901316fe00b421a8a5d15f629d430f83cd0262121457688ff131200a47cf404d802e00b400080072026040421a87e115ca297457d85f90372187c0268a8b0dfa41ec16a897b1306228c4c488f91f3e13c444985010aaa166c57681e10c16049429b83a90b01013600080070202297430f81b90bf21f842788f4b11222bb2022c3fb046100de77e8552805b000457c8017005a001c01b80350146000452e8ac102921e6489c890b0ed6238429088d703b900de4229139224e00f43c187050dae092201ac30f000d00b60008af90002001c11e8afa801b13440ae4007800e00b472a8a91005a162c00681cb08821f2c6f3912b1ff20fe408b846920560c6c18e854f01810036016860506da00d430e800d005a39540038aa7149e20b406e8299092a2a9453e83eb005a3954003806310020954061801901222aa201ac02d041e001c72a8ab4801b00b41078e55000e2acc55a906d04b6211c78f87e3155a293c845828d0c8602dc2ab86f7001a2aaa016c001153e001c01680f1003d00b6016803707ea424478e80c7016e340c01a804380022b3c57d8ae5151620b428240378002001c558402d8002001c016801f006a0fd4091858b158200dc01fc2c5035900de0008a5d0292187c22380cb15ca07545768557040900d67298022805b106c003801f088e048c4a18223030e1dac011802d00022b3c57d8aed085e20b42fa80510fed00b6223812307d60c9c82381bd1c0e3c748488072803f00045584009880e318a003c00704fe000454f8001003e115c0048435000e00b457d861d105a00d40548ac0806b0004416914501b2341c24a898d151625f47a5801c805b000419987e9016632b4840863108f620ec5728ac1027e32d442e8323078242b43c9808315da0e5454587710942238200fc001000e091c567401d94de2bb2004c001000e0024550825b153d0026003827f0002001c57c8531159e000489c9127108a00f4113876b0f061c14545802d003d001e003800920562952004c00114ba001e01a803700022a7c01a801d000e002401bc8512056026c32185d50a9e05da004c001024a10d401b8afb105a3d2c8568a8b016e02a42828ac115ca0fac00440378002116410b8ac11e962a2c14f80dd007d00d61a28001006a00740038aed153e2bec41681e4806b000400e8459000e083c5768a9f006a20a407580dd006e2b940658a8b053e00fc0c18ac0807f06e421a87e1064610141f840378002037441485570c3e06e42788205042205244938ac109060fac3d788671c9e1c8c2ce8544806b00042fa8557041e116430f81b9086a1f84537897b130e228c4498871036229d41fd80dd0a4a13c41f8813f15ca2b0406584750f5e063c54540298f2600a200ec0070fde0ccc2c5801d006a11041d2837710ae0ae47fc83f90ea602fa01ac01d20562b1a014d0ad03aa0494034821502be06ac0368268803b000400384350fde0ccc00b8441074a0c6c429828507f2388c18e845322f6092c00e8b6f16f62dac5b98b630a4e1dc41e18d1d047d0076199844122f606e40008a9f15da1dc400e400980d2127c0d64007800200a4003847f06662a7c0048aa0805300d4014902b15b900d6014800708fe0ccc004c20f10963c7c290908b059e0022014c00115f200040038a5d037200a457d87e32272449c422803d044e1e0c3828a8b005a2b040a48799078214ca016c47f03b20c7a014c00104c220d454582910ed6066400fc1f3158100362a385f304b9001e006801f1542001c006801f0882008c42b82b900522dd4395811d063a2d92014c44110ae0ae414c8ac28047000457c401f88823c7c290884d063a3b4405b810321160ae437b801f097a00045c48bb721be2f1200fc5210882213415c829106b61f9c0de8f1f21160b3c2128453063a47a47688fe304a612f400085210882213415c8f1f1da2422c37b8103016e0c7400f8b6b16e6437c5b1401f909a)) (q (ReplayFast.packedGroup 6 0x20ec31887b90f26018c43f87231106017c028801f01fa019c0388450804b0144022804700221f8c310804d08ee0c5400b806507d60c4c0209141002a046c77b914500aa172c2eb80e301c217dc041801f079a087c085804900e6016405b83871cb60bec0d7804f0049020e0ad83eb023101960268315002e018c04183c700c9020e0088045009a0c5400b8013008e018c0288437105a021c29d404d808e014421b8045036e017c0268059010611b429883f910a612340118191063a102400f80410946018c0c58239078608ac75140838022017c2328051053e18843f180170106018c009882d1a0e26344ca886910e212141be837b00e9020e0088465053e1f8c0418321081221a4408898d0686008a041c3eb02b611cc14f80110c4217941db82370f2601d6395806d88ca14a440b404d8022017c2328051053e1f8c022804709f617ec05e80d3009a01d41fc806c80eb004402f84650fc6014421b81b7002e010c745910b002623048a283eb08e6056c06d404d802218843f180510dee1bf40118013108a17848f28347003e01540248014808b011c029864d008a01642fd804d00221f8c2338d6507f20c6c02880d3017a0c54044829f00da1bf401184a5002501b6429831d00a210dc0db897501060c84081806d055e10f401183710ed63cca036c04100a2007c03a821f066a38aa032c3130081016e18c8040809b014c0268463008e011402c85fb0c9a06dc6b280210286007c2138443087e008c02887e1017a1bf414f8083067e3cca022c045009b017c18a8d64808b013400f82e1008a019401187e11076014c6b2831b063a02c4028804104860554031404d808a00846b240459aca01141708088808b011c029864d1aca47a401180110636017c1fc862508ce0144429831d0082011400f84e72246018c209809106560a243ed84d70f2602ec3d8802721261c8c6c080e8808b017c0288853063a010414f843b07f21f8c055806308d20ae420480dd0a5e0de44688793114e0882017c1f700c600bc018c419002100be00b8455006a0f24217882d0a3a121400a88ff120218bc4c4897d1a0e017c483802f00b241ec1878050805f059432440138046002e036800b063600d4057805123d2110c4268063003e003406980a3063a01048ad83c3043e0fe4715400b80da00d4031884500160efc0178787017d002e00b8845009a011c6b280c1003e0c8c0058207061e082c13e82db0b9a017c3b5801100aa042c17e88d511be0c640208ec70f261e6481a80148017005c422804d0182007c1918047085a06dc22a80510016015400987851ada47ac0c280150dee028c022801100821f8c88580ed00be230401888df0125002e0288017009a030400f8323008e10b40db84550216030c3b587830efa0bf403f88d511ba004446f886f0fc6250447980a3056e0a7414f82b50e2e017c043805b002a0c4c3858799213a08bc013800b0b2e1b0474440c3808e030400f8051108a071c02c81f5008a0102060c8450f0e0fd405fcefd006501b60be806d004619240be81a880db214c0368022816b0a7c044406da3d20c5418d82af00c6017c028800d003e028c0238323078a041418e806d008102ce4be88c308721fec68582be804b03dc1d98024815b0c4c7b183af043502a609181630341029e73f8e8280e710c403981cc814b001c24380148147016405e8046812f025c074409f95522b5c5378adc812f202c1cb407980f20ef40b98e10812b03948774093827e4272048c2990029023e42a80f4811b05b44b080cc81130c5402f4083886e2324161407586fe436c40c896104c901ce44e889b118e23640d1406f803e0f44020400d801a008c00f806300de017c78f80b70a42040c30891c506221bdc186804121be0142037c06f00e30c74020406f801a008c78f80b70a42040c3088063003e0c8c1e1806d032e0142036c431053e087c46282bc801b01ac029806308be06e400f84410fc210d40368035001a001c0ea8051002a01543b8806f1416016418a860f063a017c04980411aa608fa037c32312f6260447988d9053e025402f8311008101b6035805300c6007c0a0831500be0c74020832911ce229c292406b839611b403589ed228e18bc07f849103d6000409f831b00c6016401180510dfa0c7418a81910082017c262801e80d7072c00a8007006a0c5420d8015039601ac031805f0f321cac8b185b5131e01544718993021e007a035c015000e106c0358c4f062a11b40e58c530c620042035ce8f01b2420418d8315083600540e5806300a2017c008829f0f320de2034c323020a4312000c0010a0d018e0008ac080bf000454f405980022b9202ac00115d9014e0008a5c80a3000454540478002290a020c00114e900d60008a268067000456d402f80022b3c56083c11561007602b810c800b00040268af90fc200345458ab1092e001c00a805115ca183c8998035000a2bec4168621003a25ec4c08983131223644638d071f3e2a7c3c9808700820fac28a804704de00cc0b7802f0696136437b82151c1100160008a8b000e001400a40518002013457c87e1001a2a2c5588497000e00540288afb000b06341d8883b00aa297426a8a9f000a2b040dc829f01ba014a028c001000e00540068a8b009a2be437e8ab1105a41ec4bd89811306261c4c488d9118e) (q (ReplayFast.packedGroup 6 0x34dc4bd89891a0e017c238809c8007004400680170012008c416800f00a2001c002800b07be0c9c01284471e760dbc10e800300be0a7c009805d016e145c02c4013801a001c0058005004a010c0fb809908e60a1a001c00500160f7c0128447064e0dbc001800d03860544114816903ed003e002800b07be0c9c0128447001e008c3088f1f0f0e0b742c7400f8016001c0068017105a003c23981f6800f002c00280250152001a007c00500160c9c1ef8ceb004a06f403d84470552015c7c4908f00ee00140128dc900160c9c22381bd02e20c6400d8f8f1a9601040a7802b05a21e6c06f400d800a002c012844708d20f62005c00b000a003c00680b9000d003e00580210009002e012800b00460044007882d002e01ac0298063000a03c401a814100fa017c18e80410636014400988cd11c2025a009c0630022003c002800b004620b400b807d00be0094078803500d6014c0a08829063a01041f7831b00a2004c4c980550b6a0054195829f0bea111c24684130822188423080b30dfa016414490ab10521e4c3ed4013931e264447188cf012d003e031800f000a0fbc04482e1004a01ac0298447037a214c078831d091a00d40208413082e05041e582391cde0254751400f80260144008800b0046005c2178025000a111c4c980550bea00340038123001e0fd48488f1d1e0a068402981b300b202dc2e685cb20921bf402182d500be1c8c0564013800a009400682f9000d003e01280a5000900360058023005e0012005c7ef001500160068017004a00140fb800f001a005c01280050012008c4168030801f007400f800d004a005c00280350026015408483cf001e00fc2da813a801f0074009800f001a009400b80050fde0b4c1f08f1f00160c3c00c84731b71004e0068017004a00140fb800f0026003400b80110076007a009c0250982003e012800f00aa01440068017004e004422d801f000a00d41e784290012008c242890112fa41ec02c81590001003e0068017004a001401a800f0b6a0052007c009004e00340128017000a00d400f800f00aa04240fb91470059003e00980290ab60094305800d002e00140fb816702d6003c097841500961602014c013001a009400b8005071607da013c00d002e009400281f71106004e028805f003a003400b801f004a001401a83cf025a23fc4c48d070026004200ec00d002e009400281f6802700940068017000a1062006c02508360032003c025000e0052000c00100262b1a000c033004e000404584f7003a00542da8ad6803b022c00e8a3b00660d9442a808f09ee256c3008ad515ae2b74554911306362a0a013c01d10a600cc1fc808b08da129c504905902a60c7418a8f71026a335200ec013011601ac56340138066022c315800910a20a8c49d80130002391c1b6809b157217342f48a3b036e2b7456b8ad50fc213c429180150c36155c280821112f6263400e809f12420fd456f84d700fd00760198851011618ac15180130002026c51d8ad506da173429180150c36002456e87e112762b5c0db855710b223a44698e47157220b42418adf05de062454b40138066022c42881fd014228ea004c01d0fde0024009825b011500763f78009059a004a004c009004e21141414009894a211400e803d0dae00240d4802906e60052004c01d004e184438c8717001206a200ecd65004e1c6432483eb0e0a1c44239815b003a0f7401c824d04a20c7a013d127004e2d240124027908a013c8938047006e47a438e90af009a1024203840b0eae424c2a7802700ce192201bc4a5224e21140228f390c06012401b878300b6092432440458092211402780370f06009c023805b0eae449c204840708861ff4033864900c20fa418f804504a2154403c83ab1ead0186013805700c20192033c05707d60744032c3b5049a0c7a01bc047108a016c3ab912703c647c432483eb006d012602491270c060092024d127004a011c4228f390816012202dc845009e449c02386df0ea61b5c3728027094a0c7c01280850c063a4c37a404f8efa06d42e68592809b1b5c36f8047108a071c857877d081609e2024c6f50bae18fa023c73d008e449c01240478e8e3892022c6d70f661cd412886c6801b0034012c02506360094024801700c601141e3805a808b011c022802500920134008801300c60c3c00b882d08aa10b4697805e809b0134187805e809b3cd406c9081027e005c031887f10761c8c18c885d00821e4c286404980921924022804d004a113438c8845020e3ce2026c049002e00940228023009a07a400f804f002220b401dc30f0632017c01d8040809f01346568044809b1924024c31b004b009432480250092004401a804508da01343c9804f039e0c7400f8051008201bc10f83e510a6388c2048315076a0edc1bf807712e6029a027c0450322014401280490022018c2308047006a1f8c21b81b7003e0c8c18e8041043e01a446a80b511e50136044831d00a20094024801108ca0a7c429804508da18843f18035008e10dc0db8041009a018c1f2804f102e01b44c68991046e235c43488cf06420e0c6af80150b6a015485180230bfa139c00f806f020a069c12087f101020232027c02500921cac008404d853e188411c8074809310640224025808a009441d807f00920fd426b4049808a1bb400987ef08f6) (ReplayFast.packedGroup 1 0x120560014005844900220014012800b128601540068017064e111c0de8009004617d441680030ed6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35238 : (runProg 6 (evenMask 217) (s35238,get4 s35238 0) p35238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h36 h39 h44 h72 h80 h88 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3206,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z793 16),(R Z4583 u36 36),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1474 29),(R Z5772 u36 36),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z6766,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3375,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1023,(R (R Z4802 u8 8) u72 72),Z1023,Z1023⟩,⟨(R u16 Z1618 16),Z6086,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2529 49),Z7520,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z455,Z3615,Z455,Z455⟩,⟨(R u88 Z1184 88),Z4908,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1936,Z6272,Z1936,Z1936⟩,(R Z2756 u56 56)⟩,⟨⟨Z568,Z3876,Z568,Z568⟩,⟨Z1368,Z5312,Z1368,Z1368⟩,⟨(R Z2184 u108 108),Z6518,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z2976 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3259,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R (R Z4742 u8 8) u72 72),Z906,Z906⟩,⟨(R u93 Z1497 93),Z5946,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6873,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3458,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u29 Z1051 29),(R (R Z4824 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1733 u36 36),Z6130,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2577 49),Z7583,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z496,Z3675,Z496,Z496⟩,⟨Z1254,Z5005,Z1254,Z1254⟩,⟨Z1966,Z6360,Z1966,Z1966⟩,Z2785⟩,⟨⟨Z593,(R (R Z3984 u8 8) u72 72),Z593,Z593⟩,⟨Z1391,(R Z5376 u36 36),Z1391,Z1391⟩,⟨Z2232,Z6562,Z2232,Z2232⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z3299 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R (R Z4762 u8 8) u72 72),Z958,Z958⟩,⟨(R u93 Z1529 93),Z5992,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2485 u80 80),Z7087,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z273 u8 8),Z3527,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1118 u24 24),(R (R Z4844 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1789 u36 36),Z6178,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2615 113),Z7726,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z518,Z3756,Z518,Z518⟩,⟨Z1321,Z5103,Z1321,Z1321⟩,⟨(R u39 Z2001 39),Z6392,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4024 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,Z5492,Z1414,Z1414⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),Z6616,(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3323,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R (R Z4783 u8 8) u72 72),Z992,Z992⟩,⟨(R u29 Z1566 29),Z6032,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z7226,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z340,Z3574,Z340,Z340⟩,⟨Z1148,(R (R Z4869 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1860,Z6222,Z1860,Z1860⟩,(R u124 Z2669 124)⟩,⟨⟨Z547,Z3837,Z547,Z547⟩,⟨Z1347,Z5199,Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z750,Z4285,Z750,Z750⟩,⟨Z1444,Z5691,Z1444,Z1444⟩,⟨(R u109 Z2324 109),Z6680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3211,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4649,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1485 93),(R Z5788 u36 36),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6798,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3412,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u88 Z1027 88),(R (R Z4807 u8 8) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u88 Z1643 88),Z6094,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2549 113),Z7534,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3632,Z475,Z475⟩,⟨Z1200,Z4924,Z1200,Z1200⟩,⟨Z1943,Z6280,Z1943,Z1943⟩,(R u120 Z2764 120)⟩,⟨⟨Z573,Z3880,Z573,Z573⟩,⟨Z1375,Z5335,Z1375,Z1375⟩,⟨(R Z2188 u108 108),Z6529,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨Z35,Z3264,Z35,Z35⟩,⟨Z925,(R (R Z4749 u8 8) u72 72),Z925,Z925⟩,⟨(R u29 Z1501 29),Z5960,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z6911,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3467,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1737,Z6146,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z7611,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z500,Z3684,Z500,Z500⟩,⟨(R u93 Z1286 93),(R Z5015 u36 36),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z6368,Z1972,Z1972⟩,(R u39 Z2803 39)⟩,⟨⟨(R Z612 u80 80),(R (R Z3992 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1396,Z5383,Z1396,Z1396⟩,⟨(R Z2237 u108 108),Z6578,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3303 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z967,(R (R Z4768 u8 8) u72 72),Z967,Z967⟩,⟨(R u93 Z1533 93),Z6000,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),Z7103,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z291,Z3533,Z291,Z291⟩,⟨(R u88 Z1122 88),(R (R Z4850 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1813 u103 103),Z6190,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,Z7789,Z2628,Z2628⟩⟩,⟨⟨Z531,Z3793,Z531,Z531⟩,⟨Z1328,(R Z5117 u36 36),Z1328,Z1328⟩,⟨(R u39 Z2032 39),Z6400,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u120 Z2877 120)⟩,⟨⟨(R u16 Z683 16),(R (R Z4032 u8 8) u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1419,(R Z5545 u36 36),Z1419,Z1419⟩,⟨(R u45 Z2312 45),Z6654,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R (R Z4787 u8 8) u72 72),Z999,Z999⟩,⟨(R u93 Z1580 93),Z6048,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z7319,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3579,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1167,(R (R Z4875 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1867,Z6232,Z1867,Z1867⟩,(R u49 Z2682 49)⟩,⟨⟨Z555,Z3850,Z555,Z555⟩,⟨Z1351,Z5211,Z1351,Z1351⟩,⟨(R u44 Z2138 44),Z6444,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z2942⟩,⟨⟨(R Z772 u80 80),Z4294,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 Z1448 124),(R Z5716 u36 36),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2329,Z6684,Z2329,Z2329⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3233,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4734 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1489 93),Z5852,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z6809,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z182,Z3422,Z182,Z182⟩,⟨Z1031,(R (R Z4813 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6106,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z7543,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z482,Z3639,Z482,Z482⟩,⟨(R u88 Z1232 88),Z4941,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1948,Z6288,Z1948,Z1948⟩,(R u120 Z2771 120)⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z3884,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1381,(R Z5353 u36 36),Z1381,Z1381⟩,⟨(R u44 Z2194 44),Z6540,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3280,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R (R Z4753 u8 8) u72 72),Z932,Z932⟩,⟨(R u29 Z1505 29),Z5968,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z6970,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3493,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R (R Z4833 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1753,Z6154,Z1753,Z1753⟩,⟨(R u49 Z2591 49),Z7626,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z504,Z3729,Z504,Z504⟩,⟨Z1304,Z5037,Z1304,Z1304⟩,⟨Z1976,Z6372,Z1976,Z1976⟩,(R u120 Z2817 120)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4002 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1406,Z5407,Z1406,Z1406⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 (R u120 Z3307 120) 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R (R Z4772 u8 8) u72 72),Z980,Z980⟩,⟨Z1552,Z6012,Z1552,Z1552⟩,⟨(R u49 Z2497 49),Z7127,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3542,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u88 Z1132 88),(R (R Z4857 u8 8) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1845,Z6200,Z1845,Z1845⟩,⟨(R (R Z2652 u36 36) u60 60),Z7844,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z537,Z3799,Z537,Z537⟩,⟨Z1333,(R Z5128 u36 36),Z1333,Z1333⟩,⟨(R u120 Z2073 120),Z6412,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨(R Z718 u80 80),(R (R Z4048 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1427,(R Z5611 u36 36),Z1427,Z1427⟩,⟨(R u109 Z2316 109),Z6662,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3339,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R (R Z4792 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u93 Z1590 93),Z6062,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z7390,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z406,Z3586,Z406,Z406⟩,⟨(R Z1172 u24 24),(R (R Z4888 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6244,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z559,Z3856,Z559,Z559⟩,⟨Z1356,Z5251,Z1356,Z1356⟩,⟨(R u44 Z2152 44),Z6498,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2965⟩,⟨⟨(R u16 Z778 16),(R Z4429 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1453,Z5738,Z1453,Z1453⟩,⟨(R u45 Z2333 45),Z6698,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4738 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),Z5922,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6833,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3452,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1035,(R (R Z4817 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z7559,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z488,Z3647,Z488,Z488⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4947,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1957,Z6351,Z1957,Z1957⟩,(R u120 Z2775 120)⟩,⟨⟨(R u16 Z582 16),(R (R Z3976 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1385,(R Z5363 u36 36),Z1385,Z1385⟩,⟨(R u44 Z2199 44),Z6552,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3294,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R (R Z4757 u8 8) u72 72),Z941,Z941⟩,⟨(R u29 Z1509 29),Z5980,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7029,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z256,Z3500,Z256,Z256⟩,⟨Z1112,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1112,Z1112⟩,⟨Z1761,Z6167,Z1761,Z1761⟩,⟨(R u113 Z2605 113),Z7711,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z509,Z3737,Z509,Z509⟩,⟨Z1311,(R Z5078 u36 36),Z1311,Z1311⟩,⟨(R u39 Z1989 39),Z6384,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1410,(R Z5433 u36 36),Z1410,Z1410⟩,⟨(R u44 Z2255 44),Z6606,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3044⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,(R (R Z4777 u8 8) u72 72),Z986,Z986⟩,⟨(R u29 Z1556 29),Z6020,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z7202,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3566,Z300,Z300⟩,⟨(R u88 Z1137 88),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1851,Z6214,Z1851,Z1851⟩,(R u120 Z2660 120)⟩,⟨⟨Z543,Z3818,Z543,Z543⟩,⟨Z1342,(R Z5151 u36 36),Z1342,Z1342⟩,⟨(R u45 Z2095 45),Z6420,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u49 Z2895 49)⟩,⟨⟨Z722,Z4266,Z722,Z722⟩,⟨Z1440,(R Z5653 u36 36),Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6672,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3355,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1019,(R (R Z4798 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u93 Z1594 93),Z6078,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z7500,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3594,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1179 88),(R (R Z4896 u8 8) u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1920 u103 103),Z6258,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2742⟩,⟨⟨Z563,Z3868,Z563,Z563⟩,⟨Z1360,Z5292,Z1360,Z1360⟩,⟨Z2179,Z6510,Z2179,Z2179⟩,(R Z2970 u60 60)⟩,⟨⟨(R u16 Z784 16),(R Z4515 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u124 Z1458 124),(R Z5754 u36 36),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2337 45),Z6712,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3207,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z796 16),(R Z4584 u36 36),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1477 29),(R Z5777 u36 36),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z6770,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3382,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1024,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1024,Z1024⟩,⟨(R u16 Z1625 16),Z6088,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2530 49),Z7521,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z459,Z3616,Z459,Z459⟩,⟨Z1190,Z4910,Z1190,Z1190⟩,⟨Z1937,Z6274,Z1937,Z1937⟩,(R Z2757 u56 56)⟩,⟨⟨(R u44 Z569 44),Z3877,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1369,(R Z5317 u36 36),Z1369,Z1369⟩,⟨(R Z2185 u108 108),Z6520,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z2983 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3260,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R (R Z4744 u8 8) u72 72),Z907,Z907⟩,⟨(R u93 Z1498 93),Z5954,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6876,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z194,Z3460,Z194,Z194⟩,⟨(R u29 Z1057 29),(R (R Z4825 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1734 u36 36),Z6132,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2578 49),Z7587,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z497,Z3677,Z497,Z497⟩,⟨(R u29 Z1255 29),Z5006,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,Z6362,Z1967,Z1967⟩,Z2787⟩,⟨⟨Z594,(R (R Z3986 u8 8) u72 72),Z594,Z594⟩,⟨Z1392,(R Z5377 u36 36),Z1392,Z1392⟩,⟨Z2233,Z6564,Z2233,Z2233⟩,(R Z3024 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3300,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z959,(R (R Z4763 u8 8) u72 72),Z959,Z959⟩,⟨(R u93 Z1530 93),Z5994,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7091,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z281,Z3528,Z281,Z281⟩,⟨(R Z1119 u24 24),(R (R Z4847 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1799,Z6180,Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z7729,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z522,Z3763,Z522,Z522⟩,⟨Z1322,(R Z5105 u36 36),Z1322,Z1322⟩,⟨(R u39 Z2002 39),Z6396,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u120 Z2874 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4026 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1415,Z5521,Z1415,Z1415⟩,⟨(R u45 Z2299 45),Z6620,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3324,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,(R (R Z4784 u8 8) u72 72),Z993,Z993⟩,⟨(R u29 Z1567 29),Z6034,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z7247,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z343,Z3575,Z343,Z343⟩,⟨Z1160,(R (R Z4870 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1863,Z6224,Z1863,Z1863⟩,(R u124 (R u120 Z2671 120) 124)⟩,⟨⟨Z548,Z3843,Z548,Z548⟩,⟨Z1348,Z5203,Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6436,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z767,Z4288,Z767,Z767⟩,⟨Z1445,Z5707,Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z6681,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4652,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1486 93),Z5797,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z6800,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z175,Z3413,Z175,Z175⟩,⟨(R u88 Z1028 88),(R (R Z4808 u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u88 Z1650 88),Z6100,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2550 113),Z7540,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z478,Z3633,Z478,Z478⟩,⟨(R u88 Z1228 88),Z4925,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1945,Z6282,Z1945,Z1945⟩,Z2768⟩,⟨⟨(R u44 Z574 44),Z3881,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1377,(R Z5342 u36 36),Z1377,Z1377⟩,⟨Z2189,Z6530,Z2189,Z2189⟩,(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3267,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R Z4750 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1502 29),Z5962,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),Z6948,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3471,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1749,Z6148,Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z7618,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z501,Z3691,Z501,Z501⟩,⟨(R u93 Z1287 93),(R Z5016 u36 36),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z6369,Z1973,Z1973⟩,(R u39 Z2807 39)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z3994 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1400,Z5397,Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z6580,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3030 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z3304 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R Z4769 u8 8) u72 72),Z969,Z969⟩,⟨(R u93 Z1534 93),Z6006,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),Z7106,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z293,Z3536,Z293,Z293⟩,⟨(R u88 Z1124 88),(R (R Z4852 u8 8) u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1814 u103 103),Z6192,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z7810,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z533,Z3794,Z533,Z533⟩,⟨Z1329,Z5118,Z1329,Z1329⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z6406,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨(R u16 Z684 16),(R (R Z4042 u8 8) u72 72),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1421,(R Z5546 u36 36),Z1421,Z1421⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R (R Z4788 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u93 Z1581 93),Z6050,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z7323,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3581,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1169 u24 24),(R (R Z4883 u8 8) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1868 u108 108),Z6238,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u49 Z2694 49)⟩,⟨⟨Z556,Z3852,Z556,Z556⟩,⟨Z1353,Z5217,Z1353,Z1353⟩,⟨(R u44 Z2147 44),Z6448,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z2946⟩,⟨⟨(R Z773 u80 80),(R Z4332 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1449 124),Z5732,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2330 45),Z6688,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3234,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4735 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1490 93),Z5868,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z6812,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z183,Z3427,Z183,Z183⟩,⟨(R u88 Z1032 88),(R (R Z4814 u8 8) u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6108,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z7544,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z483,Z3641,Z483,Z483⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4942 u36 36),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1950,Z6289,Z1950,Z1950⟩,(R u120 Z2772 120)⟩,⟨⟨Z579,Z3885,Z579,Z579⟩,⟨Z1382,Z5354,Z1382,Z1382⟩,⟨(R u44 Z2196 44),Z6546,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3291 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,(R (R Z4754 u8 8) u72 72),Z933,Z933⟩,⟨(R u29 Z1506 29),Z5974,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6991,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3495,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R (R Z4836 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1755,Z6156,Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z7696,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z506,Z3732,Z506,Z506⟩,⟨Z1307,Z5056,Z1307,Z1307⟩,⟨(R u39 Z1983 39),Z6378,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u120 Z2818 120)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4006 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1407,Z5411,Z1407,Z1407⟩,⟨(R u44 Z2243 44),Z6592,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨Z88,(R u124 (R u120 Z3308 120) 124),Z88,Z88⟩,⟨Z983,(R (R Z4773 u8 8) u72 72),Z983,Z983⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z7159,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3543,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u88 Z1133 88),(R (R Z4858 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1847,Z6204,Z1847,Z1847⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),Z7846,(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z539,Z3800,Z539,Z539⟩,⟨Z1335,Z5136,Z1335,Z1335⟩,⟨(R (R Z2078 u72 72) u103 103),Z6414,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨(R Z719 u80 80),Z4165,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1437 u60 60),(R Z5612 u36 36),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2317 109),Z6664,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1016 88),(R (R Z4793 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u93 Z1591 93),Z6064,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z7490,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z408 1),Z3589,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1173 u24 24),(R (R Z4889 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1905 109),Z6252,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z560,Z3857,Z560,Z560⟩,⟨Z1357,Z5253,Z1357,Z1357⟩,⟨Z2156,Z6500,Z2156,Z2156⟩,(R Z2967 u60 60)⟩,⟨⟨(R u16 Z780 16),(R Z4430 u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u124 Z1454 124),Z5745,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2334 45),Z6700,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3254,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4739 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),Z5935,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6834,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3454,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1039,(R (R Z4819 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1712,Z6120,Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z7565,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z489,Z3649,Z489,Z489⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z4981 u36 36),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1962,Z6352,Z1962,Z1962⟩,(R u120 Z2776 120)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z3978 u8 8) u72 72),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1386,Z5366,Z1386,Z1386⟩,⟨Z2205,Z6556,Z2205,Z2205⟩,(R Z3020 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 (R u120 Z3295 120) 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z953,(R (R (R Z4758 u8 8) u36 36) u72 72),Z953,Z953⟩,⟨(R u29 Z1510 29),Z5986,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2455 16),Z7030,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z257,Z3503,Z257,Z257⟩,⟨Z1114,(R (R Z4840 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1762,Z6168,Z1762,Z1762⟩,⟨(R u113 Z2612 113),Z7718,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z510,Z3738,Z510,Z510⟩,⟨Z1315,Z5079,Z1315,Z1315⟩,⟨(R u39 Z1996 39),Z6386,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4014 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1411,Z5453,Z1411,Z1411⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6608,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3318,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z988,(R (R Z4778 u8 8) u72 72),Z988,Z988⟩,⟨(R u29 Z1557 29),Z6022,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z7204,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z314,Z3568,Z314,Z314⟩,⟨Z1138,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1138,Z1138⟩,⟨Z1854,Z6216,Z1854,Z1854⟩,(R u124 Z2662 124)⟩,⟨⟨Z544,Z3823,Z544,Z544⟩,⟨Z1343,(R Z5152 u36 36),Z1343,Z1343⟩,⟨(R u109 Z2110 109),Z6426,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u49 Z2908 49)⟩,⟨⟨Z724,(R Z4274 u36 36),Z724,Z724⟩,⟨Z1441,(R Z5666 u36 36),Z1441,Z1441⟩,⟨(R u109 Z2321 109),Z6674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1020 88),(R (R Z4799 u8 8) u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u93 Z1595 93),Z6080,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),Z7514,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3595,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1180 88),(R (R Z4897 u8 8) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1924,Z6260,Z1924,Z1924⟩,Z2743⟩,⟨⟨Z564,Z3873,Z564,Z564⟩,⟨Z1362,Z5293,Z1362,Z1362⟩,⟨Z2180,Z6512,Z2180,Z2180⟩,(R Z2972 u60 60)⟩,⟨⟨(R u16 Z787 16),(R Z4556 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u124 Z1459 124),(R Z5760 u36 36),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2338 45),Z6734,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3208,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z4587 u36 36),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1483 29),(R Z5778 u36 36),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6793,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z165 u36 36),Z3405,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1025,(R (R Z4804 u8 8) u72 72),Z1025,Z1025⟩,⟨(R Z1628 u24 24),Z6090,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2531 49),Z7523,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z471,Z3619,Z471,Z471⟩,⟨Z1193,(R Z4911 u36 36),Z1193,Z1193⟩,⟨Z1940,Z6276,Z1940,Z1940⟩,(R u120 Z2762 120)⟩,⟨⟨(R u16 Z570 16),Z3878,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1370,Z5320,Z1370,Z1370⟩,⟨(R Z2186 u108 108),Z6524,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z2984 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3261,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,(R (R Z4745 u8 8) u72 72),Z923,Z923⟩,⟨(R u93 Z1499 93),Z5956,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z6897,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1735 u36 36),Z6136,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),Z7596,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z498,Z3680,Z498,Z498⟩,⟨(R u29 Z1267 29),Z5007,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1969,Z6364,Z1969,Z1969⟩,(R u39 Z2801 39)⟩,⟨⟨Z599,(R (R Z3988 u8 8) u72 72),Z599,Z599⟩,⟨Z1394,(R Z5380 u36 36),Z1394,Z1394⟩,⟨Z2235,Z6568,Z2235,Z2235⟩,(R u124 Z3026 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R u120 Z3301 120) 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,(R (R Z4766 u8 8) u72 72),Z960,Z960⟩,⟨(R u93 Z1531 93),Z5996,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7094,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z282,Z3530,Z282,Z282⟩,⟨Z1120,(R (R Z4848 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1800,Z6182,Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z7731,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z524,Z3765,Z524,Z524⟩,⟨Z1323,Z5113,Z1323,Z1323⟩,⟨(R u39 Z2003 39),Z6397,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨Z671,(R (R Z4028 u8 8) u72 72),Z671,Z671⟩,⟨Z1416,Z5527,Z1416,Z1416⟩,⟨(R u45 Z2301 45),Z6624,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3325,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z997,(R (R Z4785 u8 8) u72 72),Z997,Z997⟩,⟨(R u29 Z1568 29),Z6036,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z7285,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3577,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1161,(R (R Z4871 u8 8) u72 72),Z1161,Z1161⟩,⟨(R Z1865 u108 108),Z6226,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 (R u120 Z2672 120) 124)⟩,⟨⟨Z550,Z3847,Z550,Z550⟩,⟨Z1349,Z5206,Z1349,Z1349⟩,⟨Z2133,Z6438,Z2133,Z2133⟩,(R u113 Z2933 113)⟩,⟨⟨Z768,Z4289,Z768,Z768⟩,⟨(R u124 Z1446 124),(R Z5710 u36 36),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2326 109),Z6682,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3228,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4689,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1487 93),Z5800,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),Z6805,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z176,Z3417,Z176,Z176⟩,⟨Z1029,(R (R Z4811 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1655 u80 80),Z6102,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),Z7541,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z480,Z3635,Z480,Z480⟩,⟨(R u88 Z1229 88),Z4931,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1946,Z6284,Z1946,Z1946⟩,Z2769⟩,⟨⟨(R u44 Z575 44),Z3882,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1378,Z5343,Z1378,Z1378⟩,⟨(R u44 Z2191 44),Z6532,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3268,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,(R (R Z4751 u8 8) u72 72),Z930,Z930⟩,⟨(R u29 Z1503 29),Z5964,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),Z6951,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3488,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,Z6150,Z1750,Z1750⟩,⟨(R u49 Z2589 49),Z7622,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z502,Z3725,Z502,Z502⟩,⟨(R u93 Z1292 93),(R Z5020 u36 36),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,(R Z2809 u56 56)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z3998 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1402,Z5401,Z1402,Z1402⟩,⟨(R Z2239 u108 108),Z6582,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z3305 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R (R Z4770 u8 8) u72 72),Z971,Z971⟩,⟨(R u93 Z1535 93),Z6008,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2494 49),Z7124,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3538,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1127,(R (R Z4853 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1815,Z6194,Z1815,Z1815⟩,⟨(R (R Z2650 u56 56) u60 60),Z7816,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z534,Z3795,Z534,Z534⟩,⟨Z1330,Z5120,Z1330,Z1330⟩,⟨(R u120 Z2068 120),Z6408,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨Z696,(R (R Z4044 u8 8) u72 72),Z696,Z696⟩,⟨Z1424,Z5570,Z1424,Z1424⟩,⟨(R u109 Z2314 109),Z6658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3091 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3335,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1004,Z1004⟩,⟨(R u93 Z1582 93),Z6052,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z7331,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3582,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1170 u24 24),(R (R Z4884 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1869 u108 108),Z6240,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2708 113)⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,⟨Z1354,Z5221,Z1354,Z1354⟩,⟨(R u44 Z2150 44),Z6494,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2952⟩,⟨⟨(R Z774 u80 80),Z4345,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1451,Z5733,Z1451,Z1451⟩,⟨(R u45 Z2331 45),Z6692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3235,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4736 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),Z5874,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6813,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z187,Z3430,Z187,Z187⟩,⟨(R u88 Z1033 88),(R (R Z4815 u8 8) u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6114,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z7545,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z485,Z3642,Z485,Z485⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4943,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1951,Z6292,Z1951,Z1951⟩,(R u120 Z2773 120)⟩,⟨⟨(R u44 Z580 44),Z3886,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1383,Z5357,Z1383,Z1383⟩,⟨(R u44 Z2197 44),Z6548,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3012⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u120 Z3292 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R (R Z4755 u8 8) u72 72),Z934,Z934⟩,⟨(R u29 Z1507 29),Z5976,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u44 Z2452 44),Z7015,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z244,Z3496,Z244,Z244⟩,⟨Z1101,(R (R Z4837 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1756,Z6158,Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z7704,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z507,Z3733,Z507,Z507⟩,⟨Z1309,Z5057,Z1309,Z1309⟩,⟨(R u39 Z1984 39),Z6380,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u120 Z2820 120)⟩,⟨⟨Z618,(R (R Z4008 u8 8) u72 72),Z618,Z618⟩,⟨Z1408,Z5417,Z1408,Z1408⟩,⟨(R u44 Z2246 44),Z6596,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3309 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z984,(R (R (R Z4774 u8 8) u36 36) u72 72),Z984,Z984⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z7163,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3563,Z298,Z298⟩,⟨(R u88 Z1134 88),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1848,Z6210,Z1848,Z1848⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),Z7848,(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z541,Z3811,Z541,Z541⟩,⟨Z1336,Z5137,Z1336,Z1336⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨(R Z720 u80 80),Z4229,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1438 u60 60),(R Z5615 u36 36),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2318 109),Z6666,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,(R (R Z4794 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u93 Z1592 93),Z6068,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),Z7493,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z429,Z3591,Z429,Z429⟩,⟨(R u88 Z1175 88),(R (R Z4892 u8 8) u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1906 109),Z6254,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2731⟩,⟨⟨Z561,Z3861,Z561,Z561⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨Z2170,Z6502,Z2170,Z2170⟩,(R Z2968 u60 60)⟩,⟨⟨(R u16 Z781 16),Z4442,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u124 Z1455 124),Z5746,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2335 45),Z6704,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3255,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R (R Z4740 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1495 93),Z5938,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6838,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z191,Z3455,Z191,Z191⟩,⟨Z1042,(R (R Z4820 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1729,Z6126,Z1729,Z1729⟩,⟨Z2575,Z7580,Z2575,Z2575⟩⟩,⟨⟨Z491,Z3651,Z491,Z491⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4984,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1963,Z6357,Z1963,Z1963⟩,Z2777⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z3980 u8 8) u72 72),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1388,(R Z5373 u36 36),Z1388,Z1388⟩,⟨Z2209,Z6558,Z2209,Z2209⟩,(R Z3021 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3296 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,(R (R Z4759 u8 8) u72 72),Z954,Z954⟩,⟨(R u93 Z1527 93),Z5988,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7067,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z267,Z3505,Z267,Z267⟩,⟨(R Z1116 u24 24),(R (R Z4842 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1763,Z6170,Z1763,Z1763⟩,⟨(R u113 Z2613 113),Z7722,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z511,Z3739,Z511,Z511⟩,⟨Z1316,Z5086,Z1316,Z1316⟩,⟨(R u39 Z1998 39),Z6388,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4015 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1412,(R Z5464 u36 36),Z1412,Z1412⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6610,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3319,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,(R (R Z4779 u8 8) u72 72),Z989,Z989⟩,⟨(R u29 Z1564 29),Z6024,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z7207,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3569,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1140,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1140,Z1140⟩,⟨Z1856,Z6218,Z1856,Z1856⟩,(R u124 Z2663 124)⟩,⟨⟨Z545,Z3825,Z545,Z545⟩,⟨Z1344,Z5158,Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z6428,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2916⟩,⟨⟨(R u16 Z729 16),(R Z4276 u36 36),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1442,(R Z5667 u36 36),Z1442,Z1442⟩,⟨(R u109 Z2322 109),Z6676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨Z141,Z3359,Z141,Z141⟩,⟨(R u88 Z1021 88),(R (R Z4800 u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1604,Z6082,Z1604,Z1604⟩,⟨(R u49 Z2527 49),Z7516,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3613,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1181 88),(R (R Z4903 u8 8) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1930,Z6264,Z1930,Z1930⟩,Z2754⟩,⟨⟨Z565,Z3874,Z565,Z565⟩,⟨Z1364,Z5297,Z1364,Z1364⟩,⟨Z2182,Z6514,Z2182,Z2182⟩,(R u124 Z2973 124)⟩,⟨⟨(R u16 Z789 16),(R Z4566 u36 36),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1470 29),(R Z5768 u36 36),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2339 45),Z6735,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3209,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z4588 u36 36),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1484 93),(R Z5781 u36 36),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6795,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3410,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u88 Z1026 88),(R (R Z4806 u8 8) u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u88 Z1637 88),Z6092,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2532 49),Z7531,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z472,Z3620,Z472,Z472⟩,⟨Z1194,Z4912,Z1194,Z1194⟩,⟨Z1941,Z6278,Z1941,Z1941⟩,(R u120 Z2763 120)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3879,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1374,(R Z5330 u36 36),Z1374,Z1374⟩,⟨Z2187,Z6528,Z2187,Z2187⟩,(R u124 Z2985 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3263,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R (R Z4746 u8 8) u72 72),Z924,Z924⟩,⟨Z1500,Z5958,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6907,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3465,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1076 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1736 u36 36),Z6140,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2586 49),Z7606,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z499,Z3682,Z499,Z499⟩,⟨(R u93 Z1281 93),(R Z5014 u36 36),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z6366,Z1971,Z1971⟩,Z2802⟩,⟨⟨Z605,(R (R Z3990 u8 8) u72 72),Z605,Z605⟩,⟨Z1395,(R Z5381 u36 36),Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6572,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3302 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,(R (R Z4767 u8 8) u72 72),Z962,Z962⟩,⟨(R u93 Z1532 93),Z5998,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z7096,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z290,Z3531,Z290,Z290⟩,⟨(R Z1121 u24 24),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1812 u103 103),Z6184,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2626,Z7761,Z2626,Z2626⟩⟩,⟨⟨Z528,Z3767,Z528,Z528⟩,⟨Z1327,Z5114,Z1327,Z1327⟩,⟨Z2030,Z6398,Z2030,Z2030⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨(R u16 Z682 16),(R (R Z4030 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1418,Z5531,Z1418,Z1418⟩,⟨(R u45 Z2305 45),Z6628,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3326,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z998,(R (R Z4786 u8 8) u72 72),Z998,Z998⟩,⟨(R u29 Z1569 29),Z6046,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z7312,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3578,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1165,(R (R Z4874 u8 8) u72 72),Z1165,Z1165⟩,⟨(R Z1866 u108 108),Z6228,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z2674 124)⟩,⟨⟨Z551,Z3848,Z551,Z551⟩,⟨Z1350,Z5207,Z1350,Z1350⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z771 u80 80),Z4292,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1447,(R Z5712 u36 36),Z1447,Z1447⟩,⟨(R u109 Z2328 109),Z6683,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3229,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4733 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1488 93),Z5816,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z6807,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z181,Z3418,Z181,Z181⟩,⟨Z1030,(R (R Z4812 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6104,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z7542,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z481,Z3637,Z481,Z481⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4939,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1947,Z6286,Z1947,Z1947⟩,Z2770⟩,⟨⟨(R u16 Z576 16),Z3883,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1380,Z5345,Z1380,Z1380⟩,⟨(R u44 Z2193 44),Z6536,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z2991⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3274,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,(R (R Z4752 u8 8) u72 72),Z931,Z931⟩,⟨(R u29 Z1504 29),Z5966,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),Z6958,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3489,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1752,Z6152,Z1752,Z1752⟩,⟨(R u49 Z2590 49),Z7625,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z503,Z3726,Z503,Z503⟩,⟨(R u93 Z1293 93),Z5022,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z6371,Z1975,Z1975⟩,(R u120 Z2815 120)⟩,⟨⟨(R Z615 u108 108),(R (R Z4000 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1403,Z5402,Z1403,Z1403⟩,⟨(R Z2240 u108 108),Z6584,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3306,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,(R (R Z4771 u8 8) u72 72),Z979,Z979⟩,⟨(R u93 Z1536 93),Z6010,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2496 49),Z7126,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3540,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1131,(R (R Z4854 u8 8) u72 72),Z1131,Z1131⟩,⟨(R Z1817 u103 103),Z6196,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2651 u36 36) u56 56),Z7835,(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z536,Z3797,Z536,Z536⟩,⟨Z1332,Z5126,Z1332,Z1332⟩,⟨(R u120 Z2070 120),Z6410,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z714,(R (R Z4046 u8 8) u72 72),Z714,Z714⟩,⟨Z1425,(R Z5588 u36 36),Z1425,Z1425⟩,⟨(R u109 Z2315 109),Z6660,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3337,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R (R Z4790 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u93 Z1583 93),Z6060,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z7352,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3585,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1171 u24 24),(R (R Z4887 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1870 u108 108),Z6242,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2714 113)⟩,⟨⟨Z558,Z3855,Z558,Z558⟩,⟨Z1355,Z5230,Z1355,Z1355⟩,⟨(R u44 Z2151 44),Z6496,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2953⟩,⟨⟨Z776,(R Z4384 u36 36),Z776,Z776⟩,⟨(R u124 Z1452 124),Z5736,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2332 45),Z6696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4737 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1492 93),Z5890,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z6817,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3451,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1034 88),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6116,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z7556,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z486,Z3644,Z486,Z486⟩,⟨(R u88 Z1238 88),Z4946,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1956,Z6350,Z1956,Z1956⟩,(R u120 Z2774 120)⟩,⟨⟨(R u44 Z581 44),(R (R Z3974 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1384,Z5362,Z1384,Z1384⟩,⟨(R u44 Z2198 44),Z6550,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3017⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3293,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z4756 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1508 29),Z5978,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7027,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z247,Z3498,Z247,Z247⟩,⟨Z1105,(R (R Z4838 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1760,Z6160,Z1760,Z1760⟩,⟨(R u113 Z2604 113),Z7706,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z508,Z3735,Z508,Z508⟩,⟨Z1310,Z5058,Z1310,Z1310⟩,⟨(R u39 Z1987 39),Z6382,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u120 Z2822 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1409,Z5426,Z1409,Z1409⟩,⟨(R u44 Z2249 44),Z6600,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u120 Z3310 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,(R (R Z4775 u8 8) u72 72),Z985,Z985⟩,⟨(R u29 Z1555 29),Z6018,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z7165,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3564,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u88 Z1135 88),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1850,Z6212,Z1850,Z1850⟩,(R u124 (R u120 Z2659 120) 124)⟩,⟨⟨Z542,Z3813,Z542,Z542⟩,⟨Z1341,Z5146,Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z6418,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u120 Z2887 120)⟩,⟨⟨(R Z721 u80 80),Z4232,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1439 u60 60),(R Z5616 u36 36),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2319 109),Z6668,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,(R (R Z4797 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u93 Z1593 93),Z6072,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z7495,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3593,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1177 88),(R (R Z4893 u8 8) u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1917 109),Z6256,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2734⟩,⟨⟨Z562,Z3866,Z562,Z562⟩,⟨Z1359,(R Z5271 u36 36),Z1359,Z1359⟩,⟨Z2171,Z6504,Z2171,Z2171⟩,(R Z2969 u60 60)⟩,⟨⟨(R u16 Z783 16),(R Z4474 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u124 Z1457 124),Z5752,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2336 45),Z6708,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3181⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R (R (R Z4741 u8 8) u36 36) u72 72),Z894,Z894⟩,⟨(R u93 Z1496 93),Z5942,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6869,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3456,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 Z1044 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1730,Z6128,Z1730,Z1730⟩,⟨(R u49 Z2576 49),Z7582,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z492,Z3672,Z492,Z492⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z5002 u36 36),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1965,Z6358,Z1965,Z1965⟩,Z2778⟩,⟨⟨(R u44 Z585 44),(R (R Z3982 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1389,(R Z5375 u36 36),Z1389,Z1389⟩,⟨Z2230,Z6560,Z2230,Z2230⟩,(R Z3022 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3297 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z957,(R (R Z4761 u8 8) u72 72),Z957,Z957⟩,⟨(R u93 Z1528 93),Z5990,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7084,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z270 u8 8),Z3506,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1117 u24 24),(R (R Z4843 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1765,Z6172,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z7725,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z3741,Z512,Z512⟩,⟨Z1317,Z5087,Z1317,Z1317⟩,⟨(R u39 Z1999 39),Z6390,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u120 Z2872 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4022 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1413,(R Z5472 u36 36),Z1413,Z1413⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),Z6612,(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3320,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,(R (R Z4782 u8 8) u72 72),Z991,Z991⟩,⟨(R u29 Z1565 29),Z6028,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z7214,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3572,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1146,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1146,Z1146⟩,⟨Z1857,Z6220,Z1857,Z1857⟩,(R u124 (R u120 Z2665 120) 124)⟩,⟨⟨Z546,Z3830,Z546,Z546⟩,⟨Z1345,Z5163,Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z6430,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z741,Z4280,Z741,Z741⟩,⟨(R u124 Z1443 124),(R Z5671 u36 36),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2323 109),Z6678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3373,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1022 88),(R (R Z4801 u8 8) u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1606,Z6084,Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z7518,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3614,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1183 88),Z4904,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,(R Z2755 u56 56)⟩,⟨⟨Z567,Z3875,Z567,Z567⟩,⟨Z1365,Z5306,Z1365,Z1365⟩,⟨(R Z2183 u108 108),Z6516,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u16 Z790 16),(R Z4568 u36 36),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1473 29),(R Z5769 u36 36),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z6737,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3205⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35238 ok35238)
