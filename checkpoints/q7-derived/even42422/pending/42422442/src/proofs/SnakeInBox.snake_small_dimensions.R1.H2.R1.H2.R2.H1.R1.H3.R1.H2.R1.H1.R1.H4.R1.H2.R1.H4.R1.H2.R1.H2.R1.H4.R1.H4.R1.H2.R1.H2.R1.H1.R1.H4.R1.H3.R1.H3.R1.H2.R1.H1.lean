import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s36863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 828752495148138532) (lf 57349)) (node (lf 10773348927599370608674) (lf 13087604766) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 8264952078723155656732) (lf 12819292335) (lf 12819292335)) (node (lf 53332555800657) (lf 1130533258775068692) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11208351879) (lf 3277113) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 954870335063883822) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118761216049288) (lf 954868685393788992) (lf 118761216049288) (lf 118761216049288)) (node (lf 16577847527) (lf 1071947981182058534) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387271) (lf 3539297) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325524299797) (lf 138548129792024) (lf 64325524299797) (lf 64325524299797)) (node (lf 5704933395) (lf 107762542403652) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056519836713138) (lf 1107993270875504708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 105564056191040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974313) (lf 139646432690200) (lf 101717107974313) (lf 101717107974313)) (node (lf 1549287205854937112) (lf 936833944040112140) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2089211) (lf 1153059509825962102) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1138823) (lf 3162391) (lf 8781532974780047196196) (lf 1138823)) (node (lf 8412526040113556504708) (lf 116559171977246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922748) (lf 810742494416699422) (lf 140750441922748) (lf 140750441922748)) (node (lf 827459) (lf 936831191234076694) (lf 827459) (lf 827459))) (node (node (lf 9731907717) (lf 3260741) (lf 9731907717) (lf 9731907717)) (node (lf 61026184060971) (lf 918841539252813888) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 7527055302971760164908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 118753161773083) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358941221000) (lf 3309933) (lf 114358941221000) (lf 114358941221000)) (node (lf 134702322458773) (lf 123154966773790) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 747682759421771784) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 1130537660177088582) (lf 16980549813) (lf 16980549813))) (node (node (lf 48932092846101) (lf 11274838040) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 819750793317302296) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 698140415144149006) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 675618012652552206) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 1071946878650482724) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 98967322124340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940561512599404548) (lf 918839882200645662) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 90170355744804) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3457359) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384938639) (lf 1008918473160097859) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 8265060175009817395246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1130511270958104632) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 954857688666898476) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 1130522262853320712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880279) (lf 138003205652568) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663780156267462668) (lf 116561319460888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 1144019866924613656) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1130517865209397262) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099197104318) (lf 6789077440436839301140) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1105927) (lf 3178801) (lf 9445669815625443835960) (lf 1105927)) (node (lf 11745468587) (lf 139649252352126) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 783720904437121068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 1153011673150554139) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3277145) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031301390908245950482) (lf 1135030264486920288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322848423588385046542) (lf 9298122889031309770816) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1144045712696983726) (lf 891820488761327684) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238650343447) (lf 13087408152) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 954848888546885656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 666609718919331852) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001657) (lf 140754333728872) (lf 17249001657) (lf 17249001657))) (node (node (lf 6510092319) (lf 878296495806578716) (lf 6510092319) (lf 6510092319)) (node (lf 16980091053) (lf 819740897712521244) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 1130494775867523092) (lf 6510338135) (lf 6510338135)) (node (lf 2105597) (lf 828744798566744086) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 548869) (lf 3178761) (lf 972867685371478052) (lf 548869)) (node (lf 95119098552453) (lf 95668450738206) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 9298122869240100470812) (lf 1581121) (lf 1581121)) (node (lf 8657838169) (lf 1130538756333289492) (lf 8657838169) (lf 8657838169))) (node (node (lf 13356032135) (lf 3473723) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 1135014320159031342) (lf 130303739125901) (lf 130303739125901)) (node (lf 614411) (lf 954875282463555660) (lf 614411) (lf 614411)) (node (lf 16577781927) (lf 1107976778201088038) (lf 16577781927) (lf 16577781927))) (node (node (lf 95667176464522) (lf 3342691) (lf 95667176464522) (lf 95667176464522)) (node (lf 93091568025198314593337364) (lf 774704907478728732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 130852286586990) (lf 16309215443) (lf 16309215443)) (node (lf 68727329169461) (lf 936857584546742342) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346069) (lf 116557896908867) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639145) (lf 100066832859160) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 85221547245580) (lf 14564384981) (lf 14564384981)) (node (lf 70926889558125) (lf 7674584199774221926408) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1204363) (lf 3490077) (lf 8707755005684329529380) (lf 1204363)) (node (lf 10847144912193109418018) (lf 123151745310750) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 581699) (lf 1008900880973791262) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1130522263792844822) (lf 942187) (lf 942187))) (node (node (lf 1138699) (lf 3211591) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 963877535526600768) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 8265006130714777223212) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 16845176880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3277173) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 95668787085358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 828747552714588168) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664461525) (lf 1130522267685158992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48932092846089) (lf 107213926793240) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564851) (lf 864790088797028376) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 738668412469018638) (lf 1827027) (lf 1827027)) (node (lf 70927023792239) (lf 7231862345302922264590) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 7305793449980110340134) (lf 4630814725)) (node (lf 92919941079177) (lf 112161461657676) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369609413) (lf 1135012667535654942) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 891802896575283236) (lf 1876069) (lf 1876069))) (node (node (lf 9887797112474035109892) (lf 3375445) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176664260750) (lf 1008922875703066708) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449747531) (lf 8265096207105371308084) (lf 7449747531) (lf 7449747531)) (node (lf 15906480301) (lf 1130517868027969592) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670547) (lf 3539325) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 963865987433283630) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254343) (lf 1130533257969762312) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783927) (lf 1130534362850115672) (lf 17114783927) (lf 17114783927))) (node (node (lf 846763051944411276) (lf 123151745310744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 1135019264605519896) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 137998239596558) (lf 8389369933) (lf 8389369933)) (node (lf 70927023841345) (lf 7674584206371291693076) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 9445624786226239815748) (lf 4764803079)) (node (lf 15772016811) (lf 864785690951942188) (lf 15772016811) (lf 15772016811)) (node (lf 14564335815) (lf 918829992770109486) (lf 14564335815) (lf 14564335815)) (node (lf 15369543845) (lf 882796796832153638) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 1144052854756982908) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 8265096220299510841420) (lf 6510223437) (lf 6510223437)) (node (lf 17248919761) (lf 972885277557686299) (lf 17248919761) (lf 17248919761))) (node (node (lf 47832446984211) (lf 9664225310) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 1144000075715018776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 738675560435449868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443449529) (lf 1130537662727225452) (lf 16443449529) (lf 16443449529))) (node (node (lf 6510092313) (lf 819744752848519196) (lf 6510092313) (lf 6510092313)) (node (lf 4362592303) (lf 1008892084880654364) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 1130504671472320532) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 1153003976569258006) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 1107975676205858852) (lf 155659)) (node (lf 125905424130181) (lf 100066497314846) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362543153) (lf 98967321215006) (lf 4362543153) (lf 4362543153)) (node (lf 9445746397716005191888) (lf 1130494776001740822) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 145136138895364) (lf 3350935) (lf 145136138895364) (lf 145136138895364)) (node (lf 130304812884109) (lf 1008913530995081268) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551710789) (lf 963886879764824148) (lf 59928551710789) (lf 59928551710789)) (node (lf 197919140266084) (lf 101165472088112) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114908697059469) (lf 3260777) (lf 114908697059469) (lf 114908697059469)) (node (lf 99517816152213) (lf 954848892573876252) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 1130480481410842632) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549875) (lf 1130522267014070342) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301641) (lf 139647641436227) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992488) (lf 117659019165720) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777877) (lf 1071941932861472780) (lf 1777877) (lf 1777877)) (node (lf 68727329366077) (lf 738667307924226060) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3440927) (lf 936838889426518052) (lf 1597587)) (node (lf 96218610196615) (lf 139648916504606) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630403) (lf 864790088797028382) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1130533258909286422) (lf 1925349) (lf 1925349))) (node (node (lf 80396297311661228071944203) (lf 3375437) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 91276186993368266130636814) (lf 1135012667535679552) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 9371864818334892130348) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 138004682096688) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3277175) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 116559508013140) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 1130511267736879112) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975260727) (lf 1130533262801600592) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 221203) (lf 100060054863896) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 864791188308672536) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 85221681004558) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186634747966) (lf 738668411193950222) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 1062950674377408560) (lf 13221568645)) (node (lf 92919873962120) (lf 116561320149076) (lf 92919873962120) (lf 92919873962120)) (node (lf 15369543813) (lf 1135019264605519902) (lf 15369543813) (lf 15369543813)) (node (lf 7047258149) (lf 936838890701586468) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3490133) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369129474381430828) (lf 1144030864524427348) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449862225) (lf 8265105215404137693238) (lf 7449862225) (lf 7449862225)) (node (lf 8523735147) (lf 1062950677531951160) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283269) (lf 3441023) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 1008923973939626070) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 1130537656016338952) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310421687) (lf 129752774836328) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8117414155484147122316) (lf 139648916504600) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1135024762163740696) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 1130534357884059662) (lf 16980386013) (lf 16980386013)) (node (lf 1729453183866765376) (lf 9445705824631253565460) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 2617434119) (lf 3473717) (lf 9076861042636729712710) (lf 2617434119)) (node (lf 26941055131661) (lf 1008900885470511148) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027366537) (lf 1144009974139043886) (lf 14027366537) (lf 14027366537)) (node (lf 7047274567) (lf 936839992360697894) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980976582788) (lf 3539291) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1482805) (lf 11275468824) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 9372081019704308629600) (lf 15101206733) (lf 15101206733)) (node (lf 17181819088) (lf 138001863475268) (lf 17181819088) (lf 17181819088))) (node (node (lf 84023517546404981246148614) (lf 13087604880) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558553) (lf 98959536406552) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061472918) (lf 85221546786828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135256306548920) (lf 1130538762238869612) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 352291) (lf 918841536836894748) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 783718704608559132) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 1130512368053829652) (lf 778271) (lf 778271)) (node (lf 3162371) (lf 9445669796933746163734) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 8781478931584518651940) (lf 1138821)) (node (lf 6641602578041397330052) (lf 107215269134366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241712) (lf 117659019165726) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564909264) (lf 882790749182656534) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 92918464454791) (lf 3547567) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674252) (lf 1008906383028650038) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 1135024765116842070) (lf 44535388872717) (lf 44535388872717)) (node (lf 24160051300) (lf 108862053597232) (lf 24160051300) (lf 24160051300))) (node (node (lf 936828446616682632) (lf 3506539) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973625493) (lf 98965710602270) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 1130484879457419272) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 1130533262130511942) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825410069) (lf 10938990616) (lf 3825410069) (lf 3825410069)) (node (lf 417835) (lf 864785690750451736) (lf 417835) (lf 417835)) (node (lf 679963) (lf 1107970729880502284) (lf 679963) (lf 679963)) (node (lf 114852675792889672121417788) (lf 9445561705045130936332) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409359877) (lf 3211553) (lf 9076734923155465437220) (lf 1409359877)) (node (lf 100617059360903) (lf 107213927809068) (lf 100617059360903) (lf 100617059360903)) (node (lf 55531042086981) (lf 864791188308672542) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1130537656955863062) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 1144021520621748288) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 7896026214343152943150) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484331) (lf 138005219033136) (lf 16980484331) (lf 16980484331))) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (node (lf 65425170178103) (lf 139649252196478) (lf 65425170178103) (lf 65425170178103)) (node (lf 8117540287063797563540) (lf 936833943771676680) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13798732086116386390102) (lf 1130538760359821392) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1269899) (lf 112155286855704) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 954868679756480536) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1130511268139532302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953199) (lf 9445471634152094990350) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074183301) (lf 3522861) (lf 1108015258624950320) (lf 11074183301)) (node (lf 3154485291) (lf 123158389915744) (lf 3154485291) (lf 3154485291)) (node (lf 5839052807) (lf 1144031961552699422) (lf 5839052807) (lf 5839052807)) (node (lf 7852564549) (lf 1130533259848810532) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720901) (lf 3490135) (lf 86321394720901) (lf 86321394720901)) (node (lf 167130062790700) (lf 1135024762163740739) (lf 167130062790700) (lf 167130062790700)) (node (lf 7449862215) (lf 9298077853035035983936) (lf 7449862215) (lf 7449862215)) (node (lf 16040943791) (lf 1130537659237564472) (lf 16040943791) (lf 16040943791))) (node (node (lf 954862087049461892) (lf 3244417) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617327796375) (lf 783712100156669976) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 1153059502443986952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001717) (lf 134150821412968) (lf 17249001717) (lf 17249001717))) (node (node (lf 4362330141) (lf 107212852936732) (lf 4362330141) (lf 4362330141)) (node (lf 12685058221) (lf 1144052852273938456) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 698140415546802196) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 7305649325995941199894) (lf 2105599) (lf 2105599)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 9076870070726705397868) (lf 10134560903)) (node (lf 33538393350157) (lf 864786790463569966) (lf 33538393350157) (lf 33538393350157)) (node (lf 972891882010476680) (lf 963870387090407478) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7449927719) (lf 91269867831334) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154239495) (lf 3440993) (lf 3154239495) (lf 3154239495)) (node (lf 33538930286613) (lf 105562780467224) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712273) (lf 137998775836694) (lf 1712273) (lf 1712273)) (node (lf 7986896979) (lf 1130534361507938372) (lf 7986896979) (lf 7986896979))) (node (node (lf 117657878806662) (lf 95668451541038) (lf 117657878806662) (lf 117657878806662)) (node (lf 1405154423445291032) (lf 116553869934616) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 48934106603545) (lf 882790748511567884) (lf 48934106603545) (lf 48934106603545)) (node (lf 1024123) (lf 1130538762373087342) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 1008892084880957468) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 1008898685977493532) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 1130522263658627092) (lf 17114587351) (lf 17114587351)) (node (lf 3285391) (lf 7305658340891777351716) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 882795691481890852) (lf 90117)) (node (lf 10773348923200854310916) (lf 94568939094046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 8265006121918684200988) (lf 17114325175) (lf 17114325175)) (node (lf 8657838173) (lf 1071941933398343700) (lf 8657838173) (lf 8657838173))) (node (node (lf 13355835527) (lf 3309881) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651596) (lf 1008901984982138926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 1008911880922333248) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1130534359494672422) (lf 16040911047) (lf 16040911047))) (node (node (lf 783705509597364358) (lf 3162467) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987297813) (lf 139647641436184) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150867) (lf 138002668584987) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1130538759554515012) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 105562780491840) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 94569274638360) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054346977304) (lf 1130517865075179532) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2056435) (lf 666607514862911496) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1204359) (lf 3277079) (lf 7674737337554715590692) (lf 1204359)) (node (lf 1368103) (lf 116553870237726) (lf 1368103) (lf 1368103)) (node (lf 140750441922744) (lf 819749693805658142) (lf 140750441922744) (lf 140750441922744)) (node (lf 827427) (lf 936833944711200790) (lf 827427) (lf 827427))) (node (node (lf 11342520453) (lf 3293509) (lf 11342520453) (lf 11342520453)) (node (lf 34637904994343) (lf 954868679756505152) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344237589254090412032012) (lf 7822203208151649861676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 118757658394672) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 138548129792030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 1130494775062216712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 1107994370387132486) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410057) (lf 13087604760) (lf 3825410057) (lf 3825410057)) (node (lf 1548459) (lf 864786790262095896) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1130485979371716622) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 6125057700878335901710) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 9076861023945032040484) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 100066833752118) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940565910645915652) (lf 954868679756480542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925283) (lf 137999715532836) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932933) (lf 3539279) (lf 42333143932933) (lf 42333143932933)) (node (lf 855780147877691534) (lf 1144026466477916236) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 9371954891426951331886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 891813891691561016) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980732527781374738436) (lf 3441021) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 1135001673762045996) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 85221278810120) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1062968269717995608) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386137229) (lf 117653516083224) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 954875276826345496) (lf 8389140541) (lf 8389140541)) (node (lf 6510321693) (lf 972862741193359374) (lf 6510321693) (lf 6510321693)) (node (lf 9408965512754617893054) (lf 7969669061156398088212) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3211569) (lf 9076861034940148318264) (lf 1006706695)) (node (lf 11611234443) (lf 783720904101576748) (lf 11611234443) (lf 11611234443)) (node (lf 14027382981) (lf 918828893258481708) (lf 14027382981) (lf 14027382981)) (node (lf 15906676901) (lf 91269867372582) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049477) (lf 3293529) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 1144037461594194016) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407054862) (lf 9371909865326282195008) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17248936173) (lf 1130512371275055172) (lf 17248936173) (lf 17248936173))) (node (node (lf 47830836387863) (lf 89620667826204) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 963856087935844376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1130484879725854732) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577667257) (lf 1071986464089030764) (lf 16577667257) (lf 16577667257))) (node (node (lf 4362313753) (lf 783715955829489692) (lf 4362313753) (lf 4362313753)) (node (lf 16980091037) (lf 864776894657314844) (lf 16980091037) (lf 16980091037)) (node (lf 794719) (lf 85222083657748) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 936831191234248726) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 90119) (lf 3211529) (lf 90166933192740) (lf 90119)) (node (lf 125905692598437) (lf 95662008287262) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356228145) (lf 9371909845535072895004) (lf 35738356228145) (lf 35738356228145)) (node (lf 8657838161) (lf 1153059503249293332) (lf 8657838161) (lf 8657838161))) (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1144009973803499566) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1008918477992099916) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 1130538757541249062) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667176464518) (lf 3178857) (lf 95667176464518) (lf 95667176464518)) (node (lf 93091568025196665124454420) (lf 810733704497758236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 138005084799003) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798484) (lf 1130517868967493702) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1677910025) (lf 117657408553027) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 105564391079960) (lf 12953526453) (lf 12953526453)) (node (lf 15101272279) (lf 137998105378828) (lf 15101272279) (lf 15101272279)) (node (lf 70926889558109) (lf 972852292208689160) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1335435) (lf 3522845) (lf 8781541981979301953572) (lf 1335435)) (node (lf 10847144907794593103878) (lf 123158389325854) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 810743593928343582) (lf 614467) (lf 614467)) (node (lf 942147) (lf 85222218334230) (lf 942147) (lf 942147))) (node (node (lf 1006739467) (lf 3260743) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 1008911880586788928) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 7822338316140471222316) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 129752774836272) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3309941) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 98967321968692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 1130504670667014152) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 114359612014672) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269787) (lf 95668450738200) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 918833285130780696) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1130493675953225742) (lf 1827019) (lf 1827019)) (node (lf 69826975227999) (lf 7305649321597894688782) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 9076861025044543668262) (lf 9463472261)) (node (lf 101716168335497) (lf 112163273637964) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758931077) (lf 1144019866924613662) (lf 13758931077) (lf 13758931077)) (node (lf 7315726437) (lf 1130512369127571492) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797121270128132100) (lf 3391829) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176664227982) (lf 1008922871206674499) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376005703) (lf 9371954894725486215220) (lf 6376005703) (lf 6376005703)) (node (lf 139104127590605) (lf 1130522266074546232) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626117) (lf 3359103) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 1008901983707070510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 1071941932593037320) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1130537661385048152) (lf 16577781975) (lf 16577781975))) (node (node (lf 990878240020267148) (lf 123158389325848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107757) (lf 1144026463994478616) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1062934733740933134) (lf 8389369885) (lf 8389369885)) (node (lf 70927023611969) (lf 936830091722620948) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 936856481612562500) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 918828892922937388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027382921) (lf 954858789789138990) (lf 14027382921) (lf 14027382921)) (node (lf 1892455) (lf 1130511269750145062) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 1144052852273938499) (lf 16308953267) (lf 16308953267)) (node (lf 184724396580940) (lf 9371954907919625748556) (lf 184724396580940) (lf 184724396580940)) (node (lf 140753462198480) (lf 972885282054144068) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 47832447049751) (lf 13087408158) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 11274534936) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1130493675819008012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248755897) (lf 1108015258624950299) (lf 17248755897) (lf 17248755897))) (node (node (lf 1297089473536032792) (lf 864780749122306076) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592287) (lf 1134992876326076444) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 882790749048438804) (lf 8523604055) (lf 8523604055)) (node (lf 2105569) (lf 9445615753738217619478) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 1153011673150652452) (lf 548875)) (node (lf 99517413499013) (lf 105557411520542) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862534705) (lf 100066832859166) (lf 70922862534705) (lf 70922862534705)) (node (lf 1013431976714764496) (lf 85222217875478) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1188963496369373188) (lf 3375425) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 846771849111306380) (lf 1135006073083625524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 1008922876038611028) (lf 42336231399437) (lf 42336231399437)) (node (lf 197919140266084) (lf 138001057775664) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114908697059465) (lf 3309929) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 1008892088102420508) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 698136016694919176) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662549) (lf 108862053875782) (lf 16443662549) (lf 16443662549))) (node (node (lf 48929945346057) (lf 89620666875928) (lf 48929945346057) (lf 48929945346057)) (node (lf 499739) (lf 123156577386520) (lf 499739) (lf 499739)) (node (lf 1843417) (lf 1130534357749841932) (lf 1843417) (lf 1843417)) (node (lf 114852675792889672658419804) (lf 7305649320498383061004) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 8707800041680603316260) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 139646432993310) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663171) (lf 918833285130780702) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1071939182068457494) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3391821) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 1135014321366990912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 9298167914032467279916) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590604) (lf 134150821412912) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220629) (lf 3309943) (lf 1220629) (lf 1220629)) (node (lf 31339772796951) (lf 117659019640918) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771093) (lf 891787497707888648) (lf 134704738771093) (lf 134704738771093)) (node (lf 65428660084791) (lf 1071971070926241872) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 221195) (lf 105564055535640) (lf 221195) (lf 221195)) (node (lf 1466523) (lf 963870381587218456) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 137998239137806) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186634616894) (lf 8781388847497343172622) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 1153035862406725680) (lf 10000375941)) (node (lf 101166412513416) (lf 117660831776854) (lf 101166412513416) (lf 101166412513416)) (node (lf 8412670172895966150788) (lf 1144026463994478622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 972867689868099620) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 3359063) (lf 112709673787531) (lf 112709673787531)) (node (lf 167129056133164) (lf 1144030862041055299) (lf 167129056133164) (lf 167129056133164)) (node (lf 7449747471) (lf 9371954895824997842998) (lf 7449747471) (lf 7449747471)) (node (lf 7449960495) (lf 1130533261190987832) (lf 7449960495) (lf 7449960495))) (node (node (lf 810733704834072708) (lf 3473791) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 85763920461848) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 1107970729612066824) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310323383) (lf 138004547862632) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2080563215) (lf 139646432993304) (lf 2080563215) (lf 2080563215)) (node (lf 12953559213) (lf 1144031961552699416) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1098963530759962638) (lf 15101304989) (lf 15101304989)) (node (lf 17249067261) (lf 9076861015148939018260) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4764917767) (lf 3506485) (lf 9076861048134287851600) (lf 4764917767)) (node (lf 24741897609229) (lf 1008900880973979692) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564237449) (lf 918833291304992820) (lf 14564237449) (lf 14564237449)) (node (lf 7047274535) (lf 1130517866820010022) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 94567664025624) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 137997836312584) (lf 14027432081) (lf 14027432081)) (node (lf 17181802704) (lf 1062957274601717828) (lf 17181802704) (lf 17181802704))) (node (node (lf 84023517546408279848181766) (lf 94568939913260) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 100059182252056) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 137998104920076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753998905528) (lf 1153059509154873452) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 417827) (lf 954852741669879836) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 864783497901375516) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 936833944576983060) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 9445705825730765193238) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 7305793448880598712356) (lf 1204357)) (node (lf 8412526040113757855906) (lf 112161125400606) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624304824) (lf 123156577386526) (lf 106115624304824) (lf 106115624304824)) (node (lf 1153045214430691536) (lf 1130511268676403222) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9731907719) (lf 3178821) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763625100) (lf 1008913531129298998) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 1135030262674980960) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 138001997414448) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 3539307) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025317) (lf 100065222246430) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 698140414741495816) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 1071965573368102982) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5972893717) (lf 4496539672) (lf 5972893717) (lf 5972893717)) (node (lf 352283) (lf 918828887084204056) (lf 352283) (lf 352283)) (node (lf 614427) (lf 1130538755796418572) (lf 614427) (lf 614427)) (node (lf 114852565098911132447113276) (lf 9076861010750892507148) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 9445669804630327558180) (lf 2483101701)) (node (lf 127005875364007) (lf 95668787241006) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412128261) (lf 918834384642424862) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3539277) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 954875276826345539) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 7896071250339426730030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 140746078683163) (lf 15906726093) (lf 15906726093))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 783720902826508332) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 1130517864806744072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13798732086116386390070) (lf 1153035864219058256) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1286173) (lf 112163272884248) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 963875879145439256) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 891797947900542990) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 828740400520232974) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 1153051255569743920) (lf 13221666949)) (node (lf 3020251147) (lf 138549740404771) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504384708614) (lf 1135030259721961502) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 1071946881670430756) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743109) (lf 3178841) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 1144031961552699459) (lf 3691421747) (lf 3691421747)) (node (lf 6375923727) (lf 7896161332227578953792) (lf 6375923727) (lf 6375923727)) (node (lf 17114718439) (lf 1130538758749208632) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230220957683957892) (lf 3277185) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 810733698323546136) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 698136016963354636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896665) (lf 138005084799080) (lf 16577896665) (lf 16577896665))) (node (node (lf 6509813789) (lf 92369916755996) (lf 6509813789) (lf 6509813789)) (node (lf 12685058205) (lf 92369445961756) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1130485979774369812) (lf 16980353229) (lf 16980353229)) (node (lf 17249067201) (lf 7674584207470803320854) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 9076897092324469669996) (lf 11208302727)) (node (lf 59926672416781) (lf 878307492130979886) (lf 59926672416781) (lf 59926672416781)) (node (lf 114362498449544) (lf 1008906383364194358) (lf 114362498449544) (lf 114362498449544)) (node (lf 7986798663) (lf 137999850209318) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154370575) (lf 3473761) (lf 3154370575) (lf 3154370575)) (node (lf 31339638464533) (lf 116557896908824) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 137999849668635) (lf 15101206673) (lf 15101206673)) (node (lf 16577896691) (lf 1098986071620747332) (lf 16577896691) (lf 16577896691))) (node (node (lf 117659959222418) (lf 107214061830190) (lf 117659959222418) (lf 117659959222418)) (node (lf 1405158271937331224) (lf 117653515780120) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 53332287348761) (lf 1130511268005314572) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040507) (lf 1153059509289091182) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 1008913529384468508) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 1134999475544096796) (lf 12953575607) (lf 12953575607)) (node (lf 139653010940118) (lf 85222084116500) (lf 139653010940118) (lf 139653010940118)) (node (lf 3293443) (lf 7674593222366639472676) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 891802890870849572) (lf 155653)) (node (lf 10773348927598900822020) (lf 94562496643102) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325167) (lf 9298023790048298139676) (lf 17114325167) (lf 17114325167)) (node (lf 70925010280529) (lf 1130534358286712852) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238057828838834188) (lf 1008901980485607470) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 630859) (lf 1135012670488936512) (lf 630859) (lf 630859)) (node (lf 16040911015) (lf 1098969578946330662) (lf 16040911015) (lf 16040911015))) (node (node (lf 79174434898054) (lf 3195235) (lf 79174434898054) (lf 79174434898054)) (node (lf 93089501971846011145191444) (lf 85771570888732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309199059) (lf 10402881640) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415253) (lf 1153029265336860699) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13745439023113) (lf 112161125957708) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719529) (lf 95668786282520) (lf 106115288719529) (lf 106115288719529)) (node (lf 1549291054346960920) (lf 972862741059141644) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 2056427) (lf 675614714117668872) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335431) (lf 3326231) (lf 7969885242734605287460) (lf 1335431)) (node (lf 30239724199943) (lf 117653516083230) (lf 30239724199943) (lf 30239724199943)) (node (lf 140750441906360) (lf 864785690750451742) (lf 140750441906360) (lf 140750441906360)) (node (lf 942183) (lf 936831194120192022) (lf 942183) (lf 942183))) (node (node (lf 11342585993) (lf 3342661) (lf 11342585993) (lf 11342585993)) (node (lf 26941189316623) (lf 954870336271843392) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 7527082324569524437036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 138003205521456) (lf 16040943819) (lf 16040943819))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 139647641436190) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 85221278351368) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 1130538759688732742) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893705) (lf 94568939094040) (lf 5972893705) (lf 5972893705)) (node (lf 1548443) (lf 963865983540641816) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 738668406630473742) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 738668407435853838) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 9076870031144286797860) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 105564391891008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 963875879145439262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 828752501791981604) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3244369) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 1144026463994478659) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898083468) (lf 8264961099116549947444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 1130512370469748792) (lf 16980484301) (lf 16980484301))) (node (node (lf 83418980840614172431630340) (lf 3473789) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 819750799357165614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106587207) (lf 137997836943368) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783975) (lf 1130533263338471512) (lf 17114783975) (lf 17114783975))) (node (node (lf 121506572181645) (lf 123151745048600) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 963882476215304216) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1130522263255973902) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 738671705970737172) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3244337) (lf 7969885260326791331908) (lf 1543577607)) (node (lf 15772000427) (lf 878297596391964716) (lf 15772000427) (lf 15772000427)) (node (lf 14564253893) (lf 954857690277511212) (lf 14564253893) (lf 14564253893)) (node (lf 16443547845) (lf 137999849750566) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3342681) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1144037459110920259) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879004368910) (lf 9298167925027583557696) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16040960209) (lf 936856485035114564) (lf 16040960209) (lf 16040960209))) (node (node (lf 47832447000599) (lf 107212853870620) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 1008892084880637976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 698140415009931276) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248985305) (lf 1130534364192292972) (lf 17248985305) (lf 17248985305))) (node (node (lf 6509797401) (lf 878297595318222876) (lf 6509797401) (lf 6509797401)) (node (lf 1564735) (lf 918820090991067164) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 137998641790996) (lf 8523620447) (lf 8523620447)) (node (lf 17249050817) (lf 972859988790083606) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155655) (lf 3227913) (lf 1071946878650023972) (lf 155655)) (node (lf 99517145063557) (lf 98966985670686) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738222010417) (lf 94569274638366) (lf 35738222010417) (lf 35738222010417)) (node (lf 106390194929471084095537232) (lf 738675561106538518) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1188963496369373188) (lf 3522875) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 1008905283517022260) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053954476615417994) (lf 1135019267558703180) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1108016365720617126) (lf 1153012772662198299) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95667109314694) (lf 3211625) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740197) (lf 864776900026302492) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 138005219033115) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798452) (lf 972886377069330459) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3825410071) (lf 123154966773827) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 112161460944920) (lf 12416622761) (lf 12416622761)) (node (lf 1777879) (lf 1062934733606715404) (lf 1777879) (lf 1777879)) (node (lf 70926889558077) (lf 1152996279987863560) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1597579) (lf 3359007) (lf 9076689887159191650340) (lf 1597579)) (node (lf 10847144912192639614982) (lf 138549404860446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 864786790262095902) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 137998776467478) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3293511) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 1008911876090257472) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871693) (lf 8265060173910305767468) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478797) (lf 138004547862576) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013723795) (lf 3162487) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 105564391735360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 882780298318929928) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298262528114529304756) (lf 138002668781648) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237595) (lf 98966985670680) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 1008905279020367896) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 747682759824424974) (lf 2056415) (lf 2056415)) (node (lf 69826975227967) (lf 7674584203072756809742) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 882806686598234160) (lf 10000343173)) (node (lf 101716168319113) (lf 116559507521571) (lf 101716168319113) (lf 101716168319113)) (node (lf 15369674949) (lf 963882476215304222) (lf 15369674949) (lf 15369674949)) (node (lf 7852597349) (lf 936838887815544859) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797121271134789636) (lf 3424597) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 35737416622125) (lf 1008922877850550356) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747527) (lf 8265006136212335362102) (lf 7449747527) (lf 7449747527)) (node (lf 9298226494919463764140) (lf 101165472481336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 3383707) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 954862086713409588) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254295) (lf 1130534357481406472) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781943) (lf 1130538760896692312) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282651873428) (lf 138549404860440) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107741) (lf 1008922871206674456) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 1130533258372415502) (lf 15101305045) (lf 15101305045)) (node (lf 70926889394241) (lf 972858889278455828) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 9076861041537218084932) (lf 2617368583)) (node (lf 1417261) (lf 918841537910636588) (lf 1417261) (lf 1417261)) (node (lf 14564253833) (lf 963865989043896366) (lf 14564253833) (lf 14564253833)) (node (lf 7449944167) (lf 891803996086911014) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980976582794) (lf 3473755) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16308920467) (lf 85771570872344) (lf 16308920467) (lf 16308920467)) (node (lf 1712333) (lf 9371954912317672259668) (lf 1712333) (lf 1712333)) (node (lf 17181819116) (lf 1130522266879852612) (lf 17181819116) (lf 17181819116))) (node (node (lf 47832446984199) (lf 11275468835) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953558581) (lf 94560953024536) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 747682759690207244) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999134936) (lf 1108015261108060268) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 303139) (lf 864776894858919964) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 1144000075715035164) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 1130511268542185492) (lf 6376054815) (lf 6376054815)) (node (lf 2105537) (lf 9445624760937472376854) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457291) (lf 7305739405685070168100) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 105564055535646) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575993) (lf 105564391079966) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942040) (lf 137998776008726) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 145137145552902) (lf 3408193) (lf 145137145552902) (lf 145137145552902)) (node (lf 1062952877763674276) (lf 1144013272338382900) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 51132727140421) (lf 1135023665605214292) (lf 51132727140421) (lf 51132727140421)) (node (lf 197919140266084) (lf 107762541953072) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114908697043081) (lf 3342697) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447589) (lf 11275468830) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1130481580922486792) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662517) (lf 138001997692998) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846103) (lf 85766403489816) (lf 48932092846103) (lf 48932092846103)) (node (lf 516147) (lf 138549740404760) (lf 516147) (lf 516147)) (node (lf 761939) (lf 1098963530625744908) (lf 761939) (lf 761939)) (node (lf 114852675792889672658419772) (lf 7674584201973245181964) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1089541) (lf 3490079) (lf 8781587017975575740452) (lf 1089541)) (node (lf 100616656707719) (lf 94569274638371) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728707) (lf 1008905279020367902) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1071941933532561430) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3440973) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 1144019866924613667) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629957) (lf 9371954890327439704108) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590572) (lf 138005084799024) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944596496403) (lf 3342711) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508531) (lf 123156577779808) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470204565) (lf 891797947497889800) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975162423) (lf 1130534362313244752) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1286299) (lf 105557613084696) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 1008906378532012056) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130504671069667342) (lf 2056395) (lf 2056395)) (node (lf 115457138711704186097745982) (lf 9002749776382260445198) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 1153040260453302320) (lf 11074117765)) (node (lf 101166412497032) (lf 123156577386531) (lf 101166412497032) (lf 101166412497032)) (node (lf 1630279) (lf 1008922871206674462) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 90170356203556) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3408215) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369129474381430828) (lf 1008923970718318659) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449698375) (lf 7822338327135587500096) (lf 7449698375) (lf 7449698375)) (node (lf 8523735087) (lf 1071957876786708536) (lf 8523735087) (lf 8523735087))) (node (node (lf 954848892909928580) (lf 3506559) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 92369445945368) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1130538755527983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 130852286480488) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572064459407374) (lf 89620666892316) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 1135030259721961496) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 1107970730014720014) (lf 14832804045) (lf 14832804045)) (node (lf 17249067261) (lf 9445840932620074926100) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 9076861052532334362712) (lf 4765048839)) (node (lf 26941055082509) (lf 1008913530458210348) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335753) (lf 954862088324022324) (lf 14564335753) (lf 14564335753)) (node (lf 7986864231) (lf 972868789379727398) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154239499) (lf 3375457) (lf 3154239499) (lf 3154239499)) (node (lf 29140480991253) (lf 98965710602264) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843409) (lf 85221278965768) (lf 1843409) (lf 1843409)) (node (lf 1990771) (lf 1130533261996294212) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 94567664214060) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710617616408) (lf 105557411479576) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777753) (lf 828747552983023628) (lf 1777753) (lf 1777753)) (node (lf 140753864687800) (lf 1130537662861443182) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1351843) (lf 963859940924637212) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 918826693429919772) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 1130517865612050452) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 9076861016248450646038) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 7674728330355460833316) (lf 1335429)) (node (lf 8412490009117514285188) (lf 112155286855710) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 138549740404766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 891797948437413910) (lf 843877) (lf 843877))) (node (node (lf 11342520455) (lf 3195205) (lf 11342520455) (lf 11342520455)) (node (lf 1433647) (lf 1144014371850010678) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 1144037461929738336) (lf 59929625468997) (lf 59929625468997)) (node (lf 109412288176133265261412394) (lf 114359611818032) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114358941237388) (lf 3195245) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702591025301) (lf 105562780467230) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 1130485978969063432) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 1130534361642156102) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 13086474264) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558540946620442) (lf 1008900880973791256) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 1153059502712422412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131228) (lf 6051198666989325418510) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 972867686445547556) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 107214062026798) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940565911115702338) (lf 1008906378532012062) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892515) (lf 1153003976569872406) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3359055) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 963882476215304259) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 8265006131814288850990) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 140747891277872) (lf 15906726061) (lf 15906726061))) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508519) (lf 810742500590780460) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 972852292208517128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13798700558169410289718) (lf 1153059507275825232) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1946329101) (lf 116559171977240) (lf 1946329101) (lf 1946329101)) (node (lf 9224227824150015983770) (lf 1008911876090232856) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1130512367651176462) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106302) (lf 9076861011850404134926) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 7305793459875714990136) (lf 13221798021)) (node (lf 7181017131) (lf 138549740724348) (lf 7181017131) (lf 7181017131)) (node (lf 15503909063) (lf 1144037459110920222) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 1098968479434702884) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293082253) (lf 3211609) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691405331) (lf 1135030262339436640) (lf 3691405331) (lf 3691405331)) (node (lf 7449665551) (lf 8265096213702441074752) (lf 7449665551) (lf 7449665551)) (node (lf 16040911023) (lf 1153059505665212472) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087519248516) (lf 10939924504) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968320663) (lf 864776894657298456) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1130481581190922252) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896633) (lf 135250333057128) (lf 16577896633) (lf 16577896633))) (node (node (lf 4362330137) (lf 107213659275292) (lf 4362330137) (lf 4362330137)) (node (lf 16980091061) (lf 774704900767727644) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 738675560972320788) (lf 14832738461) (lf 14832738461)) (node (lf 17249067233) (lf 738672809240461334) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355786375) (lf 3178809) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 918829992434565166) (lf 33538124849165) (lf 33538124849165)) (node (lf 118760544960648) (lf 1135007172930797622) (lf 118760544960648) (lf 118760544960648)) (node (lf 7986798631) (lf 1062940781927301158) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448981879698046982) (lf 3490145) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64325255864357) (lf 117657408552984) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 10402881584) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1130537660042870852) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870385950048390) (lf 98966986424372) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1405158271937314840) (lf 123151745007640) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287332377) (lf 891797947766325260) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007723) (lf 1130538762775740532) (lf 1007723) (lf 1007723))) (node (node (lf 1351717) (lf 1144003926019784732) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 1144006674798854172) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 137998642249748) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 8781397866791225835556) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 936838887815643172) (lf 286725)) (node (lf 99517413531813) (lf 107213926793246) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019871287656622) (lf 8265096193911231774748) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510288977) (lf 1130537656821645332) (lf 6510288977) (lf 6510288977))) (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 1135002774548742190) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 1144019869743693888) (lf 7181279307) (lf 7181279307)) (node (lf 16577781959) (lf 1130537658029604902) (lf 16577781959) (lf 16577781959))) (node (node (lf 783705509597364358) (lf 3309923) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 92369446895644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 129752774959212) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415221) (lf 1153059506470518852) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31337759301653) (lf 112163273441356) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526455) (lf 98967321215000) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 1130522263121756172) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 738665108900970504) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3375389) (lf 891802893152731172) (lf 1597575)) (node (lf 10846928735012479320070) (lf 123156241842206) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 565315) (lf 918828887084204062) (lf 565315) (lf 565315)) (node (lf 843843) (lf 1130517865746268182) (lf 843843) (lf 843843))) (node (node (lf 756683911430455428) (lf 3162439) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026184060967) (lf 963875879145463872) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939107644646129676) (lf 9297969755648862617644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 10402725936) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3195253) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 94569275457580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 137997836484616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 1153059506604736582) (lf 16443416757) (lf 16443416757))) (node (node (lf 5973155865) (lf 94562496643096) (lf 5973155865) (lf 5973155865)) (node (lf 2056381) (lf 1008901980485435416) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 6789140487533087719438) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 1153012772662280230) (lf 4630683653)) (node (lf 101716168335525) (lf 112161460944931) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295867589) (lf 1008911876090232862) (lf 14295867589) (lf 14295867589)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652997285959254020) (lf 3293521) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071952929991475342) (lf 963886874261880899) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436432455) (lf 8265006135112823734324) (lf 5436432455) (lf 5436432455)) (node (lf 16980484269) (lf 936849887965347896) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516339626131) (lf 3506557) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 864786795630952494) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775721031) (lf 1062934733338279944) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 1071975468972752984) (lf 17114783959) (lf 17114783959))) (node (node (lf 121508719730829) (lf 123156241842200) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107765) (lf 1008918473160097816) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 85221681463310) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841377) (lf 7305649324896429572116) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 9076689904751377694788) (lf 2617319431)) (node (lf 11745452171) (lf 819749701120606252) (lf 11745452171) (lf 11745452171)) (node (lf 13356277897) (lf 819750800967778350) (lf 13356277897) (lf 13356277897)) (node (lf 16443547813) (lf 1130504672680280102) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308936883) (lf 1144037463741677664) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 9371954901322555981888) (lf 1712209) (lf 1712209)) (node (lf 17248936145) (lf 1130517868833275972) (lf 17248936145) (lf 17248936145))) (node (node (lf 30238650327059) (lf 10939924510) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 1134992876326060056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1130485979237498892) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985273) (lf 1099008061853302892) (lf 17248985273) (lf 17248985273))) (node (node (lf 6510092317) (lf 810737553593761820) (lf 6510092317) (lf 6510092317)) (node (lf 4362592311) (lf 963856087935860764) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 828747553519894548) (lf 6510338079) (lf 6510338079)) (node (lf 17249050849) (lf 82470351798294) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548871) (lf 3260681) (lf 1098968476816900132) (lf 548871)) (node (lf 125906229469349) (lf 98960543219742) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 95668786282526) (lf 70922862567473) (lf 70922862567473)) (node (lf 141302345441489) (lf 747682760361295894) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1188963496369373188) (lf 3244349) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739076749) (lf 1008905279020490804) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1144026466813460556) (lf 1679437) (lf 1679437)) (node (lf 197919140266084) (lf 1153059504457252902) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 79724190736521) (lf 3228009) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 918820095554846748) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 698134917183275016) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 972886381565771846) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5972893719) (lf 139648916652158) (lf 5972893719) (lf 5972893719)) (node (lf 12953526441) (lf 116559507521560) (lf 12953526441) (lf 12953526441)) (node (lf 15101272277) (lf 1130533258238197772) (lf 15101272277) (lf 15101272277)) (node (lf 68727329366109) (lf 9076861008551869251592) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1335443) (lf 3408159) (lf 7969930278730879074340) (lf 1335443)) (node (lf 100617059377319) (lf 138546787147806) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 1008901980485435422) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1062934734277804054) (lf 1892581) (lf 1892581))) (node (node (lf 5033271307) (lf 3342663) (lf 5033271307) (lf 5033271307)) (node (lf 61026049777679) (lf 1008913531800387648) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 9298077842039919706156) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478765) (lf 130852286480432) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 112161461502028) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 882790748243132424) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 1062963871671484496) (lf 2023543) (lf 2023543))) (node (node (lf 253979) (lf 100066497314840) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 1144013269854748696) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1130494775464869902) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186634747998) (lf 7969732108252646506510) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 936849882931986480) (lf 11074084997)) (node (lf 101166412513444) (lf 116559507521603) (lf 101166412513444) (lf 101166412513444)) (node (lf 14295801989) (lf 1008918473160097822) (lf 14295801989) (lf 14295801989)) (node (lf 7047258181) (lf 936838892849070116) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720907) (lf 3473749) (lf 86321394720907) (lf 86321394720907)) (node (lf 1369129474381430828) (lf 1135023662652096579) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436399631) (lf 9371810780636921724982) (lf 5436399631) (lf 5436399631)) (node (lf 1957999) (lf 138001058168888) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 3408255) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 1008911879311720512) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003847) (lf 1098963530357309448) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 1153059507812696152) (lf 16577650871) (lf 16577650871))) (node (node (lf 990895282651873420) (lf 138546787147800) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95509714830349899516968988) (lf 1008923970718318616) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101305037) (lf 1071941932995690510) (lf 15101305037) (lf 15101305037)) (node (lf 1729453183866994784) (lf 828743702276407316) (lf 1729453183866994784) (lf 1729453183866994784)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 936857581124190278) (lf 4764852231)) (node (lf 26941055131685) (lf 963864884029186092) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564335813) (lf 1135002774884286510) (lf 14564335813) (lf 14564335813)) (node (lf 7986815079) (lf 1130512369261789222) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 9663922200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 9372081014206750490710) (lf 14027432081) (lf 14027432081)) (node (lf 15973843152) (lf 107762542248004) (lf 15973843152) (lf 15973843152))) (node (node (lf 84022336846697872777953286) (lf 11275624592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813337) (lf 95660598870040) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 1130494775330652172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999134904) (lf 1108015258960576620) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 319523) (lf 878307490923020316) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 774711505353801756) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 891797948303196180) (lf 1040479) (lf 1040479)) (node (lf 17248821441) (lf 936831192845123606) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 7674674287159932289060) (lf 1106053)) (node (lf 125905692565637) (lf 105557613084702) (lf 125905692565637) (lf 125905692565637)) (node (lf 8657575985) (lf 116559507521566) (lf 8657575985) (lf 8657575985)) (node (lf 1153045214564942032) (lf 1130504671606538262) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 145137145552900) (lf 3522881) (lf 145137145552900) (lf 145137145552900)) (node (lf 1062944631225090188) (lf 918834390481076278) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 1144030864859971668) (lf 59928820162629) (lf 59928820162629)) (node (lf 24160051302) (lf 138001863180336) (lf 24160051302) (lf 24160051302))) (node (node (lf 79724123619464) (lf 3457387) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447573) (lf 95667175669790) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158293) (lf 698139315229851656) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 1062958374113345606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677893641) (lf 107212852920344) (lf 1677893641) (lf 1677893641)) (node (lf 516123) (lf 139649252048920) (lf 516123) (lf 516123)) (node (lf 761883) (lf 1130537656284774412) (lf 761883) (lf 761883)) (node (lf 114852675792889672658288700) (lf 828739301008605196) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 872488965) (lf 3522847) (lf 9002947946860493013028) (lf 872488965)) (node (lf 127005875314855) (lf 94569275613228) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 1135006070465789982) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1130534358420930582) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1144019866924638272) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 7084369475098456277038) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429720636300764741676) (lf 135250333057072) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638441930775) (lf 138549740568700) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834406084) (lf 1130512367248523272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 1130537660848177232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269907) (lf 107215269134360) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 918839882200645656) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 882790748645785614) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 9076536752677232869390) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 140746079141936) (lf 13221601413)) (node (lf 1400875) (lf 123156577935456) (lf 1400875) (lf 1400875)) (node (lf 6912925767) (lf 1008923970718318622) (lf 6912925767) (lf 6912925767)) (node (lf 7315693605) (lf 1062939682415673380) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3424599) (lf 112710479093899) (lf 112710479093899)) (node (lf 167130062790702) (lf 1008923977362178134) (lf 167130062790702) (lf 167130062790702)) (node (lf 5033746447) (lf 8265060184905422045248) (lf 5033746447) (lf 5033746447)) (node (lf 17114718443) (lf 1130534360702631992) (lf 17114718443) (lf 17114718443))) (node (node (lf 954862087519248530) (lf 3539327) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669463) (lf 774704900767711256) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 1153006725885853704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372058511608756486326) (lf 138004682096744) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080612377) (lf 85766403506204) (lf 2080612377) (lf 2080612377)) (node (lf 16980123837) (lf 1144037459110920216) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 1130538755930636302) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002305) (lf 738672805482364950) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 1108015258624950376) (lf 9597689991)) (node (lf 59926672416805) (lf 1144008871808360492) (lf 59926672416805) (lf 59926672416805)) (node (lf 118761216065732) (lf 918834390816620598) (lf 118761216065732) (lf 118761216065732)) (node (lf 7449927751) (lf 1130522264866586662) (lf 7449927751) (lf 7449927751))) (node (node (lf 2080497671) (lf 3408225) (lf 2080497671) (lf 2080497671)) (node (lf 64324987412517) (lf 100065222246424) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206673) (lf 137998641618964) (lf 15101206673) (lf 15101206673)) (node (lf 7986913395) (lf 1071964473856475204) (lf 7986913395) (lf 7986913395))) (node (node (lf 100065692762246) (lf 107213927612460) (lf 100065692762246) (lf 100065692762246)) (node (lf 1405158271937331252) (lf 112155286552600) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348821) (lf 1130504670935449612) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 1108016360619688046) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 1008895937198424092) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 963862689703706652) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 972862741596012564) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 747687701318516772) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 7969876235535350530084) (lf 1597573)) (node (lf 8412526037914533249156) (lf 112163272884254) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 139649252048926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942181) (lf 1130512368188047382) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3227973) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189349415) (lf 918839882200670272) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 1144052855092527228) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 138002668585008) (lf 16040960235) (lf 16040960235))) (node (node (lf 114358941237384) (lf 3244397) (lf 114358941237384) (lf 114358941237384)) (node (lf 103915996881045) (lf 117657408552990) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 738675560167014408) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549845) (lf 1098987171132375110) (lf 16980549845) (lf 16980549845))) (node (node (lf 48929945329673) (lf 11275624472) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 810743593928343576) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 698139315632504846) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 6051207674188580175886) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 8781623046772594769956) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 98967321215011) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953868503918561476612) (lf 1135007169977434142) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 3408207) (lf 24740957888523) (lf 24740957888523)) (node (lf 131404458746023) (lf 1008918477656555596) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 9371810776238875213870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 882806692436803640) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508503) (lf 918828891647868972) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 972862740790706184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 118757658525784) (lf 17114783987) (lf 17114783987))) (node (node (lf 33537050976269) (lf 116553870237720) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575925) (lf 1135012667535654936) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 936833944174329870) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099733975230) (lf 675621311187435540) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 9445615772429915291704) (lf 7231862348606289805445)) (node (lf 7181000715) (lf 139649252048931) (lf 7181000715) (lf 7181000715)) (node (lf 14430036103) (lf 1144052852273938462) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 1107975678689460260) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479126669) (lf 3227993) (lf 112710479126669) (lf 112710479126669)) (node (lf 7717969971) (lf 1135030259721961539) (lf 7717969971) (lf 7717969971)) (node (lf 12322920488879407054918) (lf 8265105220901695832128) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114718383) (lf 891820483057057819) (lf 17114718383) (lf 17114718383))) (node (node (lf 1237015) (lf 9664225304) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 918820090991050776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 698139315498287116) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001689) (lf 138005219033192) (lf 17249001689) (lf 17249001689))) (node (node (lf 6509813785) (lf 774708756574732316) (lf 6509813785) (lf 6509813785)) (node (lf 12684992669) (lf 810733698323562524) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 747682760227078164) (lf 16980353181) (lf 16980353181)) (node (lf 17249067201) (lf 9445480645749396258838) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10134610055) (lf 3211577) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 918841538044854318) (lf 59926403915789) (lf 59926403915789)) (node (lf 118761216065672) (lf 918839888374759488) (lf 118761216065672) (lf 118761216065672)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387275) (lf 3514795) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864341) (lf 123154966773784) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 138001863180315) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1107993268392067099) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959222406) (lf 100066498052150) (lf 117659959222406) (lf 117659959222406)) (node (lf 106115288719541) (lf 138546786844696) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054346977364) (lf 1130512367516958732) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2072827) (lf 1153059509691744372) (lf 2072827) (lf 2072827))) (node (node (lf 10773132750418740527108) (lf 11275624478) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114341567) (lf 7527046286976412385308) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018385) (lf 1062934734143586324) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 9445480653445977653284) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109c32c8519088515c68ad82d68adf15bc2d48570a3af140c2b651d58df6199432351cf8a36110a8e6d1cb239a05c2002c065125a229c410866f239e1cf430f862b0d2a472c489902311e620448ea901d000a064c232902e800b01940b8800501254756032803d23a9473e032866f0aaa1534811902f08ca473c80e8913007a23cc40891d58316024a8e9c3432389474644889150d21473e23286950c9e40728e6c32d1155472e33d855508b547268d680691226024c1b3c8f310210d961b283a906cd471e025810f231901160f68044a38b07bc8dc51c383de0cf411691530d2d470600d801702ed46fe00b8178a37b07bc11591bba2c6024a8dcc67300e208b2196c92310450ca619683a10651430604490c0994f0f0c1df83c1194d327664e87cd0f96327a64ecc9b0f9232720bfc5a50b3e100c3df417b82fe008c0bd51b78e92446239dc66f0c9a1bdc347890b127224b439d51b583ea015410c51b3824e054a8cec4f50b2646722e6c5cd0b1e184a06bc02901ae42428d8c94510ab249442a51af8396049c8484859913221628d6c6710d2946ae3ac9036a353096415a51a78cd208828d2c35d06ae093a8d1cb7516e20db45b951a188020d7a8cfc12702f146763f58618a3371b5427188b3128222fa845c2b50ef6422a8ccc8911229080e0f6804104fe080a8cbc12702b1210e338869503da09fc0208842a32b0e3c8c9c7ed084546460a78326a31f02cc081518d816603aa8c5c127016600ca8a2c2db073a451449e518182924602122c6890489462633086ee8c370e3c21146198c36167c30c518792ae22361ce8899111946161a3895110f324dc43c5183885e199422985d90a6a07328c0c5d9039945fe217866921fe052422941cf836a073a8bec38f083545ee05980e8a2f306e40da80e88a0b141438051779152249e49d8926a2eb02cc082426383f2098c019517395de2bb40ed8afea2e30cf4116516f87fa106a8b6c0250c8d45ae214807508b524a64918928a2d30e941db8292a2cf07dc3428646a2cb08b48b1c10b10114586125868500f609028afc091107b20f48aec93b1015456e4879159925e21928abc69322ab08ac8a9c10b1215231e47988c6a2a324e4430514f81224536453914b927220228a4c0290209451e4a188cd926e233237fc6470f061bfc2dc5145929a22128a1c3e9083145061e18794a27f17043c9513d884e110289dc939114d44e62d385b7097944de0f682028f2b1de43ca513583a62c523c9c7790f2544ce8998d1b0306345a899c19703163762898c4270c9e11025b0c1bd16c1011617d8651008a0812897c64f0d2944b61bc8845127221f2895c12702a903c624285bf094503b6076801901e144a62ea84470979449e3c085f90eaa1efa394c4ed0de51c5e39487170c8d44961e586b10f311e8e2ed87a282bb1dfc3d087a30df6197c323415782ae006c0ae442583ea013c333831b049a087a211c425073e108a3fbc0150fee1fd2352c6a50919447e043911ea2471e0439f87bf0b521c02890c94b11e943ae007800121d5447e21885670d0e118288ec4050f85446e3288202970b2e1436a8b96a233100c3de47f98cda1a5a3f9c87d11021fcc3fc892d1222445e39e861f0d2943be007800121dd445617583bca2271c9c3b8511185c60d82887c05b02b1443602d853502b1442e0148178a21324e448551078ff223842c050e7836a439a882c12702f91f0e3c087c2a2072444880c923110143fe21781f500ba00ca87ec50f0b0124ae33084b508a5051687c8694801b00340008144903f24ec40f47fd8ffa24aa87dcdd11b9e16e287cd0f7121942d647988a2828b051485a8580a1ef24ec41e50f58a861602879c129077943c6093805906420562421c91504061ffe3ff8842817706e405d50ef8c9e43b634a90af088543ae2c090b7088543a649188e0a1cf16e41d381d0a11f00a40c048c1a11e2302872c66f2165438e3448242a1c307dc122412d825a05da86fc12702ed22f645e894d11e943760a681490065436e2ea8538a17b42f45aa50d98862118286bc43121ab1a2c23050d3836a42f2868c1f70d160912867c3d50841433644f8819925e2062865c3d7084143261c78b96a17706d485d50c7929a22f248fc92f123d42d685a881e92b324bc4ac50c58efe1e8a861c93b113943063458242a17f003c00086550d6e110448f892f113d234e4a688d29007200c46048539282214a46cc8ff11b1200640088d6a15706d485550bd8bba42ee1ea81cea173228c4798840a16f227485ac93b11b941f62ee907ca157177c85547bd8f021ef2859c00f0002193c22090b18d2a42be44e893b121942b60dc8104a1570f8c0e750a990de24dc4a150a784c20b12852c0bd0d56427a851c94b127942860fc81fb0779427e1308298a13b424c20c509b840e0f64149486d928221b284cc4ff0ab5425e171909584c20f641de5093927e2252848c1cf03960f6c0ac410b92722112084c1090042042a44bc9570832201e403889692071fcc481862ca117422c3da508f924a254a846c2b52117254c42fc92510bd216e4a6885aa113049c01950878a0614ea49fc941127d20b64a6882ca10b255441ac8ff1069252e4a6894aa1070e841b0508187a2106a83fc94b129a224a83ec1b501ca0f7c0e74805900a20a20e6c1b50399) (ReplayFast.packedGroup 6 0xdf45c5814121791fd60028051085e40c43388e4f014a43548f28f95206606f449591af15d911060238429121a242c49d8939113a229c220844308b6147c28a85e9090a0ce62ce88d70ab50be68f7809682733f24948901d202e04e4811425f83ee0d748714139808e40c432786710852394472690071f1240e434a890d1216244449d89391246241444e87f5114e2204220844308b6171424285150aa6167447788ff111610441bd837d066a0ce439982f902720e740f8801504be18b2948c4730009473621491cca51f19c419f85550fe60dea7c4c0472062193c33884290d26243449d889d088614847c4528d9042242a06bc5dd01ad481e0fb9206a51723dc465c9411195473e213864f239d4a162149284a38719cc8e15287810e435a941c08921ad4a06818869523ca1934819903723aa1a7c3fc9034902319bc408527d8a4249d62138442a4b71d8c81c522783de08b290cc1ef0ce6489a86ac05721a9483e04281f706ba0912002c005200d435621790310ce246b48f28649241e40ca7c4c75b206d204648a8935222d00167c48811000a150c86a902324b63f6c2b381a5206240e4337921924bb22444098094a4334864818525b83260254818881311222454923861d0d31491e34b9030a21b019493c924724b1435681884290ce201a422d81a524b900168188f8910224a1c00290d524ea496c7ed926b1ff619cc93e884f108a224449c8915101249e47e48127225e1a5480e864d206e0c74886526b83ee49aa92dd27503264a0c7fd927d24b6211293ed0310ce610c493e928108c14a0e0fb90c106aa40e42a68b90a1ab4a1c21882510112435293cc039033e024a8a5c7672075001694384311f12204480b8255000a3f6c0439283010e40c488f90390cde435c8e18ffa800b06a4818928b1ff607dc8609279065e40e404a914b00094a2e03290310ce6459293cc687086249e2944c9231102480a943c8110aea11fa942c54b08b54a0634586831ff640d48edc1ef23b52046817858d102210c48178f8925020184941c06721aa3fea940c465203a40c493fc64f24ca1a6293ed0310112020c7fd92691f5949d6033927503ee3fea93dc1f706aa430293cc08908c149de2ce88d791ae24dc475527580ce01947fd8fdb24d70d4c86052698ce647da905c64f241319b43494811a05e3e24818902300d248243b4903724e2244c479881124d201a42148763207240c43b4903724e2242c49c88a723963f6c338845b0a86244c4798811108a049c9059265203a016c0ac838324d605f47fd807f23ee3eb2904d02f1f12408c80b92750b1a482293ac069206219c401c819d0126204c4489219922a1a5a904cf89202e068c904520b80d240c42989219203a49948d652099f9240bc7c492092046405c0348b912416164c23d8b8f0bd22e4c21b84ff0b7a1494465894111ee18343e2841308462e2a939c91311e6204404a52718c9a46b2903c689240d49be349864d206d49b61978242a4133e24818825104aa1d8c3b48389207240dc337864d0d22242c489893911e6229c408926b2046022481890390cde1934348891311e6204404a926d0abe4822936c90d12762274818864d08ca4074213803d088614847e4926500ca44147ed526ba06219bc214806908b6472c2a18fdb010a05f409392699f92499e01c81970125499601e92639226498647988110121497e85791aca3a347444095199a332204a92ec8a724b724e44048094a41710a428785312432407401e920b08854966092818902e1495e40882d311e6219a484c84f0c5a2244484491d9276247292ad19f1f91494e32c85210e1d44b619e912d012d207649c881ca4a309ec32a849f2445493e8a882d2a49b043414e82d2a49719fc0f791fd04560cbc14e8177243b00a408647dd80ea48722fbc7dd0bee185a924c41105ad22164a688850739491e4118923101d49161ff87df0841490e239901ca3ef07bc8fb524182ca116a8e6c555067e473291fc33b23f948f60fb90c08a830134053453d8a7a16842a0523b9f92405c81b832905fe2bd225bc075096d48e61e9829291cb049428d81710b02209444888e4a46f066c7e45235833640ba919c18f205d48c60cc8fc8a45f069c817521da3fa025c197921d207148b62ec81caa4570f540e45151a2a22112914c3a30585208649c8820a44f0cec116520f8972114a310c6210c3e18742aa91cb067e22b4907873ca43314c4299921920390c3e18b830f077912de8f884b7012f07bc04b5225913a146c49d88dd0b09488e34d86b6a44318ec31e8032a43f0a7408351e988520d0c8e591fd096f47a445644ab896e12ac2dc521d8ac205f290dc6090b05486632c9036a42f1cfc323521580d247c2909c54308c1484649d89050c59483e4798932a41b07dc12147fd8ffa228a496c9391259482e8ae808ea413062c7ed517183de019c04bc67d22e1025604a8001012d481e1aa8242a40b109c01e8442a40710441bd520184d20ef28aed15d113947fe01e91d8a3fb07bc33f822ca3f7116c8fcc54302f545960f781910676459404a51f7854a08aa8fac29d021947ce029912aa3e310a433d854908b547be8e8884ea3db14cc8f5c31d02b147a6479884ca3cf477c8e551e58c961a528f1c6810eae478631f86e0a3bf1a548eed13b1215476e153822aa3b3)) (q (ReplayFast.packedGroup 6 0x193c0b9901708da40bc19f816d207243ac28c91ab21210a6e0b9884e852f0a5c1d1829a8fbb1d3c3b841738fba00140b9902f1fb601cc23690228fbb00140b987dd205d05ce7ed818f20623f6c0b988a3000a01cc8118621207215343378467203a193c875868f0a32244481b892311c246ba0b9cfdb031e3f6c00288a30c4240e42a6824b03ee04e4860832f00f61a2c120903108ce40744728fc9009a029c337864f11ae3eb40e98173104620944918891122224d481a48d7827210c400288a300f607dc7ed903101fe00cc091868f251a05c2451cfdb1ff6235c4518fad206201c409c800508ce4074327867303de401c1529156914701c409c9031000a119c80e864f0ce601f44518fc9122a40bc0f78693121a242c49d8939113a2114115829d021a443e002804d2062193c213802901663e5402184438886476428791eb206d228e0388139000a119c80e8915205e40c481988a311e6244c884c64f220719cc3494f8980fa4362499c59d073a3e244774915800a01c43ee48d79fb63fec038884f9fb604e40029031202e235c7fd81ef0ce60cec8dc884f1122245489784672039238e209837b22061a6246bd031202e235c8178fdb032a0014884866f0a9a0cfc3f9881106f22244178882524b205c47e48123009a0564287858111c2238c49188f3122224cc88b5109a07240c409c800508ce407432788d7205e405c3458fdb032a42443ac90370d32235c81785191fb60654002813900fa10c4488892311c243569098580a123405c803902f2076104c30c84230c122ef2819c047239d24ae33791ef23a5235e00287dd88da04e609c87dd205e48dc00290d51fb640c4727804d024e235c324864d0c96193c81b9033203a14d4217815508a624ac25c909091af43547ed8127000a01e4818902311ae438e33890e3221246b286ac7dd205e063c09c47dda00e1f743b19039000a40c481191fb11ae07bc3388691121624e442291d304563f6c152807924963eb2453c1ef0ce210a48d6890b1272211445392410459425e20090968fbb235c80b813920461f74918482990520e747c4c8ff1115235e7fd813911ae3f2490d8f8921a940d600286212072092c818903520761d9c93750d5800a01ec919910f1fb540d6002807b03ee40c486a868f206a187c342926d0e79090e125807b03ee458434282bb057e090a90dc139202e48bc80b8fc923f6001403d81392062408c3388429235a242c49c88a708b6150c91a921b207148d681890230ce210a48fd91ad121624e4453845b0a86001403d91cb233e3f6a90dd11d031a3f6a88ec1272239479e178815891af3fec09c9031204619c446b91e7115a23cc4899235206247ec34751e7800a188481c9031204619c4214845b2396150c7ed91cd86a605ea46bc1390332405a310c07b0496481a122c891109d04e68189023048a40bc338842911ae408c8188621000a04e43388079024e438c49c890b0d2d438e0f78429108a229c116845b065e150c0be4621800a3fec03d90312046091481786710c42092c90390390a9247c445688f3122624cc3478005049601ec90390392062187c326873d206e0cbc871510f86a6437a310d023048a40bc09c9017239a3f6c81886710852152c22d88ad11e6244c0fb910f0ff244bc8d68031206a40743108685250240e28e6d02f2046049c8e688ad11e6244c887d0310ce244bc8d6927123ca1fe480e8649206e40cc81a842f0a6a1a7c887871522cd4736002807b206219c4214845b23e2150c81c911d86ba05f2122c139048a408a85ec48b0981090e121834d07790916002804d048a3fec3ee9017223a3f6c03c81270b1a1644882838302b11f768fd8005206219c434a890b1272211490c8fdb00f2049c3ee4245a3f600148188671085201ec122824b240e42f481c91e71fb509168039017239a3f6c002807b03ee47ec818867108521a54485890f122224e44978923114e219444091cb20721d7c81d841306f60cbc1229203853a0b5a8e6c00500f6401c8fd90310ce2473434a51fb800a40c43279242a39b40c409386710852242c48889391246229c440845b0a8605f41979202a2ab07bc3fc82a722a943b60de80c88273408c87681391f92473481c87610eba40ec81b851d206219c434b8911124623843048584a39b15248f888a71272236c2c0851d206e46be3b3921b2075452e0f782a722ad43b681790231f92452c81b800508e64074818864d0ce210a4023852121d9452e3b48138a23b47a492d50e3800a092c03d9207207207dc81882430d0a40d48a590d58f521a3c30f87389f13408c002824b00f6481c81c90310ce210a485e8fdb1f12472a85ed0310ce210a41a9817b0a86116c7c4c8ad11e6244c3b4926e9ca3193434747f5800a092c3fa4e4d8bf244723fac00508e640743b48591206e14845c74139a04604e481790170fea3fec25b90391c9a39443ac903b0c3218245c94e51a02e3f2481b832905fe2e1a726c7f5049d241634f86468feb40c433884290fea235e7ed854b08b622b44798913248d1fd67e490170fea40e4818867108520d74923890b1272229c8fd4883808e44bc85791ce8feb00142a491f1115a229c47989391226220c46d85810a1e147428d9037203a1994217805108a61fd47ed812523991fd628787f5200e143c727841121aa) (q (ReplayFast.packedGroup 6 0x443e32c9274a1d742bc21e50d18a96434286ac68f1f6e242c89d88e0a1a31d8c7d750c1a012153480850918c9e23f2841c75f0de540ee2678ff8a0730f540e65037a3ba1a6281ac5dd039540c630e913ca05f152c2a6902ca047227444f501d8c9e0be280bd0e90c0e160a803c90b0d331a6430e86969ff7242c3474fdb8c0e40927e4c4d3099e40aa7d6ce491c9616e27cac1d31fb9393e24c913c92b7454c897494da25e193c023890d218649d24a0c06d24d124ee339822a9273231c4894937a1061072498c499226124be3268698924b048c3fb4923819e00ca48dc32f0ead246626784cd1f65245e3428240922b193c8d64907977a2df40ec8b6491ff019c8de48fd8ce6452a479c67322a923c6339869685f319cc17c48ef80ce44b2476c05d22fd23ae031926891d3019c8fb48e7885e4752472c07523d1238621491ca91bb01d491f48d783da446a44cc779224903c627480f08f371de43cd420183da08020ffc1ed03fd08160f68204838306b40e0443d884e10f221fc427087d1116213844483ab06bc0ea422783de089a22dc42908b508ae0f7822a845307bc11447b18ef61ec23dbc77b0f6d1ece3bd87b28f5f1dec3d747978ef21e5a3ccc7790f311ed63bd87b4906f226441b482b913220aa434c8ff10d1234647f88fc917323fc468489191fe22e2409c89110251fee47987fa915b23cc456481b91e6206a445c925111502c649280b0916f249445b486f926e21ba432c94110c91fc64a087f0916725044594881929a220243ac94d10e92316491895a9147248c49843cf925e0f3a44ec92f1189205e49d881685c324e417040159272005234ec91b0d39223e48c869c9117245c34e462d920e18b22cec8f10b392226475859c910f23b42ce488191ce1672434c8ef0b392196474859c879f223c1e7439d91160e7240ac88907391fc6443839c85c321a417040b1902a02c200ac7f100291fee3fd8014909f06d4916484580ea47f23fac1f5234d1fce0fb91608a0b1e0c28242038cae080a352c4330d491e8e3bf87a2826306dc09847018f061c02135c1f904d51eee3c087ba8f7f1e043df47c18f021f02120c1f7048108fe0fb823e891b10cc24641c9836a07220e5c1b5039507460da81d0844307d4110421f83ea087a10dc1f5043508760fa821c847b07dc11e4453885e114a354c7850d511e863bf87a08f3f1dfc3cf479d8efe1e72177c1fb05dd08660fa82188f4b1dfc3d2425f810a097a230c403224d0a6e04490d082e701bc03a8fa282db0ec41d58360827305cc811813900ea3fec002816d00f221143f9901706a6437c7e4829b03361634817429b82e6408c09c806f1f5a0014230810f1f2a05b403a8ffb0fe6405c1a980790536437c7e481bd02ee04bc422825f1c9e1fd45aa85690b3e072a3f9c00502da01e442781270fe60cbc0bb47f382da213c093800502e6408c09c8461200e104403a8ffb108a150c05080790536097c81c90310ce21fcc1bb837b05e2069c0ac8587205d213e0028173204604e40378fad08c2401c208810f1f2a0a6c7278fc9037a06645c5922b16a921160b990230272001414d80751ff605b403c884502f60d4c80b819924a9211622c8b9088c305cc002816d00f20a6c053805108ee1634230429b8536163400280a502e6408c09c80751ff6092c80b902f034e401c80b841123262be2411c22f02110a6e00280a502e6408c09c80751ff60014803824b202e05b40378fad082240c4338807910460a6c81791fb08e646b480e890f122243bc49789230a1e2194440884502fa00a49018106908b05cc811813900ea3fec00290070496405c208816d00de3eb403c832f045e0ddc1bd810705e2066401481591f91208e00c801b020e08bc0be446182e6408c09c80751ff600140b68079014e006c026817d1f920d4c80b819915e10a6e0b99023027201d47fd816d000a092c80b9007014a01e40d3841115fa2be42a48423207244743ac923a82e705cc002816d0536209480b846d245d110e17891b2853740c40028467203a11b48178ffb0ce607bc0b68079110644bc7e4890d121624ec49c889d108a0a6c80b84430002010c1158f95053a401c1528fad021e443c083429b800a11b481781a702e700140b6846d205e05cc7fd8825202e208c093804d0d160a6c8188467203a193c2188079223e118481c85430cde1a543f9891106f2248c17888e121fa0562412c24b24d5208e002846d205e05cc7fd868b2062119c80e843102da01e47e4851b2066227449d88dd21a905ce818867305360014233901d0c9e11b4817816d223e40e40b9804d024e208c412854321d6143c28c8159206e0bc418e90170fe60de2412c16d000a01e48cf4823a062193c116444382da049c002804d2062193c213844282e740c4339800508ce4074327846d205e05cc7e4422d8ce607bc8f7822c853740c40028467203a11b4817816d00f20cbc88f90390cde220c86f8fc882e742c4819416d9fb605cc80b818d206205cc80b800511463f6c14d806b1f5a01cc811868b200e10c403d846d08ce40bc80e864f02da238c81d84610a8643ac287851b0a323f2481b804d104602943ac90390cde1fcc1bc82f122920562411c68b086201ec0fb90c10482029c200874f01fe0d8c174803282db40c47ed829b00e6408c0028467203a) (ReplayFast.packedGroup 6 0xa5c0ca827515e53eae334821e8f63461c3d84fa98cd208727d3d10711553e8e03c80a69f3f119c3e74f9d9b5641c27c9c6510289392e2678fbc9b57133c8394da9899e41c26d2d0d72095256602486510d26243486190f7227a44dc247826d238d24664418fd291c7194434a47f38ce6238c3f98917821e029a471c04b0fe702c47cd47cfa0da3ef434b90588f17410c351c04924ea081428791e68d2f19cc3c5457fa25e41b2262c06724f112fe25f85a3098915c60858381108a00a488d4495808e40821c0c67f00ea042c90f822a865b1b2437743178c9e497c49842df85821a1487042438582245a0e1c19506f502c6327901a815301cc9424003800602c409c82df1f5602a47cf8073070212547d7854b0ae218847db88e111560cb448c8dab1b4e01ec3428243241a0cbc92c8f9d009a0c5c053811d031e070c0b8812302a515c600182df1f5602a47cf84951f5e152c05883811f4e06545c844958162000c16f8fab01523e7c03984731f623ea4338864f092a3e9c31090d4892b000c09c80b105be3eac05483811f3e24640c68fb108e63ea4327807b0d0a48347d2832f0822238c9478fb90ebe3eda1c0cf9f00e6092c0528fb11f4e3e9433886991216244489d910108b606342088aef02d60dea1adc6f723b21cf445188a08153000c16f8fab016201ec09c80a904be3edc33d835b1f5e11cc7d88fa90c9e0e043428241241a3e9414e83531f4e10442b8868e8703000c09c82df12323eaa1adc25f1f6e152403d89190d0a48341a98fa7034e2e42054c00305be3eac058807b0272092c0518fb11f4e3e942088699121e24448ac910121d20b5c14e920f1f6e02a47d7835b0d0a4384197837b06ee06641788f9d024e16440ac435b923204e2144c2890d461a5a1acc68f0e7a228c488426984d2191a001d117000505ce29a84528153069c30385490b05000e2bf87cf092a05cc1c08e4b1c9204e432780b100f60d641258621205a19bc347890d1216430c40e882112623e4c025835b0d0a1fcc121920d053a0cbc1a98fd900d6074c07e80a900060044898816f091e125c0c190291f8e0a440e180ee86b73f2409c43599c96392403d90150d321044486890f1222430c8ac910112620b5c16c8f93053a0aa4136804b20561a14870832f06f60ddc0c6819905e23f647e391b306b60d640e183bd124b1a9c34bc0b504d50e0609c80b100f60e022bfc0b102720b7c2ba8fdb0afe01ec34b86211f921a1490683531fb2074c0c7902f16f51a5e80e90148aff092c0529015034e467457f4495a04e11b481e438188da404a0b9c0b100f605ca16fc0b100f6435a0b9d0d7200902c62bf8fa302720e047d98fab02e60b7c7d78fb31f563e947d884731f5219fc897890b2276132c263810b04560a7c913845b121a430c498890f113a1a5c275849501611ee61ff842081633ec42398fa90c9e10a40f78da51b52164c2c88b351726324c04d8165087613fc7cf888721c602c449246978c163ee43b5875f1f4e470c7db42df827215fc7d18fa51f663eac0b984c7099a24642658fb10c0e19fc0f78697121a242c487810b22762564913822b23e20cbc14e829f05463edc16f91e31f4e1e9c3dc84110fa23ee27d9cfa508da01f42338faf1f623ea4339912f121a242c861810b20663e7486c86870d063edc7d991d3054e3e7c89382288aff445c2bf492b8caa02ac021827b0196433489e457f827215fc7fc807d1ff9181629b81588aff15fc822903e8aff15fc1c08139204a01f423390410aea24ac3029154a08301e4233815f0aea04e48aa90408aff04e4812807d08ce15fa822c46d204940fe8049157207940968029157204d407e24b91308f9f407c23687cea03f4094233901ea077146c0c48580a043146c21f501d834e46745c9501ba16224c280cc0712431404e26990d90d0640fa7eec31d0a6d3ed6486868e9f2b4894819492b9fba3e54495495b8d064362495c18f16d515fe03684d3208243643438683208a408480e9018870304e48a5824f027215fc1c047cf88e6406a2bfc57f20763e8c7d580710ce6239434c8fb7121644ec868845a8aff027423684670f9e3e8c7d78fa900e219cc327912f125608b44888fb721d21d743b08fb51f7214642bf47cf9ffa1816035867322ae4024801864f225e24ac1168911202243a43ae900f0a321d84809857f8c0a16140b2857e87030e0409c478b92b625021c0c24f013a0e0481d8da91b4a3e7c7d18fa51f5607bc339842902e61a64479890d1216243c861810b22762564422822b08b60cbc14e829f0546131c265910502fa3e7409182df1f5e11cc7d48931008e25343fb851f09fe02c444342df865e116c7d984291b4a36a48f885451f6e478c3ae87a70f723ed47dc864d0c0a1f3c3c4878d0f1621a41ce888f05be484281dd03b22ae133c8024381813a028c236846722c23e7c7d18faf1f5219cc32788831f3a049c882832f070208b40ac850f21dd45867fe9155a2ae40248aa9002a2af401c4a051558ce601b4327912f110608b4485832f021625047eb91051f89452e7d884cf204e3ec404e90409767065419f854d17654526861912d921a1a62893c32f22093ff626990d90d063ff2892c69f11cd44764898698a00f042c803504189a643643419040a2370cbc0be4931808624c288bc4cf0271)))) (q (q (ReplayFast.packedGroup 6 0x410c2ec866908a515fe83c90770cda00fc7c780692036116c26c84d51c9641cc05980bd1ed63dbc2bf907508de41b432790b12043193c80a457f807e3e3c034907920ee19b40d280a901263fd4404836700fe049c4898381209607dc019842f0afd4076237906ca037392c839803f1f1e01a483c90770cda22bc45688131226406c04981a30316065c0d290631fea3f4c83a812723da394483d501ba0ee00fc7c7803b007a00e4821906d1fa619a425884530a6a49c483d5015a4ea44f42e284ff094a22dc443501384ea0b4a7fec1711ff3150c86c4fdb8cf2476a7ecc319043d3f2633c88e89f6319e401b8fb09f8f06940494e4f8cba393a7dcc07f07012bde28d8af69f6f069483a4fb38cf2019c7d8c2af1f5f02447cfd1630455392e26690789b5349f483d48398d16090240fc03f03163e3a3f9c4dd1f790a2e18a828a807f00fc41c87f30ce241da3f9d07720b2207c3f9807b00ee412c7de91ef12811fce40f8da9007e11d4239907320da1a4c3f9890b2096042c03a84cf04563ef414e810f231d36a67cd803f08e641b4236847520e241cc18b907696c305144ac4af380ee043c05983808fe702c43f94959808209d489b4919808e0bec102487f80e20cec913483988da41c240fc03f0c9e11cc83647f39f3619c403d84cd099e41e47de89590486092482144bf919a22221bac667043d07ae87c86988287012425f8204807f3dc47b681eb2086013c01f807d02860dd4825923d0fe61a2c1209097043a199c3b8803f02861fcc1ba904b070648f23f9c3752096416483b803f028601f40f59043009e086410f826d0c5e09043e7c29d0a7b0b4c205d15b0d310dd601f846720ee050c3f987ce8403167c2b64143814a080201fd07103d6410c027820120ea029401f906d06ea41cc08981151f7a3e6c83b80430156193c0a1821d0cce41ec92f91d8828719c48368f9b008607ac821804f20ea09b40a1821f0cce41ec8ec889b113e44ec40c80a9018e3fd40dd81bd23663f4a0a1cf9b20da07ac821907507b20a641d5840b084a0c6483d8fd30a7a0724290814288174164831841b034e10445c54375a0e200fc27384768287066c5b0403f88e241cc01f83751f7900fe83b867108e241cc0f59043009e08040528669043a087c1ec842f013641d40878f9b0532098c34c81230c0e2434485890f103e44ec44e80a909d63fd4247812708a63f4c287819b037a00fc0a141eb840241640f5840b021e3e6c020827508ce41c483b86510bff12fc46b440b881641cc23881ea897f43dc48691ac88173ef40f5837588ce36a20f5c1eb1fea41d42059073031e0dd2205c1eb1fea07f4100907520b204547cd829704ea063c0528b8286eb07ac7fa820106ea043c7de81d3014a2daa1bac4e720da07f482c8f9b052e12fc13a8499173507ae836820120ea416403c840b0bfe3e6c08781151f7a41cc303891920c610440d38af3107221fc0f581bb1c960dd47e94e4b8092197435182fb1b4b22943ff820486eb46cc86f82f1065e0dd2579c0490cba430c87b86a324ea08147e9850f05e2465a48cd06d1232412c412c82508ed246682c869720ed07ae20881a703d517fe82c840b00921974100907504ea44dc41f8841103242d43519275227a3f4c2878499225641cc0dd8113018e02ac7de440b83fa080483a9059009a012c04f8fd31f360a5c13a819b1705080683a840b0bfe41c46d2820120ed1e2e0de8b088d47146c93a4201a08601e482c86710ca21e2c48c90631f461a54127890d03ee430c87b80451fa6049c351906d085e11c4019907304020bc417e81590a6a41ea100c20104ea3e6c0598e4a8f17416401a8051009a012c3c5906c923319447d1824b209601d4338807915e6438c8368127123136962ff9071081641d483b804f1f463694124904a9b4b01e403a8da51fa6049c8718af30c9e41b26d2c671110641b4579c0750ce201e42389073099e1a647de890b227615c42a1845a8bff41d482c85ff006a0144027804d009641b4821878b9fa63e6c28d860184ea2bda2ffc40b20ea17fc7de843100f21804825846708d641b483b90730c9e19cc34980b1121a3e6c86180b312b240cc8218fd303ea4222300c1f7086201e4233846b20da41dc8398699121a430c81989311fa6462c7cd45ff881601e483a80f308ce41b483b864f1f3e412c34c890d218643dc8198fd3024e029c124878a881b143c0ac440ba0ee41d45798faf20e23694339904b0cda3ec48318ff5032a416423590730de61dc43f687eb0fc21f643e2870315f22bfc5808b03081610342ff86010f36428c3da4fb19f7a3fd4125913485170a2c10c4da59f5e41c403e8af31f62150c7cf8da49f633ebc8388af31f623e7c8254fb19f5e41c47fa8af31f7a41d489a846720da193c23590730496092489790632086243448881950092430c874858309d244f27d7caf320ea3fd42a58fbd00d641dc338845b115a244c725907308e215fa3f9c07708ce11ac83690770fe641ca579caf31f3601dc8ba41c38822070a57bc65d226e42e493a4af3817a2bcc57b907108ce11ac8369073097e12645974af7a0ea3fd457984550a9615bc5994af3a0ea3fd482c8af320962bdc831824d208641dc02082750ca219cc0a288d695ef0dac0ca833b06ca2bda579c0bd20b2092c12490632086) (ReplayFast.packedGroup 6 0x163451f8fd30d4a41ec01f8f8f088208fc121904b20ee1934339805920ea1a5448690c323fe41b4334821f06321dc251fd161002241c4220868321b228fc8369077007e3e3c01c8441047e090c82580670ce6193c6d490750abe3fd40c290249b5300e493c915d239d28fe8b0801120e21104341823f21b2150c01f8f8f0486412c033846308ca41cc83a819f24f2405c4074011802241da40fc521221d004601f8f8f103e3ef40088fd300b21a9418c907b043e19348bd40119f7a207c220823f0486412c33f8429007e3e3c03380390126202c404913b08b6004418d907b0c9a4722008c5e9007e3e3c01c90c31b52110411f82432096019c07986cf1ed63dbc10f805d00aa41b47cd864f24ea24c451f84ff002212227dec81f088208fc121904b0cfe458401f8f8f00ce3ef48c38fd30072024c47f8809053a042c89d884508b60cbc2a1908f021a08fa8c3d161047e00fc7c786a5024e41ec32691c9007a00dc8368f9b016643fa40fc03f1f1e207c8bfc1a320c5207e01f8f8f103e0c640cb8fd2903f207c7fa917f2037406c7e9517fa2c200fc7c78441047e090c825806700b2049c10f864921c5458601f8f8f047e01fc7fa818b047e01fc041907120ee3ef422082432096458401f8f8f047e020c8389077002e087c324917b8cd241b48b1c03d2391458601f8f8f0cfe019c18c831b1fa641ec01c864d2049456e48986928913430c03381ef007a193c3fb9275227a12242e284e32297200c4434fbd888208fc121904b0cfe3fd401f8f8f00ce459483142438102090a7cec86b061108fe01f8f8f1f7a018c7ce906d007a02441b38913047e44bc83b423f847e412c3399076a23b0f5420d4f9d847e412c01f8f8f1f7a018c7b58f6f229641dc7ce9043222f00ec04882ad8ca200ec33980631016202487b810b11ae0814475893b244e0b6c1e282ab055a2146442885105053e7688b911d20ea14c48a58f9b1f7a0c3423284b11f39447688e803f1f1e45560d28094a29708fc825803f1f1e3ef483b8673205e202408588e920b1449e01c86a283ff0bec0ff511d9012042c82c823f20963ef44a09076a22f3f4c83b911720b1446e2af90d8a22f08fc825803f1f1e00e47de8063203b25047b8d26110991bf608f80ec85df1bf41774daba512203a51fd0c3007e3e3c01b8da9102e086c10f826d00ba031c83684270c9e49d40a08137147e1fda6d4c6490cd2199c6d4906c91db02141a9920c8d4b01643338321043d0afe46a8556847f00fc7c78fbd00c608fc83b82bf11da41c4352846f1b5523b615f84650d4b41d481f803f1f1e024404a803b035223b4821434f806e0c521a6c65112b10c36334805d08a50afe01f8f8f24fe41b215dc0b70d4908fe7de905920ee08fc01f8f8f034600fc1438f8e85170644143d03f012908fe01f8f8f08821a140318f711eda418c143823f247a483415f82bb20e2008c00b808521a23fd4821901d077a0c341778633043d0a1e831803f1f1e11040318f711eda0d3c1a68287053a0aec1de828b006a43e601f83151f1d0a2e831803f1f1e018c145904300760c5681f8090851700fc7c7828b062a3e6c10c902f04da495a86ad15905a5407601f8f8f00c64344821828b203a3e6a868c67121a10a1e1a98ff5069a0d3c2208685007e3e3c03182410042005c04490710ce20a1c82190d18076433632884d8850f3dc47b690cd203a3e6c1458286a03b19c401f8f8f205e20241b384cf2276244c83980a9225e407483a50cd8432087418a863120f309ac1de50458d4e09aa820c03d012540fe1b3911c96c319443368b60a07b4744817c0372057018c0485021824e0c640ac4441a05611027dbc24724d511062208f9b20f241dc336803f1f1e40bc034809520e2408483980b120da11947db502f807e3e3c2208f9b205b00dc048502ba0f2392c83b502980ca00dc9315027806e19b426cd1d10121110683c90770cda00fc7c784d92086194422092730d2540968e880928fe7123c89e4441a0ee1364821865120f219b422091d10fe511062209071007e3e3c03280671fea412c0d290750abe4a1a3f9c7f3007e02447c75021807e3e3c0d2846920e9406e01f81971f1d136626c8fd320f241dc01f8f8f032e0254725c36712261fe2476c24720c5136602a81f50fe61104838843120f241dc336803f1f1e23b47de80b3010600cc0938ff500ca02441b389131c9644bc349906d0c9a136483d4e4b888241c44768fbd010645d2476c0550fe6416401f8f8f00c641e483b866d05520244406836722b2244c169912f0d2609b4836864d0fea0c8483d47f3888241c401f8f8f007a41b401d904308c641cc01c8fd320f2134c7de80b3010643fc0938ff50fe641e43fc9076850f0a1c1de47f3807e3e3c01e906d12260d9c04a819308ca41d226cc6690a6a0c8422980e10441110683c844109ba13347de811120e5110601f8f8f00d241e483b866d1ed63dbc26c803500ae014c8368fd30c9e1a4c4a689130a360d9c220857f830a024a26cd0790fe641e483b866d007e3e3c0598e4b20e6406c26c803b007a00e4821906d1fa612c48bd846f11da41d403f80a91fe9136683c803f1f1e01a483b866d2036136426a845b1c9641cc05e8f6b1ede15fc7e981970126202c86190f7204241b4258917b231a09b41ef88d7039a)) (q (ReplayFast.packedGroup 6 0x4bd603480908bff169c2db842f098610c497982770cae29b497a8d791afa01242ff8d88a5eb10bc020849f1dde09dc218842f1dc2195c2ff52f38c6a10c421792f304f629b424f849b1dca13e44bb52f3836e06d46bc8d7d1ad2195410e8247049235d46878d89007a01a43388693121a244c861836724ea024c287819d02aa357a978cd911b1a192c1d283b7053235c40db83ad037235b416282a725da09dc6b481f5006610c46be92ef80ea23f2976c1b7037229945318032a5d709dc6b45261837206dc87f8d790cda07dc9748033086218d46be821d04921a4c6878913007a01a493052e9837206dc87f8d79009e01646878d5f129a1a4c29089131b2a0d9c3338095033a35d4123821aa5cf13e48564235846a094a7d3c5491f4e47c210dc31b04351b0612881f50066084432346bb8d761b0432352e58fc20f8c2ef92c7218a1c4439552e38e96117436e82330d194b860fc81f705854b7e855805325514b760f381e915d94b6e2f2877b035a170c43252d986424afa96bc267059110ce2178433097549f62df927c8e571afc35c86468e331c643958646a5ab17842f28ce2a30742ac2ef83e3039a014c22991830d7e1e92969c5e50bce312a586cb0d03b62c72968c1e113394b3e4cc81e1138d4b362ec87e30e3e4b1a965c22f058d451e2e387090f36451c96252c98132047a963c3e30f414b1627f85790a4d4a462ef9290a553177c95452bb87820b3495d52c38bbe0f8c3f087a0a583177c1f187e121894afe3338220a57b1014165c7470bf21efa163c2cb07560b1a44cc5bf23d6226295dc25905054ae60d785f1090a220428a84a6a56f08bc1b252b58dbe4ac2959c22f02da0b12958c4050f814abe4a887b2a55b037c85552ab8fc61862954c3e30399072e06f81caa54f0444164508d8daa42343db41318a1604c2952c7e5083d4a8e1eb90c48b9f17cc1fc87370b9d4a86040823ca53f096407d82b4a4db49b44a1508587f217cc3da482b8cc608721e4c3c920ea1c244158949252517de2e487988b9f05ac3db908503a90bd63a487be83830bd40e044f189e2173c2fb529d87aa04cc0e4529b8cce198c3d250d381be434a3d1c6c50f4522e6184886b10e6221445c85990a4d4a661eb83ff252f1f5c21052958bae0f5c3f49088a5271ac42e4879aa5230f8c862528f8b9222621ccc39904de0c1a946c70924654a263338770a50f1f6436f91b6a50304cc292527d890a1292937c6cf0f6949b64668526a4d71fec31652698d861af4323525b87da1eca92cc7ed22f5495e274860ca4ab0f1c3848796a49741c42ad52478fca108a921c54b09c1490606d80d1006548fe0af8364a47741b425052198fd6486291bc485094148d616d9233878e42a43cb52318dbe10141628081059148be4a587b4a45b1f9c90c51db8be2476a915c663043d48961038324a43f0f4c840521d81ba42aa90dc0dd0391486627d8618a42712142715203810200ca8fec077021947ee36390c4a3db1fb421051eb928e47a6468860ca3bb1b240708298a3b703ec0ea51d5810e437a8e5c3fb070e106a8ded1b1050146e61fd91af870e107a460c5ef090a23028d5c6ab0531469e36a87b4a15342a418448c18f6a2304271518f829e07328bdc38b0845453639087a0a1f317d42c58614a1131c7c3d0508187fa108283dc7370f6541de16d8884a0eb0f142e280c502820702838c8d912a941b64488946a0c722dc29b84370941416606e81cea0970fec1bf9080a087016410c5025845e0b0a7fac0670cfe024c8a6845a9fa719744ac4fbd809e08727cdc063011924660ce89191f1f20f404a4f6f8a86406a6d5c07f2111110609390fe847f19fc11540e589fe24ca01fd15f12b1004611f8441007e3e3c7de90430022019403380691fea412c8388fb705820a6c8319059065e3dbc6d58094802341dc01f8f8f00223f4c01c90f880230044838803f1f1e03947cd803722f503967de904300b241dc11f8083086207d401f8f8f016600cc0938ff501ca41b423290750d32064c93940e59f7a410c02c81f5086208fc04180b30066049c7fa9077007e3e3c01e903f2049004683b803f1f1e19c48bd8035007a00e401b906d1fa63e6c07290770ce200fc7c7917b006a00f483680391fa600dc7cd907b08b6242c489810b06ce004404a507ba0ee19c4456891301cb3ef4821866920ee394483d83210a6a0394186518786ce244c72840e5844203940ab5045a08a0ef28bfc08105bd45ee87c9076a03701fc90e81808023150c7de9043002200fc7c7917b230e3fd480d824722fd406e8258845065e441480d5187802200fc7c7819102ca418c4228247209545ee11f808100fe412c7fa816510894586328803b1016202487b810b11ae081449d83c504b22052887c03b22be0d327dec03f1f1e3ef4838806921a241da7dec1fd002208fc220803f01063ef47cd80b304a241ce160810ca04b00fc7c7901780ca02427ded077088208fc041803f1f1e00ec0fe801120b20d3412a825110820b7c1b38353012201947fa4f6f847e020c220868321b200fc7c781a9032241d42af8ff4902b19cc033893b244e0b6c1f782b510be2052008c03f1f1e110411f82432096019c0089043007602441b3891320ee238e33988e29ed7024451fc367122646b2008d16108820044838868321b2) (q (ReplayFast.packedGroup 6 0x27c59f46c1876e0eb408182c5053a030c01a878b25d61b0432b8a07a26e278686a883e8f170edc1d68103058a030c1d2829900b20a7401a878b140e2782536c3532381281e0dc81b721fe0244406915905a609ec6bc865524c236224f0c29d1b2209ec29e8f548f1706e40db90ff0f160254405880d2186456403482d304f635e46af8d7d0caa449c89e8d8508d2456a3c5c06500d206e40db90ff0f1627840bc8177140e0d4c6f7819d1d85281e03289e11f6e281c2af819d035237da4f0c69b1aca278470c4a078d3635d475f89e184f6127c85f478b80ca01a47018f1b1c6a06747db8ed48d834bac6b48e5b05a6218c433891d06ce4944723805b1bba025426cc1b7033a06147228e0d09270d4c0bb41038186124c97586c102061e2c68f84d913c238fa26cc49302061e2c68f83a5076e0a6406186c125d600d450384d914da4382544d15908220b62536c0351a3e095472a83531c1a0194048866d0c96474226cc66b0d16392472a80690c961362503c1b918c20aa40868da68f17281c06184930d824bac101883f123e45644f29251020606e43c5810d1b6d1e2e97580c300b606e408683a5076e0a640da8d9f022e1e2a503c0c309261b049758a069473019c7ed4a079ad2195c01a913721ee24349048d888207030c24986c125d6040c6b4865700a21a6c01a9137107e247c8ac86b722b6281c4f28d5a940f06e497b41038b4e16dc061805109860e941db829909261b0434d92eb0372040c32b8203107e247c8ac92510d6e456c4f292f71b6d279615482d2820701440dc8e47093e328463182a9013e040c6d346c19cb6195c6c88035040621041b390b50d82014402d8d4b1c0616dc2d785a70b6606e40cb8f9b1243043487d46c19b2200d477b84e3893e44f2249c0c3074a0edc14c85b7036e06d42d381b921fe016426184931dee3644701849f04f606f45ff44938b4e16dc0dc81b721fe130c0618059009e0e941db829909c61b046bc8d0f1abe19542498d6d048219ac9748d888d8306e413d86c1093e3284490810d2609248665085af075a090434487c30daa32c2360c27b1a5e1b0473482410d163b8477780690c96409a360c2a718c1138e02c804f037206dc87f803509c609ec3608d2f1bd6248473489e1854e19e4033897785a645441154921837206dc87f82471d7e3bbc0ce866d24e64792360c49f0caa13ee9288921216a44f2271c059009e06e40db90ff1af2343c6af8655092635b46c4866d25d1124e0dc82a70cf2019c11588472186449c6c2810d1ab613742698d7d08d23602061c3a5076e0a642db81b70b4e06e424980c303ea07f487f85ff260600cc2618a6d09c609ec97992f11b11138e21885a70b6e130c1db81b5075a36347b18ef31e2e138c1628e7d054e29fc06289e489c719dc02182491a8e3d4403492f88187124c1d283b7053206dc1d681b909c62a249758a6b0d820b140fb8033085e030c8ad81b513c2281c4bb84fb03b629d2061d2eb036a27846c68e57018628e2360d2eb036e06e497693070d823d8c72b82a7008239f40fb8a3900651b0697681b9021a06dc0dc930503ee00cc21786c0a60f4bb40dc8d91055204346ad52eba60e4bac6c64a8989c6124c1d283b7053216dc0db83ad0b4e06e4261842f006607dc1628645260a4bb49838a891b194c1e13a827b1cad4c1698282a9054a3a02982c5b70b5e169c2d98dad054e43ea322c1b90219138e24983a5076e0a642db81b7075a169c0dc8eab1ae23abc720864504fe130c217803303ee0b1473192ed055e04346d84493874a0edc14c85b7036e169c0dc84931d5635c49818e4104fe1914261842f006607dc5018e63146e138c1018e99107619fc03a810b04560a7408680fb1b611916720827f036e06e4535849b093e3a7474a842f006607dc32253039ae23aac1d283b7053216dc0db85a7037207d487f85ff0066130c74a8431093e19540218e99130e44f405288a51a4a204c97a52fd9cd20a946db4a899ada356c6b482a504ee4bb22ffc1b703724bf2249c493074a0edc14c85ff036e06e4536827704f635a40fa90ff006610c431a8d7d043a2a246c084cf1ab642b4052847a951309ec2188d7d037206dc13b8d6921fe35e42d385b7098635b41db83ad26060b0c6ad8a89054a1ac453f530380ea19fc31e8d0f260300f497f4a899ada0edc1d283ad0b4e0b0c6ad82a50dce431454452ff8372043414e8faea5fb08740fa8635006529b61d283b705322992535c1b7037229ac5368032a2b7456c24d84971af1456e6c0849f1dc929960db81b5037226a65328033140e27840eb89a894cb06d450189df03ae2692360ca6d140e03ec6db849f1ab519162388251146d18f608990ac89270e941db82990bfe06dc0dc8d8d092600cc0fa8e5704ea28dc1d283b70532190c31e8645036e06e44b980a50d81138e233825089270e941db82990bfe36343678f511cfa10c478b80750cfe10bc77980431a0e0edc0d581b5075a193c8ad90b5115a49d489e893108b6171424984ff0bd2219445f84e301e60a9416189e5018a29928adc67f22b54bde08981028bff06dc0dc81f7006610bc21886350bfe36347798f1700864bdc72b821d0492351c7a892fb80d219c497cc64f09b14bde2178ef3008609d451ccf5112ee10c478b88d71472210405283671a8e) (ReplayFast.packedGroup 6 0x17402d8e411bc649e4405836721ee244c10283031d6624ac3ae8eb6915300d47098ea70ce202a403988a9115e430c409849b1a4a064c047449b80a2013474a90331bc509f60db855f02f10606753827d15ee00d47518d710b6e06d42d3818100a2013c02684751d2a39046f18e9d097a24c424c88a50ffe081424d813b01462fd224dc0a317190606753827d15ee00d47518d711a4a0604048849b14923a4257bc64f0ca23a5402e8e40949329243b18eb694930d9c489892b8cde1a52109c2130525126e1b38913101643dc86188151d2a193c4988e9d0d2a19c424d481580ba016c72080451bc506060db806900ce019474c8e631c261194234855f03020d7474a8e9d1d6e1264872449b88d23a6213ec1b9036e3a8c40a803308623a6413e8ea708de3a5423a8d2500d2193c6b880430936143c495927489373a8c13e8ea708de3a540dc81b7102a00cc6b8849b1d6610c474c8ea308ea349403486710086218e8c38090902b09f46b883b7074a07d414981f503ee06d423a8251146e276c32bc0c512de13bc524449b9d4e11bc74a864f1ae2010c0db81b508623a643b48e9108ea34948e4819d02aa378a13ecea719fa35c40db81ab03723a7424d803303ea07dc7208e630082194433986570d262434485891321ee042c1b39137040a09f4139847308ca349474c84cd205e205232bce9d1ae202c474a449b9d3a3a9c6b885b7036a169c2178e95097a12644f88a1f1262227c44e8499088b076c27542038352024a0a8c1f71cc601d433f81b7021644ec054845b1c26150c0c0832f1089030e0db81b92441030631b86cc811b3a642668e9c80bf030c0468eab1ae2017c74a80c100ba390413f80511a4a00d4101883f108220641b3846f1d3a126c065800b012103060288d2500b6378c751819f00ba39047c7820280bf02346b88eab0186195424f805f04fe390402c8de3009e349401a913d113e229440c88130182023c00590ec818301646f1804f032e349202fc5a70b6e10dc261808d1ae23aac24f80c3074a0edc14c805f00b20304652820d18c503065cd8de280bf169c2db8437098602346b88eab093e030c01a83a5076e0a6472080c100be195c2228151063a32ac3d28eb3195e14643c48ea30ed63af232bc49f04aa318a222c49f0caa06d40ab850f088a22943ff8202818306d45ff804d037a378a046c0c3006a0e941db82990b6e169c0468d8d0182130c77986571a8e013c02692eb1cae37fc05088431e5e11d457b8f429087126459f483b837202840824657811a030c0608ef31b1a00d432b8e5700b237fc7a8883b10863c5c58488631ec52c2632282c1161239f2431c66d01622534797851b08d23d0a421c1b900d219c40488367021a4bfc4898e7d24160b047b1483b811a030c0608ef3006a363432b8e5700b23d443278dff1b96018c8178da910160d9c7a190c3122624c479786930ce211a478b46579ea23f4c4208367205e02445b08dcb00ce3d8c32282c11cf9030601a805d00a2016c9758e571a8e37fc06086571e8615fc7178f5111ae20ec0858095036e06748e081791da20cbc2af83531e2e211473e457f80ca15fa32bc19f012903066c6880b21ee0d347a8408d81860e941db82990b6e169c04680c104f6218c02884c30142210c630865722b62cfa32bc46b1dde195c770484384f6127c59f46578cae210a4bac0ab0195218e061808d0182218c2db85a7184e10dc24f84c312e9309e6308d2f0cae118c6a188431a6925d6061808d074a0edc14c80c110c609ec4ba8117167d25d661381b517fe06e408284f703b632b2431c27b074a0edc14c85b70b4e130469c8103893625d2060c0351a1e0144027804d1af24bac6b48d5f1b12235c42090b5203e473c6c084751b09023608180c3006a02344318d7d1b12192c76a81eb01813b563418035036e06e487f80591af2357c76a84691b0a473c0cf8f6ba4ba229276acd790c96360480f88a52186204c48680950d26067c33790d91b0a15746cc4863811a030c01a81351b11030697591371ad1023608180c3006a0e941db82990182218c034808d026a371c32282c11cf219fc97f413580d2192c7b5408d80d210a413d803501563b543608eef00ba016c72a8dfb03da080c41d883f1082005440c8367018e04d40464ed58c9619c481e4863806a3b5413d8f13217e202c423886305a60a74839805b1bde19146dd89411f3639b40c2819d0d0a438470e83531d8541ce2db85a7098641cc77050bf8c9616dc0db85af0b4e16cc0dc90c321ee080c7d690ff09c63b8276ac5b70b4e118c2618ed525ce09ec6db9073893e13e459f4ed58d823bbc650d03f205d030613d808b018600d41d283b7053216dc2d384c11942126c8ad8f2b00ba04e40f6834d107620fc420915906ce0b4c14e8645023636fc03180c11f3532862db85a7098209ec04583a5076e0a644ba4b0980ce19cc97f497582422cfa060c035036a2cfc58489750936456c060805b002a04d46f94b9b836a2ffc09d8b9a940f44f4495d15d01211e2e0dc90728d83127c4954103876e040c14e80c3074a0a6436080350f1632846878051009e35e49758d690caa281a658d0f710c5328613d82d310c6247487b925104063186630805d00a2347a630cd2f009e391a3c5c5b70b4e36446a5827b00a2130c77b849f18c6))))) (q (q (q (ReplayFast.packedGroup 6 0x36247aa8d43006e3a443008c6b1cf2019c651cf711fb531ae21881b7037207dc019805b00b23bbc72a8fd310820d9c2348095034a3cfa300ce9103d6350c6e18dfb0b4e16cc23484630a7201046c484631dde11a479f851b0c0239540cf81b5012a202c40790c321d2125463580c509f22c42635c1b9036e10c40fa803308d23cfc7aa80411daa19146e382a9194608246354ed5876e0eb4162868b21ea4362300c0370c013a460f58dc3076e0eb47898e9125ce0b2275ec1b7036a016418c81529d2307ac6e18f55037213740868dc69c970b143224e4589de42b26e1c6e500bd33f601d80371ad1318602c92d897e7042c4748dc696c301a48a79214967f3d1c9058eea8937018c2348dc28927042c47542df853a19120f5c04103d6124c02f81b9167e2fcc01b849b18c20b7c338806917fe04e426684cf1cb6369c97f810d058238fa16fc5b70b5e169c2d98fad221e2d84033806300ca3c6c7368dbb1c3a090c16f835304a932ae7708bff1c8d31860db81b9184f43fc23d449b83d6017c0208493167e2fcc0db81b90936309c72990ff0901309e8878b6100ce018c7a38e750f16370a24dc05f0082124c0f58b3f17e6309c630849b1cb604e433680b108ca391a24dcb3f00be01040f5849317e631846138431036e06e40fa90ff0066016424d8ef71bd632ac3fc4caf8c7e1b32655c037121a244c86183670afe09f4655449b886200dc24d890d1226430c1b38caf126215fc13e8e228937482c897866b0cde126c7bb4c61a07e3182657c1b7037207d487f803300b237cc4988dea995706dc0dc8e0d1c4643fc4988e1898c300dc817809100ce019413e8e0f0f163682613c275069a443c41f806300ca4564169829d04fa19146d04bf39b0a2fcc6138d69007640fc048806518c1309e5f98431036e06e40fa866321fe00cc6bc803500b2357c613857f18c309f46b24c2790160d9c8618913103e482c8978d951b2219bc339869f1b3235b437d916697e706dc0dc8d7d184e19c403490ff1af200f497c4b3f83d62cfc02f86e5008216dc2d785a70b662fcc6138c611f5a2d8478d4c61806e01a45ff80911c96396a613cd691afa2ffe03490d097e7017c37281b7037243fc5f98d791b2235f401e920b00d2498a5f9c1b9036e43fc5ff8ef71e3619c45f94bff837206dc87f866d17e63b8426e8db709f204125f9c0370c9e44bc486891321860d9c93a80950122143c0348815032e37ba59fc05f0dca01040f58493036e06e421884691b0a3d1c3368b611ca607d487f80331dd601648978df712260d9c4e0c197012907ae2498d3f138211a40f58d4b1a72134c6898121215927060f58d4b1a6a137468992e71a6a352c2668d38937b106c20881bd17e507ae02f8d0f03d634bc2498d3f137a1b9469c49bd8c9e24c4861890d0d1e19ac33786711aa634d424dc55d21b107ae6878041036e06e40f54493808206dc0dc849b0926343c69781eba1fe07ac68f44938082124c6bc8699006e243448990f706ce0d3404a80911c8e06a40c9806900ce3afc70c8ee11f6e39a2249c041036e06d40dc90ff092635a4328803b0d32243448990f706ce081404a82f10326067c6b28d5f00b646ca249c1eb037206dc87f903f006e06dc04a80910352064c0338e451c1a124c71f41eb83d60d3224dc49b0081241648286850d023a22482cf770d123a02454c06908b5126e81f9155093520560db81b500b2055224dc49b1a1e34a440a866b0cde19cc6a98d2106aa481c8708247053a347c13a853c902b010c32781b7036a1a54441890d1a2e430c87b927523b23f4c2878d4f1a3e0c7402c815a8937193c0db81b509361a54441890d1226430c87b83670302343c68b80431fa649d48ec8d1f0a1e353c02c88118642056a24dd12d0ce619c40db81b9218643dc819869912260d9c0c08d0f1a6a348468b8fd303ee347c02c8431006506060d4809482a31a7c8b3404180be35c4753818109363a440208d25006e06a404a880b06ce430c87b891302a210bc2188e95122a3a620a8c1511d2a193c8ec9109225e24ac7598e630cd619b475b865f0df607dc4828eae82a306dc0dc90ff102a3904019865103ee1a543398e6280833a9c0c0849b1ae20edc1d288a903ea07dc1498e411cc6093c02086510ce6204434a8a37121a242c06290c302a244f474c84671d2922a60c0849b1d220e941d6841b034e06dc0dc88a7006602840518af0914f06d44cb899d03b226da408c1b513b5126e0c08ea7036e229c0bc8177065e0d4c1ab8e631d6e204457b822d1256019c4868d252186126a408c5b30aea16bc2b484311d6e19cc2a181b7037200cc0fa8e410ca208b4408806d048a36c48fa8228914f06040db81b91c2622a44de842f114e00cc0fb8e62937b15d40db85a70b6606e474a8b3f1bc614e428d8189138226f40194b3f836e06d42d385b302aa3f740a948a79c2601c47538223030222a40db81b9085e43fc0198e410ca229240c98d2508ce229c74c4a49933e0944052895c9153384c0c08ea71152398c3398af70d2a243448990c306ce126c6928193012922a67098ea711520144026862109363a546f18eb71142146c0c4854d220d22a64548e990d163a9c01a8e130aea16bc2d98d250326292474a8b3f0ada436259fc0951016430c8ec875d1d6529260328af7006a) (ReplayFast.packedGroup 6 0x6d44f88a1f03b22a8230fc041007e033419b85b70b4e07dc24a84bd00be0edc1d282930bfe01344b98839053a229c30f8eef1c8e393c658834c914f229c6bc49738b6e169c25e8843811e187c056c0ad1dc117fe0db81b9006629ac31a86410d9a1bc427487e714e90cde13685ff066e188a2ffc04f0bfd0cde0fb8495066e06dc0dc884305c210c4019804d114e09d472a8e5b124319b405848a79b1236446af866d129a146c2368d8490871154047883b84ea133472d46239b0209d409c4337866e35e216fc9dd1402076c52c42d585aa078c45342d585aa28640ed8aae85ab06d44ec89fb03c227ba0b8c13f228d05be55781db13dd033616f90ad05aa0e941db8171052600fc02080cd08ce0b8431140cd85be00fc06682d50b6e169c25e816f036e06e441d803310430294321c1b513fe267c0eb89da85c316dc2d785a70b6635f413a8fac85bf0e941db81710526033401f804105c20b7c28f82750c020d3442090b50c4624c497e462380a22992300cdc7054a39e228fce3f054a369a16fc04105c20eb41db82c305aa0e940b88293007e06d416f8a6313c609d40628e4914fa119c89c44c99c7e250472a42df819a0eb41db82c305aa00fc2db81b70b4e06e424a84bd02de0b7c0194495836e06e4217805100650b861d683b705860b5401f80411afa35b46ad82a505c10cce3e987a085c310c40db81b905be125401942df8142028c59442d5819a0ccc16a83b7066616dc17083a502e20a4c066803f0082169c30084bd05be126428f84c904ea187e05088428a3f147c5354601875a0edc16181b70372014406180330c86125498286e10c020e940528973059a49144c04601946e147e13a84c9899e369a24ac979014a28ea199c2e1074a0edc0b88293007e16dc2d38333099212f40da84950a2b028c05084d1960e2cbc0628b26892b06dc0dc8494899306dc0dc8051092b00cc85681b5014a29244ed81d713fd112e1db83ad1c950cce6b68d691b1219fc03a81b911c6242c08591f504550b861d28171019a010402f85af075a169c21782e11af235b46b480750cfe01242668d910dc63624897890d1216430c87b810b2262235c11582cd09d2108430b8aae85c30b841d283b702e20a4c2db85a7085e12f400f80cd007e01040dc810514ca0ccc19bc2751c8d0cce24c80a514950b861db85b70b4e10bc25e80cd00820eb41704171819a00fc02085b7076e06dc1d685a7037207d487f804f097a00cc0b7817105c30b0c16a82e10666133c6d643338cfe0a946db80b11b8d0b8653f849905bf133c6db42d5899e356a0b8c1b9036e07d401f804f006606d40b890ac84e3272c4fd81ff83ae28aa0b7c431036a35f4770849913e2287c0eb89ba819b033401f81b7036a06e40b781f5009e07ae0198171814a277450081d7134505be6c0803f00820edc0db83a5036a06e4149813904ea26a40da804d013e37cc0aec1bd17dd049637182d305ae3cec1368275082604e4763804f049a17fa066d0ad1ce2360401f8041076e06dc1d283ad03720b0c6df82a512f625e4019804f052604e413a8b3a811f03346be403f808207ac300808f007d03362668d9081933bdc6db82431cd102be2db83b70b5e0eb42d385b303720b1449040ad899a3bda01fc1b70372362401f8275015900fe6c48d431e563c4c0db81b9007e02b66138e54807f02b4034803703721334048803f1eaa202c30e881712ea371c97f810d058239e2056c069006e06dc0dc84991dde43fc72a8275012220348ac84cf249a371a047c1eb008206dc0dc843105be07dc01980351b12350c04790ff00b639546fd827508ca3cfc0cf80951016203487b915903fe0b4c766829d05360cbc1a983551c563d742a6910c811f01040f586011e5605747aa8d431a0a36240dc81b708620b7c0fb8033006a1a2c0d58eef0932370c72a80591bf602b413c8271019238ac0328185015e023c197880b247a430c123843f1d9a147c28a84d109920cdc1998932819306e40db843103ee00cc01a8d891e56370c72a80591bf612643458fb71d9a067404a880b2186125488d8f3e815f01940928185011e20244108ffc815b01040f582df1b12350c3008f2b1dde12640dc81b7086207dc01980351b86395405780591bf616dc2d384bd1a0a06ac2408b9b194a083441c923d21ae0a74197855f015a38aa057c1b9036e10c40fb803300b237ec136820910720a74064886705a502b60328125030a023c4058809101a430c40b882122b244f421f80cb019a05c40b782d50c3e188c28f8515028202bc05681bf0bda0fac170893282bb010430081eb1e5636240dc81b708620b7c0fb8033006a017c2db81b50b4e057425e8eef0932370c72a80591bf6112c121811b037a2c3a225c69f0cc6459c1d285a704121b3437187110f41057602f869f037206dc21882df03ee00cc34583b7074a169c33090ff22ce0a4c22586cd0dc605741d985b31bef1c443804de79bee06a46f34e4fa026391a40dc06723763f6a064c03706ce206c85a8091012a10fc005813d0191370e7e990b91c9d0b7e30081eb00820edc0db83a5037236246a18f2b1cf200dc03382df1dde43fc1498e5504a209d4593811b007e187497f42df80ce00dc24c809110162024861810b227a1874474822b05be371a635c037194518060f580411b86)) (q (ReplayFast.packedGroup 6 0x9b40a280331042261207ec0bd01fa00fc0448167899e3c5a07ec0ab00c639f407e8e2f006e40bc4048015054a3aaa07ece7d01fa134c7b1808b01e602f427385af0b4e133c07d8f17010e1a0c86c855f1e8604643098607164103f603184cf1e2e447c008867d1f3e40ba00ac1ef103a042c115822701fa189c0b38014879f19cc86643b3810619121a6c08102190d0697c8ee4866f2c840eb8b1286033c6c71a8e8100823d1a17dc5cb079a1e62167c121021109e6167827885c306dc0dc80a1006606d417089eb132607a44fb42e185c226cc0eb8a1485c3078c96742d5811220e2167c4d3099e3c6a151d2070ad909e62db85af0b4e16cc6df90fb099a36ea092c1b5162a2c1c09286e30b5e169c30b41bf962a16dc1db85af075a169c2d982c9165203ec6d88dbf21f64c1426680891b7505760da8b07162a04960ed8b34820739f47178f171da219fc8b240c3854e493c7ed408f807e023c68980831a6a0204690867f03de10a403f8d1b19ea343c6928025004e06ac6a180c305460a9c14f8d4b024a34e447280b11aa634bc34081030d561a7c33088e70c8e353c37a864d0d262434485890f21ee4844085834d11ba211468f8d290682131c75e869d0ec2345c4468d5704f206fc180840f0f1a0f3a081c1251a72349468785b7076e0e942d382991a8e130413d8102824b00fc0478d131a1e030c14e84f90211030e68980811a4234946a180831a6a19fc03f8d1b00c208ac42688ad0186094c092810102ba02a43b18d3e82bb346c6908d350b5e0eb41d985b31aa60da42b98555068632e2092cd130102348403080831a6a19fc115884922b203346a3884721ee0d3468f866300fe346c00b81b5024a09b411083191a2e06f40c18aec824b344c0408d2100c2020c69a867f12ed030e0408d2100c2020c69a867f045621248ac80cd1a8e005c0da80c3059e04940808b1503b22c1a092c1b5181e07645f8408f807e023c69a80871a3634940448d21054a0eb407983b705860492066c27b05a5023e0ae8d25011e0aa46a580cd1a7e343c23782d482bb133c69c408f807e023c0428d1b01e60574118811722690b5669786e50d82351a061c26d0185057601f808f010a346c092c0f3022e074c58b4105910a23d2066c0f3007e045c0668085011f023c69040cd8aea11542d785b31a3615ac0e9854b163d030e13a882b1a3d023e01f8d250cfe01848fb810b121623c46a140418326152c7fa403f807e023c2388041014a028c0db81b50372030c019896712c603260eb895c8187023c01f8471008202940da896112ca075c4b54041811e00fc02083b7074a030c0fa8293146e032413a863d03ee35b41d692e11ab60a9451d40c9836a276c0fa86571ad1030e01f81b50186013c02680c91ad237740de80a1160d032601f80c3074a0edc0278293019a013402080c904ea357a064c3a5076e00fc061804f052601340478041036a03246bc85a70b6611d429c8d850336146c5c740cd836a30345f781d71705032613a815c818706dc0dc8033011e13e44b8408f81863cac01f80cd03ee125406181b703720324047804f006610c40db81b513ba280423b89a3020a29442c3817914a6058c71141058a1e04f440a8df2811f030c6c08041019a023c064868504820a7401f805f02720d3441f91590249032601f80cd03ee12540618ee50c9e360402083b7036e0e940dc824b04920a4c311813912b243dc48680c9006610c448a8f08819304e476383a50766013404f8df306460bec59e40c3807e03340fb8495008206dc0dc80c30192092408282d51dde395424c804304ea197489b90b922790b562db85af0b4e16cc16a89310162229433887ff069a3eb216acee11c8e19c47c9834c81930b84066808f0d9e00fc0fb849504460b5477084cf01910b560dc81b7019a07dc16a8033011e090c06185b70b4e00fc24a84bd093204744c342d5819a16dc2d3803f03ee125425e80c3076e0e9416a42e1819a16dc2d3803f03ee125425e80c3076e06dc1d281b9086200cc16ac04f052605160da851481873624066808f0186090c6ad803f03ee06dc0dc8145009e0b520a2c1f71ab606dc0dc814505ab00cc21884cf1af905160fb84951af201346af8145240e3664337894d0a42146c6ca87691b0905160268d5f1ad20e941d98d7506460bec0508b2a818700fc06681f7092a35e412582491b1235d46b480a30092193c0db81b5037200cc2188d7d0ce21a4c48690c321ee49d410280450a1e0bc40ad8d5e811f00fc06681f7092a06dc0da808f049609240618d691b1236446bc8d7500921944905890d218643dc93a8205008a143c1788d5f009a056a061c041007e03340fb8495011e0924061814505aa20ec17042d58b6e010401f80cd0b4e07dc24a84bd011e0e941db82490526030c0a2805f108617fa0a2c1f7036e06e4082c431014600ca061cd811dca3ccc79581391fa619b43278144811f00fc06681f7008206dc0dc8337011e360479580c3086220e4019829d009e04e44f0834c8187023c799803f019a07dc6c081b7036a06e478484dd1b7e041405080c3006648344ee81b7036a16bc0de8df302aa054c2e6904b05a9023e01f80cd03ee125402f81b70372187c331804f043e030c019920d0862412c45389730932023a4b9c4310159229e2db85a7097a) (q (ReplayFast.packedGroup 6 0x19cc01b809110120d9c085891323a61a4c6ea864d0df6374a0e9c0870112135c404810b1282383c0e9818b15dd135e04a902f09ad195e01f80830112021c012805f1cc636c47538d711c263a7433980371f6640bc757880b10120d9c34f86832186042c489893123a63a5475b88e71ca23aca322ce71054a36fa31ec4dd099e3d543728f2a8c471b9474e42e180aa0b82257c661085e394c0fb85b7036e16bc2d385b30372016c2e680331f5a02143388e0d0326152c05488ab21d243f422984af08fd187e2678d34828744cc0a145ff899e344a08cc053023114563b4876b0f41136e3fe925289af062c6b242e18cc60a3c10e416f836a0b8426b816f03b207844fd44d7836a28644ec81e71455110e259917882cf06d40dc803f22f21b240734145802e012c01f4143836a45ca065ca6d1f45017e0658f2f00be351c2358f171ea2059c77981451cae197492f80cb1e5e017c6a3846b1e2e3d4423a8f4302ce3bcc0a28e570cba01240db81b524ea1a8c2878dff009a056c178814280bf017c78b806902ce3bcc0a28e57009202440a28e571ea2017c78b81671de6197451f405f82ce3bcc0a28e570092032c79784691e86017c7e384431bfe051472b81671de6197402481b51016430c87b9275040a143c178815680bf110c6ff843100c2019c73e85cd00a6017a221c1451cae032c79784691e86059c779865d0092067c7b586a2828b051400b805500bd05167a8816701963cbc2d385b3028a351c23a84430a6e20540658f2f028a351c23a8f4302ce3bcc2358f170ce2135a221c0cb1e5e05146a3846b1e2e19c423a8f4302ce3bcc22184d7910637fa221c1b7036a0c840a9414582ce3bcc32781f501963cbc0db81b5037200f40a28f17086211a40198f4300c2021c6d48e2f1bfe064c049880b218649d48ff850f10223d9a0a2c67102ce3bcc3278145207a02f40b380690ce23bcc01e84270196341c0d58dcb012200fc405880906ce01fc040810b2276244c7178e7d1152482c8e285510bd205a4244414580d2059c779803d01963cbc0da81b91b1a110c6e5811101d239142478081227a042473e889b053a0512221c1671de6032c68381ab00d200f4048880b1012136c26b90c322764054454416781963cbc1db81b7074a06d40dc846308de11c47a88f171e86351c33881671b1a12c407e805701de04446e58eab052a069487f80951012042c89d8941015239f40428e2e82cf032c79784711a8e11bc7a184431bfe067c0b38e57037206dc87f803708c63c5c0348f510ce2024c404810b227602a4717807f010a372c73e89411d55110e0b38e5700ba032c79784711a8e00dc2318f1700d23d440db81b50886024c1b3891324e23d9c29a8810888701740658f2f08e2351c2378f43036e06d40d4815306323b420b3c0cb1e5e11c46a3803702ce37fc02d80cb1e5e11c46a3803702ce37fc7a8865108c63c5c0da85151ece49c4486902921ee38bc22182048a2b059c6ff81b7036a14d40aa416781963cbc2388d471ea219442318f1708de3d0c0cf91c8828b042c1154103806e40bc0558015802a202207ec057096245e2065c1031b96059c28a8467020603f40658d8d09ce0edc1d28295023e05122e6c1b7037207dc04480328a2b03f427385a70b6e12ec08180cb1b1a145408f83b7074a06d40dc804b052a03ba28ac4e70b4e16dc25d8ef30206372c07e8e57019636340a2917904da012c6a3806308671974024915f226d040e07e80cb1b1a139c1db81b7074a06e414a8103028a043c6a385150106173401981f71cfa019c07e8e57007610ca2e6c515010603f472b80cb1b1a139c1db83a5052a05140878d470076015c0298ef31bfe065c04a836712263d44584920b1ec5145607e80cb1b1a139c1db83a5052a05140878103036e06e478b85151cfa07dc040803300ae11ea28ac0cb1b1a139c1db80fd074a0a540a2810f1a8e395c01d8075086702441b3891311c63d420a2c5b7036a169c0dc80ed01ce015c25d4103836a169c0dc801f086603ba07ec0cb1b1a139c2db81b70b4e06e40fa805501fa39f408190ff00663bcc25d843122f23c5c03a867f028a043c9808d46828b032c6c681b900aa06dc08181f5006610c428a41038b9a3c5c08185ff1c5d040e2e68f17028a01dc6a3815f01fa39f42e68f1700c2040c4728f6d0c3e062c04a461f81fa39f42e68f170cfe0d9c4898f510eba1a4c3268f668bff01fc0a245cd81fa39f40418dcb0b9a3bcc75586971ea11736043808300fa351c0308dcb1c5e03f473e80cb1b1a01547a8867322ca3b4475582a511d62124426915906ce0b4c048826d00721fd418c8dfe81fb03f404080890a2b059c6e5440f8322025207ec0cb1b1a01540fa81b7037200cc2188f1701fa05162678dca81fb032c6c681b900aa139c2d385b7036e43fc25d81f5006610c48bc810f08f5032e05e80cb1b9605147a880fd1a8e00dc03380911016430c20780cb1b96139c2db85a7017a13040db81b912623bcc87f830d010612562c8847e881f03f46a380370196341c0d58e571ea219442078e7d00ce409c048910f22c1103e0658dcb017a020402f41459cfa020401f40fd8196372c05e807700bd032e27385b70b4e02f426081b7037202ac07e8d47099e3c5c218807d08ce3bcc02184991ea224c444f88190196) (ReplayFast.packedGroup 6 0x242180c05f0972123c40583672186244c89888e31cd105a60db81b50372018403380331cd2276c4ff9131113e22742224137811a10c42e68143002a022c02f81b7036a06e4077826d051e094409b88d710820d9c04880610c8600ca09bc05f037206d4077828f086217347208e3f00ce19cc048880906ce042c48988eb127644bc09b4143811a10c400a808b00be06d40dc8035007a00ec01c81430b9a02fc25c80ef04da0a3c71f91570a7a04de0ae829d076502fe7238deb0cc60b8414782210632094a046c0150116017c0468169091200d401e803b007202fc18084e7026e06d40dc80ef051e391c6ee866108a614c423f43018116017c0da81b9059e0c04077828f000a391c6ee866108a611bc29a84af1cba13248a9927089131344244805f0aa201a4048880b2186180431ec48f22620b3a300c0690122202c87b805f036a06e4077826d051e235c37281388aa3017c0da81b91e1212cc221811101de36ec136828f00c63924048883d11ad134624484d11016024404a806900ce018c0328dbb1cda38748bf835303463b0a268d0f709a2139c045805f0b6e06d42d785a70b6606e433084b908a603bc23f852f04da0a3c46b8fad1cba01a426bc67110c51346273808b08f5122602a805300ae1224405809100d2019c0328ee11bde39247368e1d0c9e24645368ec2891332ac861864f25f637bc7248919103e40cc7618f1f0ed23c3a0b4c05f036a06e474c8069028602444058367218643dc489816903a603bc57b91ac83a7123c25c91311d2905a602f826d051e235c7204143836a06e40a1408d802a06dc0da808d03ee074c0b48f1b0cda1224905864f121a244c861836724ea024404a850f00c2019470e817706a63b0c0ce91f31bdd122602f81b703723b842178057006602fc03090cc82d3017c0da81b900d20244405836721ee244c24484d1122a3bdc0b484b911ae09b407744d18ce2015c8978ef68913017c26e84cd24162ffc180805700aa32aa180c2cf036a06e40ae80e901de04441478138859f12cc25c8ee483a707dc02f81b7036a06e401a803d007605a405f84dd02ba0204019842f19560a3c07784b3099a3b9205fc5b7036a16bc2d385b303723eb405f8ee082d306d40dc8ef7017e396a0aec1b5037236dc05f8da6828700d40a140ad822242b2046c015076e0eb416280ad1d323abc26e808d1b61050e01e803b1d2a390405fc4b9051e03ba046c08d02220422057c067002e00d497f40ad817e019c00a80bd035602b46848143002e00d402a80911cb60ab40574143815a342403380bd00be06ac0da81b9028612cc22180ef02220a3c6e791171cb5050e0568f1b0116017c0da81b917fe396c14780ef026f12e423d40ad80ce017c0da81b91fb623f4061884d0c9e09b41b38091006a03bc25984b9015a3b9205fc01500be06d40dc8e6d1d022ffc71f828f00aa03bc25984cd1ce1005601f8061002a074c040807f017e04dc0a18d6d1cda383c74080370ce213340488e7110120d9c89d8913015202ac2378e74828700fc0e98081017e005409b807f00c219cc0a180371ae235f46b286011b224bbc8b2864d1aea1d746ca41438ce600fc03f8061012220241b3810b122624ec0a182a71d32384c020808d1d4611bc8978e94828700fc03086730122202408592272276202c1db83ad01020b1403f80f3011606ac78d8e351a120c04214845b0bd215440b481090242139c23784891ded04de01f80611d4e362473c8c6b1ea902fe02f869f0d9e00fc0e9807f0102005403086e50c7a195c167829d02021b7c01f8061002a074c040807f09ae18cc05f8d891ada1804338893b0df6042c6ca890b1ca102fe01f81d3010203cc00a8061011600dc048880b101244ec05f847b007e074c03f8081002a005c045805f08fe04dc1298ebd02860c34364838d0441050e045858f028504de01f801700be0874364830d0b1e057205fc429007e018402f81b522d209445938b1509a225b45838b39017e17c489c86c5088e11fc1fc87f7086e2cdc5988575026e172c2808525119220b44a581d511c21eda32bc03f002a0094013808b00be191c330847a8c7b1a0431e8f131afa39b470e8f23006e3dc48e9463d8c0200dc18a8e791c5623947ae46019aca35b44728d98859f074c02f86e501160b3a26bcf13069e35f20e9c01503a63c4c6dd8ca11af9074e0e9805f09ae00dc6ad84dd099e36443728d8089af00fc03083148927123c89841d39b8e18f402f41bfa24a3d62081c6e500bd005601f808b00be0224041801504a2040c08d8125824a06fa081c03f01120054041806100be1b940818e791c7e398c8878d6c820700fc03081031d5e3d5472d910f1b21040e67e803f00c23dc433c8fdb04560abc6d84015807e020c044808700c2017c00a86e508c6040c7578e631b623ec46b841038206373c6e38dad212236da081c4d710120d9c0858913015623ac7e48f54815739e4740920b1cd10056045803f01120eb404183b70586046c32b8083010e022403080151b1238ac6e38e790c02040a00ac0610112021c041801503a64c1458b845f169202ac6d68da11b9e356c0b18037103502ae26b84d31012124c74040159b7e388c6c08e7109ae00dc05582a50029074e012805f0d3e198c01386830c8e020c043808900c2074c6d68da11ab6)))) (q (q (ReplayFast.packedGroup 6 0x350c697864f01fa173401a805300aa345c68f80e91a9e197c02280ed121a482c3498d4b0cde1a7c8b386fb1aa503b686190f72262050c247826d01d9011600280e708ca34bc6a1864f086203f42e68035011e014c68b80551a3e03a46a781251a96482c48690f7008a1da46944125800a039c07e808908d204da07ec4651a5e350c6928d210ce61a5c8978d131216020c08580fd0d060ecc86c829d0abe08ac0388d1a81fb020c22540e9903e0c0c6d240e7800a017c0b480e7011e349469a8d431a4201d407484f901fa1b9469790911a9503a600280e7011e017c23d866100ae12e42c8845281cf05a423a80e700be00fc04d809d00ee0492073c05f076e0eb402580e7014a043c04d82c301d205bc3228e9c82df0e942d783ad0b4e09e437184210c2e05ba0b4c05f036e06d40dc81f702d201ec01f804b03d6039a0b4c00500be06d40478d351a8619c40b484f901fa12cc0738d2f01da0154897826d1a3e243487b814282d334d40fb81b7037211ec69c842f00ae00cc04085fe82bb045422141438092197489b40e9836e06e451d8a3d0065039e0da81b901ce1b2407440bf81de02be13682d2815b009c8b640ab83ce07845a9408d83b62d7200ac01515ea04f45854015828204fc5764005802a0014753808d1dde00f40568e79017e3c4c055867f00ce02440578bf3101102ae00280ad1cf2019c00a8ea7011a3bbc01e808b00be02ac0488e551016198c170828f0442430c1298319063637ec40f8f58817f00140568e7900ce0054753808d1dde00f402f81b5037202fc00b80830156371c0488e551016202414790c3021603bc8fb848f206102fe2188005002a06dc0dc80bf1caa07d402a8032817f005405680051cf23a9c033808d1dde00f4048880b21ee430c04581b503fa1974055825124ea08140298dfb027e05045aa40ad800a0054753808d1dde02fc21885cd00a601546fd8e550cba24640568ecd00ca29b471540ad800a0054753808d1dde02fc21885cd00aa395432e8053015a37ea09bc78b023d02fe046808b00be06d40dc8f13017e3954147805501de12cc23d40bf80d2023477780ab00a637ec32e8069015b00f4048891910163b34861881f0d463d643b48f3e81570234777865d007a06d40dc80910866202c13690c30fe603ba046c05f036e06d40dc842f0cc2015c25c845301de45e4136828f1caa00ec0468e7903ee17340198f1300c2020404280911b8e38ac405880921ee44ec89b84dd11c2196c7aa8f5d120a06fa046c03b0116019c048880b101243dc08591370c3a196c474822b1eb2371c14e852f02220ecc23f4005802a022c02f81b5037202342188137015600d401e803b0072173416780bf01de118c1478004815704dc046801500be02b40a180ab02d2017c21885cd00ae1b9477240ab802a023405684310156173402b805300aa074a055c015011a04dc0568143036e06e405590ff08c604e47998e9d1ce2194413e40ab9cd2057403380911d2a4c14055414380be0b3c05e81ab036a06e400b80610112020c0778301051e118c72380911a0239a41568db6815b04dc046801500be06d40dc8437028602b400b806101060c0425986e501de09b414780910866390428f80aa86033a741808e70815b050c09b805f015a05a63728e7100ce05a4339810325fe0c0680e8dbe82d3188c02f40ad8286193c21b8137011a10c400a80ad1cc63a74033830100a6378c6d481688603017c25981b7036a06e401980ef03ea09b42198e40815b057498280ad00c60244055c80906ce042c489893b015502b66d680ad04fb019c47e415d81e642b405681110cda39c403383408287005404684310b9a0154029864f026e017c13e81431be6482c3728e028287023421885cd002a014c02a864f04fa022409b808b00be06d40a1880b218643dc31e903302ba1e2c081813911ae09b437e416988d23a8a0aec43724162cfc2348f32828710c42e6805300aa193c13e808901220254031819f02861e2c90580ac8287018c24d8dbe815b16dc2d785a70b6643ec0568f32826f023400a8143026e005c02b805300aa05740b4878b03a6193c34c827d802e243448990c321ee0d9c93a8091012a01941808dd914da09f46f34301860213620e9ce471bd6194477b866d0d26243448990f706ce01142bf8ebf14da38620b4c05700aa014c218805f03a6391c6f58db70ca2018c048880b06ce43dc48982050d260c0c337866d1df63c040b48ef683a7015402984e70862022c02f81b5079e44c4247811f01da09b4222880b06ce43dc48988d7241644bc6ee866f103e074a222c091012a018c0cb8d9e879f22948618813121a0244897806300ca19bc6d08dd506ba4702180c13f0409074e72d8e5f1cba05a634f86fb0cbe459a0aec015026e014c00b8143011a0574048809500ce01946ef8e0f04fa067c73a415d802a04dc02a805300ae00740a1808d06ce244c0ae816900ce0f3a0b4c3671226202c861843100be39a40558ddf0d3e1a0c40f912f1d0a19bc32f8e890df6191a0aece47221238fa09bc143011a10c400a805f036e06e42e68137091e12e40b483010122202c40490c30216074c8988e471cd207d4475803301060572180c1b703720184033803303ea38fa0b4c015028604dc02f84b9091e023421885cd011607f4128830102d2) (ReplayFast.packedGroup 6 0x2c9e417886d061117ee2fd85b8962f4aa496f815885ef214c3f882f705012c3e1058296961700a4011810694a31d1c528434786de0d1a584c7db23712bde1f7907693471b1c4d1879e95430bac1b0430785b60c1a471c7c918b51436286870087e70fcc471873702ca461253fc75f0eca1c0253ec7090b8e04fc919408f8b22023a185c7030615238e2f588e294eb04fc6034a6d8e0e4842535c1f503ee093a532c7e5235d298e2eb908894a705944f54a518b12475a524c3d308411b2e2ed86ca93df093c4f782528d971b2c51fc71d0f3928f61d08362943f1c7c3ce4a01940206fa49bc3fb0fb61d2449b4a0187620b7a4f8c7df084527be02792be93d70fcc39b9185059d278e44689490f29278617587130a0927760fe8306937701747d549a98036008c05347238e46191a4d1c299052a0dd602a8374930f10d42178536930b0f748a6498180b244aa4bdc3fd03d525e61ee838b254925de1e082829037206c641497387a245ba4b8cd510f1235224b6c45d08fd259626987b492bb1f2465a495982ca058462b493b8b0e140c48cc44721b5241604282c691d707e40fb82c491d346c414248e784660b1a471c7370f6d23863c292008bab140c2c385d5088e14da46ec4e70ddd0ca602980550651235e16482c30d0a4832199c3dd0e420cca18ec31d0691229e39087d30691142e28585b8911f17ac39b82cf0af213fc0b2924a8ea71c9c3a948638e4e176443147f78e061fda17ac40305e90c8e1918667064d222e397876e90c7053c41e4857906a0e72424c3250cc61a8a421c5ef21192106127825500f643822cdc28310a2215c2cd883f9122129241ec589210d057641788330fe2217c0ae483b835a20a238ac6db0f7914e62d885a50a710c7618e92a88deb14243a087150de920e649e894b059d208602580a68f6301e40bb433186621ec2188c31107791ec61f7833d05561ec240fc07902f9207603d920c8fff15e484c436982be0da239ac7310e6a240c7fd478d85c61e3484b87830ffd206e5c9837118f5205639092c2902303cc11182c68fff0b8c84b84010f0a1732103c207052d1ff63f086c703711fde0fe83248feb17bc8d347f3845e0d820fdc1fb0cad1e361ec82150e4a0c923c5c7d9236d1df6103824e85cb06dc17290948ebb0204083469d89da0cb2120c0850481052e0a3814b006502b620182e30fb21a748db87490c8a118436b86db06c20d8c0569167006205e23a9c3db23211d46290894c8e8b1a7c14a426987620e8c1db82688e0b2f3c0b58b7c8dfb2ed4668816318791bd6173870089b7136c21946a3864a0c9c02c821c8d3b0b9c38a91228cb71d1c726465785ca00ca322c7250edd187e3a9861e84d3428413483bc8c8701fc083463d80ae114a311c4811f1211da11ec07b0479187e3a88646860317641804617846e093a300c85525750eb61ed83ac8bff083c12a45cd8c8e16cc11d83608b6f1c1490845b38e861d3432345af841e093a2bfc3db0399154613082948a3f1b6436e864689b319cc8f2420380ce080a1ccc3c50731035e00c80d683a717840e944d18cda4792264c64d1255032e12580ca82e30f1c0b844b582024b22259c4e924f912be01c857e89530f64912449b808e1a8a244c06d23ed112e3be888e888b1df444542ef8be60bba167c3f3059d06e61ee81b8847f01d411f421b8cce086a221c5c724a910ce023881e879f0f2c94943b387be41621d6c5d9231d0c4e03988e082a3198c0a841038626040a073c66501cd0e5621885cc869701747d443498bbe4b1a1a0c05d0fe90c0e0e792df01d50c060e681cf01664372177c3f90f650b7e11791a0859f17ac83d42ad8e861d3435d42798e4e14ea131c2330dba429a116c3d9036a037484b85a503a108166c38d850b7107ae3f490ca83a715dc84c41bf880240920dcc7210f3d06ae16282c90166480a0b9c5dd039d05be20286df0f7905a63a2921682cf03741ef8207071a426c12a83b10132027c191814704c5057619882b082a301541478220828b12a425a85b88287197c0a84137807a193c8e486710c9e46b401e890d1216430c89d92750af222a2092c34b072a0d22081c12905dd03f6033893a81db193c85891fe81cf016c0b940bf80f2441204ec1d703be2c4a047c4470901017e8f7822a808b0cec116403f80fe0432002c03f000a039c69c809d1a26187c0228005007e039c6a18d25013a344c047805f036a06e421880ed0b9a34841528697128234bc42484b922b202fa076c08f01d3015c24040e781ce001401f809d1a26011469f808f1a86040c6a5866d09ba34d421885cd08c6014c69788831a2d039e002803f013a344c02f8d2100da039c69a84dd0dca352a073cd211a4a118c3728d2f1a9642446a1409d800a00fc04e80831a6a011469f807f1a360204690867f00c24a1447288af115a354c122891311ba34a43ae8d4f24e2350a04ec005007e023c8ba8045000a00fc69f808f0b5e169c0888d390c26181c24081b7036a06e42178057006627dc51381d7138d00fe04e8145008a017c2d785a7013600fc0ae8613028a06dc0da81b9014a190c16f8032813b017c0a28167008a16bc2d9807d00f6027403b80790ad60eb41db82c316522bc458a8b3302c6384c70782a51b410116022846d01cd01160738431000a017c0da808f08ca)) (q (ReplayFast.packedGroup 6 0x261c6e84a818f0a1e046d782a9130e3a0a43ec0a51689041e1da83af049209341b083290216041c114887c820f092412683290cfa1e143c0829d020e3a2c1538f79130f1a0c3704107876a0ebc124824d06c2041c43ece6708da39dc2d685a508d639cc3098607034e2ed2083c249049a0ca433e82a7053a0ed41d7836100f224b405284310f0a1e0c3c081f5020e00842a1845d0e7a191c37086f70cce3dd233ec10b1cca3a4c33990191c2a1a6448690c30cfa3ae419e8097108a3a6c2368ea510fa119c74b487d8002013c44190ef23b237942878eb50642465a33ec10b1d261a6448690c32032385489d87850b6a0eec2d685a503ea19f4752887d1d3610c434386ff109611ac33186671d2e3a7c75686531d6921f674990191c2a1e0411f88451ad20a74197854323c602fc7588de5099a40cc74f84711d2d19f6085878108da158474d823f108a0a7419791e31d6213742668db31d3e044c2b8432992160ca434c8ea88653242c44d824d04920ebc1da86991d9e39ec33e8f1500ea0ca439788e5067a025c1b08e2d109a22b46b48543017e37f476783a7075e106c2088199176112a63c2878303ea212c3238ef10cce10cc7ad43298492093448586991cf6226c33e8f150cfe01d402781f51ebe2e84115884d115a35a42a184a90d02212c7788da1065112a61dc83af058a3d5c26e84cd1b923cb40898ecf074e0ebc20d8411168d0ca644d887d0f0a1e0c3c087570c8e0cbc6d28f4109521d647ad80a5065112a67678f610826069c1bd43299e8200c41dc83af0b4a0ed43818659086614648ec89871bfa10f40218a8102b2123c6c582c309520ca26d2c0311d9e226c43e875f0eb63d847ad841308660ddc6fe859123cd3686124824d12161a647788e7b113619f478a867f00ea2e84115884d115a35a42a18f5f009e1e0c1d785a50f020ed42d8862f0cce083c3ab8f5b06be10cc6fe812702b2367e2c8853697433d7c1248e7b0f0a1e0414e82a71eae242634086e090971e143c181f5085e19a432346538ca6146424b843c8cfb1e142da83bb0b5a16940fa843108ce3bc433e8f5f0dfe11b432486630cce3d047a98f5b0a3210f424b846b1e5919f6124824d08ce3bc421384311cf63b3c3c28783075e1e041da81f50e5e19f419e83611742191c32486630cce3d4c7ad86f712123d5c4258cb9853a1b82425ce7b067a19f403e82291096228c7fc873c92130a9c34d8908974339ec19e83b9075e1a0c1628f57054e11742368cb917423d042a681a11c5a02fc6fe492f88621e143c181f5125e191c3358683225e1fe477c4d999eca482c77a492f8cc6199c6ca8673125e3a1a6cad1e51ca23da26c8c6710ce639ba6c6c10b12823a0c26e8e6e9b1339dc75289411b893616327864d1df9360603a805e9afb01b4152805e9af31f2c92d4d7587aa072202fc67300bd046602681189ae300f432a92749a1f343c59a47a58e06143c5c381570e1207143d28b9486eb0c6c1ba4d6d80ce02426b4c67f22d513ee24f804309f535962d4861494a70b6c5294d5f8fca4a8a6adc3d70fd21e8a2ebc7e10bad287e221870924d91fd61fc81d4815b0e0c056477d871a1df206bc1b501ad14361f88a1e876f0fdc3fa42ed85da14321d2c3b7000a1aac1d282989aaf01d487148eb8b8a4ae22b8c07f0ae106ae47581aa97ef01fc8cf49d996aa15ec5fb4997932e27640f2899c932f076c0ef89969aa72fb40f28b809a9f350c5b581e517b5352e0ef8a189a8f2dcc0f28be09a87076c0ef8b54933307a44cc49b383c226ca69fc39f06c534e661c82cf189531662f285e70bc2316269ac68b0c8d18f625c863c9a5f097c2b44b2985522ca2694c3a9073e0c92692c06723853486014801b01d514162ef87a4813b17f404e42e785ce141268fc765064d34260a581cc99ab16fc2de8cd499b7198c366432986524632582cf111b0e35047a28d091e812bbe5778bb90af6336a577c57d0aee2eea04ec09d15de0794582409d813a076c5764b03964a077c5814d1b95e2077c58a4caf8c6632ba68bc3db03f60c9c19281f502952f8e35586ee8e37198c7de40c18c5e0302282c71b0a092c1e0f38b06815703bc090408d815602340558b7503ca2f8a055c1e9015502360ef808c8c7b198431e4b0da5ba2c32689c5c10b7e336232bd0a10cae0ef20b9c0df02e526ce0ef89b29a1f2cb40f08b149a1300dc09a4af995f2077c0f48b1c95f32bbc0f08af8830b3f947c581851f99341e2f08556804300848474d058bb20eca50fc5ed02d60752391c7130e45175e2eb8a1e9a030fb41f58c5c99fb176441e4cf58532016491547178bae1c5c3d04cd1a1461e623dcc3d50f711bf638286fc996b17640e741bf871208bc0b681be9963199c39649598cc60882382c9590e0932ae01482e92089207e4d4881e8f3f013c053471d8e3a1e7a650c5f9256131ee0d681af17d131ae27f886494eb197c3964897912e0b3a4f5d0932285278e0b589ea85fb04ec53a42f3878a09cc17e82f313c5309e05e90aa94cb0f5c1fd8a64980f0efc184490983de24241144bff87861e625f9d0a916752fc6397876c97df1d043a59268973704fc1844b83853e0d1237fc6870dfd277643789dc96bb04fc9624b4987e20fe46694b3f84b20f143f84b3b878e1e6a599c62f0cc62102595c63923c1) (q (ReplayFast.packedGroup 6 0x146424b8f4108d23cb2020c8e500823d7c3b18f408953019c754884b068218141368f1511ca16047af4489849a0e241c68e7b00423514754887d1de200f42448d6d086200846a280670f0a1e0c0fa880b1012430c0858fdb1eae1a0c32384a90c9208446fe9205081b049c20644899a8a3bc401e8e7b1d523c5433f887f120e3724244884d06ce35b2483c67f007a019c3c0807f1ada202c40490c3021644ec1158d69053a150c8f191051ebe37f490a84331e821da47ad487f9cf6019c7548ca31ead21f673d80671d52212c1a0826d10fa1606340858090fb39ec3028f1504da019c7548f5f10fa362c01b8b611e821dac7b0902d101a456420b82d890fb181478a805d085e019c0fa828f10fa11bc2588f41061a143c0d28fa690fb3cb42678dc900fe02cc01981271bfa00e45b08f4110c31dac379460584da212c0338ea90d0616060618f568367133479641b1836206cc67d81ef0ff50d7e0ce9040867706a40ce8df8865300dc01c8d62854b47bc8b8424d8042094a113c55d0ead06563279162820f399c76b887d1fb503ae5868b21169e07645894097811a241c04b81dd03ae300a04bcc4703c62fa2036c2d310c24564085890f047e1a443268e868043008404b806d1e29025e01083290216093476782491cf63aa40758e2d22761e0403a867f047e21146b48fdb09120a741978b450a86478c7ab406d80420ca4085824d1d9e092473d8ea901d638b43c18781020e3724152806d0912089c04b866b065e2e847af4107849209340108ea908620ca40858ecf1cf603ac7168785077216d41dd85ad075e16940fa8107058a3d5c5408679054e08a40ca833d0dfe3d7a0cac6630ddd041e88f8b4a81d71e143c0807110fe0cec7ed866b044e32e47ab4021865244ec085824d04921e141d78781076a19f434c890d218600841af80eb0ce625040ca81070f0616b43c085b11c2e368c71480770b0238ec3028e1f0ad601d43ab8fdb0d0238da302c7850b6a0eec2d685a503ea10c434386ff1096198c3338e1b1c6238e4329846b1c4d160671485ad0b621cbc19e84b70ada08a470f82a712b638da0cac1951c2e160471d833d108a11b470f45818f0211b470f8075047e35a47ed829d0a86478c71b41958ce61e143c0810780e221fc8e9822b1fb63b5c76d829d121103ae12483b5075e0934010835f065219f489d83b90f061e0470881071b2239bc039831308b63a2c2a187570d0203aa083c021049238441268e67076a0ebc1af83290d322444874892d0b5a16c408386871d1611b473b856d1765041e0ca84310f0a1e0c0fa884b0c8e39ac3338e87020e3a2c19f86f70e7a15346d041078f061e043ab846d020d065621887850f061e040fa866b0cde212c3238e8b1cd6199c3ab846d1d0e041e2a18e770a3206542c0402184921a6448690c3004219ac33986051b210086124824d065219f408587830f02041c01089410456489c14e832f168a2d1c6d2c6871743159c3ab4b47a276042c7ed9227065e08ac14e89410b6a1e0c2d685a50f0216c45d087570d023c745a390fa97431e143c0854308b636925a2c32f0652042c7ed913b049a2e846da8ed716962d147624ba18652042c7ed913b012e375c7bc8b4b1e4a3dbc6b44b47a2762d166b48543014a15c2010c10704920934194867d0d32243c8ac913b075e0ed47338b451cde116c2a18ba1168e0d840104b478f0a1e043408b470dc12e8673783b9075e03ae1628d8d1d0636bc2668a811ce5008612480bf1bc239bc1948699121a430c89d804f1d1647c473b8021014a11cc23a8e6b1ce6011c498901f226235bc73f848f051e03aa5a2c249049a1a6448690c3075e0ed45a28361174237846d384671cd5369e4418da188da39da5d0c07921bd18161da83af049209345a283610862013c3c287830b4a16c40fa884b0c8e39ac333820f1d0e10cc6f080bf024e157c3024b4588621e142da83bb0b5a16940fa868708da1bfc4258e7708d6198c3338e6b1ce639fc3298e86820f041c88f81070002092412683290cfa1a6448690c302161e143c08b4500ea2e846d082a71b4b242478e4da180ea21f41d383af04520cbc20d84111746069c0cc8f111be2158405f4ba187721e0c1d78781053a0b141148681065e212c3ab8ee30ac2193c93a8f110a1e40cc8ec8df121e23c825a2c249049a21f4194867d0d32243c8ac8b45168f0a749244b459cde01bc6d780a50211041e124824d065219f434c89112202041c43e83b5075e0d841d385ad0f0216c420d8411168e3a2c5d08b4517821cdc5dd858d0ad12e861bd8b45834e066473b8b451bc12d1e03a8f25067a0dec0d381991e2237c45a2c58d017d21f676280751ccd089673980751e15041e1d78249049a0ca433e83b9020e21f42368b4b058a2a045a3822516892d1e1d783b9058a2a042368b47168b39dc7338e73074e16b41d785a516892d2e126846d08621e143c181f50d064a243234b4788da2a045a38ecb1d9216b42d280a50c26181c5a54b4788da0e9c2d683af0b4a0cf47a68f39168b029420d86130c0e10445a74a818226042243ec10704920934194867d0d32243c8ac810b07720ebc161887d150225046eb833d1b692a069248e6690fb08945404107876a0ebc124824d06c20ca433e810b0f0a0ee43c08107058621f45408941054e) (ReplayFast.packedGroup 6 0xc848e48137007a19c43bb819d19ee12c648a890d1216430c89d868d226222a42e284ff0a4e12142f484be8953199c3c1877f0e5a143c48a90af0d190d3e02e8efd050e06a40ce81911dda37b470d853321e109363c187810d120d743ab40719dda1d6c781405d8ce20104123805d1ca2244c1b3809503463b0202ec069007a135a020c021049a01040388d2300ba39ac11f8e6f026e39dc1a787631d150d3e09b8e770ed23a1c264890d1216430c89d868d08660c4c2878de11c220d0602c9020847f00f411f8e770ed23a1c3b18e8b0992243448990c306ce1a34219850f1bc2016418c8159024e405c708423f88621e142da83bb0b5a16940fa823f1d161bfc3338e87229247fa11fc64f007a1e0c3bf866f1256220c4868de121860c6434691d90a1e32c4743405d804201c4691804100ba39bc0a8c15108ca39da0a8c84b0d063a0c3fc891306ce455202ec84b004201c4691824d0082017473b81511ce6133474186811d1640dc90a415180e2093402080211a46017473b884b0cd6054401b80391ade378425880e71d0e49c4485913b1152485405485431d1638441ab817a82a301c412680410042348c02e8e7700d2212c5b080911d160d9c34089130ff23a0a02ec05d08de39ca02ec7691d0e1934034884b00ba13348d68e831216244c340913b06ce3a2c18980911c2200e46f083190a62465a038c34f00420d0469880410952242c085824d1a4e01c469b80751fb6353411f829d015e1a046aa91d31a3a0e344a08d15227635a48f885431a8215c43b5846f0de605440904341869e00841268d27008212a4485810b128234540388d3700ea3f6c6a6823f053a02bc3408d5523a6347403f913b121a430c32791f11aae350409387691a3210cc6a840af8f0a1e043704071869e008402084a91216042c33987850f0607d421888611a8201c4341883f1096191c14e8d310cce08ac87785191aa101c601080410ce60d3c69384a91216042c35b832f0f061e046a68fdb00e234740578da51aa902be1a780211a9a02bc1268d270952242c0858fdb00020104430872f0eda110437884631a6102be010824d069e349c254890b02163f6c00082a7071a21846a0890f22b2243486187671aa2476469880af068121861a78021049a349c02084a91216042c4a08d15010619cc35b832f121a430c3b487631aa235548e98d1d0abe441468c843308ca34c2426c6ad08791ade1148845053a0a9c69b883f1a990d3e1a7810b121623c4020468d8c9e481229ac28f0d990d3e020824d069e14d435b88f08a6b00f4220434f80820d3c29a891306ce1a3435bc067049a01041a784c512260d9c485913b1fb625043399227065e03f414e8ef91b721adc8e98e1b00fe20fc7718d690a86441404880391bd920fe3c28781130d1ade77c87850f022424781468d807a35b2243c487107e112a29acd852205131633980671d2e00f432784411d6a1a54327890d1226430c1b39205086641042878de500b20c640ac812703163852220c64f0f061dfc18d86670e5a143c93a90af22050d3e020824d10960d3c22084c50d061fe475844c588823a6c9388eb5207e19a43c1877f06361cb429a852f1bca13147524441909619cc0339227065e242c489913b06ce110475886830d023a6c75c91d3242a3854752868d1b66133c2378e9e8d1b44ec6b4854300fe44144e08de4888319fc2208e9e8cff244c1b3809508de0694752444192260d9c486891d0cd210bc033867303de1e142da83bb0b5a16940fa8441068209b40488009006e00e46b98de502a23ab4325869b099a1adc9088e9b091e1bfc0738eb90dee3ad2220c31924ce37921a7c067008219cc1268fdb08820d3c18d83191eea381432680390b031a4c8cc8d6c869f019c7ed89411ba219a42178673244e1e142da83bb0b5a16940fa834f1ef21bfc78e903f205a02546c981511eca1364485913b1ad2059471b807f0b010d3e0338fdb12823744425872f23a61a3471b80830b020d3c6c9458180ce05440598f6521fe136409389131c0a0d9c933444180821a64020824d0ce6019c9138941109a212c340844101fa0a7481f858123a640b4197890b227635a433f8543071a0104126887d203635744308d8890fb38a46b3886182a221822c0c067205a0cbc6eb8d9b0122025401c8e090632054400884d9121644ec6b4854302ca160471d444190961a0434189411b7a3c948e98e1f207e01fc033902d012235fc01c80b3088237c2426c0671fb601044a0884b01fa0a7433984a91216244c1b3902d07021a0c340884d1b7a3c946bf91d3022202cc3218e1e909b212c02086731282019c7ed84a91216244c1b3902d07021a04341913b244e0cbc01086e50cfe11bc4a08f4d160a37148e9811101663ee4714467f9ad2150c33980a9098a485471d8e091bae160603f9104870344ec6e88d9308de118c08880b31e923c741c080a900fe38da254c6990081122673d80671d523d5c7ed884d06ce40b46c58055115a19e40fa842f08de118c7a08f1509ba02a46e48e2d10fe01fc01b80391b16462c6fe42c38f0a0ee41d787810586372437084cf0d063c52020c24d1cf61224716838d004235140338ea90f0a1e0c0fa84a91de200f4048880b1012430c0858fdb1eae010478a84310d06191c32486630cce481489e8f531eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ea190c09d066e2bfa145caf915fe2d3c0ee8b20850f045414c4227899a3742108c02107720e9c10c821f0cc60a62057c1f50cd20d3c73d80210c0a0d2a02ecd4d1a460ee41d782c51a4e0a9c63340418f061e043438226804301740208247015e008476283211e29082e544890e838701940c89040804307d4020834f041e084433380890d16137410580af048e0084143852f0082091c05781c303ea0d3c33380210416137434580890422083c143828b007a3d6c71680650122202c2a7d0c323fe11a47a0452f8642385c032927e86430c8434c428b9e5a3b241458e26850f0a1c26b433ba15e10ca143c5a50b6211a429b8287007a3b3c7ad8f4106763dac8ec4287807a0a1c76c8ecb22924762143c2870677465c19d44dd8416070c057805d0082091c7718ee71d823bc434c891306ce12c604a81a908d23bb2105c1c3015e0174020824703ea19a41a78ec51e2a3c2c2378f110d3206a493941c3815e0174020824703ea070c333834f1d8a3c542588ee304161a62258c1f50082070c333834f00ba12c478c8f15015e1e143bf84dd091e1264366828f1afd1376327803d229244f2258c04103ea070c333834f09ce008423d80af008201740fa81c30cce0d3c78a82471d8a212c33591e50417244c1b3840f012a387c0d4819d1e2237c429790f0838702bc0208247004207d40e1820b09621a2c1a7884b0c9213742a78693121a244c861836706ee3b042078e1a8a9f3bc4716803d092e019450344dd81121a2c88d84dc8a6b3b3c7608ed90ea237a226ec4e70901135e88d84808963082c35581c3015e017402082471d8a3c541908d9486ef00f480f420b838602bc02e8041048e07d410583770cd20d3c7628f21064239421bbc20b038602bc020824706ee198c108820f1da63bd47b48d95121a244c86183670d1a10cc207850f1c02465c71843778416070c057805d00821e143bf81f5069e3c847718e51007a02c44868d7f218644c424785351e310d3e3c28783086234d2105c05d00821e143c181f51e2a3d4c218868b069d070e057805d0082091c3c2878303ea19ac42581c304163c547a98431069f198c323420b8082091c02e80af0cd6212c01081f50386082c27387850f0619bc12686630c8e10c423d424d9da600447b48699121a244c861836723fe103c7a284a91c61070e0e1820b9d823bc4771866f1e061a644898367081e386c2b3824c838719ac30e803d092e44f445290c31026243434c8ecf1e2a022404a81a903223d0488d8e2c815f0174020824700421e142da87830b4a07d46a28d2b1a6e10c4345884b0c8e34c432486630cce082c108820f084e35246a88699121a24748618927015e11a469d84bb203e125c003843d03861acc0d989710cde35643af8d5483870e9c1d7877f0c52070c386917d17920dcc66c41c38e121abc65241b3923a16dc35940af9a56354434c8911220224348618d31084e02243458d410ca614648ec8d3b087a001c021848f1a2206cc6a6866d015d06ce3738774815f34ec69386cf0d36484437b8d55015e4384907832f03863472057c3b9075e0b24953918c80bb010412380210f0a1e0c1d385ad075e1e042d8845500ba34ac69380af1a8206cc698842f0cd2212c8b382330d1235346aa85690a92106c20884b0836700840578455086e11f2057c02100ba351433881b31a62193c8ef8041048e0e9c1d7841b03ea1e0c3c2834f00420104123805d1a8a15d40d98d31015e34742548d550b1a135c3238915122244046938d2b0efe1e042088ab315522ae42c985910a9e1cdc5578aa5136e0ddc2e087c709b9135e69889151216193c3388d271a5610a41d383af0f0208cc11b86851a9a106c20884d689bb066450f44d78962135c55a8ccf197e1ccc369890289af1cdc36a8cb68963338c36a8cba8953158412640af869e0104010805d1a8a19c469382471a561e143c183a7075e1e040fa80730626116c6aa85430d121d7c3ab8647083a35641178413015e2ae453d86d51a990d3e020802100ba35140d98d310c9e19c421487830f0218bc33186670422083c6a48d511b2a243486184331a320d3c22d8543095234741898d550ebe1d5c11780af0dd912a686184331a32249c12681271aaa056437b850f0e1610f493a840d8d5a001c908434f8ce201cc877840d1a3906ce020802100ba1e143c1842f0cd2459c6a6846f099a34ea02ec04100ba091c76787850f060d3c217866922ce3d5c25488af102606cc0c08f40836711bc0d944a980ba01041a7884b0d123d7c3c28783085e19a48b38f57242a13347a0837b88de3cb21a7c04100ba3aa41238ecf00d23bc401e809110162024406880f218644ec8ac910109520d3c7ab84dd06f63722254c455004211f21bdc03d1d523b3c1d383af0efe0dec716819106263d7c3ad875f1eb610747b08659082649d41be8709177d0dee7548ecf074e0ebc3c081a3083610441bd832f22fe3d5c33b88a90a8609347af873717810d3e3c287810d0a1b8414e82c11b92133c16b8f2d08261b9c7b0405d8d320174190c91306ce068c04a405d8082017442586890f0a1e0c334842f22ce091c76b8edb0d32242c89d9215099a3b2c2378ec880bb01a4020824700ba3b040cad2651229017602e86710eee0d3c01e81370642342c0ca819d09610c86327803d0952) (ReplayFast.packedGroup 6 0x49c4486890b1106430c89d91d90152010c6ed8d63022a3e8a143c671067101c60068017026e15d42d885a50a6e19c403885190a3635447038135225e38e4485913b015101c60068d85002e15d42d885a50a6e19c422a8021074e1dfc1da8a4d192a11f40278071026a0c9c10f8c750cc60a1c19cc8831c0d0a1e338842924e21c1c486890b1106240c861884d1c0101c63c08c970efe3254338857508aa1ddc2d685b10ad632442a4854b0a8e151471c8cf91ca224343ba90c30f8a10f42e4848510ca253c92d87ed1901003600b857508aa00842d685a50b623bc400685371eb6146423e8071050e04d42b58e2d0a963242143cecf1eb60e9c1da8dfd064e0bfc63a400d802e15d401087830efe199c35285390e5a0bc418d800c82fb0c6c29c872c801b15d429c8ef11bfa3b3c28d800d1ebe1d640be400d834215240068fa682fb3b3c2ba83a70b5a0ebc2d28f61083e1854304841519b904d603c804f00420e9c2d2879f225604540e740718cb201ec6fe849b1136228489d90e900e238b42a5903a80e3013c01083b9074e0ebc2d280711f4639ec08a8d6909ee073c108854302f60dfc04b407b804215c418c806f0cc60a1c821407180f63e8c1a9811311ae08f200bc021026a01c400b87030eea13d427c87ed1a1d005e2c9835f026a01c4381876f0672193400b8021074e0ebc3bf8781082605f40d88edc8827164c1af8475026a00841d383af0efe1e040d88d58881b3274307417d8ce21a54485913b121a430c4898021074e0ebc3bf878102fa3c1c0d8cc9d083a183a0bec06906ce10a43bb81c302fa00f467c84a903610d7e23a80710672193409a80170eee1d7c6868f031db6355448a890d1216244c861913b06ce05f219cc135002e3d7c7a0875f0127164c01086b280e3005c0388f411eb61d6c7af4071802e024c32780711b09024e09a80170eee46b4486890b1226430c89d836706be024c76c8d0b1dfa05f423a8d5082fb19c401e9205038622a489e84ff0bd212142e28338812704d400b80210d4a05f47608ded08ea34c40348039033a024a0bec0210d4a1d6c76d8e0902fa11d46aa435f80420e9c1d7877f0f023b2c7a68f4b0eb23d3c752841d08261adc643417d80d20d7a09ac017026a1da40be87631ef905f609a8769002e05f47af8f030ce2361423a8d550d1e24348618433240a382428783411e0611d46aa803d0ed23d7c6c28e3b031611d48e48d5482fb1d8c09ac4551e8219c47768f410c9e00842d285b109f211f421285371e9601bc2b38df880df013c18c89a902b1005e22a806f002e3d04302847c802f01bc33d842900421da423a868d002e35146a8864f0d1e243448590c3227610cc1898d191a3a15c41a0850f0819005e037868d09ea13e433d8021007a005c2b886490cc605f4347890d1216430c89d92050626143c1a081351c6105f6010831920861da433d872f08aa16b41d785b11eb61bdc33b85731c5a0c4c2aa88ab11461dac39e8a4915f21c1200bc06f0d1a1da433d80210f1e3d6c6fe86590dee10cc290889b114244ec4948313115238b42a1876b09b61c2c7b082f10f123d4c33185b7043e39ec00d801706a605f23c7c03d00d219ec97c468d88ea1da433d8ef11a623614347890b122644ec1b383131c361a3428783411bda1b4e01c92f48d1b1da47788d850cf61a3c48689271dfa1bdc27c80210f021c2c3b58f070f123bd43728ef90f522ce233bc5910681159e8588432881b193c010862f0cc623b40828d511ed23a1c90290af09b1041632786f70d1e243486189270d1a49d421e870b081a3522037c67b08aa19dc0378f411d96193c30e868f1cee242c89d83131c52021401084f90f3e11f2037c677004201bc2b384751a8a13d435986e702091ace7548ecf074e0ebc3bf87811ec21074209860f8d66321a26ac4d51101159e767872f08aa16b41d783b50b6238b42b983630aaa0cfc63c410589f23aa43748f531eae195427d8d8b020a00f443f808522e904167ab8ea907720ebc6e482c9165101be33b867b225e244c1b3806f08ea34ac034875680df00843c0806f09f22ce2037c67b225e193c30e847512260d9c03787a9020a159c6ac41058cf644bc48983670c9e187403787ab0f5211d427384290dd2183c369912f121a193c01087770efe1e046798d49020a1d946a846d38c9e159a037c64f0da601bc37384750ace3532037c0211ef63a3c23a82431ab201bc3abc03d01211b4e3e28021074e0ebc3bf878109ea327420e86b399061f1c64246778e5e00841d383af0efe3bb476086771e0e1acc20e8e9708261ade64284f50f8e320a359cec100421acc3b786a51bd91ace3c084751a6206745cb46779de23bb467f867b09ce10a401087770efe1e043e286e90dce183c77a8ef90c964794486890b227611d469888a90aa604143b28efc820b1a6c37b921103e207cc52f8a5514b61eb4082461d80ea0be2302c04f1dda193c33d85a50b62109429b8f4b0d1e243448590c3227610cc1898df9204238a22dbc07500420b846c588a5102640b423a8d4480df01a40378dc508ea34522b8c0591fb1159e01e81a3239104163c78791020a1832297cf750d4a381226ece010d4a3da225ecf030022127c6cd44bb9e0e3d3c8ff8f7e850f0ee41d38286834b06944774337804216d42d284bd05c2)) (q (ReplayFast.packedGroup 6 0x199c352834f0dfe191c6fa866b00e202a63b4817c80e33ce4739864f1d920a944418d3b08da3ca2023cee7001a3c2c796864f066e00840fa80a91b060844798837d218624340238f370cce0d3c26c8e72808f3b9c327849f084e1c0c16c8071008d0b663bf8c8c84231e143bf8cda81533cb4773802100aa46d410e82f10cce3cdc0548319008a37d20c8cf390ec23cf2054c00d1e163cb40108055043a199c79b82e11e623b9c32784271a060cdc3bb877f0f023b24023857500e2327c646846d0b261644248849d0b1a34ec64d8b95192a32642f281910a2649dc2ac40718f123cf4038875f1e7101c626486f70cde242c0388c63146a1ab448140718d5e1ac45238902808f3cdc77385a50efe16c479485370a32322463286b1192901061d3877f0f0201043af91b901510116327843309b6430c3128fb4801b003419b80210f0a1e040228ee7008e37b43528ef10ce236140388d7b05c23bd4349890f22b23a5c0c38571063218bc821826d05a60a7426686e11df1061e74b83a7075e1dfc1bf8ec080e3011474b80bd004201140238ded0d4a0164108831900e209b413d882b1de901c67608efd1de219c41058e50808f00340228ee7066e00843c283a70b4a1dfc09980711dea0b8433186cd1af607441368e971de2011c3bf86e31e0e0b640c381bd17f50b663c081bd17f9061e3e4840b05b101c60228ef10c9619c400686931216042c099845500421e0c3c0847708f601c4317866706263c0c0c38e6b108a163448d41879dfa3bc432586931222440409986210952207429a8e1b065e0bfc0c3837886270114778864b0ce20034773869312160cdc010877f0f020ce41918e6b0486133c6dc4071801a115423d804f08ee0114778864b0ce21a4c485913b0d560cdc01083a70efe1e041da821f00e23c0c1898e1b06460ce4735868511da347c3794339a276042c21481ef108a35a439987371206327c3568c8e8647011c773407188aa003423b86ab2105011e2668ef8808b01c402280470266003419b80210b4a16c419186670a7e0ce4338833b0ea23cda19dd01f215e245219ccf2d1eb6125c2908c88864701c432a86ab008a011c00683230ce21a4c4a6890d0a36148486186f3203e3ca43b28f36864701c432a86ab008a011c006833708aa00843c283b90f060e9c7968497149644f423d889b113e013c48f821d04da488c7ab916705320b0c5798e7a80e301140068021074e0ebc3bf878100e23cb4338894d0a3614847948f370ed208163b2835e815304dc79e40939e8a0b8410240718152011400683370b2201c404983231ea600841708d8a8647008424c8c890a423d6a049c04500e20c5c48a833b050d01c601083a7075e1dfc3c087690eca024c18b807106723dca038c021074e0ebc3bf878105c20ce46ce4045804201c435285b10b4a367c022428780423da41708d96808b0114006845508f501160228071001a3a7c02c8021050e0c641914287801a0cdc14380210d4a3cb47648f31074e0ebc3bf86711b2a243c8ac837f883610446428c7f0d620b6203cc0a700ee01e46e091351c4d0df602184e2850f00843528f370cb2198c38d85711d3e09b476482871e590d7e79e8339883a04da143c67104161a4a09bc593081901160388045026d05562668f6480df13346c94045892e126403780210d4a0164006845508f60ce4143912b02aa26a41be8d771b2e362c6b3865900e60114266835f1ade090c6c9437d80420b8408784cf1b990a1e24c84970042016414380a700ee01e41af82e11b9a44d4718435f899e3572143c0210d4a01642d282870c6a0ecc10e433980b20084191c5a52086055c0ac83b3135101be010800d08aa15c418c86632086363c23d806f01ba055a09bc071001a0cdc22a80210b4a322409b831908f6410c0ab83b300dd04de03880a9001a0cdc010877f191a1a9402c8455026e1c24639859319162e340f28bf508f6292c5978287874e169404d8d17019e073a09bc0710042003419b877f191a171c35287771a163d6c3388b8d026e3da417080b11b2d04de32786710d26243448590c32276407c00084cb098e116c09ac4ff097e4b12054c00d002d01c6006833708aa00846fa8135015201c464481371bf211e428c84251c0d04de010877f191a1e043b48e070e1231cc3b585930716103470540a9801a37d428780a91bf904d601084970932045670082e11ac502a633880a90162358a054c64f00420b84700849721d64792038c00d066e37d405480711bf2008408a87651bfa0c5c6b182e10de50456006845500420e9c1da8327043e013c23d40a980420e9c2d2877f076a16c4331866706463804703853f092e3224646870918e501c60068575002f115423b400d8042005c006867100e21a9408a8137225e220c4858d192276013c33880a91bb601e427c80a6822b01c433387830efe005c2ba80210d4a14e4396831b074e37b476081a105e2003433885a509f2073408a8ef523ca244488090e906fa10545838f070b061d642a48f02822b3b0401083a7075e0b846bd89bd1d2d01c60068671002e15d422a85a50b6214dc6c280711dfa1a54485913b0152386c08a851d1bda04d423e41158aea16c42d28537004211f409a8ded03362e3a038c0170aea16c42d28537001a19c422a802100e211f4027807b050e) (q (ReplayFast.packedGroup 6 0xe9c1d7877f0f021b9c20e81371e4d029e03d80410016192c01080a7015205d47ba81811d0619cc0764181a47a0d547bc866f01db03b42348f4882eb1e143c086830dc20a74082823f01fb019c02f40a7808211a403d8041004203f4339866f225a430c34c891306ce029c7658e771e9a070c12f8e2881fb002c07e8113a186064207ec4310016192c01087850f060e9c1d7877f0f0207d4349891306ce029c7a486830c8e199c37384f5036212ea053d1ff030207c203dc0410016192c336807b014e03f40898e971a4e3a4c01e81ab0d26430c489836708d23a94076903304063ad401081f50cce1a940ba41f180423b047658ed920661a946f441ab8cda06463258fb4822703f40538112815300843c1877f0cce1a9405441139a4e04142628e6481fb003474d40a7801a11ac74d407b808201ec235804100f619b4005864b014e34c4349890b1226042c1b380fd1cd604142588ec081fb0a9c07e4105804216b42d8868b247a02247db835521b211a42b640a7808201ec336800b0c961aac01084fb0226029c68883751aa242c4213866d0042064428c91d9020a00046aa88fd24f6348a0c8c4691a81029e32584fb0d9e1aac010877f0f0200f4905890d121e244c861915906ce44c4053802107720e9c14c821b1b2e10cc6b183192085044e020800b0c9613ec03d80212416243448589132186042c1b38191022634446bb803d038644c46b381ab053a0a9c16a8d6e8357021c01e866d00161aac01081f501fa35bc345923d069e097c23490d9065e199c25e8d870a860d6c6cb4191a416243c8ac890d2186010403d866d0016192c01085a50efe16c421e8d71129a34ac0be8d190d4a0644234853683233254358841105a1044e905890d2186010403d8021022611a46a090330a3234643528d5082fb0a7415382d51a45044e3c0877f00420104005920b121e456448690c3007a44c4367807b12260d9c053c0a7022505d61a78de082272cdc59c86b10daa0b4a053c3b9075e04446b680910592018c16a8dae80f7002c32586ab001a3b8c27d8d7f2416243448990c306ce01ec69b803d1ae2044c05381110122018c6de41138a1e00841d383751e4210cc6f8831906821e940c58e1e814f00841d383af1d8a106c2088b2c80f700347718021008e11d4788807b20661a946f8407b9e223b1477183a7075e16942d88f210a6e106c28c806588223202023c00d1dc616942d884251e4210cc6f8807b08ea14da005c00d008e3b8c78c80211e2a3a6c3728f1d001634dc38d826d009e482c487915913ca36f403b8113014d002e78a800b24161b9478e4035a2ba35b2005c64f00420b846bf8043121a244c861881706ce00d493a8095012209b4287800b00ca031c70f81bb027a26046f8404780421e143c181f50862011c7788f5305c2198c6c5834f0c8e3aa40218e7b0cd61a0c7ab82a700e201e62358d4480e3019c7d74047886200843c287830b4a1dfc3c085b103ea011c34186470cc6199c3738ef51ed23dcc23484f51e8a14dc035c519192a325c3e38c92808f01e4023806b1eca13b4108406b8cda482c48690c3006a01ac01e846b1a9101ae01a802100e208743338f6923b201aa072c1c31c6101c6027846900e100d6010882b042200d4249407983ea3bd477c8e970cc60d3c73588f300ce11ac698404783ea011c6cc8663069e24ba023c43100421e142da83bb0b5a16940fa80471d5a0b843318d73069e1bfc0218e650dd211a43b684410ee5011e48690c30042011c7b282e11b26010c2348f4920664764297407180423d146a4903301da1372023c66d08621e142da8783077616b42d281f5008e1a1c37f92690cce3da42358d4901da01ae2348f44808f243c8ac890b021609b401083b9075e1dfc3c0806b058a011c7458011054e1ba46388c6f05a21f247c0406b886200841dc8783074e16b41d785b103ea0b54345923d01120d3c934821721b20a640d5846902ea15b2023c3b9075e0b1402386e91cfe11ac15380fd1a91011e010804708d211ac3b9823f1a45011e3c082a701fa31c43d4846b1ab1010600680210f0a0ee42da8783077616b41d785a50f0207d47858ee708623cb402380411e62198c934834f0dfe3a7c33586831ce60b1479c8f35054e482c638890b08ba042c63687370451010635586ef008e07d43c18785001a3c2c21886830c8e085c10a8f2d00d601c413680210d3224344858e9f008219cc73987cf05a9010679b8ee7218610cc6fa8f2d0c9e0df46c184270b4a1dfc2d8807900823ca429b91d90a32001c21e8c9518ea1ab453640799d923cb479b8ee70c9e109c3bf8f390dee01e491e8e7303de0be419e890321661ab463e407988620ebc1da836106c6022426b8127248201e2035c00d1e163cb40388f37008e09b4773864f1a0600843bb817d1ce648f47db832f06aa389c79c86f70cde039479a82431b8201ac347890b122624b41b3873d0a9a3ca423687571a75039633786f70c9e109c34d84d10e76243448587ad0f5624748619211125a488c35a81f1000e07cc39e8491093a1e44072927482fb00347858f2d00e23cdc023826d1dce193c21381ef0ce605f479a869b09a2243448e92110d6a1bdc3c4819082fb09b47968e9f0f9e20fa038c00d1e163cb42188ee700421e142da8783077616b42d2877f03ea) (ReplayFast.packedGroup 6 0x22c03e807a8117024c0458f1c8127119c003408b8d560084003834b07720e9c14c800708ce134c6de807d80ee043c8ba407b899e089a03ccd3700d713346a640638042444c4dd40358d5600d403140659b1635bc6cd8d251aed018e27380071096002c04584e708fd01162b8853a806b001c42580350d0a1aac273866b00420d2c2da85a50dba01142fe858f061a123c26080e102120b0c3258693121e22742754045800e1aac2738021069616d42d28591061a130407087290fda0a2a020c495061900d62738be2801b13347ab400b8d061bba003c00b09ce001c045800d006a1a2c04490d90b1a120201ac041001a001c00580350c96011474b8e6b00ce03f447e829d107e3be2022c00b0082001c006803506ee430c486892e806b3bc473d803d0caa125c01a913c8083001c0228ef51ea600f432780411cfe011e3398580808301140fa87830f0a003421880411eca1a0c32386671ed2001c77a803d1ea600841218dcd00c6024440583672186244c8ff84c91e8a00443b1824c80830104022c045001a10c4003800b09ce0cdc010878303ea0b84331821124d20d3c34180470932362c6c98d731ade193c13e404783ea0034331834f000e3bc40668e971cd6019c4794045801a002c273833700420ee41d781f5008a3bd406686630d9e0d3c74b82c5008e39aa022c00d0862001c00584e7066e1e0c0fa803d008a3d4c331821124d20d3c754866b0d0639ec7ab805f854e01c2022c007007a022c006800b09ce12043279131114a430c409890d008a482407640458c9e01148818e7e808b003400381f5069e199c7b484c900221d8c25480e51da50036003808b0016139c23d4007801a001c69b800b001a3b8c78a805f1e32013c0108e9b008a35fc0328e6f0d2e36f403b891680cb0034010800b1dc63c5402f8f191d36125c2738337074e0ebc379806500f63b12032c00b001a3b8c02f8f19015218847908f250cde01ac3b58f10808b193c27d86c1008a3c741218dbc80bf0034771864f0016139c19b802105c208446bf826d00861264498889f2186206448689751b7a011412192091e3901166c880b0800f002c010800700be01146a48d3105c203b44908d10808b10c401087850f0607d4027807d0126033423680a701da3d147b286830c8e199c7b4851900f2363c48b8dcd1d5a1a5c73f82d5053a011410c826d0a790116756802105e2011470083191da625cc03240798126033423680ed0c9e002c49890c3121a01f4347867300f239fa076c431001600843c2878303ea0b8433186470cd61a0c0588d92819b10c43c2878303ea3bd477c86630d06191a049c00b09ce0cdc0fa80931dea198c108834f1d2e09b473582a70a79024e336800b0042193c236868f121a430c49880932066033414386a50229024e01085b50b5a16942d88092819b19b4005864f0d1e2434861893100fa013c01081f523b2000406682e10cc60d3c6b990911add03366c7891709a63732053c0210b4a16c429c86a50a6d017e00384310016139c19b80210f0a0ee43c183af03ea3d4c77882e10cc6362c1a786471d52126473d86831eae0b14023c2a718d1001e218800b09ce0cdc3c287830b4a16c40fa8047000e017c7788f57092e1a0c32386671eb611b47a085370a323d0427385ad0b4a184c3038ce880bf017c77c846d0c96013c01080a71cd619cc347890f22b23a5c325807d1afa36e441f8917053a03346bd40a783ea1e0c3c284310d06191c3338eed1dfa192c03e8021247a0cbc0538fb7240e386c781866f0dee15341ac40a78016139c19b80210d32243c8ac818680bf11b402f807d00f101ee20d841118fd01e60fa834f0cce008491e868b21b21f7401085ad0b623edc151405f8016125c355843109ce0cdc01087850f0616942d881f50dde1a0c323866700be3a1c2368e770a6e1464644406b8226194a02fc6730d06192c3c287810d262434861901f000232e402f4007808e1aac218800b09ce00843c2878303ea35146a68d310c961a0c21384970c8e199c6a8806b23ca243448590c3125a407c329843d000e00046a081b30c5201e4691805f053a20fa03cc683247a022419790d90a86157439e8d5480d735143378d5521061202023c6ab00831b3c46e800b801a0104023800b00f23c52005c047001a3c54023806b1eae3bc401e80410016195401083b9075e3aa427d8d8b00f6029c16a8089059204448ba40a79d9e3aa47ab8e7b0cf20a9c47f846903523d0203dc041008e3aa40358f571de202a40828f5b1cf6019c7ed854f108d01ae0238ef10082002c21880210f0a1e0c2d2877f0b6207d434186470cce11a43738f5b0a6e3d047b085190f123252023c041001600340108785074e0ebc3bf87810c9601ec0238ee31df211ac34186e71a621b8478384f5053a103407e841d020a39aa023c07b0082029c0068021008e01ac78e83a7075e1dfc3c086e709ea06c4793406b80421e143c181f5086211ac6a686830c8e199c0354047804202a4023846b1a9a01ae27a86e71ab211a46a885a50efe1e042d8853700d63502023c00b0c96003469b804721862434347866f1b22188479240a780f60104005800d0042022c0538f1d01da02a4790847d0efe1e043738f270f12327c2c987630b1a10347928c99070e1cdc63e40ed801a022c23e8f1d0042)))) (q (q (ReplayFast.packedGroup 6 0x3602580e880170f54840400783ea1e0c3c28021000e10bc1a586691376212c178800b001a00d479480391d9200dc287830d1d3e3cb4008842f0f0a16d41dd85ad0b4a39cc02084670dfe34ec0d28f38808339cc7858225096e23cc79c86811e6900de01a800b1e5a00d400580391d92003479480071096008401b86a51bea06840208f350d061a143408f0b044a3e9c79c4041806a008401b800713760d2c3678727065a0c3201bc0350016001c425866b1e6e39440058035000e212c01089bb05e200347948f370c9a00dc79a890d124e1c3c37b8f390d0e1a247858e7325de3a7a01cc00d001600d47948021000e26ec178884b0cd20d2c2d285b1063615c479b853b1bea0c3428e8f2d0c9a0cb401bc6830d0a1a047858225006e3ce201ac021000e26ec01a8727007100d60108007001a00d433485710b4a16c429d8038806b001c01a803989da0c3201ac00d000e212c01089bb05e2143c2388463006a34ac7678ecb1db23b143268069006e3b6c34086891dae399c4798e92806b001c42580350d121a0423880390912351201cc00708e2212c01a86890d02118c01c86991216042c0208e6f1e3a28e474d404187720ebc16280070cfe001c425866b121601a44898367021600340108d8d00823a0c816838080831e047ed8e7703522e1201ccd371a4e3534691807511e500d600380211376444c006c00708de002c796800b001a3cdc3268034801b00340058021074e0ebc3bf8781040900d6006800b1d92001c425802113760d2c1d383b50e060c9c23285311e160c3401a8f350d0a1a04739861d1e7100d6367869c801b002c003884b0cd600844dd831b006a00e479b864d0d1e00e40058021000e212c006868b1e1619a42b88df512260d9c23986d31a7500e62378006806b001c005837a801b002c003846f1e5a002c010800708de26ec18d8f371ce619a42b88df50c9a440c489836708e6119469d822524cd002e003803508e600e4006800b0042001c4dd8041008a1c9c3ba884b0d121a04343803509ce0d2c34c890b021619f4083832d0fda1fac40d84e918fe31dc1b88b8c808b001c425874d008300e40058063000d00e60058035000e19a401085a50b621094022400b8042001c1a58669085e1e143c1830d001600468b3869c8017001c186802106961a74003830d006a11cc0058021069600443648f448023001c334803508e6212c340830d001600841a580390022010435285710ee100e6003830d00420d2c1dc83a723ba2cc2008c007006a119c186800b00420d2c28e8039084a1b2478c8ed31cfe12dc00840418d92380201cc6c91ed100de37b91f122ee1c3a006c0350016001c0108669069616942d884731ea6003421285710a761b24186400d806a001c2398f4101263c544258669085e1e143c18ecf006e39ec8b3800c806f12dc2668f5f0d023d5a01ac007006a0174020805d0042001c33480370ae226ec18d8035109619ac1a5826d085e1e143c1805f1e4237c432680391d36011c3488e6f121e244c8b3915906ce3c7416989e5095e0a746de8e1f06a64a8202fc1f5000e19a41a7805d02a2001c02e81f50cd20d3c2d6842f0b4a1e142da83bb0dfe002c033806c80bb00840038035069609b44258d370d06349c6a28d4d02fa14f201bc035000e212c334842f00421e142da83bb0b5a0ebc2d283b503ea00dc69b8d2b069e1bfc3418d2306c2355419e805c806f00d40108007069609b44258669085e1e143c180370d16459c78a8e9b1d8a3c7410587f8806f00d40038037008302bc78a4037806a002c003884b0cd6008402082e100be35fc74d8ec51cde00dc038806723860a9c79286811e39017e003884b0cd600841a5826d0cd210bc3c285b5077616b42d281f50dfe1a0c032806b1d263b5c02f8e6680d701ac7328e830d3214f448982a906ce36bc04a840f033a06a47088de11cee157c5fb406b80ce470c75c80c31ef101060108007069609b44258f191d5a39fc341806701863d9201ac04100d2001c01a8785085e1e0c334916700160084037800c80831e14003842f0f0619a40458035800e00d422a800b09ce00841a58f530d92010201ac03500d6002c010806900df40fc048803700de0b840aa40358016001c42580210d0200d403480791cfe0b84032831480f3001c034884b0d02002c036c06d207e35b2036c0070cd2008401c806505c2004470091c30ae23b4a032c0070cd2008401b83290ae2019201ac00710961a043678429001619ac01089bb05e20d2c13686690eee33cc6938d231aaa07bc03a91c31a560c6c2b88d511a321bdc264864d00da2434485829f124e484489d870d0e1e35a42e385170aa6131c22288868017139c003884b0d5600d403e800b1a6e0084003834b0d560ee41d38299085e19a4425803500fa3514325807b016619ac3bf878108aa029c69180791b021a04349829d1aaa242c47283391a3a038432140a7806a01f40038669085e1e143c1808ba2ce01aa03dcd271a8a1e143c18d151afa348c345916700f634da03ec021000e0d2c35583b9074e0a64425809301161a1403e80a71b7a3c5474d8e6f0c9635f2053c08b0042001c1a586ab07720e9c14c807d10961a04342866b099e36bc6eb8dc900ea192c349890b021644ec23991f11b11022e010800706961aac1dc83a70532) (ReplayFast.packedGroup 6 0xfec521402b871e29aa012c01d035e056c0bc401d803a27fc1c7801d248e28b200ec17907fe0074574817907fe263c1ff89d1005e077c0eb8ae313fa041458b401d82f20ff400e8a8707fa26ac0ef804115050076017801d1526467494a8a8d162e032200ec77b003a05e41fd83e5005e467401581f7004a27344e3929503b604544c9402585b6077c1b78add004a09de1c7924683ef0b84538402584b20092015c277153100961e281af110a21ac184813314ba295c9548d42803b00740158025145a077c4e64025805605e41ff82d9004a077c4e8402585b200ac0bc802507fa077c4d5402580561f1c16c85e70fda17040bc83fb07ca009401782f90f66421417f817703ee09de0ef89ae83ef0f1c0fb82db04ee411c1a18fe884ef06bc3bc81f703ea0a9c1508fff1fbe22340b08949134a09dc3cc42ff85b20bfc01542f985b200ac17c82ff83be26b217cc94f127e1de40bc83fb05f2299c4bf808b152e26bc86981e513d10be64a781af02f20f9416d8b3f05c3077c4d242d98fda00ac2e0877902f20ff41fd83ff07ca07dc0fa8a03141a28c45088a09079617943e382db04b20b6449e87990daa1ed44a78b3f1cc209dc75d42d9929622143da8ebb054e3a320adc2db0ef20f9459f894f076d00ae8ce87ed0c36295a00ed19d0e0605e41fe83fb07fe0f941cf87e5252a1e841a485db003a29c45718a9915062a344fb8c7b15922afc3bd82db04b20f144149074803b1c0c3f28349003a00ac0bc839f0f42176c077802f252a056c1fe83fb07fe0f9416c82e1152a2a745188a8b158627f456883c505b606bc12c9075018a05044138d6111090b86064877b078a0b8450d8a21142228244ea907505b6096441d42e183b6077c4c942d99406076c4ef41798fda47b48ce8423071e0f540a940c98192279a0a9ca57133e07944ed40c983ca26b2016c02d228501062c98041259a00bc58b404185f2010490c80c8808300bc00e815305c20be416c87e30ba200944c9896313e604fc02090f913ea05e40b18fc2808315e44fa84f700810be690c896685c31f8c2e8871f1aca14ea16cd2ab09ee25f216ac5f914a10b4e16d834685a31ae416887c10b3e16ac86283a30d510b461cf83ab218a168c35442c3843a4462156c6df0f850aa613d8476854b1de42e3886485470b348a1429f8352110a134c029004609a214ac2f7167500b60168892850f1aac6af423d86a608f2029c7a10b3e169c3df90a102d1007e0598053003d09f631b838305c618e4317821484f71a7c34181ca84eb13fc2f08558816f1a8405b848c803f007c6d54271803e3422134c01f1a2d07ee00f81fa84bf007c32b424d803e1c5a0a5c01f029508fe00f87228453007c5f74227803e09a2112c01f0f19087600f861e8437007c1804169803e05a210cc01f0559050e00f814282cf007c0b34217803e49a210ac01f0b99084600f851e8417007c2d94205803e4b92101c01f0e5507fe00f86ba83e7007c38c41f1803e43720f7c01f248107b600f91668397007c3234033803e00ca0e1c5f90e8e1eea0d9c383222104163f38105245906c627f85c7143d012e2f2804a835705cc04b41a9805a24f20cec007033a390c6b9827f1d5906960038e42833b001c0d2819d1cb1069613b82751b1d067613d8d6a81b3007c06c89228233007c08c8033019e054a0c3caef030d064600d91be830f337466f8579177905560aa8bdd03ca2db20aac1db03be2d5a024c1ed0cba012493540e5a5024aa2070c8cd116900e62f5877b09fe16f430688f51296234c3d987af0aae0e5c26a402d92960eda013c6ab2581007e00f919d01ca009a00fc7ed005a0f4c0aa80270c6a007c2118421071e0e2c1d5821f007203840bec0dd052505d627c86f081171f1c947402d82aa009c4cb802d02fa190431a86cd011605d20c0c38f04a905f6869815501c2009a0bac7ed0dd905563f784f50de2022e045919d004d05462e384ff027e287a045c0e50116190431d86e1132e04de3f6800a822b205458b41138b221db2084c9470aea47a2083ccd1210904161a48533255103f649f879281db001c1dc83a7052903a61c492b681cb039496889b681cb07a46a540e192d6077c4b0409187be0242061c8b711f5022e04581e10185033605e84b2818707a44ce40af8a262202036c40500d9029e45e860c8117022c3ef83ff219e265a045ca1903be26da035c6c5252100d61ea92448063100c1c38749147a46e2016c7e906924a443638d5b0bbe0f8c016830308461da401a4027814e2a444e5808b155e01ac4fd83d5085e10d48e58a9b05b60dbc01380310f8a1f943ed8ae115ce29f45298acd15ae1764054c5890a6d00c60458031155d009e0458aaf004e00c6211838f14b1009e4e580a71522022c557806b13f60f548e58a9b06de10c401880270f8a1f6c3ac876515ce294c56b81770add029e0459259155d025639087e50691024e06e811c8123037484f408b93960774515407d8d8e4b0203dc6c5258101c62ef83e325221e8c038407987c247ea038c6c7060501be35584c280db1b7c164406b83fe272a033c5dd01be0742032c3e303a1018e2ee81ca80bf0f1c84e844280bb178c025c4e91131011e2f28d78808b448430640418bea184201cc99704e100de1e99244806b10c4217802189f211da008c3d10841)) (q (ReplayFast.packedGroup 6 0xe968ce85c10b922b021cbc8811162129a1bbd19d050e2b2c2e28ac0850f16f42df8aba832f109c216842b0b7a0dea0c1d19d030627244ca81970b7a17044df817d139d065e8ce89c90bc210b4214842b032e1cbc68388d5075e0a1c4e9919d139210a421681970e5e341c40088f90bc20f8c1bb83970c190dde1f1919d139210a421681970e5e341c46a88cb084e1f141a487030a46298c4df4287a33a2724214842d032e1cbc68388d50bc210ac3bd8376832f46744e485e1084e10b4214842b050e341c46a880112a20e944e9877b032e011c43287c7136a3bfc4e78d5b252a460a1d2d19d139210a421682871a0e23542f0842b074a0ebe4e7877906ed0a1e14389cf075e0ee44e983a58fa60e921dcd19d139217843bd87e107c6177c213842d08564a441a48a630e0626fc29188c9039e220431e8f04875f0a1c4e783e3233a27243e283a513a61f2c39b89b5237226c21d2d19d139217844cd83a507fe07844da43a5a5221aac1f185df084e10a421587bd0d9e0e5c26f88bf1166073c4af84a101be26e21cbd19d139213a40bc89b8850f0a1c4d88779233a27242f0842d08520e5c2ac816b13350a1e14389d3233a27244cd81e1136a0f545844397885a10ac46a837790ca0d660d7899a850f1cdc4d8919d13920a1c15fc9b503c2266a143c3d52395029e05384de83070a1c0b1818313ad065e2f0842d0852341c15f8801072e4aba0c1c197050e060c0b1834f02c60d642f0842708560ebc8698a23143a17642df90bb017a0e941bb860c875f058c4b443778186128a1acc7c514464a5451787c70f7228ca1aac1df069f07a450b42878306065c1aa81df085210b42f0855911aa22cc213842b03d20ddc85580bd050e0d642df840b094d0a1e14390d3069d0a1e50e90ab017a177c214842d0bc2156446a88b3084e10ac2df8287094d0dde213842b144628bc50b89690bb217048698d052176287450280bd06c71ac4253435583be275a0cbc183233a27e4565819715ca28a40d781dd0bda058c556898d07aa0ffc8ce817315820d5494b8ade86ab1de41d7434b8396213a0cbc5eb0ef617648ce8a29035e07740b18377155a42ec4c680df158217240be8ade830746741a58a2906aa109c214818306c63ba476f846d032e34b21b1c355030610a41dc81978b7a109c21684290316065c1b1827487730ee478684731a650ee623284671a79060e2de85eb0ef6109c21683b906ee23240c1440b8d56260c06e92c114d21ac455843818b7a109c21690ab1aea28bc09987c70a4a4a2c306435586964674213842b1452275c51985e103d216f44b48a1721a628741aa83a50946128405e90ab145e1ac41c043a5a33a13a45144355884e10b421488b1116a234c466835486bf04cc03143558ab2060e0c18524869707742f6835506be235446583a5233a109c0ef8ae513f22ab456f92a90fae04cc1a4870306950e961af8163035e46741d281df0b8a27e456f898d255a2b02070c427085a10ac07043bb86b22ac21dcc42d08561dec2f58880857f10b421482be875f17241bb43a58ef617ac1bb4381806e2812070c5c509460384292437f884e10ac2e4923b251d0dde216842906ed0afe19d82be86fb17cc440437b897e14921bcd0ab1a4204521bbc33b11aa15621bac945116e129a1b1c8d5119614921afc5ed035e10b42158579054a0d7a1b0c0a5011d0d7e46a835486b71c0c2ea4359953e260c95689ec86ab10b421481630ab10d3e94a8988869714a42ca852c86831b1c3ea9290867710ac21688648673100495942c1858202cc3ae431b8d561f14948430184ce02ea161c3df039d0aa616d928c84fb043c410401d803a0c6a13dc01d0601007e00e801e84e30074161424d803a09ea11fc01d055108a600e827c81b3007406c4119803a0462112c01d04e1087600e824c829700740a5421b803a08fa10cc01d0451085e00e8224842b007410e4211803a086a0b4c01d02d1082e00e8218840b007410b4203803a08520ffc01d042107e600e820a83eb007410241f3803a080a0f8c01d03fd07be00e81f2839700740f8419f803a07ba0c4c01d039500ce00e803282a706240cf8f8480570fdc845401d803a00ac8ce833b067100768ce834102a600740fa80dd12dd07d60fc81f52472007219dc33b144e0ce44d981dd138d0d1e1ed817286870f8c0fb4341948a27fc0f08a56867726cc4cc4339942a26cc55543378b261862198c3cb251e1ac48de432d8d9e48ba194c5c123d6110a191c2db0fe10c6e2ec81f110790c6691e8d2e862b1bc434f86f2809f094c027824e86271c7c3f0876c861b1724242859c86070f8c2824301836e07bc1d242ff8f961f1c5df42f98db646da13ac57704e900c63ed803085a30dbc52942ad8faa0b42026c04d1f4509a620282ac8037006c13442f78be61fd2113c3ab044d02de25680b685e70f1417b427f84fe0bca157c2af066105761f7815c842b100410a42e1836e32aa138c3db04e108961c1822485b30fdc42142a1870e24da113c3b9044d07de3e98a6282fb1c7c96141798faa1e8a0adc3ff0fb60b2a082c1a917fd03261ef817c80cb0b6c4f1404186da0b6c603402f85b629f2012c5df00c9007692c802b146e00ac0bc83ff14c200ac0bc83fd147600bc8ce802b003a27fc52b8a410f8e0092017c02b02f2) (q (ReplayFast.packedGroup 6 0xbd42d4817902fe46dc36d86d703e628fc0c4417985d637da029c77f066606e41ee87210b42167c35f86b900a605a41d487010f761b6c0f9414386261afc35c80e78e961d040c440e5870e464a063c6d70559012e3aa8268801f46745148009233a075c4e44009a33a0024007804b1596050c004919d1392031c51481dd0fda2ab2063d19d00122724004919d01ca2b7c514804b1596031c54781dd22f62ab2063c5c70ef24674213842d027e1c2429588c901ce031a072c009233a27e403d919d0012012c565800f01ca050e56a8579139103963f0804b06ee00248ce8ac114522b2c4fc80e501ce2b9420581f481cf06bc216842b0ef60df2072d2910d560d243818427085a10ac45888c9094e14ac05e8133004903861ef80dd03a1012e004919d00962b7c0708a29035e17c44c680bd0ef2467400489f9084e10b421580df01ba2b041d2817881c3467400489f90bb2038485d8aac81c346740048a29233a00240ee89c8818f0cec572404ba33a00240be89f880130ebc0258009001e031c567857d139d031e063804b001e050c07080e50f9617943bd92ad050e07a44dc87e101cd050e4c4857d12bd0396551857d136903863f2861b134215f452740c7809600240078197018e2b4c2bb8adb01c209b4206814281c311740fa40c7801e00240258197057e031c3e981c30d0607d2063c0e103c2039406342bf8fa609b69488427085242ac31e860920d1065e5758acf0aee104c20d404b801205f41bd4009801e002402540e581ca15f42bd8ad302b62b1a072c9d3137e056c2bb89c28097182402583d5084e10a430380e513a6056c3ed89c32372266c4d8817b02d63fac7f684631fe103962bd81df144a056c519404b86aa0afa009c7470fb21db2004c00f0012039402585770af61f1c4df89b90c0e004c4d38d0512bd012e072857b009503960cb8abd1316434c07241978f8e181c0098a6f0b82109c2158197094602f416185d9158e15f44e141978b8217943bc842d085622c444081af1449038651285771445031e55385771545002600780090afa031c0ef8a22818f077c2ec834f217602f41ea83ad141e0f1c3e385c1084e031c4a788b3127e03c43cb835b1439031e1db8a0b0fda4202053c259005500263e3804b1372029c00489a700271ac41bf4009814e012c4dc895f0bca17043bc8427002600242168627085210ac13683df1a0a03740e489bf0266038445888c9094614ac0638817121a13e4728812120d6119c83740e1885a10ac1ac8880814f012c27489b88097257c86982be801f0ee4007836301c20dd44af80a70096269c1ef921a8097029c03189b90f8e012a053c2bf026617042f2877b085a10ac8698197035e2204053893d1372022c4df8d05134d0dd61aa81df12d2065e86985c1084e10ac0cb80bd01ba287450286b106ea022a0cbd0d3143a42ec2ec85e5144613a41c040e5954e07a44e140e1801e0d8c1dc80e5077617943bd92a9026603840d781df032e4a544df40e18bca1dec4b490d3143a16fc07087e901cd030e061860c81cf42ac05e92a9084e10b421583492522039c3558f05072d038685580bd255204cc3e2860b0692038438f8a2287770d8c1bdc9cf03be28ba072c36301ca103c55840e5801e0d8c1dc837b01ca01ec3e585e50ef6109c216842b083a0eec2df860d11ea23dc44088b309421aac948830301ce1d94774441d89d20eee0f489b881cb0d8c1dc83bb153e13a4072817d15450eee24783ba86f74aa41dc4363801e0ee48ce89c9233a0d8c56f841d155a107c5398a290ef64674213842d085606bc2f9898d21a62b041d286b1110222c425380bd217635d42ec813306f5107e8ce841d155a1dec83e8a29035e17cc4c68d0501ba4a741bd4363a33a107c1b18aac883f4aa4099877b233a28a40d785f3131a434c94a837ba33a109c216842b15960ddc1bd441da33a0d8e0ee8a2883071fb48674179910229cc4588362814f10b421585c7097e109c21685c70a49003e1dc8183233a003c0bc80a70836107456a815b1559107620e8035154d10762e08779085a10a421585f902b61f6495a81c314f21b3c50b85e301f606bc8a584e488372b640ad8ab0814f029c209d19d15be103e0f08a2e814f46743bc80a715aa2634514840f074a0cee0d785f9233a10a421587d9256a070c54286cf0be203ec19d88bf09c9029e2e087cd03c2104c512842908561f640e186cf0bc613a4053441383c228944b48a1d081f09141cf8172848b1f64165417983060ee40078aeb02f22b144c8919d15ca17043bc8427085a10ac1228ab7146606bc2f38887111222dc466840f217635d42ec81330a4a2b4a207d19d15ca1704213842b017a037425386b114ed10360f08a32867b4a3c16689ea82f30ee41228179156d09164e9919d03d22b920bcd0d31321003e3f0840d2522003c3628ac4801f1034007806b1579003e1f18a6306924a442ef800f02f2460a0a1c7e50fa62ada072c5bf084e10ac0728c2709450396213842d116a2334072400f8e22197c3158427001e189c2148747038609340a1906720ca412439c8515126a4174122833d244d1036247919d084e10b421592c102fa4b0c0fa87e10d560ddc381840d0a46233c45b84a109d22b542058ae4881b2b1c569840b8db6070a1dcd19d13f20ebe4eb81df1329) (ReplayFast.packedGroup 6 0xf7c13080dd0122085c064829300920724102805904c6087a24fc14d093b05241bac0ff020200ca129c389045e0294129423981fe04041ba422d88020b1c96b82390395001e116800701910cf606e833c883f107c3e587cd18bd126e0c1808c892f312444c8c24830700241fe818308c5124e16d83c51735124637382c688431f1c0f281df17d90026004815b084112362468b7703b62d7a246c1e503be2f92189c6b10625122601b805d17b9121e07d802a887711744384421881a002421d842088fb2d6c0ed8b7088431084206447983b62d9a231c7ed08c3186c6a7442180121fb492c861b1a9e433c1d5843d0841117e35880c50625117645b84b2888b2da40ed8b808883433c1d59259087b186c1ea80dd019233d46ba443b8b1a07b2210c4f9084110ce355812288631b3c0ba442182460304212440ba32e072211fc3a9109107b63f2929509f2048c0ba86bf165608fc12681ed08a50d8e1fb8b6e861b1de4186431f89d210c206ac3df01a90c463ea8310800f0c7c00341518af2054219ec3e108410abe3ec840a82f31f540bc427d80ee09f211ec24b047908a6200822884ff1de413f41158ef60aba01cc5770071009e0be81148013009c00442d583c22dda004c2bb00110afe9478b9880271f6400981c285770a8c0ef84e9188107be1ee81ef0f410a8e2748bb68027102c36b8012851310ec21c8362850b1f6423042258b7e16f45e141f7878e1de42be813f0e1222e20a1c5890286175a091c4f90de50026004802783c207a40468af916ee2dbc1f4802716fe1f340918b81076e0afc4a780f3127e4a3c5b680dd036d048e3ec84610fb2102c0e186d700262de416583ab07861f345b9812316e2468c16d84430e1203e44a18b6d13ba0322091c7d90816070c36b87470dea048c0c4836b0c89048e1ed85f90e8e1f3407c8b6d076603740e4858d0401009e0f081e915f207dc855921d170202f45b687cb076e0964166894f10a6009c4bb411787820a8a07cc3c3067900260048d13011a2be411281df185a310462485e301f2312c1fb86d50f8e1ed44a78955127e2344045860d184a15f46828c4281f300240468af9044a077c6248d1301f21f642fc874703be1184165839f022e310c16a8589010e46040bb411783861b3c165839f03be118461c85f90e8e310424285e315f215f401788990c1a30c461288f50766037486385a1039210c426f814701e611542b987b1022d03e60ef8c2d0f8a182423082cb038630e41cf83ab07ca102c36b801318860a14618836f05b60f1c384813f01f20c2412c886f184a250c06e8122850b1f1420581c30dae1d1c02a876f071a3052112cd1317462efc5ba822517820bfc21e422581f60fd45db82850fb21d1c07d83f5035e178c23081c317621b3c2198431177222fc4618803127e20dc47d928f088607543068b991752057c2ba8224850b17e43a381af0ef22edc24285e30f8a070c3678431117e230c432883709fa07540af858d0ad906de27c811c824746ac3cd40f98ef21c241b782db027e22e2004c1f70fc202349548133215602f41f185df15f24874969877f25220d244c28a630d560a243818b1719aa06dc09183e50576077c6168c41189630946188c43090a12cc36a8259078a15f445888b51176121c4a590c7119a21643db843109be149c29682850df219ec07a80f900110aee9698bb717462dd45e084b3090a03ec8cd41f78efe1f4c2fc81c3011a177c85592a925be0aec16181f6808b01141db443d976e2e8c5ba8435874a2f02219c77907de34141d68b991752096494783cb228908860ef8c4080ab1bd43928188804b088402c80550049014602884528863178c909426584ca1d12217cbcb085b077c629442b85321bbc132890881ab460406a4081810201dc12941b7836e43ca214cc1f0f8e3072213c5c10b7e2f22212c6f1062a1b821becb970f8e2e52193c0e70ee508062d0820123aa15a2149c2990cc60a4a078c4850b7e03c485284a08623102c06381888027086c00941ed80a211fa0b6c1ed02d9021e2818569010e475a009c58900250bae2f1848509d21382025c5f900950b0e0db850a82770bac53f4015802a2c4457d813b169908962b7820108be089416142018b42080214bc7650ed60c9a003c0070621082600c81590049038e0718209052d035606a837c88431b1c84f407d80fa312220fcc4b0f8e312220ec6df0cb5106e58187c708272c040ef8b22881f2e043e38b7e881b2be41ddc7ed08460e3c68d43b995ea077c58c43af88be11e21d2c3f501f60afa194c5e309d20ca21cbc3f7057d00be1b7802e844b035411240c3818612ca1c2c6dd0de10e0605b85fa842b08540b74129805204a483c437982fa0de21bfc02709650df6071803286eb0ba401941f787c6229c0fb815880a7141c029436386c60dd21bdc6c90de501263c1911480130024024437780121cd21bac0090c590d8e00487fa86b7171c3848b3a86b311dc1aac6870c450d3e49f877917fe45042cb82f2867702f421b84a286671f1c3e68ce2863b1fb490f40a78daa029a136d19d04d90c4e83684b2857f1b5427488c0855b0fec1c2911c84db09b45a84287863a108a136cafd03be2c7a134c82f10621fc443c8b8280a7052448c400f8fa6014a004c009001e07940ed899a832f086c3b741798e92))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac06681ce829f17841ed85bf04ea15640a78c4283a3052c0e84197806a09b209ac20d04be00d406187c50b7e0024136819702f608640ef860b186230e41b782db03ee04d410ecc2d04131b7c0ba41f7806a0d049488349255242ac61286ab0e0604cc05e83c5090a0c2410f84a4826b182c0ef80350f8a31241e3877907de0b6c1b781df0af6178401a85bf090a04d46218d05184a09640fb872f05a621dc43d87f111b216642ad41f7806a12141e382db06de082436b86db022504d63bc85e1027e07dc384839b026908263bc83ef0f7a1eec1cf859f039e0ecc05e8c2504b21ac42cd84a5116221d44428345054e38ca0cbc03504da4a1c01a81df1862100c0da87810f8a08240ef80350f8a31243a4878b02fe1b5c36d83b3184a1ac40b88c43032e0e2460a42098682031c1f192910d7e012613886db05c208740f98049124a082413541138436044a136c1df188908660b281631871053e27e8727029e0862106c25f041a030c13682bb102a084a15dc20d04be09b406185bf0012077c20f8c4518624b04961817d21561aac3818c43017a2d7413dc45d119d09b606185bf001209b492c827387aa1f148dc800b03be15ec867861b08460f941b58273252a4b0c95487030266307c6088c0d181e304c60b877b078a0b6c12c88b884e7077c214426d8f8a186c0ef8c1884bf097c046426383f21dba12fc0c30f8a07940ef861b17b508ee1998ce0841b030c3e2820d0d8e0f8494887fd011a292430d83ab13450836061820d04261f1422081df04c50836106821583ca077c5f5420d81861f1c210820d0427077c20f420d81861f142208b02833f031c3ea82150d7e43120a6c6db0311030e0f4820d033e023485580bd0012077c622857b0bc205343ea92910d560aec2df80c2833f00240ef819f041a31142bd85e10576125a106c009029a08342bd80352532077c0f2848917d5083601a820c833f077c11d819f163a02340ef81671829067e11d81df011a2c740048d05243a30c46228c4302a23122036c781080a0b9413083d900da48c407f827b033e084c12f423b806e0532119c7d905e908b61e98b08829b07a40a642198bb2074419d853e829b053410c81df163908660a68b03029a0864004826d03be08b492c83b8845b0f5416891cb163508660a6809c841b07940ef8be6830702f41bf414d8012077c0a68219188a4b54625820d0576312c2bd85bf0c1a23d44a582cf030630e40888496841b077c2bd820d185908660a6808c841b16fc100c4e9008905360ef800904020f543f692592396433c211861b02f60eac1f28c59087a30642bd814d0432083462f42198bbe14547f981651825083661f82d1186d05360ef8c1f03be0834947814d1279083661082d1184500e62748737007108060ef81e500121fb492c8423070e2f9c5f68bdf05a22f820c1c13700b2077c69c414d865a05d2004c0090306053416a8bb6836f08ec11991c704a105360f4800903060882057c6cf0db21edc10d8bf080fb083412a4021814a046a004c00900fa02bc0a68b7500421f2c20e8b808043053457c8009083a0082084c4f9008f0294090402180fa02bc0a6800900422dd404692a9215604cc05e92c3102a4b04088870316e21aac5b9843b008100865c085e516ea0fb45bf810916da4a3c49e894b0f6a1b3c023872f128a22dc86386b10b7e13a444c808d0aea06dc1cf83a3059203cc175923708aa10dc01041b7896602f40e785a10b3e15a422a82eb01e606da084c5e516ea16fc274808d00b203741ef80910766072435582190b3e08040848bfe829b02bc03e800907fa05343e2815b2196103a0a6c00912f6002403e80af16fe0c745b686b1251e251445b87ed00162d4c06284b2815f00240578af9026e0272057c1db03c201f400480af0f8a4af40a6897b042e02320a6c7c5029a002c17f8bc0829b11143e38b66815f002420e8009015e25ec04680fd8fc2085a057c0af03c2179c0d7807d001203f40468bc117322efc1fc808b127a252c84286cf0576022c4a288b7128621bc49e83cb0d621dec2df8899029a2ec42429237110214445dc886317520b6c44285750b7e12142599237110202f413984370a2213f45dc85d9109e14dc099830a829b16fc24284b3246e220405e85111772213c0a6849d045903f600481db00fa0ff43f690cf0c362d52057c009015e0cf44bd808c815f07842f381af00fa16fc004831d011a2f045df805901ba0f7c0488d0507661dec0e486ab1772167c15d8219040215d430688f7015e03f2149c5091bed098e59287c7164508ee36e88e680fb01f4004849b026e2be203ec00900fa1f1495e807d0f8a126c0c1800903be107c10bc21703e9087e4488872842f13e41c2414387be098406e829281e30984064407d83d201f410b818303be30e424d85bf0012107496982bb0c1a15d42be81a70336310c28181430bb2218c6828c49186230942429235251e1ac43819063128901f610b818303be126c00488f710da30e40788c4900fa05f440a92c3184a310c618870306de124a078c41d18964b4c3bd88f7127e16fc9478c2507be037484f86ab0f3244fc1c983c71862218c62184e9015f23dc45988f50b7e121405780f0842f07a40ef81830012094c60a411187c6177c0fa87e10dba08ec16386f10222073a02cc401036a) (ReplayFast.packedGroup 6 0x9ac61581df173d09ae92c826a84df077c616426b84d62e8c0f08b6e84d7077c0f48c2c84bf0d1c04b425d849e013c4ac425b8b1a0c9a120c48525b6151426f423f859e2ec2118c09f0241083e1c6820f1081074e39b82cf20e2074a100c5e1040108b63a189e0844713cc1bd41ed976a2f5c39b8bce8383172c3bc83c5018a07b4947893d128e221440281c0844313cc06f811c843f0fd407d83b70daa254c4aa885f106a0adc0c2821d87ea476a10cc4f307121bcc105876e84231f643a4878b0ede1b5c36d821a83eb1f640f9c6df0de107b635880c511d24a3a0e2c3c70ef224fc14a406f890610dc0374185844648fa0b4c34f1129054e4ae8cb2807f01fc885803e8143028404d8032825306140a98fbf03263e0a081c681031100660e280190fc2053c00c8815012d031e2ed87e10d8a1e7438887a3073e1b2c06381690e2a062207ec0ff25ad006600c80fd04ee083207ec0191ab60f5c3f480350bbe04dc211851503d9006600c8096804b1ae435f81f301ce0a4a00cc0fd25821ae40be92c307c606d4012877f03ea101c954810302520ef400c815883eb07d43f086db02e900965328211004a320a108c097004a01ec01581dd1835009604b80250712185c0fa40498faa0122106cb931836075c5fc41f783de06220b7c37102dd00961f185df253600920e2c6c70fc2048a020c04104b20b34438886d10aa2254141831b022d05be1f68896824b0fe41b141158d62041a015d19d005503de35880f7251d041645b92368097096416685f3009503de300894480971b54243402b80561fb430d8b9280572bfc5c9802b012e0374084402b80562f545de804b0f8a1f245eb820917262e9c5e3802b17aa2e745be8bbd07d6012c3e284170f922f5c07b84150d620f0c0828bad071a414459986cd0dae05d2082c25901ee2ed40d786b10ef20b6c42880bd021103de0d786b10ef20414943885d174e02b449f8259175a0bcc1e7404b977a2df404b802b17aa2f1c5ce86b1078617243cc893d105a21d407b811508220b345d38b93009607145da8b7d0dbe32840b78bcf0dfa1cbc28688110249012e2e48799127a252c41681af080208bc0258bd7020e0bbc367872f25960b1407983b106d20bda025c6df00960404965411581ee00ac5ea8bc7173a1ac42e48bbd07862df408a81c597ae10c4083411580562f545e38b9d0d6217245de83c30f3225244038b7d07d610641b580f7127a216c082881b20b6030408a841d0dfa05e60bd8fe8822b2e9c420825903fa0cc2082d2870f162e9c367929e81ef00ac5ea8bc7173a1ac42e48bbd07861e644a288b7127a252c5be83eb035e025c3bc89c50fb22f5c08382ef020a2ed41678bcf01ee10441668ba7172604540bc8bad07b60e341d68147179a121436881b7039202f447584a71f9e10e41bb41b78b4607140a580ff060105e64a1886f127a1de416d888504de0e6418287030e1204cc67e8bcc81ef1ac42e48bbd07861e6449e894b05de2ed439881070cea17cc4a48807128a22dc41683eb035e1de44e2841906da0cd419f8bad110a0bdc1d6825b04ba2f3424280f709a6220491b8501051104165be86b10b920f0c3cc893d12960bbc39781070d9e04141668ba717260e2419c410596fa1ac42e483c30f3224f44a582ef0e5e041c3678949100e0fac20c836b020a2e9c19c8b92820b1ac42e481048097101436f85c90ef2012c11792cb179e0b142f484850746220410884ff179900ae0158aff243a025a075c0f3023d00ae5de802b0f8a2e7404b90ab25524a441a480bd02661aac630881503ea03ac438885525762e9c0db8b9281d72eb43818041176a2e4c1c481f6805700ac1bc80ea805700ac3f08217012d045608084b504621242015cbbd173a0f045d383e904b20b343f08179176a08345eb85ef076e1b544a989570056217c40382b322863aec08a420d977a0b3412c800f175a0db408b889510a608320bccb9d059a09640bc8bd70bde1b5401580fb16f9083604b929121561aac05e89768033006413541ef880208bc1c481f91541067e41b830c828f0f6c2bf814701b303640e74197a09a413c24c8f968323417c7cc849920c106061e3832280934a4435f83410bbe031c1f181b50f02100c0cb819f009100c63a48387045a46dc36d86df00620a843b7819104824afc0528180837307a411041978faa031c0f7862f032d04d609a809501ea07a40ef80351881065e36d8270812b03d42168095026a065c301820c832f02542e080f503be314204ac1b901ea04d40cb87cb0f8e077c62887c50bbe01e40048c4d012a09cc620420d902a083204ac0951881083600480f503be31340ef81e901ea310461982d103d60fec61d41f7846e27ba0cbc1e9032e06e607a842e832f04d407a819703be49646204197801203d40ef8c4d188230cc1ea82d1239630ea0a7c1b90e420f743fe838b12f2186c11f4135891a03d60f480c2819b13fc13d85268187030c57c80c3041a17f401a83208187083409a800f0012030c106825f026a065c01a87c503be182c62480ad02f6086461c84f91c4208741f78035075a310c27f8779142615ec2f083db0b7e1214440886510d222c445f88d5029e1ffc22b84590e5e1ccc06686cf063e03cc07a8093184a096435883cb126648dc22582dd051103363dd86eb0b3e)) (q (ReplayFast.packedGroup 6 0x3946a3412583be07a4624407b8072001c0ef81e9024a434c03d8c48824b07940f481df000e04946ad8282824b13cc60286c50fc21bca088d2ad000d00e600380390222434c061847c8223001c2fe825f16e207845d440398072001c8ca90d31a9d019602e80628073001c046806302664ab401c81b100ca017602e808b81be13cc1108077024101965bc81e11771017606f81cb09160b5201ccbbf03c22dfa01bc035056d001e00381db008a04d402e80390bce002401b803502aa2d9c5af827b113246544ec40458072002409a8045232a2e42022c007007204d43f69195084649641c38b8706d6011202ec039000e04d44bd9299033e01741358bab074a2eba02ec03912f64a640038009026a01745d28289074a2f4a02ec0390fd2108c1b581eb07f64a640038135232a01168648065171100e601c82dd000e07841858135176e17f404b8039033e2e8c5d480451732022c5df82bf127a20b486385e709d203ec242805d24860872045c00703c204d45d180390bfa025c185819f175201145cc8259078a0fd45db81af001242ac1f185df00921f5405e90c502f62ec4355816b05b612cc71e8891073901161a08045177d00e601c8135000e07845e0830b0bfa025c0888bbf01160afc49e894b047e094c5c5408b8616001c09a80591a0a022a088c00703c20c2c2fe8097026a0f8c08887e114c6022e5d881d3177100e609a800703c200e45e0404581ba0f7c68281c9177204cc0d84039800e078409a8bb7074a2e8a003c009026a011401c8b790452001c09a830d00122de41148182807304d45a98009008a08a45bc8b7b16ee00e4092808b006e25ec0078b6d16fe0f245b8412596a62de40cf830d02ae050417f8b7f253207ac3f48b8107f6108c7e88d470ec61cdc7ea4039826a011400485fd012e2de41148125000f04d40048b7b16ee06b45b8800f000e01b45b98039170106b609a818396ee0ca413a8b7f11ee42ac4598182824b04d41128b7700122dec5bc8229024a2e045b7830d033e2dd4194827516fe240490e8049100e2db48d18116824b08045b74045826a0114092897b16ee2dfc0d68037006a2db4133845f16a506b60228125026e022e09a8b8112f62dfc5bb8b53063a022c5b64125808a0b740228009026a17f404b8b7b1a0a05f40fb825316d5011609a8045024a00d494c803716a62ddc5b6826708be2dfa092c045011a04d4682834316ea2ddc5b68b6f16fe03dc05e80c582122daa022c241008a04d400480c507aa2dec94a91cb03ed03161208045026a0c345a98b7716da2dbc5c08125035a09640e0929516fd022e062808a8483011409a830d0482181c151817d16ea2ddc5b68b6f170204945bf82cd04b203dc07c833104fe16447504241808a090409a8b6f17020edc4a7817d127e099a120c4f904810116022813505890a8e13d81e7054509ee2748b5e808b341409a831304f600242f182b716ee2dbc0228b80862704d45a9424184f6002409a831303ce2edc5e0830b25aa2e8c022c6d5008a09041db431384f6002409a8b5f16d22d642f28045072e03cc08f80a513b10c360cf8b708483253c4a9880304810c2e0048272841b353c10642a98b8e0aa213ac5bf04e90a26004828883df18cc0f743058fda110217ac3eb05e90896112802a84f704d413d42938e820a4a178c4270055067e178819e81eb123c07a4303a13e10aa134c3ef04d10c061b589f085ff05040d842f587f20fd465f42dd8dbe1f640ba41f38fb213cc0f942a7a4de1bba13ac5e324ad09062f08240836315dc0d8400f81862be4061800f0bfa09d409a800916da2ddc04b83ad0452017440a8b7e84eb17f4061825e83ef04d416e400f801e07840ef80c303ee09d41d68b99176e2efc0048aef00b9022e189808a83ef0234061c3d105e20e2c8b7819e801f003c0f081df05e20a9c17a8275075a067c5db8bc100122ee40fb80c303a62ec217ac2a70119074e0b581d285e71f6495a407f80fe2412003c40104c206d400342ef97a21f345dd42eb96fe1f345ba42e597a61f2c5dd42e197021f2c5ba42bf857e2eda16ec267170220e45b9422996f215dc5bd41f78e420c0c0da83dd08020b8c1c1832511c2198c114838305c61c841ee81f70d45099e5bb8b7f251e2db2069c3eb07e22ec205dc26701fe122c06980ba85ab13bc89442d385fe2f043e68bd884f7170c2df8b5e80fb027c03e423f847e2f020cfc27b04d649640cf42bb829607220cfc2bb0bc217f457c808d04be0eb416982d5035e07845db8bb9177e13fc16e82ff178202b45d8816b033e087216ec2bb15f217f412f82d503c22edc21a81e10a8617f457c825f176e1f64056817b176205ac27c84e91fe10b5615d808d075a17845bc85770bfa2be412f8b7709d217f457c825f05a62dd45bf8b770f9a023444c8b6d02ce2daa169c81501190aee92c82ba858b13a45bb42bb83d2077c2fe8af904be03d462042b7856e077c0ed8b62856f2dec0f28be685672f443e38bd2854f1fa40a742a198121f1c605429587fe004213dd25904f50a0e5bf81e517d509ee13d828304e60a540f080f516f50a5613d828304e6078462640c381862eea144c13517890a0e004827b8bfa097c57c40558fb21d1c15781c30dae01543b64277823a47f40904275868e2be2139c135177509c636b805484d7) (q (ReplayFast.packedGroup 6 0x902159c245076e0312068c121023e03441a642a587860f2c0aa4009824a00240be412580120064092414f8d9e1bc2004c00901ea002400c81de80130acc004812b0032108c1c7814e80130a9400442b78ede15843ba42b38fda00243f682a58032077403d4281927e214c1e5879b0fee0a02151c2d1042d0a8624c8931204608ea14fc69f01821b82149d04f03323f2a112c37106e608920e0c1bb03a608040178216811b023408883f7018d02361f683e9011904f609e81c0812b1dec3bc809480d701ac0aa416987d209640b48116808f13bc023428982220a1e0ee824484070bd40ea41b58712080a004c00903ba0492095c7ed0c3604aa0a5c36f05b61c245f940b9836a052c05c830e850741f4190427f848203ec133427ba51e072a135c3db00cd07b633086f2834306841354007800e07b213ac00705f9006600380188057001c0154273800e1bf2137c0071a0109b60038b4884d7001c7ca4267800e2df2131c007173909160038c2e8483001c5d3423f800e160a11dc00709d508a600387d0844f001c2c24225800e331210bc007199908560038cd28427001c62a4209800e2f32100c00719b907fe0038cec83ef001c62b41eb800e337a0f4c007189d079e0038c3c83cb001c61a41e1800e311a0efc0071641076e0038bbc83a7001c67241cb800e335a0e2c007175907060038cc88377001c66341b9800e332a0d8c007179d06b60038bb4833f001c5eb4187800e2d920bec00717a905ce0038c2882d7001c6564155800e32a20a9c0071725053e0038c9a826f001c6014135800e3002095c007166904960038afe8237001c6604111800e32f207ac00718b5031e0038ce6818b001c62e409d800e33aa04ac00719e102360038cc281171b0c587408383fe089c164407b800e467467240718f061e140c4406f800e2fe2036c08312b5014e003805280d7001c0a94065800e306a02ec0071905014e4718c5c80931f241674045835e0f1c3bc82db10ae143201cc5c70e12232c0e282a500de14aa007c25905b100265a78007801e079c0f081e916a600242068007001e07a40f080df0189009e3a787f2801f009c00781bb08c5009e00781bb0119003e0078463011a003e007813700122be400380df004e077c0848c14804f2be4004800701be04245c5400f801e00e41dd400f833e002457c800f00f62ea2007c00915f2001c0248045001e002414f8026808b0194022404984de2e8a022cbb903be310a007c00f1896077c5e04027804e03d4013800f001201246ad8135008a2bb2024c08d004f009c02480390825012603580278092009c0248af8804f1fa401340418132046a01bc0df09de0102007c009006e014c007805d00da2be202ec19f00a7014c02e81e103d22dc202ec053006e30c40ef8ba880a7014c01b808c80a7014c004800702e60e7c03881e903c201743ec82cb16f501c6038800900a6001c01b85fd03560e7c122407180a6002401b805d04da2eea035c125177d014e01b8af880830b5424580408093002408840419276161c223805301420ebc0e540398012434c0034037806a056c004809d00720ada012c38904c5002601b80090f8a0094013c02700e1009601280090835009e0148026804b0104004802507fe00dc1ea917d1629010601283ff0012077c01b83d522fa2bc201bc08b004b2be4004c025006e0024869808a806f00dc01280410f8a01ac94a814f0efe17f415b81b52582177c8558049255101ae012803700820acc04a90d303ca0a8201bc02502b6010401b40258bfa025c01287c5018e002403581ac818f010409584f30f8a009406386c50de504ae0128041012a0b92063c33304761f2c677402580821f1409580c7004a09cc0f481e116f504ae3e285fd02560024165839f035504ae02082ef03d209b2012c2af05960ea41cf8293004a1c7418840f5842a11e414140d3874234fa03cc1f10de5010603c804101150336226862281171f142304079811a01063e2808b2522177c3bf81b50a8617f40208035050e42ec81c929500932c5c0958380808301040f080488083022c3e2806b008202541704049811601043e2806b012a4aa409990ab017a4a4435583490e06150c2fe8bb70b7e05f45dc818701990106045817d01161f142ef807900d60554024804103c2034a06bc6db0de1034e07a80d3035e150c0bd8225033e17845dc8ba917462e645db8bb109fe0f1412c860b090a05ac16d893309f23892020c08b0f8a01ac07a8155033e01242ef807906921c0c5b88b7516da2dbc5b991a3077e42ac95480bd02660102045c08b01ae434c0d6c21305a5035e045809505a646541be408b835a055403284f301be035c08e808b021906b601a80f505d6078401a80f505d60bc40aa87c517462efc5db8779035e178407d8485035a2ec43c5874905f21b3c36b831f022622fc6358bb8835b03ec2868833100610c418f40f581ea06e20aac1550f8a08220aac1ad0f8a002c0aa82d2835b1f1410b41558f8a002c10992ad0129030e2778360807300e402e807b800e077c0f481e500f6434c1a38c3080f717f404b80c317bd01760aa8007035a00d401c807b02a2077c0f4805c835b00e42fe81df03ca060e04b919517b5055603d803902a2001c0ef81e902aa434c02ec06300ba310a0aac03903be17f46a9809705a2) (ReplayFast.packedGroup 6 0x4a0c8058ff70ce602c2019c51b0336089c85b843e803f00f42a18003002e043c7c880a50002402423390050a963f5c5fb8fc5033606f4015806316a9005e01e8001201200cc800801708ce40142a490110ec20cdc0654017800200f40199001009a3f5c0068ff70a86000c00b801f200a19e4036900c803f00f409c9003003e3e44058900a802f00f40008016803f01347eb803d0a86000c0009009003e3f14441900a809b0004804854b200a119c860803d0a860d52019c03d0a86000c09c8001201200cc802846700da402c801900d034219b40588fc51f22007c7eb8359218100ce00090090a92152c8088fd70066469400090090a9647e47eb4033800240242a58fd70a86207c80580012012152c7eb85492022401c019403d80024024235847120164014801803d200206847e2807700e615242a5806920223f5c8d2804c80ef00f48008001201213bc0d3802a80e7402c238900308d64014338912f0002402401e9001122243a40d3823e80d3000480485430a9601a201ec4f909da00ac01e824b1fee11ac8028075201611c4801864f0ce2000480486951106242c7e2810b2276211422d832f02ca150c034c0bf1fad01860c78fd6807b11ac802803d00c2402c238891520050186805846b200a19c4238900300024024486890b218644ec819845b1f8a01842a0403d800240242a1854b00d2000480485490a9600f48084069903e3f5a019c32f06ba00ca01ec3571fad0006805800108ea3e1c237900308d240140348194806721147fb40018b260004802846d1f0e068c01981c320060004802846d1f0e00f4805864f027201cc48690c3126244c493a8f91091e11b47c380771fae007c7e287690a42403a03bc18b005501ce0198001200a402c0e190030c9e01cc808855d00da48248064073a016070c801864f125500ce000900508da04aa000c1c3200604e422a847b0b1a000c000803304fa3e42019c3172015000603b900b0ce2029405181c7121a242c861810b12623e440598033000213348068b0b05820a741158ff6800324c47c8800100e601d48988fd71fee123c00f824b00563f140cc9000838f245480541c388e63e1c0e181a3a00209540d18152838711cc7c38465200a01a480586710b221da43b5900f0c9a1a5437989130c7a0d9c8168f9083830d4418741ab805606760ee81e8830f07740bb40a78bde029a0c1d19d0195040e3ba877302061bc20bbd19d042503e60f4817301f209120b6c1ff0f9208020adc1dd00a5040e37d810280f31f6403c404587e20112013c401004d052e0d5828a828b0f6c15d40db81b608c20a0c63f03dd02be36e80ae80631f6c0184013a33a004a09ec0a50901004e065841d002504de13381e3030504d60f081db03ae04da076c02f03ba084a043c22501d901560e081da80270024142814104ce01540f2813d026a17e43a381e700261f140f1802f0306084c2ec858923ae021c86f80e0802705040f3813d04ce0f0c02a81e50026084c2e3813f0866052a0a0c15b026a04f404b81dd20fa00aa09ec15b0222056c02a81bb078e07842fc82330026085c100870903b60b6c1b78161027e2c9c10e4135803201542fc815b026a074c0f0811102aa06ec3bc82a5035e09641198013042e08040ed82db15ee1c2409f836f1f3904d609a817303ba098a09ac0550032329c09a813d00aa056c3ec801305960e7c0a2814103ba07920a2c1ab005505060ee82130b8e04fc0a581ab0d6207a209ec28503ce07740d64135803203d4096c1dd02f9017615f815280ab17e40ad8055025a0e3409e87d905e60b2c1cf813500b904f602a815b051504d604281ab03ba00aa096c7d9025904be1448240825b070c3a3876f055e09c2095c11f019504962b185650289043604f8099006500a61ba82c6804700a4011810c81ef05ec1398fe681df256c23f40ed835a0db40e240d5837607ac15180c6819704ac14540bd8f0e049205bc3db03a102ae1c68fe0810b07840ef8097010a05cc0b38064810b006407a8267068e07a41ed86f5010a1f1402980ad055e070c36b8189041e0192042c24501ee4a3c07c80bd127a0dc40e7894b03ce167c11982b280ab162c02a4047808e061c0e281410411011e13a813d02690056353816c801b032c8e68353010a04bc906824708fe12042b28563001a0ed43bf85a5074e16d403886610892113433280ed008e437c0bb832b1a42439c0ce801516822d0c59e87091c0d011e0658481025e0034038844908a219841d385a506a6021486f81770052073407680aa801b46741a980cb08fe02dc8e685630aca1204097800d09560d4c042920d21be40d40238320816f47041ca400d801a0c8400680cb09020d4c042812f241a43841238353010a437c0bb80b71aea0a2a05bcd2107be035431e8550801b4734065847f0aca04bc1a9808521c2003409681770242047c8bf82bd05720ef40e382c3016e1bba006c0cb0242032c0978353010a43840068353010a04b40bb802901de098408f917f057a0ef414886ee825f032c4b691cc819747341a980850c42092c11e88ed0c5e04bc18c859f0bea032c8e090df104a0b141c5827908a609ac04b42c58c5e0e4416280510a761d9c1c242c5803218bc31c89190e5a1fb43b6412f86a602140978176857f01740ee8064804313e40104287850e)))) (q (q (ReplayFast.packedGroup 6 0x1f1437983150172076c006801d1fc205ec15b865f04b5007600387c500ba005c06583150de602f404b8347075a059c366806d014a16340f68480800f017407a80cb000e0f0c1e382a5079a06ec0b38042800f00a42f78001016203d40658007042e076c0f0800d003a24f40168955106a0bdc04b803b81e600ce049822104f60552016c7b50f660b3c367872f03d61bbc35587990f2a171c381803b040100760ed800d03c217bc416894b009a08743da8fe3025e1b3c03f90df0525001e02e80290bde000405880f50196001c0ee81e702de078c1b881f70086413c20c802d11262254097894b127e1ed436784d30dde3eec355808101fe1e643ca85c70e0600740bb4007805202c407a802b0066224c44a894b127e1ed43d986cf0e5e001c37786ab0f321e542e38703041200ee2c48770806702c4065841904be005a014c03d018d000602e80b101ea0dac00080330f8a1d9c1c6876b005200ec01ec0b3018900ee1e18419112a24fc449894b019617bc01687b5025e1b3c16386ef01fe040435587990f2a0bec2e485c7008600ec00e8187041100ee139817b01ee3f8c3268102805302c405e80cb042e031c0ed81e1026a06ec02a800d01aa01dc16d85d90a0614dc41e805b029200a4022812f093e01bc25a8118805317bc06583b70f6a04bc3678028806700041b5805d016203d405e809501960e3401d807301421bcc03b82db0d561bc436780b9018e076c0f08135001a17bc1f981af03d600f43db872f00660bdc417883310da24fc0c0885f06b6095c0b685890eda02bc3818111060e46a40fe80c900d500ce16d81e10de61aac07a80f301f6044401980bd00ee032c0a584b500ea029c100403d83c2031c16d80bd00ee03d4065894f12aa011449f883502220d6c0ea805302d900ee1b580b101ea00ec0ed803d0786106483f8020807701741c6800106d602c406580bd0076085c06381e1026a06ec02a800d0bde01dc16d802112aa011441a812f03aa014e0798033096a01d2026c5ef105a252c4b281d4807702c407a83c30832077444980c5129600862f7814f0f69003604c8216800300040bd858d0019000602e82470002092c1b580b101ea00ec3e2876b0ece0e3423f81232506022401081db00560714047804c8043017405880f5019602f4094805303ba04d402a849f003a033c0104053819607840f3813703ca0f0c20c80f101da22540b980c3017d00ee09580bd00760784029811b1fd23e340c9858d20a900ee09581dd042e05847f38f8500761a64378891322fe0d9c8158fa0825702c407a81db04ce00f401583c30be21f24247841920ae414c44986511296040c3da4127817a056a090cd05081502e607a80bd0f92014c059c1dd033d026e1c883db0196024c06e80b3076604840e484070b4a026c05c412384a20a6c23f411b84e605e2017c0bd0196079c029813703ca00bc682817681eb02f407a812d00f50456117825c801f003c131410f84de0fac1f483e7048a4a1c0f3410b86e6079200ac0150531040e336823b12721a5206cc315020503362e482a5018e05540f080a3022902fe49f928f03d1027604e811b02d6072c02581e8816b07740b940b381ba0f7c07881430ae20722058c26d04de0782055c1dd03cd029e384835b128621bc184813f0055028e06386d5022102860dc87c9037502660b081e0801f0b34053800f0f8a222a018c94f0565004601887d9052a0042043c7d903ea1bc418a8b330299011e0ee841702ee07dc0a881e4806300c401a80108063004c1068097008e055c1c7803080f3010c032c1d700c900c6018827302f60c047e0401180f21e9c15f801080f31f64009806d8246000c08480a5023e18f40364051a312014203bc3bf078e074a03ac5d923020362039c2170f920852037c033196a025a036c6f100da11ea016c3c30f9200b2034c62f019901862e983db0242072404c81b70109017e10181850561010e0218096808b06bc3bd83ef129e25444aa87f110f220d41a282ab05ed010e8ca806e802f021c00b81da80731fb430d8152803300f400884f10055004601e804304c6017c065824104b2099c00981b1003205f401c87db07fe00440e2827f008a00c40d6403983b601840e28241059a00640be825904ce0fd400981b10bda06bc01587d909e609fc02281ad0e920be43c5817f00f21b3c11682b50412025c42e84ff00c6037c099803880c30904166801902fa0f2c3bc825904ce004c0d780ad02f606b4139827f043a0574055815280bf00ac0f980ca809b017c1044043807a00ac02187d90445010e141802a807b46740cf4033873e48a200fc699045223144884017810e085c1b781ba800713d427c80ca8003402c34c891306ce000c7c3800122aa4022001c01f0066005c2339005201619c4001803d000200347fb8075206e116a00fc01f000201848044033803e000480481a72001007e00b8467200a402c3388003007a04e40009009047e236c89d84cf08b63e942668075201a3fdc8bf8243014a208a00bc003007a04e40009009034a390400b8f910306026c087801f034e063c0cd90011fae3f1409380a1023202d40e090de803f00ac11f848f11be227411d4017807a400c09c82a12015000e01e8139000240242a18003002e043c7c8801f2006010c24c80331f8a2fdc7eb854b200a) (ReplayFast.packedGroup 6 0x41c3e286f1084a0a7c11b821900ce3184127401b855a005405680a2802b032c15681db017a01ec1c4800f0d5606ec00a81eb02e20804108801d0f8a006c051822f00b2097200ec38901960ab400786ab0376076c05e807b002a07ac0b88201042217641168003062a0074317823701b200944f7853301c1007621282050229005606582ad037602f41c4800f0d56000c009874f004600543e286f10ede1dcc2c48b2b14e90056009874f017a01ec1e38111018e078405e807b0196028c083821f0b7609641d98154801f032c00186f30dde1f143f687d90d9e03d40008389001e1d3c011801d022207840639085129e24fc04b80270376110c100822d002a0082013c0cb00061bcc3f687d90002003c00e87c5018e078404b802302221d3c1c481670043055412c821e803b032c00186f30fda1f64000800f00460074010813680471d3c1c48027045e06fc174804f06e9008608780cb00061bcc3ec87ed007a1f1437786cf003a17bc3da8957100e099c0078001071209145958015010a00b200ec0030de61f643f6803d0002003c3a783890dde1b3c3e2908512aa20d400e815f01a600ba007c0cb00061bcc3e287ed0dde1b3c3ec801b007a03d40878021004642144aa8835003a057c1e181070b96010c2e4800f068e06aa011c6cf019607dc2f587b5129e24fc5ff85c90b8e07a406181768043000c37987d90fda1f1437786cf003600f408780290bde1ed44ab88070042008c04b83db005f07740a5802a80471fb43ec800107120b8c0af82df01961f141338245012e059c0b9818d022d008600186f30f8a1fb43ec86ef0d9e006c087803d0bde1ed44aa88350052007404b80cb0fda03d41ed816702e61ac40a581e8803b032c17b80f3012e0774110802a803703d40f080c703b607ac84281630042025a007c0cb00061bcc3f687d900020e24377800f0eca008a007c10f0196000c37987d90fda00f43e286ef0d9e17bc3da8957100e00041c4801b0ebe03a4595800e8037043c06580030de61f643f6803d0f8a1bbc36785ef0f6a255c4038001071200743b8809f0e8600cc007c287001e005400d400f805e003a019c2df04722802014c0cb00061bcc3f687d90002094c01480cb00061bcc3f687d900020e2407a86ef0d9e1f14595803f012e0054110802b013a00cc0664015800603741ef808b06060052014c0cb00061bcc3f687d900020e2437786cf0f8a00a43b2875f01d2034c1b286850dc200dc132824901a100de07a800f006603340a581ca8067023401e82870bde1ed44ab8807005f0774016c10b022e05ca007c1db0032090413f800e8053032c00186f30fda1f6400083890dde008e052801d846a03ba000c007042e031c0ed801d000207ac06a888f04020eb404b40218196000c0f0894f12aa24fc41a803b05ed000600e800703b600340f080c7000202c407a80cb00421b3c05186d50006008c05286ef05ae1aac4339159118e243c2c692e30d32120423f84370cc201c401685c9005e0bec0148042805f24f44a2804d020900b635580050006072c11d81251fdd00a606585c9251e1e640aa83c702ce06ea011c0cb000e031c01080030d9e00742f781db001a078405880f5017a008c07981d5105e20d449f89550f661cbc2c686ef0d560bec021802903960d1c01b8054805303d400e82fb0086000c00385c9251e1e4c0aa870301361dc2011c0cb000e008400180a30d9e07840ed80bd058e047c08e881d247a18bc31b86ef0b1a11dc0eb84b900a2010c68286cc8043007400381db001a078406380f5019642144a78955012e24fc41a82f701e6000c019401d800e0784063821701961f14001805d0de60c5437886cf014a00740f5858d12da120423f811f0212109402b81ed049a18f41ba80e70e260bb200ec0eb0b9d001e0008417000e032c00180f5000202c401485ef012e007402e81dd03ce008c05a82cd025e12d401680df004100b6065811d01fe05141a580ed03c9008e065800307be037468280930122038c10381c900460562010c19d251e24f44a582a6803b00ac0658003012e037c00385dd217a06b407a834700c6088413b8017038a04cc24f801d05522e3a00dc04303b2078c1334007812e000420b80070196000c014801b04ce00ac131804b01be1774097805d0176007405b81010081007601581ad01ea032c00b81c5003a08241af82a8803b032c01580bb01be000c010401b800e000400d80b5003a0b34144401d8156007406580bb00ba037c00180f503ba07940768021896a0d2a00ec3470195006e01480070d56001407a80bd018232bc00e893d12960edc097805d00361e1431886a1005a02c407a801d127a252c065800300420e3403e80ab07b603d406581dd009207dc25a83ad028e114c03081b7019e07ec14b813c805b00a41db812f01ea032c00181dd03ce079425a804901da07dc2ec850300ea16242dc83a1073e020c0528481092a113c1ba849f0aca04c200dc00701ea1aac00e893d00ba02c401485ef12961ed436780bd076e04bc06586cd0cc6198432f801b03ba079c0f2804901da07dc2ec85030151006e1c685ff1a52006c07e810c800f1aac07a86c90056001c0938029003a06a4144401d878617dc0ce40078056000c07a80cb01ba0f7c0ee802f076604740e48101036d00060018001000e)) (q (ReplayFast.packedGroup 4 0xac0ee8121026d0026007800d040a001c116800f0d7a1b0c0fc80cb0d9200ac0028409001203d401e87c90712000c04b81dd0356036c0b380dd07660f7c229810b039216842cf8191032e465c09d856d008d00360028409001203d41e180cb007a1f240038389021e003c355800d04ce00ac12082630be6082c0f88259059a08b410485c70f3224f404b882d10b60884079805e801b001400480070712003c355800d081203d401e87c9012e07742088173048a042c12c82e3075a0f6c0bb85c7050200c2006c0050812002407a80cb007a1f2400786ab012e07740b9824501f20b341a3816903c900260038389019608440084007800a102400780cb0006001c00887d90026035c18a821b001200340c480150ec601a200ac0cb000a102400387d900060c5406b8113002100360658003000a102400387d9062a004406b873f022500263ec80870e7e1dba002c00f0196000c0028009071a46540008011010e1cfc1734009a32a00140048779000607840ed81bb0002085c00b81af001a0f1c3d387d9002607d416d8111043a09a408d801f01ed00160029195012d00161c4800f0d56001400a82e307b6006c2008141045e23842d781b4803702f406582ad00f6005417183890ea608042e38167054a02b406383db03c2003c35580030036) (q (ReplayFast.packedGroup 2 0x1fb400186f28013032c86980088003000401c80068003001400080e5057d0026002820c8003000c00281f500021fb4005820c800f0174002c0cb000e094c0028409000e0e2400780bd00121d3411b800d018209740d9839f02950036003838900121d3411b83650196013c1278005001e1b243be828f051a) (ReplayFast.packedGroup 1 0x46740038005000200d402187a700ca0062000c7ed019605d40048003000202f414f8005019600ac18280788007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36863 : (runProg 6 (evenMask 217) (s36863,get4 s36863 0) p36863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [10, 54] [12] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h76 h79 h80 h88 h100 h103 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3333,(R Z7501 u88 88),(R u1 Z3 1)⟩,⟨(R Z905 u20 20),(R (R Z4192 u20 20) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),Z5122,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2446,Z6216,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z126 65),Z3585,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1117,Z4396,Z1117,Z1117⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5366 u20 20),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u113 Z2612 113),Z6434,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z332,Z3764,Z332,Z332⟩,⟨Z1326,(R (R Z4749 u8 8) u76 76),Z1326,Z1326⟩,⟨(R u45 Z2090 45),Z5915,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2942,Z6562,Z2942,Z2942⟩⟩,⟨⟨(R Z564 u79 79),(R Z4006 u8 8),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1441,(R (R Z4936 u76 76) u79 79),Z1441,Z1441⟩,⟨(R (R Z2266 u36 36) u60 60),Z6070,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6712,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3422,Z7527,(R u65 Z24 65)⟩,⟨Z934,(R Z4226 u79 79),Z934,Z934⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5209 u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2493 49),Z6261,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3637,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1152,Z4520,Z1152,Z1152⟩,⟨Z1945,Z5422,Z1945,Z1945⟩,⟨(R u113 Z2713 113),(R Z6465 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3816,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1353,(R (R Z4779 u8 8) u79 79),Z1353,Z1353⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨(R u124 Z2985 124),Z6592,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z581,(R (R Z4059 u20 20) u76 76),Z581,Z581⟩,⟨(R u93 Z1485 93),(R Z4967 u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6106,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,(R Z7056 u88 88),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R Z7553 u116 116),(R u1 Z41 1)⟩,⟨Z985,(R Z4262 u20 20),Z985,Z985⟩,⟨(R Z1735 u36 36),(R Z5259 u79 79),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2516 113),(R Z6354 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3684,Z256,Z256⟩,⟨Z1193,Z4603,Z1193,Z1193⟩,⟨Z1974,Z5554,Z1974,Z1974⟩,⟨(R u120 Z2772 120),Z6496,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨Z1374,(R Z4806 u8 8),Z1374,Z1374⟩,⟨Z2188,Z6004,Z2188,Z2188⟩,⟨(R u124 Z3028 124),(R Z6632 u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z696,(R Z4096 u76 76),Z696,Z696⟩,⟨(R u29 Z1502 29),(R Z5011 u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6140,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3261,Z7177,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7711,Z88⟩,⟨(R u93 Z1070 93),(R Z4310 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),(R Z5313 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),Z6397,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3729,Z289,Z289⟩,⟨Z1278,Z4704,Z1278,Z1278⟩,⟨(R u39 Z1999 39),Z5741,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2839 u103 103),Z6534,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z518,(R (R Z3976 u8 8) u76 76),Z518,Z518⟩,⟨Z1408,(R Z4914 u76 76),Z1408,Z1408⟩,⟨Z2225,Z6035,Z2225,Z2225⟩,⟨(R u124 Z3085 124),(R Z6672 u116 116),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4132,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1535 93),(R Z5061 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z6184,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7332 u88 88),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R Z7505 u88 88),(R u1 Z7 1)⟩,⟨Z921,(R Z4198 u79 79),Z921,Z921⟩,⟨Z1606,Z5181,Z1606,Z1606⟩,⟨(R u16 Z2454 16),Z6228,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u65 Z130 65),Z3594,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,Z4416,Z1131,Z1131⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5383 u20 20),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2616 113),Z6442,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3774,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1330,(R Z4753 u8 8),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z5939,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2965,Z6570,Z2965,Z2965⟩⟩,⟨⟨Z569,(R Z4023 u8 8),Z569,Z569⟩,⟨(R u124 Z1448 124),(R (R Z4940 u20 20) u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 Z2271 124),(R Z6078 u116 116),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3169,Z6798,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7534,(R u65 Z28 65)⟩,⟨(R Z958 u20 20),(R Z4235 u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5217 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),Z6268,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z194,Z3644,Z194,Z194⟩,⟨Z1158,Z4532,Z1158,Z1158⟩,⟨Z1956,Z5459,Z1956,Z1956⟩,⟨Z2731,(R (R Z6472 u88 88) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R (R Z4785 u8 8) u20 20),Z1357,Z1357⟩,⟨Z2160,Z5986,Z2160,Z2160⟩,⟨Z2989,Z6604,Z2989,Z2989⟩⟩,⟨⟨Z585,(R Z4064 u76 76),Z585,Z585⟩,⟨(R u93 Z1489 93),(R Z4980 u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6115,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3216,Z7085,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,Z7588,(R u1 Z45 1)⟩,⟨Z1018,(R Z4278 u20 20),Z1018,Z1018⟩,⟨(R u100 Z1750 100),(R Z5266 u79 79),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2522,Z6366,Z2522,Z2522⟩⟩,⟨⟨(R Z269 u8 8),Z3707,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1198 u88 88),Z4654,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1980 39),Z5633,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2776 120),Z6504,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z492,Z3879,Z492,Z492⟩,⟨Z1384,(R Z4820 u8 8),Z1384,Z1384⟩,⟨Z2197,Z6012,Z2197,Z2197⟩,⟨(R u124 Z3032 124),Z6640,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4103 u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5027 u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),(R Z6148 u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3268,Z7207,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,Z7740,(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z4327,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1849 100),(R Z5331 u20 20),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2558 113),Z6410,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,Z3735,Z295,Z295⟩,⟨(R u93 Z1292 93),Z4730,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2032 39),Z5797,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2880 120),Z6541,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z528,(R (R Z3983 u8 8) u79 79),Z528,Z528⟩,⟨Z1412,(R Z4920 u76 76),Z1412,Z1412⟩,⟨Z2236,Z6046,Z2236,Z2236⟩,⟨(R u124 Z3094 124),Z6680,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4142,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1555 29),(R Z5068 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6192,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u120 Z3305 120),(R Z7342 u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7510 u88 88),(R u1 Z12 1)⟩,⟨Z925,(R Z4206 u79 79),Z925,Z925⟩,⟨(R u16 Z1623 16),(R (R Z5195 u20 20) u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2482,Z6244,Z2482,Z2482⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3613,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1141,Z4452,Z1141,Z1141⟩,⟨Z1930,(R Z5397 u20 20),Z1930,Z1930⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6450 u88 88),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z383,Z3797,Z383,Z383⟩,⟨Z1341,(R Z4761 u8 8),Z1341,Z1341⟩,⟨Z2138,Z5956,Z2138,Z2138⟩,⟨(R u124 Z2973 124),Z6576,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z573,(R Z4047 u8 8),Z573,Z573⟩,⟨(R Z1460 u76 76),(R (R Z4946 u20 20) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6086,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3176,(R Z6947 u88 88),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R Z7540 u116 116),(R u65 Z32 65)⟩,⟨Z968,(R Z4250 u79 79),Z968,Z968⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5236 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6276,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z218,Z3671,Z218,Z218⟩,⟨Z1169,Z4547,Z1169,Z1169⟩,⟨Z1963,Z5480,Z1963,Z1963⟩,⟨Z2754,(R Z6480 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z455,Z3855,Z455,Z455⟩,⟨Z1362,(R (R Z4792 u8 8) u20 20),Z1362,Z1362⟩,⟨Z2177,Z5992,Z2177,Z2177⟩,⟨Z3012,Z6612,Z3012,Z3012⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4075 u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R Z4991 u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z6122 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3233,(R Z7089 u116 116),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R Z7638 u88 88),(R u65 Z65 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4288 u20 20),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u100 Z1754 100),(R Z5283 u79 79),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2526 49),Z6371,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3713,Z276,Z276⟩,⟨(R (R Z1223 u20 20) u56 56),Z4670,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u39 Z1985 39),Z5693,(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨(R u39 Z2801 39),Z6514,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z505,Z3883,Z505,Z505⟩,⟨Z1392,(R Z4889 u8 8),Z1392,Z1392⟩,⟨Z2204,Z6020,Z2204,Z2204⟩,⟨Z3038,(R Z6654 u116 116),Z3038,Z3038⟩⟩,⟨⟨Z722,(R Z4118 u76 76),Z722,Z722⟩,⟨(R u93 Z1527 93),(R Z5045 u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z6156,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3289 u56 56) u60 60),Z7277,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3568,Z7789,(R u1 Z102 1)⟩,⟨Z1098,Z4350,Z1098,Z1098⟩,⟨(R u100 Z1857 100),(R Z5339 u20 20),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2578 49),Z6418,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z299,Z3741,Z299,Z299⟩,⟨Z1307,(R (R (R Z4735 u8 8) u20 20) u76 76),Z1307,Z1307⟩,⟨(R u120 Z2070 120),Z5868,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R Z6548 u116 116),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z536,(R (R Z3988 u8 8) u20 20),Z536,Z536⟩,⟨Z1419,(R (R Z4924 u76 76) u79 79),Z1419,Z1419⟩,⟨Z2240,(R Z6054 u88 88),Z2240,Z2240⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6684,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4156,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5074 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6200,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3317,Z7376,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7518,(R u65 Z20 65)⟩,⟨Z930,(R Z4212 u79 79),Z930,Z930⟩,⟨Z1628,(R (R Z5202 u20 20) u79 79),Z1628,Z1628⟩,⟨(R Z2486 u80 80),Z6254,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z173,Z3620,Z173,Z173⟩,⟨(R Z1145 u88 88),Z4494,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1937,(R Z5406 u20 20),Z1937,Z1937⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R Z6458 u88 88),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R Z401 u80 80),Z3808,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1347,(R (R Z4771 u8 8) u79 79),Z1347,Z1347⟩,⟨Z2150,Z5964,Z2150,Z2150⟩,⟨Z2979,Z6584,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4054 u76 76) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1477 29),(R Z4955 u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2308 45),Z6094,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3182,Z6991,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3470,Z7544,(R u1 Z37 1)⟩,⟨Z979,(R Z4256 u20 20),Z979,Z979⟩,⟨Z1729,(R Z5247 u79 79),Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z6284,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,Z4552,Z1186,Z1186⟩,⟨Z1969,Z5526,Z1969,Z1969⟩,⟨(R u120 Z2762 120),(R Z6488 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z469,Z3866,Z469,Z469⟩,⟨Z1367,(R (R Z4798 u8 8) u20 20),Z1367,Z1367⟩,⟨Z2184,Z5998,Z2184,Z2184⟩,⟨(R Z3020 u60 60),Z6624,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4087 u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5005 u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6132,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3242,Z7094,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3534,(R Z7680 u88 88),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R Z4296 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1783 39),(R Z5302 u79 79),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2530 49),Z6384,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z284,Z3722,Z284,Z284⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4687,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u39 Z1994 39),Z5723,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 Z2817 120),Z6524,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z509 u76 76),Z3889,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1400,(R Z4907 u76 76),Z1400,Z1400⟩,⟨Z2211,Z6028,Z2211,Z2211⟩,⟨(R u124 Z3079 124),(R Z6662 u116 116),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4124 u79 79),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1531 93),(R Z5056 u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6170,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7311,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,Z7844,(R u65 Z116 65)⟩,⟨Z1109,Z4379,Z1109,Z1109⟩,⟨(R u100 Z1866 100),(R Z5357 u20 20),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2588 49),(R Z6426 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3760,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1319,(R (R Z4740 u8 8) u76 76),Z1319,Z1319⟩,⟨(R u120 (R u100 Z2075 100) 120),Z5890,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u49 Z2907 49),Z6556,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z3994 u8 8),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z4930 u76 76) u79 79),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2246,Z6062,Z2246,Z2246⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6696,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4171,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5083 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z6208,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3324,Z7492,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3335,(R Z7502 u88 88),(R u1 Z4 1)⟩,⟨(R Z906 u20 20),(R Z4194 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),Z5143,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2451 16),Z6218,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u65 Z127 65),Z3586,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1119,Z4402,Z1119,Z1119⟩,⟨Z1871,(R Z5368 u20 20),Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z6436,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3765,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1327,(R (R Z4750 u8 8) u76 76),Z1327,Z1327⟩,⟨(R u109 Z2110 109),Z5922,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z6564,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z566 16),(R Z4007 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 Z1443 124),(R (R Z4937 u20 20) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6072,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6752 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3427,Z7531,(R u65 Z25 65)⟩,⟨Z936,(R Z4227 u79 79),Z936,Z936⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5210 u79 79),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2494 49),Z6262,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3639,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1153,Z4527,Z1153,Z1153⟩,⟨Z1946,Z5424,Z1946,Z1946⟩,⟨(R u113 Z2714 113),(R Z6466 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨Z1354,(R (R Z4782 u8 8) u79 79),Z1354,Z1354⟩,⟨Z2157,Z5980,Z2157,Z2157⟩,⟨(R u124 Z2986 124),Z6594,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4060 u20 20) u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1486 93),(R Z4968 u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6108,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,Z7082,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z7559,(R u1 Z42 1)⟩,⟨Z986,(R Z4266 u20 20),Z986,Z986⟩,⟨(R Z1736 u36 36),(R Z5261 u79 79),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2517 113),(R Z6356 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z265,Z3688,Z265,Z265⟩,⟨(R Z1195 u88 88),Z4618,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1975,Z5580,Z1975,Z1975⟩,⟨(R u120 Z2773 120),Z6498,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,⟨Z1380,(R Z4811 u8 8),Z1380,Z1380⟩,⟨Z2189,(R Z6006 u116 116),Z2189,Z2189⟩,⟨(R u124 Z3029 124),Z6634,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z714,(R Z4099 u76 76),Z714,Z714⟩,⟨(R u29 Z1504 29),(R Z5022 u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2333 45),Z6142,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3263,Z7181,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3546,Z7725,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z4314,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1845 100),(R Z5318 u20 20),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2555 113),(R Z6402 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z290,Z3730,Z290,Z290⟩,⟨(R u93 Z1281 93),Z4706,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2001 39),Z5742,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2868 120),Z6536,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z519,(R Z3978 u8 8),Z519,Z519⟩,⟨Z1409,(R Z4915 u76 76),Z1409,Z1409⟩,⟨Z2230,Z6036,Z2230,Z2230⟩,⟨(R u124 Z3088 124),Z6674,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4134,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1536 93),(R Z5062 u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6186 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u124 Z3302 124),(R Z7335 u88 88),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3352,(R (R Z7506 u88 88) u116 116),(R u1 Z8 1)⟩,⟨Z922,(R Z4199 u79 79),Z922,Z922⟩,⟨Z1611,Z5182,Z1611,Z1611⟩,⟨(R u16 Z2455 16),Z6232,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z1138,Z4418,Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R Z5385 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z6444,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3793,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1332,(R Z4755 u8 8),Z1332,Z1332⟩,⟨(R u109 Z2122 109),Z5942,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2967 u60 60),Z6572,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4027 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 Z1452 124),(R (R Z4941 u20 20) u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2274 124),(R Z6080 u116 116),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3170,(R Z6822 u88 88),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z7535,(R u65 Z29 65)⟩,⟨(R Z959 u20 20),(R Z4236 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5222 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2502 49),(R Z6270 u116 116),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3647,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,Z4534,Z1160,Z1160⟩,⟨Z1957,Z5474,Z1957,Z1957⟩,⟨Z2734,(R Z6474 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z3848,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R (R Z4786 u8 8) u20 20),Z1358,Z1358⟩,⟨Z2161,Z5988,Z2161,Z2161⟩,⟨Z2990,(R Z6606 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z618,(R Z4066 u76 76),Z618,Z618⟩,⟨(R u93 Z1490 93),(R Z4982 u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6116,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3228,Z7086,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,Z7625,(R u65 Z62 65)⟩,⟨Z1023,(R Z4280 u20 20),Z1023,Z1023⟩,⟨(R u100 Z1751 100),(R Z5267 u79 79),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3708,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1199 u88 88),Z4655,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1982 39),Z5646,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2777,Z6508,Z2777,Z2777⟩⟩,⟨⟨Z502,Z3880,Z502,Z502⟩,⟨Z1385,(R Z4821 u8 8),Z1385,Z1385⟩,⟨Z2198,Z6014,Z2198,Z2198⟩,⟨(R u124 Z3033 124),Z6644,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4104 u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5028 u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z6150,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3274,(R Z7230 u88 88),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,(R Z7742 u116 116),(R u1 Z99 1)⟩,⟨Z1091,Z4334,Z1091,Z1091⟩,⟨(R u100 Z1851 100),(R Z5333 u20 20),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2575,Z6412,Z2575,Z2575⟩⟩,⟨⟨Z296,Z3737,Z296,Z296⟩,⟨(R u93 Z1293 93),Z4731,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z5810,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R u120 (R Z2887 u116 116) 120),Z6542,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z531,(R (R Z3984 u8 8) u79 79),Z531,Z531⟩,⟨Z1413,(R (R (R Z4921 u20 20) u76 76) u79 79),Z1413,Z1413⟩,⟨Z2237,Z6048,Z2237,Z2237⟩,⟨(R u124 Z3097 124),Z6681,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4146,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1556 29),(R Z5071 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),Z6194,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7361,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,(R Z7511 u88 88),(R u1 Z14 1)⟩,⟨Z926,(R Z4209 u79 79),Z926,Z926⟩,⟨Z1624,(R (R Z5196 u20 20) u79 79),Z1624,Z1624⟩,⟨(R Z2483 u80 80),(R Z6246 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3614,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1142 u88 88),Z4462,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,(R Z5398 u20 20),Z1931,Z1931⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),(R Z6452 u88 88),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z386,Z3799,Z386,Z386⟩,⟨Z1343,(R Z4763 u8 8),Z1343,Z1343⟩,⟨Z2144,Z5958,Z2144,Z2144⟩,⟨(R u124 Z2975 124),(R Z6578 u116 116),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z574,(R Z4050 u76 76),Z574,Z574⟩,⟨(R u29 Z1471 29),(R (R Z4947 u20 20) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6088,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3179,Z6950,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,Z7541,(R u65 Z34 65)⟩,⟨Z969,(R Z4251 u79 79),Z969,Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5238 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6277,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1170,Z4548,Z1170,Z1170⟩,⟨Z1966,Z5501,Z1966,Z1966⟩,⟨(R Z2755 u56 56),(R Z6482 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z459,Z3856,Z459,Z459⟩,⟨Z1363,(R (R Z4793 u8 8) u20 20),Z1363,Z1363⟩,⟨Z2178,Z5993,Z2178,Z2178⟩,⟨Z3015,Z6614,Z3015,Z3015⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4078 u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1494 93),(R Z4996 u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z6124 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3234,Z7091,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R Z7666 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4292 u20 20),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1763,(R Z5284 u79 79),Z1763,Z1763⟩,⟨(R u49 Z2527 49),Z6374,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3716,Z277,Z277⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4671,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u39 Z1987 39),Z5701,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u39 Z2803 39),Z6516,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z506 u76 76),Z3884,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1394,(R (R Z4904 u76 76) u79 79),Z1394,Z1394⟩,⟨Z2206,Z6022,Z2206,Z2206⟩,⟨Z3043,(R Z6656 u116 116),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z729 16),(R Z4119 u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1528 93),(R Z5046 u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6158,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3291 124),Z7285,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3569,Z7810,(R u1 Z103 1)⟩,⟨Z1101,Z4351,Z1101,Z1101⟩,⟨(R u100 Z1859 100),(R Z5343 u20 20),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2579 49),Z6420,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨Z1309,(R (R Z4736 u8 8) u76 76),Z1309,Z1309⟩,⟨(R u120 Z2072 120),Z5874,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),Z6550,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z537,(R Z3990 u8 8),Z537,Z537⟩,⟨Z1425,(R (R Z4925 u76 76) u79 79),Z1425,Z1425⟩,⟨Z2241,(R Z6056 u88 88),Z2241,Z2241⟩,⟨(R u124 (R Z3103 u116 116) 124),Z6688,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4162,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5077 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6202,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,Z7382,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7522,(R u65 Z21 65)⟩,⟨Z931,(R Z4218 u79 79),Z931,Z931⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5203 u20 20) u79 79),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2487 u80 80),Z6256,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u100 Z174 100),Z3632,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1147 u88 88),Z4496,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,(R Z5410 u20 20),Z1940,Z1940⟩,⟨(R u49 Z2682 49),(R Z6460 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3809,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1348,(R (R Z4772 u8 8) u79 79),Z1348,Z1348⟩,⟨Z2151,Z5966,Z2151,Z2151⟩,⟨Z2982,Z6586,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4055 u76 76) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1480 29),(R Z4957 u76 76),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2310 45),Z6096,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3183,Z7029,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7545,(R u1 Z38 1)⟩,⟨Z980,(R Z4258 u20 20),Z980,Z980⟩,⟨Z1730,(R Z5249 u79 79),Z1730,Z1730⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3679,Z244,Z244⟩,⟨Z1187,Z4595,Z1187,Z1187⟩,⟨Z1971,Z5536,Z1971,Z1971⟩,⟨(R u120 Z2763 120),(R Z6489 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨Z1368,(R Z4799 u8 8),Z1368,Z1368⟩,⟨Z2185,Z6000,Z2185,Z2185⟩,⟨(R Z3021 u60 60),Z6626,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z671,(R Z4088 u76 76),Z671,Z671⟩,⟨(R u93 Z1498 93),(R Z5006 u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6134,Z2329,Z2329⟩,⟨Z3258,(R Z7107 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,(R Z7681 u88 88),(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),(R Z4305 u20 20),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1789 u36 36),(R Z5305 u79 79),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2531 49),Z6386,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z285,Z3725,Z285,Z285⟩,⟨(R u29 Z1255 29),Z4691,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1995 39),Z5732,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u120 Z2818 120),Z6528,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z510,Z3890,Z510,Z510⟩,⟨Z1403,(R Z4908 u76 76),Z1403,Z1403⟩,⟨Z2212,Z6030,Z2212,Z2212⟩,⟨(R u124 Z3081 124),(R Z6664 u116 116),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4126 u20 20),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1532 93),(R (R Z5057 u20 20) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),Z6172,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3297 124),Z7312,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,Z7846,(R u65 Z117 65)⟩,⟨Z1111,Z4380,Z1111,Z1111⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5358 u20 20),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u49 Z2589 49),(R Z6428 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3761,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1321,(R (R Z4744 u8 8) u76 76),Z1321,Z1321⟩,⟨(R u120 Z2076 120),Z5902,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u113 Z2921 113),Z6558,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z3996 u8 8),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z4931 u76 76) u79 79),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2249,Z6064,Z2249,Z2249⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6700,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4172,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5086 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6210 u116 116),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3325,Z7493,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7503 u88 88),(R u1 Z5 1)⟩,⟨(R Z907 u20 20),(R Z4195 u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1594 93),Z5146,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2452,Z6220,Z2452,Z2452⟩⟩,⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1120,Z4403,Z1120,Z1120⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5371 u20 20),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2614 113),Z6438,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3767,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1328,(R (R Z4751 u8 8) u79 79),Z1328,Z1328⟩,⟨(R u109 Z2115 109),(R Z5931 u116 116),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2952,Z6565,Z2952,Z2952⟩⟩,⟨⟨Z567,(R Z4014 u8 8),Z567,Z567⟩,⟨Z1444,(R (R Z4938 u20 20) u76 76),Z1444,Z1444⟩,⟨(R (R Z2268 u36 36) u60 60),Z6074,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6767 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3430,Z7532,(R u65 Z26 65)⟩,⟨Z953,(R Z4231 u79 79),Z953,Z953⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5211 u79 79),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),Z6263,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3641,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1154,Z4528,Z1154,Z1154⟩,⟨Z1948,Z5434,Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R Z6468 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z4783 u8 8) u79 79),Z1355,Z1355⟩,⟨Z2158,(R Z5982 u88 88),Z2158,Z2158⟩,⟨(R u124 Z2987 124),Z6596,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4062 u76 76),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1487 93),(R Z4973 u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6113,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,(R Z7083 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z7562,(R u1 Z43 1)⟩,⟨Z988,(R Z4270 u20 20),Z988,Z988⟩,⟨Z1737,(R Z5262 u79 79),Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3691,Z267,Z267⟩,⟨(R Z1196 u88 88),Z4619,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1976,Z5593,Z1976,Z1976⟩,⟨(R u120 Z2774 120),Z6500,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z483,Z3877,Z483,Z483⟩,⟨Z1381,(R Z4814 u8 8),Z1381,Z1381⟩,⟨Z2191,(R Z6008 u116 116),Z2191,Z2191⟩,⟨(R u124 Z3030 124),Z6636,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z715,(R Z4101 u76 76),Z715,Z715⟩,⟨(R u29 Z1505 29),(R Z5023 u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6144,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3264,(R Z7203 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,Z7734,(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4316,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1846 100),(R Z5320 u20 20),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2556 113),(R Z6404 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3732,Z293,Z293⟩,⟨(R u93 Z1286 93),Z4707,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2003 39),Z5745,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2869 120),Z6538,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z522,(R Z3980 u8 8),Z522,Z522⟩,⟨Z1410,(R Z4916 u76 76),Z1410,Z1410⟩,⟨Z2233,Z6038,Z2233,Z2233⟩,⟨(R u124 Z3090 124),Z6676,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4136,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1553,(R Z5064 u79 79),Z1553,Z1553⟩,⟨(R u45 Z2385 45),(R Z6188 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3303 124),(R Z7336 u88 88),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R Z7508 u88 88),(R u1 Z9 1)⟩,⟨Z923,(R Z4202 u79 79),Z923,Z923⟩,⟨Z1617,(R (R Z5193 u20 20) u79 79),Z1617,Z1617⟩,⟨Z2456,Z6238,Z2456,Z2456⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3596,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1139,Z4450,Z1139,Z1139⟩,⟨(R Z1920 u103 103),(R Z5388 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2626 u116 116),Z6445,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3794,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1335,(R Z4757 u8 8),Z1335,Z1335⟩,⟨(R u109 Z2128 109),Z5946,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2968 u60 60),Z6573,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4031 u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1454 124),(R (R Z4943 u20 20) u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6082,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3171,(R Z6828 u88 88),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,Z7537,(R u65 Z30 65)⟩,⟨(R Z960 u20 20),(R Z4246 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5224 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6272 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3649,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1165,Z4535,Z1165,Z1165⟩,⟨Z1960,Z5476,Z1960,Z1960⟩,⟨Z2742,(R Z6476 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z446 65),Z3850,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R (R Z4788 u8 8) u20 20),Z1359,Z1359⟩,⟨Z2162,Z5989,Z2162,Z2162⟩,⟨Z2997,(R Z6608 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4070 u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z4986 u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3229,Z7087,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R Z7633 u88 88),(R u65 Z63 65)⟩,⟨Z1029,(R Z4285 u20 20),Z1029,Z1029⟩,⟨(R u100 Z1752 100),(R Z5279 u79 79),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2524 49),Z6369,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3710,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1203,Z4656,Z1203,Z1203⟩,⟨(R u39 Z1983 39),Z5658,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2785,(R Z6510 u116 116),Z2785,Z2785⟩⟩,⟨⟨Z503,Z3881,Z503,Z503⟩,⟨Z1388,(R Z4831 u8 8),Z1388,Z1388⟩,⟨Z2199,Z6016,Z2199,Z2199⟩,⟨(R u124 Z3034 124),Z6648,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4114 u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5037 u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),Z6152,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3280,(R Z7231 u88 88),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,Z7761,(R u1 Z100 1)⟩,⟨Z1095,Z4336,Z1095,Z1095⟩,⟨(R u100 Z1853 100),(R Z5334 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2576 49),Z6414,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z297,Z3738,Z297,Z297⟩,⟨(R u93 Z1299 93),(R (R Z4733 u8 8) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z5846,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z6544,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z532,(R (R Z3985 u8 8) u20 20),Z532,Z532⟩,⟨Z1414,(R (R Z4922 u76 76) u79 79),Z1414,Z1414⟩,⟨Z2238,Z6050,Z2238,Z2238⟩,⟨(R u124 (R Z3099 u116 116) 124),Z6682,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4147,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5072 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),Z6196,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z7369,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3366,Z7513,(R u1 Z18 1)⟩,⟨Z927,(R Z4210 u79 79),Z927,Z927⟩,⟨(R u16 Z1625 16),(R (R Z5197 u20 20) u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2484 u80 80),(R Z6248 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3615,(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R Z1143 u88 88),Z4466,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1935,(R Z5401 u20 20),Z1935,Z1935⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z6454 u88 88),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z392,Z3800,Z392,Z392⟩,⟨Z1344,(R (R (R Z4768 u8 8) u20 20) u79 79),Z1344,Z1344⟩,⟨Z2145,Z5960,Z2145,Z2145⟩,⟨(R u124 Z2976 124),(R Z6580 u116 116),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z575,(R Z4051 u76 76),Z575,Z575⟩,⟨(R u29 Z1473 29),(R (R Z4950 u20 20) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6090,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3180,Z6951,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z7542,Z35⟩,⟨Z970,(R Z4253 u20 20),Z970,Z970⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5242 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6278,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3674,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1172,Z4549,Z1172,Z1172⟩,⟨Z1967,Z5502,Z1967,Z1967⟩,⟨(R Z2756 u56 56),(R Z6484 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z460,Z3857,Z460,Z460⟩,⟨Z1364,(R (R Z4794 u8 8) u20 20),Z1364,Z1364⟩,⟨Z2182,Z5994,Z2182,Z2182⟩,⟨Z3017,Z6616,Z3017,Z3017⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4079 u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R Z4997 u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6128,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3235,Z7092,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R Z7672 u88 88),(R u65 Z67 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4293 u20 20),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1765,(R Z5293 u79 79),Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R Z6378 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3718,Z281,Z281⟩,⟨(R (R Z1225 u8 8) u56 56),Z4675,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u39 Z1989 39),Z5718,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u39 Z2807 39),Z6518,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z507 u76 76),Z3885,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1395,(R (R Z4905 u20 20) u76 76),Z1395,Z1395⟩,⟨Z2209,Z6024,Z2209,Z2209⟩,⟨Z3044,(R Z6658 u116 116),Z3044,Z3044⟩⟩,⟨⟨Z750,(R Z4122 u79 79),Z750,Z750⟩,⟨(R u93 Z1529 93),(R Z5049 u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z6162,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3292 120),Z7292,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7825,(R u1 Z104 1)⟩,⟨Z1107,Z4352,Z1107,Z1107⟩,⟨(R u100 Z1862 100),(R Z5345 u20 20),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2586 49),Z6422,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3758,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1315,(R (R Z4738 u8 8) u76 76),Z1315,Z1315⟩,⟨(R u120 (R u100 Z2073 100) 120),Z5875,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z2893,Z6552,Z2893,Z2893⟩⟩,⟨⟨Z554,(R Z3991 u8 8),Z554,Z554⟩,⟨(R Z1434 u20 20),(R (R Z4926 u76 76) u79 79),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R u124 (R Z3104 u116 116) 124),Z6692,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4166,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5079 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6204,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,Z7523,(R u65 Z22 65)⟩,⟨Z932,(R Z4219 u79 79),Z932,Z932⟩,⟨(R Z1654 u88 88),(R (R Z5206 u20 20) u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2490 49),Z6258,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3633,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1148,Z4510,Z1148,Z1148⟩,⟨Z1941,(R Z5411 u20 20),Z1941,Z1941⟩,⟨Z2705,(R Z6462 u88 88),Z2705,Z2705⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3811,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1349,(R (R Z4773 u8 8) u79 79),Z1349,Z1349⟩,⟨Z2152,Z5968,Z2152,Z2152⟩,⟨(R u124 Z2983 124),Z6588,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z579,(R (R Z4056 u76 76) u79 79),Z579,Z579⟩,⟨(R u29 Z1483 29),(R Z4961 u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6100,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3205,Z7039,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R Z7546 u116 116),(R u1 Z39 1)⟩,⟨Z983,(R Z4260 u20 20),Z983,Z983⟩,⟨(R Z1733 u36 36),(R Z5253 u79 79),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2514 113),Z6291,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3680,Z247,Z247⟩,⟨Z1191,Z4599,Z1191,Z1191⟩,⟨Z1972,Z5537,Z1972,Z1972⟩,⟨(R u120 Z2764 120),(R Z6490 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,⟨Z1369,(R Z4800 u8 8),Z1369,Z1369⟩,⟨Z2186,Z6001,Z2186,Z2186⟩,⟨(R Z3023 u60 60),Z6628,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4094 u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1499 93),(R Z5007 u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z6136,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3259,Z7165,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,Z7688,(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),(R Z4306 u20 20),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u100 Z1799 100),(R Z5306 u79 79),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2532 49),Z6390,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z287,Z3726,Z287,Z287⟩,⟨(R u29 Z1266 29),Z4702,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1996 39),Z5733,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2820 120),Z6532,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z3974 u8 8) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1406,(R Z4910 u76 76),Z1406,Z1406⟩,⟨Z2223,Z6032,Z2223,Z2223⟩,⟨(R u124 Z3082 124),(R Z6666 u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4128 u20 20),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1533 93),(R Z5058 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z6178,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3298 120),(R Z7314 u116 116),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3581,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,Z4386,Z1112,Z1112⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5361 u20 20),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u49 Z2590 49),Z6430,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3762,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1322,(R (R Z4745 u8 8) u76 76),Z1322,Z1322⟩,⟨Z2083,(R Z5907 u88 88),Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z6560,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z3998 u8 8),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z4932 u76 76) u79 79),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2255,Z6066,Z2255,Z2255⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6704,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z883,Z4186,Z883,Z883⟩,⟨(R u93 Z1581 93),(R Z5087 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z6212 u116 116),Z2435,Z2435⟩,⟨Z3326,Z7497,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R Z7504 u88 88),(R u1 Z6 1)⟩,⟨Z920,(R Z4196 u79 79),Z920,Z920⟩,⟨(R Z1604 u79 79),Z5173,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u16 Z2453 16),Z6224,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,Z4414,Z1127,Z1127⟩,⟨(R u45 Z1879 45),(R Z5372 u20 20),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2615 113),Z6440,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3773,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1329,(R (R Z4752 u8 8) u20 20),Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z5935,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2953,Z6568,Z2953,Z2953⟩⟩,⟨⟨Z568,(R Z4016 u8 8),Z568,Z568⟩,⟨(R u124 Z1446 124),(R (R Z4939 u20 20) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u100 Z2270 100),Z6076,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3158,(R Z6794 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7533 u116 116),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),(R Z4234 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5213 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),Z6264,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3642,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1155,Z4531,Z1155,Z1155⟩,⟨Z1949,Z5441,Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R (R Z6470 u88 88) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R (R Z4784 u8 8) u20 20),Z1356,Z1356⟩,⟨Z2159,(R Z5984 u88 88),Z2159,Z2159⟩,⟨(R u124 Z2988 124),Z6600,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4063 u76 76),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1488 93),(R Z4974 u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z7084,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z7577 u88 88),(R u1 Z44 1)⟩,⟨Z1017,(R Z4277 u20 20),Z1017,Z1017⟩,⟨(R u100 Z1749 100),(R Z5263 u79 79),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3694,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1197 u88 88),Z4651,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1978 39),Z5603,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2775 120),Z6502,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z491,Z3878,Z491,Z491⟩,⟨Z1383,(R Z4815 u8 8),Z1383,Z1383⟩,⟨Z2194,Z6010,Z2194,Z2194⟩,⟨(R u124 Z3031 124),Z6638,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z717,(R Z4102 u76 76),Z717,Z717⟩,⟨(R u29 Z1507 29),(R Z5024 u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R Z6146 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3267,Z7206,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,Z7739,(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4322,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1848 100),(R Z5328 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2557 113),Z6408,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,Z3733,Z294,Z294⟩,⟨(R u93 Z1287 93),Z4708,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z5746,Z2030,Z2030⟩,⟨(R u120 Z2874 120),Z6540,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z524,(R (R Z3982 u8 8) u79 79),Z524,Z524⟩,⟨Z1411,(R Z4919 u76 76),Z1411,Z1411⟩,⟨Z2235,Z6040,Z2235,Z2235⟩,⟨(R u124 Z3091 124),Z6678,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4138,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1554 29),(R Z5067 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),Z6190,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3304 120),(R (R Z7337 u88 88) u116 116),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3355,(R Z7509 u88 88),(R u1 Z11 1)⟩,⟨Z924,(R Z4203 u79 79),Z924,Z924⟩,⟨Z1621,(R (R Z5194 u20 20) u79 79),Z1621,Z1621⟩,⟨Z2478,Z6242,Z2478,Z2478⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3601,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1140,Z4451,Z1140,Z1140⟩,⟨Z1924,(R Z5389 u20 20),Z1924,Z1924⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6448,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z380,Z3795,Z380,Z380⟩,⟨Z1336,(R Z4759 u8 8),Z1336,Z1336⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨(R Z2970 u60 60),Z6574,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4046 u8 8),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u124 Z1457 124),(R (R Z4945 u20 20) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u100 Z2279 100),Z6084,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3175,Z6876,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z7539,(R u65 Z31 65)⟩,⟨Z967,(R Z4247 u79 79),Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5230 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6274,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3651,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,Z4536,Z1167,Z1167⟩,⟨Z1962,Z5479,Z1962,Z1962⟩,⟨Z2743,(R Z6478 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R (R Z4790 u8 8) u20 20),Z1360,Z1360⟩,⟨Z2176,Z5990,Z2176,Z2176⟩,⟨Z2999,Z6610,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4074 u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z4990 u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3232,Z7088,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R Z7635 u88 88),(R u65 Z64 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4287 u20 20),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u100 Z1753 100),(R Z5280 u79 79),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2525 49),Z6370,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z275,Z3712,Z275,Z275⟩,⟨(R (R Z1222 u8 8) u20 20),Z4667,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1984 39),Z5662,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2787,(R Z6512 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z504,Z3882,Z504,Z504⟩,⟨Z1391,(R Z4854 u8 8),Z1391,Z1391⟩,⟨Z2203,Z6018,Z2203,Z2203⟩,⟨(R u124 Z3035 124),Z6652,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4115 u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1526,(R Z5042 u76 76),Z1526,Z1526⟩,⟨(R u109 Z2357 109),Z6154,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3285 u56 56) u60 60),(R Z7242 u116 116),(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R Z7770 u116 116),(R u1 Z101 1)⟩,⟨Z1096,Z4347,Z1096,Z1096⟩,⟨(R u100 Z1855 100),(R Z5338 u20 20),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2577 49),Z6416,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z298,Z3739,Z298,Z298⟩,⟨Z1304,(R (R (R Z4734 u8 8) u76 76) u79 79),Z1304,Z1304⟩,⟨(R u100 Z2069 100),Z5862,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z6546 u116 116),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z533,(R (R Z3986 u8 8) u20 20),Z533,Z533⟩,⟨Z1416,(R (R Z4923 u76 76) u79 79),Z1416,Z1416⟩,⟨Z2239,Z6052,Z2239,Z2239⟩,⟨(R u124 (R Z3100 u116 116) 124),Z6683,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4148,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5073 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6198,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u124 Z3309 124),(R Z7371 u116 116),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,Z7514,(R u65 Z19 65)⟩,⟨Z928,(R Z4211 u79 79),Z928,Z928⟩,⟨(R u16 Z1626 16),(R (R Z5201 u20 20) u79 79),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2485 u80 80),Z6252,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3619,(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R Z1144 u88 88),Z4478,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1936,(R Z5402 u20 20),Z1936,Z1936⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R Z6456 u88 88),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3806,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1345,(R (R Z4770 u8 8) u79 79),Z1345,Z1345⟩,⟨Z2146,Z5962,Z2146,Z2146⟩,⟨Z2978,Z6582,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z576 16),(R Z4052 u76 76),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1475 29),(R (R Z4951 u20 20) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),Z6092,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3181,(R Z6971 u88 88),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,Z7543,(R u1 Z36 1)⟩,⟨Z971,(R Z4254 u20 20),Z971,Z971⟩,⟨Z1712,(R Z5245 u79 79),Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z6280,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1174,Z4551,Z1174,Z1174⟩,⟨Z1968,Z5521,Z1968,Z1968⟩,⟨(R Z2757 u56 56),(R Z6486 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z466,Z3861,Z466,Z466⟩,⟨Z1366,(R (R Z4797 u8 8) u20 20),Z1366,Z1366⟩,⟨Z2183,Z5996,Z2183,Z2183⟩,⟨Z3018,Z6620,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4080 u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5003 u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6130,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,Z7093,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R (R Z7677 u88 88) u116 116),(R u65 Z68 65)⟩,⟨Z1042,(R Z4294 u20 20),Z1042,Z1042⟩,⟨(R u39 Z1782 39),(R Z5298 u79 79),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2529 49),Z6382,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3719,Z282,Z282⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4676,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u39 Z1990 39),Z5720,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 Z2815 120),Z6520,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z508 u76 76),Z3886,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1396,(R Z4906 u76 76),Z1396,Z1396⟩,⟨Z2210,Z6026,Z2210,Z2210⟩,⟨Z3051,(R Z6660 u116 116),Z3051,Z3051⟩⟩,⟨⟨(R u16 Z778 16),(R Z4123 u79 79),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1530 93),(R Z5050 u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),Z6164,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3294,(R Z7308 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R Z7835 u116 116),(R u65 Z115 65)⟩,⟨Z1108,Z4367,Z1108,Z1108⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5354 u20 20),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u49 Z2587 49),Z6424,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u39 Z318 39),Z3759,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1316,(R (R Z4739 u8 8) u76 76),Z1316,Z1316⟩,⟨(R u100 Z2074 100),Z5886,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u49 Z2895 49),Z6554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z3992 u8 8),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z4928 u76 76) u79 79),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2243,Z6060,Z2243,Z2243⟩,⟨Z3105,Z6694,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4170,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5082 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6206,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,(R Z7489 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z7524,(R u65 Z23 65)⟩,⟨Z933,(R Z4220 u79 79),Z933,Z933⟩,⟨(R Z1655 u80 80),(R (R Z5207 u20 20) u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2492 49),Z6260,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,Z3635,Z179,Z179⟩,⟨Z1149,Z4519,Z1149,Z1149⟩,⟨Z1943,(R Z5417 u20 20),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z6464 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3813,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1350,(R (R Z4778 u8 8) u79 79),Z1350,Z1350⟩,⟨Z2154,Z5974,Z2154,Z2154⟩,⟨(R u124 Z2984 124),Z6590,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z580,(R (R Z4058 u20 20) u76 76),Z580,Z580⟩,⟨(R u93 Z1484 93),(R Z4966 u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6102,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,Z7054,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z7548,(R u1 Z40 1)⟩,⟨Z984,(R Z4261 u20 20),Z984,Z984⟩,⟨(R Z1734 u36 36),(R Z5256 u79 79),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z3682,Z255,Z255⟩,⟨Z1192,Z4602,Z1192,Z1192⟩,⟨Z1973,Z5541,Z1973,Z1973⟩,⟨(R u120 Z2771 120),Z6494,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨Z1370,(R Z4804 u8 8),Z1370,Z1370⟩,⟨Z2187,Z6002,Z2187,Z2187⟩,⟨(R u124 Z3026 124),(R Z6630 u116 116),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z688,(R Z4095 u76 76),Z688,Z688⟩,⟨(R u29 Z1501 29),(R Z5010 u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6138,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3260,(R Z7176 u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z87,Z3540,Z7696,Z87⟩,⟨(R u29 Z1062 29),(R Z4309 u20 20),(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨(R u100 Z1800 100),(R Z5312 u79 79),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2553 113),Z6394,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z288,Z3727,Z288,Z288⟩,⟨(R u29 Z1267 29),Z4703,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1998 39),Z5738,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2822 120),Z6533,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z512,(R (R Z3975 u8 8) u76 76),Z512,Z512⟩,⟨Z1407,(R Z4912 u76 76),Z1407,Z1407⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨(R u124 Z3084 124),(R Z6668 u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4130,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1534 93),(R Z5060 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z6182,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u120 Z3299 120),Z7331,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3582,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z4388,Z1114,Z1114⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5364 u20 20),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z329,Z3763,Z329,Z329⟩,⟨Z1323,(R (R Z4746 u8 8) u76 76),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z5914,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z6561,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4002 u8 8),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1440,(R (R Z4935 u76 76) u79 79),Z1440,Z1440⟩,⟨(R (R Z2263 u36 36) u60 60),Z6068,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6708,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4190 u20 20) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1583 93),Z5093,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2440,Z6214,Z2440,Z2440⟩,⟨Z3328,Z7500,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36863 ok36863)
