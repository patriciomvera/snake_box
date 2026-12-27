import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s23870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021518205829148) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 1008892084880850972) (lf 3154485291) (lf 3154485291)) (node (lf 48933972254741) (lf 972868789379727398) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443580633) (lf 135255500439656) (lf 16443580633) (lf 16443580633))) (node (node (lf 9739988966106397196292) (lf 123151745310772) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65424633258023) (lf 8265105209906579554348) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622493385) (lf 1108004263508508699) (lf 123709622493385) (lf 123709622493385)) (node (lf 3473693) (lf 1099008067020685416) (lf 3473693) (lf 3473693))) (node (node (lf 44533509398537) (lf 702640710196887568) (lf 44533509398537) (lf 44533509398537)) (node (lf 1630403) (lf 698136016694919176) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 81373255860236) (lf 843877) (lf 843877)) (lf 3375457)) (node (node (lf 1302683) (lf 94561490010136) (lf 1302683) (lf 1302683)) (node (lf 128107132035209) (lf 882790749048438804) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1062946279149404182) (lf 16040960235) (lf 16040960235)) (lf 963859940119330832))) (node (node (node (lf 1597587) (lf 963859941058854942) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 9371720695450234617886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 1071953478740197424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089087) (lf 7305793455477668479024) (lf 2089087) (lf 2089087))) (node (node (lf 13624270987) (lf 109955995164736) (lf 13624270987) (lf 13624270987)) (node (lf 1548443) (lf 963865983540789294) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 81372987424776) (lf 2056415) (lf 2056415)) (lf 3227943)) (node (node (lf 936845489248239752) (lf 6420241635954756255760) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1630279) (lf 1130517864806744072) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 114358739402766) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 10551960965571011592206) (lf 123151745187864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 182524299526156) (lf 140754333909014) (lf 182524299526156) (lf 182524299526156)) (node (lf 16040943791) (lf 135250937036836) (lf 16040943791) (lf 16040943791)) (lf 13086654488))) (node (node (node (lf 13221568645) (lf 963864889196724268) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221903) (lf 963857187447685150) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881943) (lf 1130537660042870852) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))) (node (node (lf 702640716170477700) (lf 954873085252239432) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094074925) (lf 954873077803057204) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 127552476479496) (lf 8523604055) (lf 8523604055)) (lf 3408193)) (node (node (lf 117108525670533) (lf 963849490866290704) (lf 117108525670533) (lf 117108525670533)) (node (lf 57729796874311) (lf 792718755963994124) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 91269397528596) (lf 16443547845) (lf 16443547845)) (lf 3441021)) (node (node (lf 1466531) (lf 1144030862041055256) (lf 1466531) (lf 1466531)) (node (lf 1071978771065159878) (lf 16846028880) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443662547) (lf 15839133744) (lf 16443662547) (lf 16443662547)) (lf 123158389325848))) (node (node (node (lf 2617434119) (lf 900827139535339566) (lf 2617434119) (lf 2617434119)) (node (lf 35737416605713) (lf 7822203208151649861676) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106603545) (lf 1130538759688732742) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 8560262136579375169606) (lf 3326217) (lf 3326217))) (node (node (lf 11745222795) (lf 1144031961552699459) (lf 11745222795) (lf 11745222795)) (node (lf 8523341871) (lf 1144031961552699446) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818520) (lf 8560181037701221892104) (lf 193520556818520) (lf 193520556818520)) (lf 3391821)) (node (node (lf 118208171532423) (lf 774704900767711256) (lf 118208171532423) (lf 118208171532423)) (node (lf 99135164195684672269221896) (lf 1130511268139532302) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 8560262109091584475156) (lf 15638257831) (lf 15638257831)) (lf 878287698908119056)) (node (node (lf 1450151) (lf 7822194192156302082076) (lf 1450151) (lf 1450151)) (node (lf 6510223377) (lf 747687708499165220) (lf 6510223377) (lf 6510223377)) (node (lf 17114783987) (lf 15839313990) (lf 17114783987) (lf 17114783987)) (lf 85766403784732)))) (node (node (node (node (lf 1138821) (lf 86865915314206) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 1008892084880932892) (lf 15772016811) (lf 15772016811)) (node (lf 12544182333624451366932) (lf 1130538757541249062) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105577) (lf 16510713974) (lf 2105577) (lf 2105577))) (node (node (lf 9740205143287027277828) (lf 10939269174) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11437512784544503578646) (lf 95661807009838) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778323) (lf 1099005862830047336) (lf 778323) (lf 778323)) (lf 3408159)) (node (node (lf 79724190736521) (lf 7822122127965194256400) (lf 79724190736521) (lf 79724190736521)) (node (lf 5704851525) (lf 1130485978969063432) (lf 5704851525) (lf 5704851525)) (node (lf 106994141370981130044981282) (lf 15838838796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490145)) (node (node (lf 10478020865789331144716) (lf 954857684640038936) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8560262142083443769480) (lf 1071941933398343700) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906717924) (lf 1153035863883120662) (lf 15906717924) (lf 15906717924)) (lf 1143993478645571600))) (node (node (node (lf 1409359877) (lf 1008893184392585246) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 7822203200455068467230) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 140749300785200) (lf 1761367) (lf 1761367)) (node (lf 14093884494345342271550) (lf 8560181059691454447664) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1946296333) (lf 116561319460928) (lf 1946296333) (lf 1946296333)) (node (lf 2056383) (lf 7896161322331974303790) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1062930885046861832) (lf 1728667) (lf 1728667)) (lf 3359023)) (node (node (lf 12013707411) (lf 783705504295010320) (lf 12013707411) (lf 12013707411)) (node (lf 98531217821732469624815622) (lf 138004548091912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 130851414065166) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 105014031999119) (lf 116553870131224) (lf 105014031999119) (lf 105014031999119)) (node (lf 16040730827) (lf 16845684774) (lf 16040730827) (lf 16040730827)) (node (lf 17114718383) (lf 108862791794726) (lf 17114718383) (lf 17114718383)) (lf 4295254040))) (node (node (node (lf 11074183301) (lf 1008913530458210348) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 954849988058808350) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 936857584546742342) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260675) (lf 8560226106682844512324) (lf 3260675) (lf 3260675))) (node (node (lf 774704907479523460) (lf 1144024264971190339) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 499757) (lf 1008923970718318644) (lf 499757) (lf 499757)) (node (lf 1843423) (lf 17180983304) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 116558232961156) (lf 954842291477413904) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729259986953) (lf 936833944040112140) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 114359142055956) (lf 7449944167) (lf 7449944167)) (lf 3359103)) (node (node (lf 1026915284114751620) (lf 6346391615862070296604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1071978771065127054) (lf 16846225512) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224480056519836713138) (lf 17181311024) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 734173611149213724))) (node (node (node (lf 10134560903) (lf 1144009973803499566) (lf 10134560903) (lf 10134560903)) (node (lf 11879702701) (lf 94562295382060) (lf 11879702701) (lf 11879702701)) (node (lf 53332287332425) (lf 1130522267685158992) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375377) (lf 1153049061244076102) (lf 3375377) (lf 3375377))) (node (node (lf 11745353871) (lf 711647907975200784) (lf 11745353871) (lf 11745353871)) (node (lf 17114325151) (lf 1008916274136809536) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490649) (lf 8560226073697495678984) (lf 141302345490649) (lf 141302345490649)) (lf 3424597)) (node (node (lf 117657878806662) (lf 900805692213133336) (lf 117657878806662) (lf 117657878806662)) (node (lf 110514274869385) (lf 1130517865209397262) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 1153055654958497812) (lf 16577781959) (lf 16577781959)) (lf 774708755769425936)) (node (node (lf 1908903) (lf 783712101364776988) (lf 1908903) (lf 1908903)) (node (lf 123709085524113) (lf 891802896575283236) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 127557308317776) (lf 16577781975) (lf 16577781975)) (lf 900827138327379996)))) (node (node (node (node (lf 1138823) (lf 86865713848350) (lf 1138823) (lf 1138823)) (node (lf 11068316686594672508940) (lf 9371846795140289593372) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 117112149942421) (lf 891809493645049904) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 135256305746036) (lf 2089211) (lf 2089211))) (node (node (lf 13490069641) (lf 109964249595958) (lf 13490069641) (lf 13490069641)) (node (lf 499739) (lf 95661807026222) (lf 499739) (lf 499739)) (node (lf 1558297153620230170) (lf 1099009161364930670) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3522847)) (node (node (lf 114908697059465) (lf 6420178585559972954128) (lf 114908697059465) (lf 114908697059465)) (node (lf 125908377215173) (lf 1130493675550572552) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1062977064804352012) (lf 1876163) (lf 1876163)) (lf 3260771)) (node (node (lf 121506572181645) (lf 95661806960664) (lf 121506572181645) (lf 121506572181645)) (node (lf 614411) (lf 792718756635082774) (lf 614411) (lf 614411)) (node (lf 130307833233580) (lf 1153049058022850582) (lf 130307833233580) (lf 130307833233580)) (lf 107212852920344))) (node (node (node (lf 2483134469) (lf 783720904101576748) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 86865042898974) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426780905495) (lf 1130517868833275972) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 8560262124484747264048) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3020136461) (lf 123156241842240) (lf 3020136461) (lf 3020136461)) (node (lf 2056363) (lf 9371909855430677545006) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1153003977105915912) (lf 15101305045) (lf 15101305045)) (lf 3359031)) (node (node (lf 1220629) (lf 8264925050528321617936) (lf 1220629) (lf 1220629)) (node (lf 14430036103) (lf 1130538755527983112) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 1153018271159943182) (lf 7852564549) (lf 7852564549)) (lf 3252619)) (node (node (lf 8191210140077751713934) (lf 109955995140120) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14027382927) (lf 13153894427) (lf 14027382927) (lf 14027382927)) (node (lf 7449747505) (lf 130853024677926) (lf 7449747505) (lf 7449747505)) (lf 109955995164696))) (node (node (node (lf 1105927) (lf 95668450803758) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 8265042151815214858270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1044943975603830854) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 1062968272469295172) (lf 3416479) (lf 3416479))) (node (node (lf 9961448974183116652550) (lf 1008922877850550356) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362592311) (lf 116553870213174) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 7305793433487435923464) (lf 17114587351) (lf 17114587351)) (lf 3162439)) (node (node (lf 30238650343447) (lf 7822320286348798918672) (lf 30238650343447) (lf 30238650343447)) (node (lf 57730333745221) (lf 1130534357749841932) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 130851816718356) (lf 7449927751) (lf 7449927751)) (lf 3473791)) (node (node (lf 10847144912192639614982) (lf 7379409283991684235292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 663625) (lf 16846274670) (lf 663625) (lf 663625)) (node (lf 13724904574675183108148) (lf 127556503011396) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 774704902311346204))) (node (node (node (lf 11208351879) (lf 10939269172) (lf 11208351879) (lf 11208351879)) (node (lf 97318457409680) (lf 1008900880973873196) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691760790363645214744) (lf 1130534362313244752) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3391763) (lf 1071986467645800528) (lf 3391763) (lf 3391763))) (node (node (lf 26939175854093) (lf 79168461275152) (lf 26939175854093) (lf 26939175854093)) (node (lf 1441187619047702576) (lf 1144030862041055296) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345474257) (lf 1153040260990173192) (lf 141302345474257) (lf 141302345474257)) (lf 3424599)) (node (node (lf 48929945346057) (lf 783713199668314136) (lf 48929945346057) (lf 48929945346057)) (node (lf 128107668906183) (lf 1071941932995690510) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 118757322850326) (lf 1908841) (lf 1908841)) (lf 89619861864464)) (node (node (lf 1351817) (lf 8264925057125391384604) (lf 1351817) (lf 1351817)) (node (lf 7718232147) (lf 1071946881670430756) (lf 7718232147) (lf 7718232147)) (node (lf 17249001705) (lf 127557845188696) (lf 17249001705) (lf 17249001705)) (lf 963859940924637212)))) (node (node (node (node (lf 1204363) (lf 900806791725080606) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 774706000816341022) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 972874286937866288) (lf 121510330671253) (lf 121510330671253)) (node (lf 25502318652) (lf 1153018272770555942) (lf 25502318652) (lf 25502318652))) (node (node (lf 9597722763) (lf 117660831105078) (lf 9597722763) (lf 9597722763)) (node (lf 417819) (lf 1008901980485500974) (lf 417819) (lf 417819)) (node (lf 2056413) (lf 140754334629998) (lf 2056413) (lf 2056413)) (lf 3309861)) (node (node (lf 114910844559501) (lf 7379409277394614468624) (lf 114910844559501) (lf 114910844559501)) (node (lf 954873085387358340) (lf 1130511267736879112) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892547) (lf 91268994875406) (lf 1892547) (lf 1892547)) (lf 3260777)) (node (node (lf 990895282651873420) (lf 1144009971319816216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5033730061) (lf 972862741730230294) (lf 5033730061) (lf 5033730061)) (node (lf 7449927727) (lf 108862657576996) (lf 7449927727) (lf 7449927727)) (lf 94562496643096))) (node (node (node (lf 4630814725) (lf 94562496806956) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 1144001175226843166) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748167) (lf 138004548583492) (lf 119311441748167) (lf 119311441748167)) (node (lf 9408965512754617893054) (lf 140753327489072) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 95117487743109) (lf 139648916504640) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362575925) (lf 116553870213172) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 107761266884616) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 46732801155093) (lf 954842291477315600) (lf 46732801155093) (lf 46732801155093)) (node (lf 48933166964805) (lf 10403020812) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 82473304375316) (lf 15638241477) (lf 15638241477)) (lf 3219847)) (node (node (lf 417827) (lf 139646432968728) (lf 417827) (lf 417827)) (node (lf 13624729743) (lf 13288824902) (lf 13624729743) (lf 13624729743)) (node (lf 202317119488048) (lf 108863462883376) (lf 202317119488048) (lf 202317119488048)) (lf 117653516083224))) (node (node (node (lf 4764803079) (lf 107214061174830) (lf 4764803079) (lf 4764803079)) (node (lf 3288719405) (lf 8265105202209998159902) (lf 3288719405) (lf 3288719405)) (node (lf 9076798001593970114710) (lf 1098987171132375110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 140753327652932) (lf 3547567) (lf 3547567))) (node (node (lf 10671497359) (lf 1008923975214694486) (lf 10671497359) (lf 10671497359)) (node (lf 4228309039) (lf 963880277192015926) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 1062957273326321672) (lf 17114587295) (lf 17114587295)) (lf 3293511)) (node (node (lf 47830836371475) (lf 8265096187314162008080) (lf 47830836371475) (lf 47830836371475)) (node (lf 48933703852041) (lf 738675560569667598) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 7305793440084505690132) (lf 6912794663) (lf 6912794663)) (lf 89619861536784)) (node (node (lf 11879637157) (lf 6420241642551826022428) (lf 11879637157) (lf 11879637157)) (node (lf 663569) (lf 16846340214) (lf 663569) (lf 663569)) (node (lf 2023543) (lf 17181474884) (lf 2023543) (lf 2023543)) (lf 89620667072540))) (node (node (node (lf 13356032135) (lf 109955995164724) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 963864884029161516) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384981) (lf 129756868313115) (lf 14564384981) (lf 14564384981)) (node (lf 3424537) (lf 1153049062452035672) (lf 3424537) (lf 3424537))) (node (node (lf 44533509398543) (lf 1008885487810838544) (lf 44533509398543) (lf 44533509398543)) (node (lf 581699) (lf 8265096218100487585864) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 1099008060578234376) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359067)) (node (node (lf 237595) (lf 954849988058529816) (lf 237595) (lf 237595)) (node (lf 114912455598217) (lf 738675560972320788) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 135249997512726) (lf 15638241481) (lf 15638241481)) (lf 900827137522073616)) (node (node (lf 1908913) (lf 900805692213329948) (lf 1908913) (lf 1908913)) (node (lf 16309182611) (lf 882796796832153638) (lf 16309182611) (lf 16309182611)) (node (lf 2023657) (lf 135254426697816) (lf 2023657) (lf 2023657)) (lf 1008892084880957468))))) (node (node (node (node (node (lf 286727) (lf 774708756708950046) (lf 286727) (lf 286727)) (node (lf 11745468587) (lf 900805692213428252) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610133) (lf 1130522264866586662) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007273) (lf 17181769832) (lf 2007273) (lf 2007273))) (node (node (lf 9740205138888510980100) (lf 123158389325876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65425170161703) (lf 9371909854331165917228) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272277) (lf 140751985139800) (lf 15101272277) (lf 15101272277)) (node (lf 3490077) (lf 140753327947880) (lf 3490077) (lf 3490077))) (node (node (lf 10035389090457605750796) (lf 702640710331105296) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1663171) (lf 1130481580922486792) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 96766418878476) (lf 942181) (lf 942181)) (lf 3408225)) (node (node (lf 1269907) (lf 94561624227864) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443769540) (lf 891797948303196180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 1153029266813255702) (lf 15906726091) (lf 15906726091)) (lf 963877532305375248))) (node (node (node (lf 7158066364012550996100) (lf 963857187447791646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 783713200071098398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 1130534360165761072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563640382) (lf 7969876242132420296752) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7453250302387237781643) (lf 109964249595968) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056381) (lf 1008901980485582894) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 7231790284410349322248) (lf 1826971) (lf 1826971)) (lf 3309863)) (node (node (lf 1543675923) (lf 774698305040252944) (lf 1543675923) (lf 1543675923)) (node (lf 12027736550504451858498) (lf 972862740790706184) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990851) (lf 118756785979406) (lf 1990851) (lf 1990851)) (lf 3375473)) (node (node (lf 10551960982613777399830) (lf 139646432870424) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 182523896823820) (lf 11007123492) (lf 182523896823820) (lf 182523896823820)) (node (lf 17114718439) (lf 17181212708) (lf 17114718439) (lf 17114718439)) (lf 3624165400))) (node (node (node (lf 10000375941) (lf 963864884029186092) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 1008893184392478750) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 1107993268392067099) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 1062958376864497732) (lf 3195139) (lf 3195139))) (node (node (lf 774698310208405636) (lf 963880284506996808) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094074909) (lf 1008916274136809524) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 15838806024) (lf 6376054815) (lf 6376054815)) (lf 3473729)) (node (node (lf 85771907383428) (lf 1008885487811084304) (lf 85771907383428) (lf 85771907383428)) (node (lf 44535120453641) (lf 882790748511567884) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 96766955749396) (lf 16443547813) (lf 16443547813)) (lf 3473789)) (node (node (lf 10773348923200854310916) (lf 1008923970718318616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 999913480043151502) (lf 14496784472) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880275) (lf 130853695766576) (lf 16577880275) (lf 16577880275)) (lf 139648916504600))) (node (node (node (lf 4764917767) (lf 963865983540813870) (lf 4764917767) (lf 4764917767)) (node (lf 4362477613) (lf 7895990184446622285868) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348809) (lf 140750777180230) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 1062968272603512902) (lf 3195149) (lf 3195149))) (node (node (lf 96217938911367) (lf 1144037461594194016) (lf 96217938911367) (lf 96217938911367)) (node (lf 8523341855) (lf 1144037459110920246) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818512) (lf 1062958372837965832) (lf 193520556818512) (lf 193520556818512)) (lf 3457357)) (node (node (lf 86871553228934) (lf 783712100156669976) (lf 86871553228934) (lf 86871553228934)) (node (lf 114912455614661) (lf 891797947900542990) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 1062968269248069652) (lf 16577847527) (lf 16577847527)) (lf 734173610343907344)) (node (node (lf 11879637129) (lf 7895981168451274506268) (lf 11879637129) (lf 11879637129)) (node (lf 15101206729) (lf 1130494776941264932) (lf 15101206729) (lf 15101206729)) (node (lf 16577880279) (lf 135253218738246) (lf 16577880279) (lf 16577880279)) (lf 107212853215260)))) (node (node (node (node (lf 1204357) (lf 107212987334686) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1144000075715313692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308436063486623764) (lf 140748629696550) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105561) (lf 2097388) (lf 2105561) (lf 2105561))) (node (node (lf 9731907719) (lf 4496818230) (lf 9731907719) (lf 9731907719)) (node (lf 516157) (lf 954858784151732270) (lf 516157) (lf 516157)) (node (lf 778315) (lf 1108013062084804712) (lf 778315) (lf 778315)) (lf 3440927)) (node (node (lf 97316511015053) (lf 8264843985735028801552) (lf 97316511015053) (lf 97316511015053)) (node (lf 6778691653) (lf 10402988040) (lf 6778691653) (lf 6778691653)) (node (lf 1892581) (lf 135249326424076) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 1279055281468424212) (lf 1144008871808172056) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8560262142083443753096) (lf 10403102742) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307833233580) (lf 1062968269382287382) (lf 130307833233580) (lf 130307833233580)) (lf 1144021517400522768))) (node (node (node (lf 2483101701) (lf 1144003926154002462) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349391) (lf 7895990176750040891422) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426915254343) (lf 891820488761327684) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304358953199) (lf 1062958375522320432) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3020038157) (lf 117658683621440) (lf 3020038157) (lf 3020038157)) (node (lf 1466539) (lf 8265096203806836424750) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1153002877594271752) (lf 2056395) (lf 2056395)) (lf 3457327)) (node (node (lf 14161191059) (lf 7379481334988652527632) (lf 14161191059) (lf 14161191059)) (node (lf 14430052551) (lf 1071941932593037320) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 135249460641806) (lf 7852597349) (lf 7852597349)) (lf 3539313)) (node (node (lf 999886538786652302) (lf 117653515976728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14027415695) (lf 11811553307) (lf 14027415695) (lf 14027415695)) (node (lf 1144045712696983726) (lf 114360350015526) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 10939269144))) (node (node (node (lf 13221666949) (lf 1144008871808360492) (lf 13221666949) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 963857187447767070) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804116164759) (lf 1130517868967493702) (lf 135804116164759) (lf 135804116164759)) (node (lf 3285391) (lf 1062963874422718532) (lf 3285391) (lf 3285391))) (node (node (lf 1171471) (lf 1144024269602144328) (lf 1171471) (lf 1171471)) (node (lf 499741) (lf 1144031961552699444) (lf 499741) (lf 499741)) (node (lf 17114603743) (lf 1062939681140015112) (lf 17114603743) (lf 17114603743)) (lf 3178821)) (node (node (lf 954848892909928580) (lf 963849490866372624) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 48933703852101) (lf 1130517865075179532) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 118757188632596) (lf 7986815079) (lf 7986815079)) (lf 3383707)) (node (node (lf 1368103) (lf 711654506521411612) (lf 1368103) (lf 1368103)) (node (lf 1071978770662473870) (lf 1933467) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007157) (lf 108864805060676) (lf 2007157) (lf 2007157)) (lf 711654507528044572))) (node (node (node (lf 11208302727) (lf 1144009971319988270) (lf 11208302727) (lf 11208302727)) (node (lf 97318524526737) (lf 94562295398444) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332287332377) (lf 1044949473161969744) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408145) (lf 8560262142076933308496) (lf 3408145) (lf 3408145))) (node (node (lf 6420178585566483398790) (lf 774698303697911824) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1441187619047702576) (lf 1144024264971190336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345490641) (lf 1062963870396186632) (lf 141302345490641) (lf 141302345490641)) (lf 3539285)) (node (node (lf 117658348609670) (lf 954848888546885656) (lf 117658348609670) (lf 117658348609670)) (node (lf 119311039013063) (lf 972862741193359374) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781927) (lf 96767089967126) (lf 16577781927) (lf 16577781927)) (lf 783715955024183312)) (node (node (lf 15637733513) (lf 7379481341585722294300) (lf 15637733513) (lf 15637733513)) (node (lf 123159329702032) (lf 1130512369127571492) (lf 123159329702032) (lf 123159329702032)) (node (lf 1144050111280365782) (lf 15839395920) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 954852741669879836)))) (node (node (node (node (lf 1204359) (lf 89620801388574) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 8265096193911231774748) (lf 97318390292621) (lf 97318390292621)) (node (lf 134704738771141) (lf 1130512369932877872) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056435) (lf 17181868148) (lf 2056435) (lf 2056435))) (node (node (lf 900799099506311300) (lf 116559171977270) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 516147) (lf 900815587817996334) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1130537662861443182) (lf 1827037) (lf 1827037)) (lf 3178789)) (node (node (lf 114910844559503) (lf 711647909451644944) (lf 114910844559503) (lf 114910844559503)) (node (lf 117111478853765) (lf 747682759421771784) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 81373390077966) (lf 1876131) (lf 1876131)) (lf 3309923)) (node (node (lf 846763051944411276) (lf 954858784151683096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1925323) (lf 882790749182656534) (lf 1925323) (lf 1925323)) (node (lf 15906668716) (lf 1099008061517758486) (lf 15906668716) (lf 15906668716)) (lf 89620801110040))) (node (node (node (lf 4630618117) (lf 94568939159596) (lf 4630618117) (lf 4630618117)) (node (lf 25841409253391) (lf 86865713987614) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151174) (lf 972885282054144068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099734106334) (lf 1062968271127117872) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 80999653353768227677749252) (lf 123151745310784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2056347) (lf 9371954891426951331886) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 90169080578056) (lf 15101304989) (lf 15101304989)) (lf 3408183)) (node (node (lf 46731190509587) (lf 9371729694952907980816) (lf 46731190509587) (lf 46731190509587)) (node (lf 8486466154191170060422) (lf 698136016963354636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1062963870798839822) (lf 7852564517) (lf 7852564517)) (lf 3277175)) (node (node (lf 303139) (lf 116553870213144) (lf 303139) (lf 303139)) (node (lf 16040845521) (lf 13154607172) (lf 16040845521) (lf 16040845521)) (node (lf 7047094321) (lf 135251071254566) (lf 7047094321) (lf 7047094321)) (lf 109964249595928))) (node (node (node (lf 1006706695) (lf 107214061092910) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 9371846796239801221150) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 138004548599878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 1153040265016705092) (lf 3449251) (lf 3449251))) (node (node (lf 9731956875) (lf 1144030864524427348) (lf 9731956875) (lf 9731956875)) (node (lf 4362592303) (lf 117653516058678) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 7674728314962298044424) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 47830836387863) (lf 7896107262643771342864) (lf 47830836387863) (lf 47830836387863)) (node (lf 48933166948361) (lf 1130484879860072462) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 134150351650836) (lf 7449927719) (lf 7449927719)) (lf 3506559)) (node (node (lf 11745419399) (lf 7822131141761518780444) (lf 11745419399) (lf 11745419399)) (node (lf 5436416017) (lf 16846323828) (lf 5436416017) (lf 5436416017)) (node (lf 16443662549) (lf 15839297604) (lf 16443662549) (lf 16443662549)) (lf 783715955829489692))) (node (node (node (lf 13355835527) (lf 4496818228) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 1144008871808253996) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438467608) (lf 1098992668690514000) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277077) (lf 1099008065410072656) (lf 3277077) (lf 3277077))) (node (node (lf 44531361898509) (lf 79169132363792) (lf 44531361898509) (lf 44531361898509)) (node (lf 175926223028272) (lf 1008923970718318656) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441489) (lf 1062977064535916552) (lf 141302345441489) (lf 141302345441489)) (lf 3490135)) (node (node (lf 48929945329673) (lf 86864908501016) (lf 48929945329673) (lf 48929945329673)) (node (lf 128106595147913) (lf 1130534357884059662) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760200) (lf 127553416003606) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 79169334018064)) (node (node (lf 1908901) (lf 9371729701549977747484) (lf 1908901) (lf 1908901)) (node (lf 14430150867) (lf 1098968479434702884) (lf 14430150867) (lf 14430150867)) (node (lf 17249001689) (lf 15839461464) (lf 17249001689) (lf 17249001689)) (lf 963856087936163868)))) (node (node (node (node (lf 1335435) (lf 900827138461597726) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 774706001621647390) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134704470204565) (lf 1130522265537675312) (lf 134704470204565) (lf 134704470204565)) (node (lf 25502318652) (lf 1062963872409452582) (lf 25502318652) (lf 25502318652))) (node (node (lf 11476770955) (lf 123156241842230) (lf 11476770955) (lf 11476770955)) (node (lf 11584834534455200006170) (lf 1144009971319881774) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 76974940848136) (lf 1810587) (lf 1810587)) (lf 3326245)) (node (node (lf 792713258540826760) (lf 7822131135164449013776) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1026930679425286276) (lf 891797947497889800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 96766553096206) (lf 1892515) (lf 1892515)) (lf 3309929)) (node (node (lf 8117414155484147122316) (lf 3624304664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436383245) (lf 1044920335768289302) (lf 5436383245) (lf 5436383245)) (node (lf 8523735087) (lf 114360215797796) (lf 8523735087) (lf 8523735087)) (lf 95668450738200))) (node (node (node (lf 9463472261) (lf 900814494413422636) (lf 9463472261) (lf 9463472261)) (node (lf 97318524477583) (lf 86865714003998) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415315) (lf 1071964473856475204) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249067233) (lf 1153052358302613552) (lf 17249067233) (lf 17249067233))) (node (node (lf 95118293082253) (lf 139646432993344) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362575917) (lf 117653516058676) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 108860778528776) (lf 6510338135) (lf 6510338135)) (lf 3473723)) (node (node (lf 46732801187861) (lf 1008885487811067920) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259987013) (lf 738675560435449868) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 6124994653782087483412) (lf 16443613413) (lf 16443613413)) (lf 3375485)) (node (node (lf 1351843) (lf 954873077803057176) (lf 1351843) (lf 1351843)) (node (lf 16040681615) (lf 16845946950) (lf 16040681615) (lf 16040681615)) (node (lf 7986913395) (lf 114361021104176) (lf 7986913395) (lf 7986913395)) (lf 117660831105048))) (node (node (node (lf 1543626759) (lf 900815587817930787) (lf 1543626759) (lf 1543626759)) (node (lf 35737416622097) (lf 9371909846634584522782) (lf 35737416622097) (lf 35737416622097)) (node (lf 1777753) (lf 1130537660177088582) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7969930297422576746566) (lf 3178761) (lf 3178761))) (node (node (lf 11745239183) (lf 1008923970718318659) (lf 11745239183) (lf 11745239183)) (node (lf 4228309023) (lf 1008916274136809526) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1153029265873731592) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 47832447049751) (lf 9371900831738748370960) (lf 47832447049751) (lf 47832447049751)) (node (lf 57729796874249) (lf 747682759824424974) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 8560172037099036901396) (lf 16040927463) (lf 16040927463)) (lf 79169333690384)) (node (node (lf 1368229) (lf 774704901304713244) (lf 1368229) (lf 1368229)) (node (lf 6510223433) (lf 2097179) (lf 6510223433) (lf 6510223433)) (node (lf 69826975031351) (lf 114362497499206) (lf 69826975031351) (lf 69826975031351)) (lf 89620667088924))) (node (node (node (lf 1122313) (lf 116559171977268) (lf 1122313) (lf 1122313)) (node (lf 64325524299813) (lf 1008900880973955116) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709622509769) (lf 138004548747352) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375389) (lf 1071986468182671448) (lf 3375389) (lf 3375389))) (node (node (lf 26939175837705) (lf 1143993478645219344) (lf 26939175837705) (lf 26939175837705)) (node (lf 614467) (lf 9371900862525073948744) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 140753327161352) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391835)) (node (node (lf 253979) (lf 963857187447488536) (lf 253979) (lf 253979)) (node (lf 119310502109321) (lf 747682760227078164) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908965) (lf 17181098006) (lf 1908965) (lf 1908965)) (lf 954852740864573456)) (node (node (lf 15637815433) (lf 1008892084880834588) (lf 15637815433) (lf 15637815433)) (node (lf 8929188018558074372242) (lf 891803996086911014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023641) (lf 17181638744) (lf 2023641) (lf 2023641)) (lf 1008913529384468508))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783715955963707422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 954848888547180572) (lf 11611234443) (lf 11611234443)) (node (lf 64327135043605) (lf 1044926383417786406) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007257) (lf 15973843054) (lf 2007257) (lf 2007257))) (node (node (lf 9740205143286557491204) (lf 139648916504628) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424633159703) (lf 9371954890327439704108) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368585) (lf 138004548878440) (lf 14564368585) (lf 14564368585)) (node (lf 3522845) (lf 140753462198382) (lf 3522845) (lf 3522845))) (node (node (lf 10035389090457605750792) (lf 702640711002193936) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1728707) (lf 698139315229851656) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 114358605185036) (lf 827459) (lf 827459)) (lf 3440993)) (node (node (lf 1269899) (lf 94562295316504) (lf 1269899) (lf 1269899)) (node (lf 7969930299079227113608) (lf 936833944576983060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 1153030366324899862) (lf 16040943819) (lf 16040943819)) (lf 1008913528579162128))) (node (node (node (lf 1089541) (lf 963877533244899358) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 783713200876404766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 1130537658700693552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563509310) (lf 8560172052492199690288) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1155085) (lf 116559171977280) (lf 1155085) (lf 1155085)) (node (lf 1564843) (lf 1144009971319963694) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 7305577260705321746440) (lf 1728715) (lf 1728715)) (lf 3326247)) (node (node (lf 82814444134824463330082835) (lf 7822194185559232315408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12027664485213765386246) (lf 1130522262853320712) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990819) (lf 127552879132686) (lf 1990819) (lf 1990819)) (lf 3408241)) (node (node (lf 10551960982613777399822) (lf 4295409688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 182524299477004) (lf 16845668388) (lf 182524299477004) (lf 182524299477004)) (node (lf 140203773452463) (lf 96768163708966) (lf 140203773452463) (lf 140203773452463)) (lf 4496736280))) (node (node (node (lf 11074117765) (lf 1008900885470511148) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 1144001175226859550) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 1107993270875504708) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 1153030369411907652) (lf 3219847) (lf 3219847))) (node (node (lf 774704907479523466) (lf 1008916274136809539) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 499765) (lf 1144024264971190324) (lf 499765) (lf 499765)) (node (lf 8523603999) (lf 134149546344456) (lf 8523603999) (lf 8523603999)) (lf 3506497)) (node (node (lf 954848892909928580) (lf 1143993478645465104) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57730333745223) (lf 891797947766325260) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 107762072190996) (lf 15369543845) (lf 15369543845)) (lf 3506557)) (node (node (lf 10773348927598900822020) (lf 1144031961552699416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071971074081079438) (lf 16846094424) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577880243) (lf 134152230699056) (lf 16577880243) (lf 16577880243)) (lf 139646432993304))) (node (node (node (lf 4765048839) (lf 1008901984982138926) (lf 4765048839) (lf 4765048839)) (node (lf 3288702993) (lf 8264925065921484406828) (lf 3288702993) (lf 3288702993)) (node (lf 53332287348761) (lf 140754334302278) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 1153040265150922822) (lf 3162383) (lf 3162383))) (node (node (lf 10671480967) (lf 1144037459110920259) (lf 10671480967) (lf 10671480967)) (node (lf 12819226783) (lf 954873077803057216) (lf 12819226783) (lf 12819226783)) (node (lf 193520556769360) (lf 1153030365385375752) (lf 193520556769360) (lf 193520556769360)) (lf 3490125)) (node (node (lf 963857191810515078) (lf 85765531074584) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 119310502125765) (lf 1130512367651176462) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 1153040261795479572) (lf 16040911047) (lf 16040911047)) (lf 711647910458277904)) (node (node (lf 15637815463) (lf 8264916049926136627228) (lf 15637815463) (lf 15637815463)) (node (lf 14027399313) (lf 792723704772952100) (lf 14027399313) (lf 14027399313)) (node (lf 17114783975) (lf 17181491270) (lf 17114783975) (lf 17114783975)) (lf 900809546141335580)))) (node (node (node (node (lf 1335429) (lf 89620801306654) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 7822320292945868685340) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 882802294390292528) (lf 119311307530437) (lf 119311307530437)) (node (lf 1908953) (lf 135255903092846) (lf 1908953) (lf 1908953))) (node (node (lf 13490004103) (lf 13086752822) (lf 13490004103) (lf 13490004103)) (node (lf 499763) (lf 1008901980485484590) (lf 499763) (lf 499763)) (node (lf 778267) (lf 138004683128942) (lf 778267) (lf 778267)) (lf 3473695)) (node (node (lf 114908697059469) (lf 9371648630159615164432) (lf 114908697059469) (lf 114908697059469)) (node (lf 5704818693) (lf 16845438984) (lf 5704818693) (lf 5704818693)) (node (lf 1925349) (lf 17181016076) (lf 1925349) (lf 1925349)) (lf 3539297)) (node (node (lf 1279055281468424204) (lf 95661001654296) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1663051) (lf 738675561106538518) (lf 1663051) (lf 1663051)) (node (lf 130307833233580) (lf 1153040261929697302) (lf 130307833233580) (lf 130307833233580)) (lf 89620666875928))) (node (node (node (lf 4630585349) (lf 1144001175226966046) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 8264925058224903012382) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 1130512371275055172) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358953151) (lf 1062963873080541232) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1946263557) (lf 117653516083264) (lf 1946263557) (lf 1946263557)) (node (lf 1466523) (lf 9371900848231422787630) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 82472499068936) (lf 1663131) (lf 1663131)) (lf 3391797)) (node (node (lf 12013723795) (lf 7822203192758487072784) (lf 12013723795) (lf 12013723795)) (node (lf 118210990497927) (lf 1130534357481406472) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 17181032462) (lf 7047258181) (lf 7047258181)) (lf 3277173)) (node (node (lf 999903581552459926) (lf 123151745204248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14966988999) (lf 11812429872) (lf 14966988999) (lf 14966988999)) (node (lf 7449944145) (lf 118758396592166) (lf 7449944145) (lf 7449944145)) (lf 4496818200))) (node (node (node (lf 13221798021) (lf 95668450787374) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 1008893184392560670) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804116066455) (lf 972886381565771846) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 1153035866970128452) (lf 3293443) (lf 3293443))) (node (node (lf 25840603766799) (lf 963886881576763476) (lf 25840603766799) (lf 25840603766799)) (node (lf 12684992669) (lf 1144037459110920244) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1153011673687425032) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 116558702747780) (lf 1008885487811166224) (lf 116558702747780) (lf 116558702747780)) (node (lf 57729796874309) (lf 1044920335097200652) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 127553281785876) (lf 7047274567) (lf 7047274567)) (lf 3408255)) (node (node (lf 10846928735012479320070) (lf 711654506655629340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1712209) (lf 2056428) (lf 1712209) (lf 1712209)) (node (lf 7852679253) (lf 114362363281476) (lf 7852679253) (lf 7852679253)) (lf 878288799225069596))) (node (node (node (lf 13355786375) (lf 10939187252) (lf 13355786375) (lf 13355786375)) (node (lf 11879702673) (lf 900814488306368556) (lf 11879702673) (lf 11879702673)) (node (lf 48933972287513) (lf 138004548681808) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457297) (lf 1062968273274601552) (lf 3457297) (lf 3457297))) (node (node (lf 1187857) (lf 783705503086870544) (lf 1187857) (lf 1187857)) (node (lf 1441187619047702576) (lf 963886874261880896) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709890961617) (lf 8560262102494514708488) (lf 123709890961617) (lf 123709890961617)) (lf 3359063)) (node (node (lf 13745439023113) (lf 1008892084880637976) (lf 13745439023113) (lf 13745439023113)) (node (lf 128107132035271) (lf 1130522263255973902) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 107762206408726) (lf 15503777959) (lf 15503777959)) (lf 89619861766160)) (node (node (lf 1450149) (lf 7822203199355556839452) (lf 1450149) (lf 1450149)) (node (lf 1728595) (lf 972867689868099620) (lf 1728595) (lf 1728595)) (node (lf 17249001717) (lf 135253889826896) (lf 17249001717) (lf 17249001717)) (lf 954848888547205148)))) (node (node (node (node (lf 1335431) (lf 86865915412510) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 9371909845535072895004) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 936845489918836784) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 17181884534) (lf 2056427) (lf 2056427))) (node (node (lf 1138699) (lf 116553870237750) (lf 1138699) (lf 1138699)) (node (lf 516139) (lf 954858784151748654) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1108016360619688046) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 97316510998665) (lf 711647909585862672) (lf 97316510998665) (lf 97316510998665)) (node (lf 125907571875973) (lf 1130500272620437512) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 82472901722126) (lf 1925351) (lf 1925351)) (lf 3178857)) (node (node (lf 990878240020267148) (lf 963865983540641816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663115) (lf 891797948437413910) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 140753327276054) (lf 1957999) (lf 1957999)) (lf 86865915133976))) (node (node (node (lf 2483200005) (lf 94568939175980) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 954849988058710046) (lf 61026049777679) (lf 61026049777679)) (node (lf 103366625961301253300994070) (lf 1130522266879852612) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445881521099733975230) (lf 1062977067220271152) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95117487743115) (lf 123158389325888) (lf 95117487743115) (lf 95117487743115)) (node (lf 9224227824150015983770) (lf 4295409716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 91268592222216) (lf 14832803997) (lf 14832803997)) (lf 3424567)) (node (node (lf 29139004497941) (lf 79168461504528) (lf 29139004497941) (lf 29139004497941)) (node (lf 1646665) (lf 698139315498287116) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1062977064938569742) (lf 6778560549) (lf 6778560549)) (lf 3449251)) (node (node (lf 319523) (lf 117653516058648) (lf 319523) (lf 319523)) (node (lf 16040730767) (lf 16845930564) (lf 16040730767) (lf 16040730767)) (node (lf 202317522141232) (lf 17181229094) (lf 202317522141232) (lf 202317522141232)) (lf 116559171977240))) (node (node (node (lf 1543577607) (lf 95668450885678) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 8265096195010743402526) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076770979996205891734) (lf 1071965573368102982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3482023) (lf 1062977068562448452) (lf 3482023) (lf 3482023))) (node (node (lf 9731956871) (lf 1144030862041055299) (lf 9731956871) (lf 9731956871)) (node (lf 4362592287) (lf 123151745286198) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 7969876220142187741192) (lf 2089183) (lf 2089183)) (lf 3227975)) (node (node (lf 47832447000599) (lf 8265042144118633463824) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729259970569) (lf 698140415144149006) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 135249863294996) (lf 7986798663) (lf 7986798663)) (lf 3539327)) (node (node (lf 15503515783) (lf 8264852999531353325596) (lf 15503515783) (lf 15503515783)) (node (lf 794705) (lf 16509747227) (lf 794705) (lf 794705)) (node (lf 16443547861) (lf 134153572876356) (lf 16443547861) (lf 16443547861)) (lf 783712101566103580))) (node (node (node (lf 11208417415) (lf 13086752820) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 900814488306450476) (lf 16308920467) (lf 16308920467)) (node (lf 123709622509781) (lf 1130537660848177232) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277079) (lf 140753327751248) (lf 3277079) (lf 3277079))) (node (node (lf 26939175854089) (lf 900799095143333904) (lf 26939175854089) (lf 26939175854089)) (node (lf 175926223011888) (lf 1144031961552699456) (lf 175926223011888) (lf 175926223011888)) (node (lf 9445746397716005191888) (lf 1153049057083326472) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3277145)) (node (node (lf 1261021641035644936) (lf 86865042718744) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 119311039013061) (lf 1130537656418992142) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257865) (lf 15838920726) (lf 15638257865) (lf 15638257865)) (lf 107212047908880)) (node (node (lf 15637717129) (lf 85765531271196) (lf 15637717129) (lf 15637717129)) (node (lf 16309215443) (lf 1130537657895387172) (lf 16309215443) (lf 16309215443)) (node (lf 2105591) (lf 130856380121176) (lf 2105591) (lf 2105591)) (lf 963877533110681628)))) (node (node (node (node (lf 1597579) (lf 954852741804097566) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 7822194193255813709854) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 1044931880975925296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3113020) (lf 1062977066549182502) (lf 3113020) (lf 3113020))) (node (node (lf 13624254603) (lf 123151745310774) (lf 13624254603) (lf 13624254603)) (node (lf 1564861) (lf 900815587818078254) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 78074452492296) (lf 1827027) (lf 1827027)) (lf 3162407)) (node (node (lf 936828446616682632) (lf 8264852992934283558928) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8412670170696942895236) (lf 1130512367248523272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 107761669537806) (lf 1990891) (lf 1990891)) (lf 3342697)) (node (node (lf 1302559) (lf 4295393304) (lf 1302559) (lf 1302559)) (node (lf 182524299526212) (lf 1071941933532561430) (lf 182524299526212) (lf 182524299526212)) (node (lf 17114718443) (lf 127554355527716) (lf 17114718443) (lf 17114718443)) (lf 10939170840))) (node (node (node (lf 10000343173) (lf 900814488306475052) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221927) (lf 900806791724974110) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441748119) (lf 1130534361507938372) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249059040) (lf 7674737355146901635140) (lf 17249059040) (lf 17249059040))) (node (node (lf 95118293049477) (lf 139651063988288) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575901) (lf 123151745286196) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 114358336749576) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 83418980840614172431630340) (lf 79169132609552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 40136939708425) (lf 747682759690207244) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1153003977911222292) (lf 15906676933) (lf 15906676933)) (lf 3391869)) (node (node (lf 1368227) (lf 1008916274136809496) (lf 1368227) (lf 1368227)) (node (lf 14966907023) (lf 13959299099) (lf 14966907023) (lf 14966907023)) (node (lf 7986896947) (lf 118759067680816) (lf 7986896947) (lf 7986896947)) (lf 123156241842200))) (node (node (node (lf 2617368583) (lf 900815593925050414) (lf 2617368583) (lf 2617368583)) (node (lf 4362477615) (lf 9371954882630858309662) (lf 4362477615) (lf 4362477615)) (node (lf 53332287348821) (lf 1107994367903711259) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 8560226107782356140102) (lf 3211529) (lf 3211529))) (node (node (lf 96217938911371) (lf 1008923977362178134) (lf 96217938911371) (lf 96217938911371)) (node (lf 8523341879) (lf 1144024264971190326) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 7674737322161552801800) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457353)) (node (node (lf 84023517438318590189256710) (lf 9371954874934276915216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 57730333745161) (lf 792718756098211854) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 8560181044298291658772) (lf 16577798375) (lf 16577798375)) (lf 734172510832263184)) (node (node (lf 11208532105) (lf 774704902110019612) (lf 11208532105) (lf 11208532105)) (node (lf 53331750363153) (lf 2097307) (lf 53331750363153) (lf 53331750363153)) (node (lf 65427854778423) (lf 118760544075846) (lf 65427854778423) (lf 65427854778423)) (lf 85766403702812))) (node (node (node (lf 40133315338247) (lf 117658683621428) (lf 40133315338247) (lf 40133315338247)) (node (lf 64324987297813) (lf 1144008871808335916) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272279) (lf 1071975468972752984) (lf 15101272279) (lf 15101272279)) (node (lf 3391773) (lf 140753327816792) (lf 3391773) (lf 3391773))) (node (node (lf 44531361882121) (lf 6346382602065745772560) (lf 44531361882121) (lf 44531361882121)) (node (lf 680003) (lf 9371909876321398472788) (lf 680003) (lf 680003)) (node (lf 1153045214564909264) (lf 1153055654153191432) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3490139)) (node (node (lf 221203) (lf 1008893184392282136) (lf 221203) (lf 221203)) (node (lf 128106595131529) (lf 792718756500865044) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908937) (lf 1062939682079539222) (lf 1908937) (lf 1908937)) (lf 954842291477438480)) (node (node (lf 1908873) (lf 85766202376220) (lf 1908873) (lf 1908873)) (node (lf 1744981) (lf 1130512369261789222) (lf 1744981) (lf 1744981)) (node (lf 17248985321) (lf 15839592552) (lf 17248985321) (lf 17248985321)) (lf 1144003926019784732))))) (node (node (node (node (node (lf 1106053) (lf 89620801290270) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 963856087936139292) (lf 15772000427) (lf 15772000427)) (node (lf 12544308436063486623812) (lf 1071947981182058534) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17248887001) (lf 16376496244) (lf 17248887001) (lf 17248887001))) (node (node (lf 9740205143287027277830) (lf 139646432993332) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11437260579116744491030) (lf 95661135921198) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101272265) (lf 1071984265065775208) (lf 15101272265) (lf 15101272265)) (lf 3359007)) (node (node (lf 10035389090457605734408) (lf 7379400270195359711248) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1613893) (lf 1130484879457419272) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 118756651761676) (lf 843843) (lf 843843)) (lf 3473761)) (node (node (lf 1286173) (lf 900814488306286616) (lf 1286173) (lf 1286173)) (node (lf 8560262138234951729288) (lf 1044920335634071572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 1062963871335710742) (lf 16040943787) (lf 16040943787)) (lf 1144003925214478352))) (node (node (node (lf 872488965) (lf 1008895937332641822) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 7379481342685233922078) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 1107982275759226928) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1720444884026638398) (lf 7969885249331675054128) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 24740957921293) (lf 116553870237760) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564827) (lf 8265042160611307880494) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 8559955857719852957704) (lf 2056403) (lf 2056403)) (lf 3457325)) (node (node (lf 10134659219) (lf 8264916043329066860560) (lf 10134659219) (lf 10134659219)) (node (lf 12027736542807803314182) (lf 1044920334828765192) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 15838855182) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457393)) (node (node (lf 86441664369572064459407374) (lf 109955995058200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14027415751) (lf 11141341222) (lf 14027415751) (lf 14027415751)) (node (lf 16040911023) (lf 107763280150566) (lf 16040911023) (lf 16040911023)) (lf 13086670872))) (node (node (node (lf 13221601413) (lf 1008900880973979692) (lf 13221601413) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 900806791725056030) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415255) (lf 140754334285892) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 7969930296323065118788) (lf 3227907) (lf 3227907))) (node (node (lf 774704907278172292) (lf 1008916280780783688) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094009373) (lf 1008922871206674484) (lf 4094009373) (lf 4094009373)) (node (lf 15101321431) (lf 135249057988616) (lf 15101321431) (lf 15101321431)) (lf 3522881)) (node (node (lf 116558702747794) (lf 900799095143661584) (lf 116558702747794) (lf 116558702747794)) (node (lf 48933166964745) (lf 1130512367516958732) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 108861583835156) (lf 1892455) (lf 1892455)) (lf 3539325)) (node (node (lf 11611185285) (lf 1144037459110920216) (lf 11611185285) (lf 11611185285)) (node (lf 1071978771065159822) (lf 15570526312) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16309182643) (lf 135251742343216) (lf 16309182643) (lf 16309182643)) (lf 139651063988248))) (node (node (node (lf 9597689991) (lf 1008901980485607470) (lf 9597689991) (lf 9597689991)) (node (lf 4362477585) (lf 9371729710346070769708) (lf 4362477585) (lf 4362477585)) (node (lf 48934106505241) (lf 972891879123910736) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 1062977068696666182) (lf 3244303) (lf 3244303))) (node (node (lf 11745222791) (lf 702640708586242064) (lf 11745222791) (lf 11745222791)) (node (lf 17114325167) (lf 963880277192015936) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 7969930263337716285448) (lf 123710025179345) (lf 123710025179345)) (lf 3391829)) (node (node (lf 117658348609682) (lf 85766202163224) (lf 117658348609682) (lf 117658348609682)) (node (lf 128106595147973) (lf 936833944174329870) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1062977065341222932) (lf 16040911015) (lf 16040911015)) (lf 878288798419763216)) (node (node (lf 1368201) (lf 9371720694350722990108) (lf 1368201) (lf 1368201)) (node (lf 15101206673) (lf 882795697320525860) (lf 15101206673) (lf 15101206673)) (node (lf 17114783959) (lf 118761215164496) (lf 17114783959) (lf 17114783959)) (lf 900805692213452828)))) (node (node (node (node (lf 1597573) (lf 107212987351070) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 8265042150715703230492) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470319301) (lf 1130511270421233712) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153056760913527000) (lf 17181818990) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 9731907717) (lf 109955995164726) (lf 9731907717) (lf 9731907717)) (node (lf 499755) (lf 1144009971319865390) (lf 499755) (lf 499755)) (node (lf 680011) (lf 17181925612) (lf 680011) (lf 680011)) (lf 3490079)) (node (node (lf 97316511015049) (lf 6346391609265000529936) (lf 97316511015049) (lf 97316511015049)) (node (lf 97926681115941660810297348) (lf 738675560167014408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1062968268711198732) (lf 1990885) (lf 1990885)) (lf 3195235)) (node (node (lf 103914386137229) (lf 95661135872024) (lf 103914386137229) (lf 103914386137229)) (node (lf 876619) (lf 747682760361295894) (lf 876619) (lf 876619)) (node (lf 15906717868) (lf 1062977065475440662) (lf 15906717868) (lf 15906717868)) (lf 85766403489816))) (node (node (node (lf 1409392645) (lf 1144021518340046878) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060967) (lf 9371729702649489375262) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426915254295) (lf 936856485035114564) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304358887615) (lf 1153035865627951152) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3020005381) (lf 117660831105088) (lf 3020005381) (lf 3020005381)) (node (lf 1400987) (lf 8265105211006091182126) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1062931984558505992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424565)) (node (node (lf 14161207443) (lf 7895990169053459496976) (lf 14161207443) (lf 14161207443)) (node (lf 15503909063) (lf 1130537656016338952) (lf 15503909063) (lf 15503909063)) (node (lf 7047258149) (lf 1153012773601722382) (lf 7047258149) (lf 7047258149)) (lf 3211639)) (node (node (lf 999903581552459918) (lf 139646432886808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16040730823) (lf 16845766704) (lf 16040730823) (lf 16040730823)) (node (lf 7449944113) (lf 15839051814) (lf 7449944113) (lf 7449944113)) (lf 13086752792))) (node (node (node (lf 7231862348606289805445) (lf 107214061076526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715618958) (lf 1144001175226941470) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061571270) (lf 1130522267014070342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 8560262135479863541828) (lf 3350935) (lf 3350935))) (node (node (lf 81604190059559036492267526) (lf 1008922871206674499) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1564735) (lf 109955995140150) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1062940780651659272) (lf 1827031) (lf 1827031)) (lf 3293509)) (node (node (lf 1237015) (lf 1143993478645547024) (lf 1237015) (lf 1237015)) (node (lf 44535120437257) (lf 1071941932861472780) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 15838904340) (lf 7047274535) (lf 7047274535)) (lf 3441023)) (node (node (lf 10847144907794593103878) (lf 711654507326717980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510223433) (lf 15973179502) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 118760409858116) (lf 7852433461) (lf 7852433461)) (lf 774708756574732316))) (node (node (node (lf 10134610055) (lf 4295393315) (lf 10134610055) (lf 10134610055)) (node (lf 11879686289) (lf 963864884029079596) (lf 11879686289) (lf 11879686289)) (node (lf 53332287234073) (lf 1071971070926241872) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522833) (lf 1062977069367754832) (lf 3522833) (lf 3522833))) (node (node (lf 9346855575561) (lf 79168327057424) (lf 9346855575561) (lf 9346855575561)) (node (lf 175926223028284) (lf 1008922871206674496) (lf 175926223028284) (lf 175926223028284)) (node (lf 141302345474265) (lf 1062968268442763272) (lf 141302345474265) (lf 141302345474265)) (lf 3408215)) (node (node (lf 48929945346069) (lf 1144000075715018776) (lf 48929945346069) (lf 48929945346069)) (node (lf 114912455614601) (lf 1044920335231418382) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 108861718052886) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89619861782544)) (node (node (lf 11879620745) (lf 7895990175650529263644) (lf 11879620745) (lf 11879620745)) (node (lf 5839167571) (lf 1044925283906158628) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 17181573200) (lf 2023669) (lf 2023669)) (lf 954870333855924252)))) (node (node (node (node (lf 1597575) (lf 107212987432990) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 9371954881531346681884) (lf 130304007577741) (lf 130304007577741)) (node (lf 134705007206597) (lf 1130517867491098672) (lf 134705007206597) (lf 134705007206597)) (node (lf 3113076) (lf 1062977066414964772) (lf 3113076) (lf 3113076))) (node (node (lf 1006739467) (lf 117658683621430) (lf 1006739467) (lf 1006739467)) (node (lf 516123) (lf 963865983540707374) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 140753461534830) (lf 1810635) (lf 1810635)) (lf 3260709)) (node (node (lf 114908697043081) (lf 711647910256951312) (lf 114908697043081) (lf 114908697043081)) (node (lf 1026937276696404162) (lf 882790748243132424) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990887) (lf 90169483231246) (lf 1990887) (lf 1990887)) (lf 3211625)) (node (node (lf 990895282651873428) (lf 1008901980485435416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5436432453) (lf 936833944711200790) (lf 5436432453) (lf 5436432453)) (node (lf 7449960495) (lf 96768029491236) (lf 7449960495) (lf 7449960495)) (lf 94568939094040))) (node (node (node (lf 4630683653) (lf 94568939257900) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 1008893184392462366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151126) (lf 1044942876092203076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099197104318) (lf 1071986465498316848) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95118293049483) (lf 139646432968739) (lf 95118293049483) (lf 95118293049483)) (node (lf 1548349) (lf 109955995140148) (lf 1548349) (lf 1548349)) (node (lf 123160135106716) (lf 96766150443016) (lf 123160135106716) (lf 123160135106716)) (lf 3359035)) (node (node (lf 46731190542357) (lf 79169132593168) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535120453701) (lf 698140415009931276) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1153052356020912142) (lf 15906709733) (lf 15906709733)) (lf 3187075)) (node (node (lf 352291) (lf 123151745286168) (lf 352291) (lf 352291)) (node (lf 16040681671) (lf 13288128539) (lf 16040681671) (lf 16040681671)) (node (lf 1657385142991847472) (lf 107763951239216) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 116553870237720))) (node (node (node (lf 2617319431) (lf 95662008434734) (lf 2617319431) (lf 2617319431)) (node (lf 26941189365777) (lf 9371900839435329765406) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061472918) (lf 1130534361642156102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 1153049061109858372) (lf 3514795) (lf 3514795))) (node (node (lf 96217938927759) (lf 1144030866671910996) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523358271) (lf 139646432968758) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 8560172030501967134728) (lf 1826975) (lf 1826975)) (lf 3260743)) (node (node (lf 30238650327059) (lf 9371846788543219826704) (lf 30238650327059) (lf 30238650327059)) (node (lf 57730333810761) (lf 10403037198) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 17181081620) (lf 7986798631) (lf 7986798631)) (lf 13086654499)) (node (node (lf 1035923583015338118) (lf 9371657643955939688476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510223377) (lf 16510050422) (lf 6510223377) (lf 6510223377)) (node (lf 134706416615636) (lf 135253084520516) (lf 134706416615636) (lf 134706416615636)) (lf 878297595318222876))) (node (node (node (lf 13355901063) (lf 109962102112308) (lf 13355901063) (lf 13355901063)) (node (lf 133052920774802) (lf 954857684640202796) (lf 133052920774802) (lf 133052920774802)) (node (lf 119311441764553) (lf 1044953871208480856) (lf 119311441764553) (lf 119311441764553)) (node (lf 3408153) (lf 1062977069904625752) (lf 3408153) (lf 3408153))) (node (node (lf 44531361898505) (lf 954842291477086224) (lf 44531361898505) (lf 44531361898505)) (node (lf 565315) (lf 1144037459110920256) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 1071986462813962248) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293529)) (node (node (lf 1261056275853262868) (lf 86865713807384) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 128107132035269) (lf 10403086356) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908967) (lf 130851950936086) (lf 1908967) (lf 1908967)) (lf 900799095143686160)) (node (node (lf 1450121) (lf 85766202359836) (lf 1450121) (lf 1450121)) (node (lf 14430134419) (lf 792724804284579878) (lf 14430134419) (lf 14430134419)) (node (lf 16577798361) (lf 134154915053656) (lf 16577798361) (lf 16577798361)) (lf 1008895937198424092)))) (node (node (node (node (lf 1335443) (lf 954849988058832926) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 8264916051025648255006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117540287063797563540) (lf 129754183630875) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 25502318652) (lf 1153052357631524902) (lf 25502318652) (lf 25502318652))) (node (node (lf 11476787339) (lf 139651063988278) (lf 11476787339) (lf 11476787339)) (node (lf 1548459) (lf 954858784151830574) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1062927586511929352) (lf 1827019) (lf 1827019)) (lf 3211559)) (node (node (lf 936845489248256136) (lf 9371657637358869921808) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1026937276495052932) (lf 936833943771676680) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925315) (lf 108861181181966) (lf 1925315) (lf 1925315)) (lf 3506539)) (node (node (lf 10551816850382935736334) (lf 109955995041816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1495239061718728716) (lf 140747891458070) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 140203773485231) (lf 15839035428) (lf 140203773485231) (lf 140203773485231)) (lf 4496719896))) (node (node (node (lf 11074084997) (lf 954857689941966892) (lf 11074084997) (lf 11074084997)) (node (lf 131404458762415) (lf 954849988058726430) (lf 131404458762415) (lf 131404458762415)) (node (lf 122610110881991) (lf 1098986071620747332) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 954873077803057219) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532541) (lf 139646432968756) (lf 532541) (lf 532541)) (node (lf 6510338079) (lf 118756383326216) (lf 6510338079) (lf 6510338079)) (lf 3375425)) (node (node (lf 117108525670547) (lf 900799095143579664) (lf 117108525670547) (lf 117108525670547)) (node (lf 48933703852103) (lf 1130494775330652172) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 90169885884436) (lf 15906676901) (lf 15906676901)) (lf 3416479)) (node (node (lf 1400995) (lf 1008922871206674456) (lf 1400995) (lf 1400995)) (node (lf 16040648847) (lf 13959913552) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 127555160834096) (lf 16577896691) (lf 16577896691)) (lf 123151745310744))) (node (node (node (lf 4764852231) (lf 900815587818102830) (lf 4764852231) (lf 4764852231)) (node (lf 3288719377) (lf 783720897457799212) (lf 3288719377) (lf 3288719377)) (node (lf 48934106603593) (lf 1107994370387132486) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 1062963874556936262) (lf 3293449) (lf 3293449))) (node (node (lf 10671480971) (lf 1144031964036055126) (lf 10671480971) (lf 10671480971)) (node (lf 4228243487) (lf 1008923970718318646) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457315920) (lf 7969885227341442498568) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375437)) (node (node (lf 118208171532435) (lf 711654505045000216) (lf 118208171532435) (lf 118208171532435)) (node (lf 99135754527527676485877828) (lf 882790748645785614) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 1062963871201493012) (lf 15638257863) (lf 15638257863)) (lf 702640711203520528)) (node (node (lf 15637733541) (lf 7379472334386467536924) (lf 15637733541) (lf 15637733541)) (node (lf 5436416017) (lf 2097403) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086116386390102) (lf 127556637229126) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 89620667170844))) (node (node (node (lf 40133852274697) (lf 123156241842228) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950764785684) (lf 8265042159511796252716) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564384969) (lf 1130534362850115672) (lf 14564384969) (lf 14564384969)) (node (lf 3440925) (lf 1071986469256413288) (lf 3440925) (lf 3440925))) (node (node (lf 44533509398541) (lf 6420169578360718196752) (lf 44533509398541) (lf 44533509398541)) (node (lf 1614019) (lf 698134917183275016) (lf 1614019) (lf 1614019)) (node (lf 1153045214430691536) (lf 78074720927756) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3318163)) (node (node (lf 1286299) (lf 1144001175226662936) (lf 1286299) (lf 1286299)) (node (lf 119311039013001) (lf 1130500273425743892) (lf 119311039013001) (lf 119311039013001)) (node (lf 1630363545428901930) (lf 1062940781591183382) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 954870333050617872)) (node (node (lf 1044931881714614408) (lf 900805692213346332) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 64327403610181) (lf 936839992360697894) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105589) (lf 134155988795496) (lf 2105589) (lf 2105589)) (lf 1144000075715338268))))))
set_option maxRecDepth 524288 in
private def p23870 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199235bc74b0d6e0a6a7bec1b51ef93dde29b8eb6864b0be41924427807a024a211c423092a109a7b7cf771edd0c7617f831c8dab034433386d49f1712d40ca4f89894a127c2274f8785fe011c18d4f7b9ef602127b2c55f06020dc47b2455d860214dc02383670635105e180855d06e2105a387c551064d022602c8f78810f1ce438785088003021c00080889f0b0bdc016830e9f0715647884f818cfa1a227bfc02d1edd3df611681ce9ef7198435e86db1e413de617c855508560ca210ac2e909b206b2109c21504260ad27bbc6cd0da53c2678486a48c8319043654441842e030a21ec441087a12ba7bac5731ee73bfc38a4f71845e073a7b7c2f70a620ffc1874f098d7a1b6c193445786020da4784445588aa127422b4f6d87e6114a7b5c5bf0a82149a7b4c401061d3a8617f8ea08e630a143984f678aaa10c41944f5f9e96016438d80850cbf1bfc32f4731836a3d7a350c6a10ccf1cc43334f65888a0cca7b1c00b000e058a7b0c00702c93d7e2a7806103a119d639086749ebb0f9c77c4f5b8bce059a7acc17b097a0b8c3128e8b03453d5e267832b089d3d562588f53898e13da762c4c909f51cbe28485df0e1e1ce4397416b85ce3b120b3c16b0026059a7a8ce131b4609f46ab4f4f9942331413e8cb28b27049c0a1458f8962120427b450d8b2614342c74f4d81563bbc10887430d4f1ca43534f4b8a9a15ca7a4c5450391104620884ae9e8f16042d541af85420a7426681ae9e8b037c0114f438a1614342d5471d8d7a1c727a0c53d1d6d3cfe2a780651e7b15cc79dc6410e293ce609381489e6f02640754f35899e12ba797c09901853c1e14d8f070e7515ae09f8f2e83af06f42b581d689ff124c27f4f33899213dc27fc49707810c7e17f84b1063d13f627f849309f93cc614487358e9e1ad639a86b49e5f12d40cb4ec785ca3b1a0ccc17f03313cb626684f69e5702640604f29830a05fc0604f27837e08140114f1180b23c42792c65b0c83190436883269e4700542934f218ab20c9e17c83269e3f0be403283289e3b1a5c396c7210e593c6e15082af04353c660de85670a4d3c5e34e865a9e2b020c34ac6950e721972789c69d0e293c4617c832701061b4439b865a9e1f0d6c1a08b1c880f101c786c7410dd31cd43744f0b8b5203ac1e14f0980820c722e1c5270c26170c2574f078e961ada39ec2d305d9194639e86510e061382782c2bd05dd186615f86189e070be41914f018d263bfe39b86d0838706cc0e14efd80d2024a77dc06700da0f0a2e0c6130b813be626484f68b8317042574ef78a5a0d442b94ef59dea03fc0788d209deb33fc07c8d04819313641748636818b031400480c89de705ec16d815103453bc616986389ddf0b2430e4ec9857e12ec6d4c4e305e23666384870b0d8906b60c081ac829b130c0bd8153034210dc329868a828f051c005814c8c8b012c18c4643800a19143214d25813a030a68fc4e31a3b189c74487008cf31cd433c4d1785ce01f237ac539062d110e29781c286d70c041b5441788860cca207c40f082e12ba327c30106da157c199464b8096052231cc2bf05e1151e39b8714847b192c37a84708477083413841d9824e05a203ec6110c71000e11e80fb00fa015c02c805300a2000c0008d1f1b7236a411d81bd03ae142c28a85470ac207646ef8d990a5e15cc38b86450d2a070c106858d1bc108f607e805700a608f46d583b11a3108f607d80fd00a60144761823d1b7608ec690423d80a23b0c07d80fd00ae0164029823d1a3a3b241d882691a4e14f42c9423d80a23b0c03e80531dde08f411d81e503b234a4692864f1a2d3bbe07d80fd00b2014c7644eed85fe0c7a775c2ff037601340114ee98a32142c18f4ee787fa11c2772c53d062d3b8e770857288930e9c1d68449095d2dce5b98b71095d3b8676e87169dbf1514026831a8d9f1bfc3674edd8e721a521b5c44506d60cca76ac40113751a6e02481488c9f15242968003000215cc055871d0386193c34d40a3830a028a6d3c7210de91a461d883af0499196634884e30cb21c32343ced50d0d347668e8db70476369a76dc1bd03ad3b6609381628d0712cc3414ed7840609a41264ed58e961c02769c141027e008a768cc1507623042767c20304993b361da83bf1bb53b2e37984e29d9336ec68d83b11b713b1e26b818101d206ba762c61109aa16a431b4ec3837a15b40eb46738e4219ca366c7390d991bb63a586ec9d8319f438146f39d221c0a378c70b0de5194e32986f09d7f1b3c37f86989d7b15f41c54ebb8d9a1ce438b4eb984ce09744954eb78b02162a391c7230b691abe35787350e811d2610182488e4f195c3a247238e921d2c39146558caa1c9a75ac2c70c393ace744873a9d6306fc0e082b49d5f3a9c1774ead8d8219f639f867c8d5b09fc360873f0d593aae1818305095d3aa61f784369d273a4c2dc418b82f2062a753ce910d813a960a481949d470b4c1688a929d43150418e4e9f8d261a7639b869c8d8f196436346ab8e521aaa74ec2390e461aa63a586a89d37049c0114e99830206ba74bc3f308413a562da861d1d271c94748c73f0e793a3e35f8e8d8e961a1a745c7530d1f1c2c3474e898e961d22341c2cd0331195e32b868285eb040c33e873f0cd5065e0bf819685e70bd414582f29d0f05ec25f82d50345) (q (ReplayFast.packedGroup 6 0x18ec82440d381a6028a82dc53d06391ae635c8744a0b30bb482bcea70c394156816839c8e6b0a2439a862484ff0b1413f50538966065a828c2cd20a11bae34286eaa0a312cc814504f85961872826c3f308a1412e05d8192a0930f9c27e504787ce3b12812c50f2049411626484f8a0870f6474a50418e8a1bec26e503f8b9e09fe13f861c8e471c8c313503d8dc20e82819c2e5206540ee17186251d160692357c135031509fe357827ea073122c1d05037898e40d623e84f8a05f176c3124677898e19da1cfd02f073d40c62419030a067035c7525031896213e233bc47509f105d633b8174a05f1b8c34046f18de21d4a816c6e50e8940ae3a186e3074140a605d81988cef19f433b502780963d7a812c51d0b11408e2598198a04319b4346501f8a6a3f727ccc3731f31407602980f50101406e29c87289d3701bc74d50198ab2073a80bcfdd01f63c5280ac0710acd0a6e297802b0cba196c76e869d088607147b382c104020a6a809c02b01f63c547fd4fa589a606b2001c0850006000214dc54f00ae3d9c7d2827305b208e4355829a8a63101429850118a8a0dd47c3500f8cbe1c6c806c54f0ae5402e04b81cd019e055c321500980520d4c7ea443f8a8a10fa803c53304fa020434a81c4a00b134c74c5003823e0312800c6ef08653ffe02383189ffb03d47884ffb8a5e3f727fcc545009a3bb27fbc0271e213e8601380531f4110fe026831c887310fc21c84ae8ce719cc0e24ff5846a3d9a7f9c3631f0d3fc620a86449fdf14d47ea4fed8a720ddc7c34ea180963a827f5c5331fb93f7e29c8fde877b0ee41de4f718aa63dc27f4c5530e113f862a9802701de3f82339c67302793f9e09381ac9fcb154c0e74fe38aa6015c07b8fe1846a020c78b81ce9fbf0d9c18d4fdb80ba3f6a7eec031041e070a7edc09701e21a827ecc49308a53cd61f98f349f370fcc7cd4fd7893a13da7eac401061d3afe1a88ebe9fa700fc10f4ebf8a6a070c75f830e9fa3254c47a8153123108f611e86d68d2f133c22746738ce61a5a7dfc54f1f7d3f3e32486b305113f3602b8f9c9f971564032822f0d49159e12285671db5106603184189f93138433887028dab017c38782310da9082610485269f8f128c25683c29f8b14dc38e4fc388363bb22c3c5150b11026e2c3809b04150e5e1cb86709f833bfc7724fbf8a5a15ca37fc5810dfd3ef629585728a6314c41874fbb8b66366a323c64701a13ee602086668d4308b435046678a720c6a323c6670c8d3ede24f84f69f6b13340d54ea188363a827ccc06d0e653e4e5f48beb095d3dae26b81aa9ed301747cc4f678a9e073a36dc05f0db51a963528ee49ebf14f418d46018af617dc30085c90a4d3d3624e84a507853a962668e989a3f18ec27e474b89660652350c0d10d42073a36dcee50ab208b4352c6db0d4a073a39fcef909923eca39cc4d705d23a62002c67300091cde2b682768e67157c13b46d19df21324368472985fe347a390c3491ebd1c7e0bf8ea48e270b247a64711868a3e4a385c0531f311c2602b8f7c8dff0bfc7b546fd85f23d9a221c1b30885067e0bd819e834b05ec0d241c5836607120c6c179031906260bc8188834f05ec0d341a382f6068a0d0c17b034107360da81cc86530be419441cf836a073a364c3511ed11a1636486848cdf1b2433746b98e161ae237dc70b0e111b9638586e48c9b1bfc32646f78dfe1bda36cc6ff0db11b8e39486e28dbb1ca436e466d8e5219b2338c73f0ce1192639f8648824b1cfc09246e18e7e1b82248c74b09211ac63a586b08df31c8439946638e72198a31fc7370c7d15fe38f857e8a131c4c28446bb8e221422248c6f909211ae637e84908ce31bec248429b8d760a6a324c6b9053504963388124800b192400246478c8e001231fc63f0009193632680049f5b14742c54f8b82fe3e2a387c05f0e1d3d562598f2c9e9311d47aa4089868e0222790c1bb1e913b960328f208c8b0bfc32246f585fe3b92341c2ff0de90dae03b836a8c6f05fc34145c98c261722105c1bf041518ce30886328c6b184431a43338c2218da0c9c17f032506560bf8194833705fc0cd41c98376072218cc2ff063109de18083328383070413b43fb860a0fea0d5c181035506c60c081b09f230b2c30d431b85fe0c6a18bc2ff062d3e3626a8f909eeb15a47c640c98c220322761c0791d853b7e17f8ede8647153417c8f7506453eae1f9844e844b0d447d641d18a9e06d47d581d0843f087c14f82249f67125c1e34f69806e3da27d8c4930da3125c1e145478a9a1b442a38f4a8d7b14f47c346a58d7a1a927d7c495089d1b4617c86d1065210a40b44f098a9a3c2268bc4d11a2d3cee2a68f3a9f5b00dc77b8ebb1ed13eae78985729e7b14b42a68f3c9f53129422c4f9b899e114a373c73f0dcd3da617b852d1ed1198602b85730cc23e7220cc2f91f35104620c84109f4f06d411a81ce861f0bdc1874fa5836a07427d1c54d1e493e86077808283af01d40eb4f9f8a9a0c9a7cec02902e60212070c0e100453e6e21683289ee306d47b84f998a9e3df27cbc09d095d3e5607d80829f2714ac7a545838b0612ba38ec5810b11198638e86609f2316a468b4f8f9e2e02027b2c0771ec90ef61de84ae9f1b0c0403b844d0665347e025831a879312f468f43c5878a127c1e446658e6e) (ReplayFast.packedGroup 6 0x30125f0cbe1045a2d62639c51318e532465f08f6917dd31ce290859098c70c8457f4c5f98be30cc1a78c6698bf0d4c1ac8c2e96f7086c2864b438a6e0ab425485810a4e180c2fc85c8967b020c78b8f709677015c7c78f70961f0ec45b74049830605fc02481428007000c5878bc6966f2cf46038bfb0daa2d6a587c18503060a841578b0f043606ec5e58537038e43140114b1b804e00b45a14b17962e097412c8922962f248413189288d4301743504b0f8a1a2f2a582ce9f039d1d5e3ab8347067a30ca3abcc2b06a63132321c02b004e2cea112c33d075e3142027c4290449000e5e582af03060a840c28003009e190c3318eeb04363d02331c3af0cc60d541a483288cc72c6c19d8b168c872f2c027858100060abc0c182a1030a02cc29e8eeb0acf086c2c840b381660d541ad8c2e81672c7c1a68b16809f2eb42d78bce80072eb40278567166e2c1401380fb0166000c0a5d0ad0265000e059804f175a000c2b38b37160a03ec15782a707621a440a5865b0d3a16bc5b8870b180e15b45b8870b1db6301a1b5c05300aa2dac1b58b548297009c7d0808316d601548688b54826716bc62a40b3809e2eb42b38b37160a03ec013818503063bac5e5853f037605fc2c08b0f06520bdc29683b5075e2d8c04b80531f4219743668663061e0ff42c6820d038e02cc011814b170604cc09d87570c852c3e0278bad0ace2cdc58280fb161d2c160c281831dd62eb45a18b01169e00b45824b378ace2eb402785af166e2cec5a7802b160b0ebc5a290ad217a2c1259bcbad0b5e159c027802701f62cdc1d78bce966b0dd420983168acf2eb42b38b138b662d222b3c567179614fc38e8bad0b662c4a595d0d117252c4e2d78c6e8acf2eb40278b1300062c3c2b38b7b16562cd25bdcfbb17592cde8568567895a128c24d84a91f26404c2d7805700a631545fd856716c52cd680985af00a631f41df8b6a9657404c2d7805300aa43445ce83bf16a92c4e08080fb16912c3e01390ac960b03d407d8b32960316bc5d64aff895a128c1e0404f975a013c2d78b2a8dab025c07886d4809f013c58b8bad15fe16cc58f4aff875e2c6c1da8f3d00be2c02027caff175a060c0c28b0480072eb40c18185009e000c57f8b17160b3bac5878ffb0b5e3b745958717030a060c7758b0f0a5e3d2c631400380062eca194c3af1855000e5d68bcb055e060c150817f030a3bac10d8329167600ac582871b0cbe000c0b88173166e2cd42c9c04b0b252c160c281831dd62cec29785af1e9616cc5a78b45075e2d22194c53d065206140c18eeb0a7a16bc75b8bf08d9f3b848654003a03a000a194cffb202616bc34c80590cbe16cc2c686cf0b023152001c001000604045a4404f975a013c5e5422580b20ca2027c04f0cba197c366871b18be3bda027c2250a5a013c36687170b5e3bdc7a585b30a9e1b3c5a28c5517f63e8480a8b628d9f1b3c5a48c6f1f420efc5b346cf875e0ec45a78fa116e1013e016852d060e1b2418783fd0d9e03ec041804f00ae05fc0a38b7a809f1b3c07d808300b2060c0c281bd03b62c145c1804f18e52c160bf81468d9f05fc0a38b34844b2bfc112854f1626076c5878ffb0d321b3c62f4225806614b40c1817f0ae6089438b8b050d9a3b74187901f07fa2c3c024814a98c72c6c2d98c6298e70c040114c5f8a9e15342a585490b66435c62f8b2b1636318e1d78b1e98bf3dfc62f8c6319220ebc6394c638a76318c38e8c9498c714ec2df85ed192e302c2c08f1898bf317c86a8c62a1af0c0458d8c5f18c63dfc86ac5ed18b1434e17f8301070d43460c18181088a0592867c52d0a5e30340268be4a19b197c38d90cb8a9615ca320c641061d432629e83750635431e5e58511218b147c2c450c38a6e1622860c5150b211806006800f055a12a42c08600810301540b68080a17f2ee419d8bc6a17b04041da8b48a1770d6c1df8c50a1730ec4637509d897e427285bc0571ee142d685a8231045a301a85ac4ad0946126c2548b5b045e2dca859cf17010542c616a82eea15f0da41b381fea15b153478850ab969e16bc5a0501d810a407402c8b3307622d12854c153034108f6215823d1ef102c6058818ca14f14f429d841ca14b3abc30e45858c2a161425750a3837e06f412340a1896a028404c84af05460662850c15f02c2008a84fc4bb097a2bd224fc4a5093e114a84ec1a521371a1c27050999d123a34171907f034a165406583ca9f53133c7d483ca9eb317640a78f58a12f0b1c053818ca12b12f425f8a4e9e1b3924674833d1cb9187e2e7861f1e1a423a849c47d1eb94246263847d09ed423e1f784610815069e17181a6a11b14742eb508b85ce093e2f384d10c69092e12782a5049542262f38f8ca10f410477746b98d721872842c74f0c49095e10082570e25420e12c820101620842837d06f0e8142062cd907f85c61314313507d899613e283dc4b31eb941e603a8ed8834f3a2c0d350478966411a359c6490d660a1a83bc0ab074119de2588676a0eb080412c8210a0e7132c31d84f8a0e309cc2e7827ea0c312cc31d84cb20c141be374840a81a70e54069506d85ae1892835c4b120d3120c7ae5067858a173c30d50658de210da81ec7230b6a122c81e8724a0c7166c74a506187ce13ea82fc20304d6036c2d482e7049941762cd8626a093))) (q (ReplayFast.packedGroup 6 0x3b822c6c0cb064f16bc1934001839202e40008bad0d2a03d42c64695877e0ebc60a836b81ea2d9a000c04901720c0486b8043039200045be8b850b5e0ebc5c4400181720c0486b8049008a072403d817f0002197476e836b077e0ebc6cd8443041a400a2b6c3af18290dae15782a706d60934761436b8642032c19385af1da100062b680830002014c0b9836b077e1636580832686d7014c1b58b66864f12b4251849b095242e45b941c98b662eb20a5c0c7043207fa099cbe70a7e031610c81c88173012403d8bcb0266052c05c8025005a00ac0148b3d018a0f340bf8185018e08645f38b790a7a1af47768415071103165e5817f030a2c4c06382191b362f9c5bc853d1dda432420d8bed171a2fcc6488f130e2102e60bf81850172031407680c0818b16cc05c90ad179605fc0c28c491e5204340638b63041a08640298be901061a5422140b9979616040628045000e083405c83271dba110c5d14327864e1b4c7cf8bb8864f06140c0805900ae014c5fd8b63048a03aa062c0450086011c0bf8181018a03b4193865d0106016402a8f6317290c9e5e58edd064e2e045f3852f038a163413e853b187d0c9e36690ad170614c43648c590c0a31320a5cbcb02fe0614608805902960c9c041865d0cbe3b7438d86d5018e433c7a546d59796083410c844317c90c9e0bf81850da9052e02c817f030a03b40a580250181052e076817f030a03040768326826701240a580ed0266304402c8f29004a0c9e2a6817f008a2f94062820d064d04ce076817f026601642a685af1e5203140128045041a2fc4193c4431e020c9a0a5c0490dfa2ce40a54b4d841a031a589c17f030a2c4c06080c7021a2d0610c8d9a96732f2c012802b0b5e2ce259ec4ad02fe128c24d84a9030a07547c94b3982fe06140ea8bf0962705fc0c281d516b11bf60248bcb02fe06145ae86d5804a00ac5f281d58432031a024c00303aa01c436a80491dc22fda024c00303aa01c436a8bcb00921bf45898b39004e42aa59cc54f000601442b380830cb61a747b38b39045e3c446084b398a9e159c7888c549627000c0288567183a2d346028c87004e2cf237ec003000e308437e8b9718a11bf61a486fc8dab07541da800303aa01c402485670daa2c4c6288b4d180a009c7c14b138092075436a856716721534788802716262d0259cc049182216cc62446d5a17631ac1a48c4883ab012400180510ace2f2c0ea853f0daa31446088b63168a025c37e8fa10cb61994068823116671c7462a46fd866a0d5476f8c2a8dab000c02885670daa0d242a68ff70a9a0d245998f2516711b565e58c1d16de2d340018007172e1b5464381d50a7e1c720eac049000601442b38bcb0c863084041865d1dba075437e46ff83a6091a37ecc5118223bac2218be883ab159c3218bcb00923084856800300f607fc0ea80750ace01443218bcb00923084041865b1dfe197476e8015183a2fbc5a68b6f1736407c80b86d50dfa30dc2998c8719161bfc6444c219e36000c00390bd18420d245cbcb97068631aa610cc5106aa30ac7a08132972f0d241a3833d18ee432461b4b9396b21c3c5f84b5da17a304460e8c210a923c42024c00300f601e402481fe969330741aa8c0c819f154c7b881cf046a2d72024c00300e601e403b80510ace033c1d78081009230846068bf716ba30745a083551fc101260248b4916e216bc5b74b499672196c34e8ee10e163fa4643408186c63b7a024c3351dbe2c6c5a48b9706aa2fe45c980490e162e04351865f01012e5e5a48b1b169a2e6c6028c951fc52d265b7835516bd033e001807900e601dc02880070ace309c61480cf16de0d6c5b340cf866a01ec5e590d906b602cc1ae8b9716922ffc82d8c67004e025c1168415019e2e1432d8080a1b32d345cd8c05192a009c7f1c097019e196c0248081170d30a6039807700f201446148b4d17362dbc6028c9521b530a6028807900ee01cc2d98b67172e2d245ff8b39004e025c11690d896733e8459c4c27854e000c03982af00f2091c03b8bcb17ee2d7460e8b4117223054013835b1fc63e84610865b0b02159434e8731184e16ac3158c289d973b2c30e46f38de61872773cbff045a2d9a59bcb3717ed2e3629e82ff17da0d740de84ad0306128c24d84a9030a012c86b80231f2601d42a68b8d02e210b420c86d71b4e3b9c77650e18212043c001501d8306061480e50df8306061428f8521004543760338fc69df712b42518efb000519ce299827d0ce5436e0138fa1012e4366067865aa1af060c0c281bd00f2008a78ac535007218fe78a81c2839b015c04140cf836a199434e81cf039a033c28381570c7d435626281a4a1770d0c85d50c5982a31bc7b88bfea17f3a3c17750bd983a0d246084b9988ce054c5cc413d895a128c1e34005800a04f25bdc5e7089d159e0018bad167203c407d8b5700ce2c2a001cbcb05420abc0018567007e2dea78cd0bd1e320cec1a88c4ca17b30ac61b834518653c6678c8c508acf060c0c28567203b144428980228acf06140c185670046147c5e5858d00060abc15081f10435159e5e582af054206ec29085669f7714f4020837906353e3e85f8bb29e330ce463b4ef780460c041e1461f8272187a775c4ad0946126c2548b45041e3e4a770cc050b5e301a64bcba7045e2f3a64acb6f045a) (q (ReplayFast.packedGroup 6 0x11406240cf805614bc39040b980ae3d9a045c04b1f8501ae1b98fb8809301a40ec402584fa0712001c53d166900060008b0b0092000c03390e080072f2c012804900d6022c19a82190306128c24d81850006043435e84f701720c0486b8023177e2ecc15382af048e0d2c60c8b6b180208b41ed8864817302e46268c49069630aa05cc0b918660cfc61740b986720cdc633408d97662f0c19c8bb880d7012410c84ad0306128c0c2808b000604340488ef7175a2d5c15381bd214621741168ba6809308640248f2900050126046802517960abc25182a7095202e4001856700da01ac0338069048e114402480cf027a30746088b91183204cc2168952827b009405c80030ace0a9c03582af00ce091c067804900da128c254806908a22f2c0c08c9502663f445c7822d16a904ce78c8fbb02660d041ab8c4c819f01b425184a900d211440c0892b125e24445cc88ec809302e4001806d17960c9c0368048817308647944025819e009403682191796437c80e8588804b00045858219004a02e409e8003095a128c1e180db1e5104f60c084ad094606141e190e101d502e686e8025843204f405c8bcb055e0a9c7dd810d004a000c0358067048e0ab41128bac855b019c5ab422580d63e3c5d3822d011624aa09ec0cf06fe04f410cc0070076000a09ecefb027a3ca20eac065044904f625684a302120f0a099cee71829043608b8f28819f00045854071807214d40e14049895a128c03383ca804b03b47948566800300040128bcb03e63c6c2864025804a0cd45e586bd000218343048bb306a6320a012cbad004a2f2c00082af030605fc153818500e204cc08680490602435c1b683b1048e0ebc85a885d0046014403b80cf1e52031c076820d0432105a067c2a7055e091c85a885b10be159c041865d0cb61a74332813d019e1824605413d895a128c24d84a9169e301c5b9900b173901c6038804980922ee2038c02500e2437c00090c3179501c6038800117961574180802521ae2eb4157817f054e06140288073048e0ab40ea813c855b00542af83010a6e0ab209ec36b027a16c461790c5005a42ca09ec17f030a2fc461d8b4d1e2901c609e8bad0092000c2b380511796000429b8b45004e020c32d869d1f8e01c45fd8f71166504f600180010abe01cc0018015002e2f2c5a1813c855b16042d582ad0a4d01260008049065207cc3214329809200ac5d18bcb004a05fc0c281d4821b00ac016817f030a04cc58d81d517cd012602c802500022f2c0bf8185065201242ab81331e52043406380ed041a0864041865b1dfe2e4c78a8b5f0e1e30ea2abc04918c50dae080836a882f2ecc78a8ba286e3005c7914329979600041908003064e01642b380830cb61a745d6832903d20c8459b90b520310ca602c85670106196c34e800300e22f3c7b88ba6864f005400b8537055e0a9c2c0855b0a4e0ab42d58327076a1bfa156c4a3054e0ab425485e10c6a17f42e44327895a128c2d580e7078504ce1bb8f5e804b2eb400081e9004902e63038bdc80932f2c7e28000804b04cc0248bcb00023f140038003008e2fe45fd833d004a301c05c85511ffa2d6a099c0070006011c02483270eae2f2c0998000864f183400041339f8a04ca112c5590d4904ce0e58025000e02e40998b631f962dc2099c05701ea020c32d869d1dfe3dc47728c5481730abc1538249000606140c08aff021a03aa024c0070006011c0008bcb055e0a9c2af8133039602e402484171eca0dc43008249044a2efc1a78bb2844b072c64b8bd717160a14549404980ae157c0228043008e00940068007001e2f2c29b8c5f009208945bc8b850202020c78a865b041a1a747b88f77171108960238c5f00ae01140128bcb044a197432d86cd0d3a3dc41938101065240245f68c7d1e2a08347bb4329808a2f2c29a8fc517e10c9e6cd8fef18cd08960418f9d0202319a024cc5f00ae2f2c5c08be7185e30cc02481011f3a2cec803865b187630fc34e85810a4e16fc62285570e120efc5af41c982e63b520a5c14b11de04dc480414b827604e44734133800207a45d340b9800e060c25184a90302193c2fc860d02c6114a059c6911d8501260b981331865000603d8bcb0092000419a86bd169202e41aa80b30cc61632099c16d165502e6000804917960cd435e8b4900f605fc0c28c37067a314418080b921ae052a05cc35318ee0d3c635833d18a200b415782a7000e010c05c8225170e321c1d8824d02662cec7618c04826705b48688b9a8173040407a8b0f18d500065e38049179605fc0c280b903920004012802d005604cc0638695168100060e480b900920004193856d06020c8486b8047065230ba193c04901720004180832721ae011c606858d8b5e30ea193c049017207240008bcb064e1a5463785af18290c9e6068bf90b1a015c6068b5f01ea0c9c04146958a7a3fca193cc0d216a1a52000c1c9017201245e5817f030a0004193800700a201cc36a83af1e52031c076820d0432020c78a8be517c21a5236acc150daa2ffa193c001039202e4193856d875e2ffc02b856d075e0efc36acb6701ea42cc38543278002072405c8301009201ec1938bf700ae1b5402281fe8dab060c0bf81851e52008c06380ed0376083478a8be4864f163485a832700a61a54364c0f501051a5632d869d1ece) (ReplayFast.packedGroup 6 0xdbe1b7809287f30fe42e44f2385ca03a48514f219d8e2d5a13fc5cf027209fa78cc3eb07850db612f836c8b4f13042d34c19857a28b25abcc19154627c415e826716ad306660c8f19142e2b3457b82bd04b60bac360867d0d22271a509c13914253c6e09c8d569e333c6412d82f30d823a4478d89fb1e3b0b1430e4f1b8cfa2e02393ced10e4e419a78ccabd14120b0c75cc25f1d713c4e60886909e03099c12f8aa29df7142c2d54ee182aa3b8277bc4791ed93bd65268abd15aa26dc5c881350d1219f40c442418192090439c4eeb86aa15ca2afc55f0a4d306660c8a9905ba2aca773c9fb058a27c45048c8ba0ae2c4a619cc330cfd244664589e518b224445044c8b8596316464582f312a61b02770c2dd0bb63cc42544ed5826a05d25abcaa3167a0bac360867d16ad3b46161813b03153b3e3608b8c90bb0b6c42e4ebf8baa149a75cc3d920c53aa618282ff08393a2e07b8cb69b8729344db815115a9169609b8ca08b3f167c2d24d1787960cac1f54211857608420a2c0070289325e00880070185325626282e30345324617190d499171cdc53d4c89874a40b47774c8785de3a3c5c84c7d899e3aaa637c63d18c714347054c5f88ce2bca5c7c4cf171d3166133826514f531560aa815114b13146810819e989b01d41254c4996fa189a622c1bf037a0922314c3931e69169e2ed86288b4316842d38526987f165483f4c3b87ee12ba5c2c4d71d562e1261bc2bb05e130ce33c8176985f14346e046e58bb211621d0c6e5074108de17086a9046d30ae16b82f0985301bc0b14c2785960ca40864c2188f23a5a194c2cb0651307631e8dc898330b641708ae2982b13647554c119d5a0bba606c3eb1bdd302e10182690439301e1ec825f05c2166c81e4c05857a300609b818a97ff0b2c08642518b5209425fdc0c90bea2c6a5b9c2e3098a2dcc83f4bf9867633725cec2e317391d5e165875697ef0f641d04bf382de32aa5f8c1ad00de3a625f7ce8909512fb66d28d1b046a370a5f4c493092e0f2a5f3c06902c52f961958be1899e0f025e7c03b01252f1e00480ea800b100c0024bad89860b8c254815b16e50a0616f828082eb0b2c0ba818a8e5701a40b4466f820a16dc337872a973b080c1238749019616545ce90d4974f3a2c36a4ba3866a15ca140c59b05022e76745907e9737130436a4b99857e099c5b54b97817a086a5cac4611d512e4e0a88288972313147794b8f9e9a11425c6c2d105dd2e265b182f2970f3c742e84b8581ca3a625c1c32b070928b6516810c814f029c6814b81857a0432582c06116092a164888a8496fb2bfc3aa4b7986560f125b9ce8b03452dc616b8eae96df1c9c0994b4f8b522d3a5b5c2d720b12d9e7788b638d822d7e7488b37857e1872140c4c5166d08de140823696bb0afc82c4b5b87be3a52072c0e51e892d6616f81a481cf1d5c34440e181ce0382071c2cb16b2062a06ec0e301b92d663938f9096af04344f84b559e6e001c7974a2d9d5a0bc2387c2d305aa28b2157c47f0e1d0a7e15f829e8557099c105429f84ce4162104c2ab053e0abc104497d9386056c4be40dd81ba008a521c9ad15be054c5214849908a21242934b4f85ce03a476b4b4d8bce345a5a2c197168a0662104ceb104120ad25a4c2d505a2290a59ec2d316792d1602180c2968709844884b419dea340c6dd80f31a352cf61688a98967703f46814b3985ce3b3a59bc0cd03492cd685f8ef29667011c7764b2b803205a2105c2711b91027e04f820a96371364174807c8b4b16942934b1384b63bc22b6c4b50ad92c3e2be83869603415c7784aff8d8e0bba4a9c67d021924be0a8819e92230afc77787130e8e0a5436382f091cf18f4705485d82b6130c0d1485b87b23a4c30e47579d22187239bceb50e4e425a043c5cd010d1c8626783c68e1f0cac22a41c986a60722050c17f01411c2e15f90a48e1300e475f46ff86763cf237ec541062d1b56170905c854f12ec15346af8a56432a012c5330049187e162861e8d4b130c8544695898a40ea348c2c30d5d198e1ae8fcc8c9f015c7fa4037806e3f52220c047088105f602e8f7c824b05f409240b1858e02c22adc4c50ab512a616e84a88c8701dc868460186a63dfa298c0370a6114fe1669028808b14fc022408b8a82022a1bec37d1f7101e603c87368bc3013479045bf85c63a3474484c50ab6068c2ec814f08a516361ea84e28adb065c0cc80991da5159e0a0819a8abb131439d87471d1a3a2436381a520fe08c4778455b85c618922abc137095b0b2c0c544a9898240ba251c4bd09c1126e0a88e86882f12ec27042819d12189c311848d05021ada002c097005e00121bfc4c302a6068a1b9c46509c90dae26b80d91d310a9e22e8ea8844b13641748634818b0a9c1748a47059e0b9c54e8947019a089457384c3034a1a3433680c4854f251c1b5829d014a0a9a112c22515d218ec1b940c5953a291c4a380cd01890dce1b5822515d2132c81a40c5928e03141b6c3d902050dae1128ae905ce2a741748a47128e033456782cf0966280c05482cb031a19ec746819f02a226c2194c6850e8e1872193c63b09960ab62f38632854f02a40cc8a02844b251c1f082e9148e0b3c1738a9d128e04f606684bf0cb20692099c2cb03190436054818c818b031412e825f128d031675c8a9c808b)))) (q (q (ReplayFast.packedGroup 6 0x8f42b18569191a315c8648c7f0e2217bc649423d9ed242ec2a286150ade159411e85891c1115be85d80810add08f635790bb009a015c2b78ee9076a0ff45ba841b08262d4c8598b6502e608f2110d0112192088286cc1f31791069e26281a68abf185430983010abd009e01380fd0105435e30a86110b56089c0ea50cf8aca42ec8674c35989e30d463f8565217543561d78b2ca1a33bfc7cf50cf875e30c2862c5af18e1430e2f4844ea18316cc62550bda17a0cec1a28c34a17b313c1a88c2c993316bc64c4c619dca3182611c25f11e5304e2d68c130aca308a85dc6150c2606ec17f85450a4d42e62d78c3ca16b16cc6384c6998f63eec63450b39806306c7b48b6c988314b42958c40a15b15640be8e9f00e110e627684389d970f5476550ab8a5a0cec7a550a9874e3cd211cc2d304ba0bc41478238a14f166c1e4413d87c204f2852c2d5097e36a2851c2c91d95426625f8ecaa12f425c84c8ce4a137003418d50999c8a0d4c7325097a12e33c419e8e52a12f0ce41a38cdaa11f019c0494f95804e3e52846c02b01053c7e2ac8f1ea0df0ba40d64f259e4a41b282ec4b1083905160098144a07b054416d8cb6a07712cc0cd4e97896211d474b4583a14e162430a8582a06b12b47c081a2a05f1a447c0837e9dc309cc770502987c63be261bc263186d408625e82bf05ae138c80ecaff0e19406615f826320ae30da80bc5b50caa1c1a6cccd9909c90fe683385cf20dd009601a802484eb09d41fc454780ca151a35cc2bf0d71402e2629098a0134024572846b1361402623784691365401e578846b1371400e16e8a90831b0af40c6455d85a6157268ec4bd1a3a13827f0c44519fd2a6e16b82d305a22a6a66accd5069a33b20c6cc1103193df625e84bf0976296a7b2c4bd097e247a782c2d506fd3afe16a8f049d173bbc4914b59819a2d62690c4cf08a1127624e8ebe99ff01dc13b4c9d9efa138a078cf6501e2327407d8cfe87bb3f841ee4d1b9a363a2c64e81011a413fa67f18fe89ffb12f46d44fe999aa3fa46764ff7868a0c8a7fac50b04ed3c967928752843b06ec10e4fef894212ac1e048f586aa391a1eec3dd11e93f8e7f18e4f067a398210ec1bf04393fa619d8cde9fc70d241aa8e3e98570afc6154fe188de11a447b4fd588de291a7e8c0590dfd3f36479846b12913f0e05886850e8e3bba487ceef121d2cee29c831c88bb11744d9846515d91176235845d136903fe07f8b3a9f730afc85841a1897e19640d04fb3863600342934f9d8a1643027c9c2d505e13e3e020831a9eff03040794e8b9a3603d407c8cbc9a0b135458d82e91eea06b264dce5b1cd60d246734b338a7a2cca078c0f501e2326a079ce8b01e634140778cbc81e703cc07b8c9a9efb1a1c0d14e8b9a4233fc07e8c9c9a37346c7458dba996f12fc84d81a281ff03fc68280fb197903fe07f810119352cee6dd8b3b196d3db613b851707f53d9e1f98f35074e11427a2c231045a36c2792c6fb09c53c0648b825714353afe25283ca87bb11ac4a8436188de01fc1ee8360886712ec2194b2b80222caa645c4b50a7d31667c0885c84670b7c0bd82328ba7174c75f4a5d85ae0b5452e4c5581b21ce2614ca430da90a1e2cd8d7684673a3435886b7033e08cc1434bc787e616fa521ceb30c3914ee29d908d0b11018603080e702d63c020bac17514852e5e25a819886e3285c1b8852692fb019c5e3809280c301846e4424380ea3b6a030c0610b2a3d9a096cf451851018607384d50c6607840fc81f7025a039c2f38f5b0bf617bc6bd8db51c0633246fd8e1302ea0184295835d03a1090615f8c8a82eb31544be412d81ce0ba426c81ad0e7205d4064822502fe18440968f0118b2090c1668f25056904b609680e70192090439c41c7838e2e5a717c4b5083d09061da83d91c5d04b607382e909b205d4308824117e206b4096821385d2093c0b4412d859a05fc09681270426064a7b3d043058a0afc55e424181ce03b41204f659a0632dc0778d1a9e8b006400980ea86e30dc400e80ea9e830efc1da83829e7b15042eb4241848209c2792c12d0b8b17140e04e4d8612393270ccea70e7930760528c068acf12d416680bd0acd169e16e85a6942704d45094a85846a3862073c0e71e4a099c60e8acd05722a141348c8b15652a161338a849e6f133c2df4f31857e410a797c26717113ca682b82f29e4b2e640734ef584ce0b5c15c905896d70afc5b54eb98bc60fd42274dc3896a3cd22e1c229050d15a62b485c287a70f4c0834d438272423a571c2db05c62b8a160c201058219225c9c2731725345e2678d170e41002600480190291244623f83ea81cf244457b8abd149a0b1426282e3149a370c07381a292233b1c55e82c515ee3ae45514175922205d46a18ef51e4a2d243854f2584d22af45268ad50b520b6c13982e7169a1d2457981cb10ba056c34586b5050d3bd64888175169e350a773ce8f1719350e6138ee696af04d40a18d42942f006c00a80ea8587179c77b417596ae3bd450b8ec714ba2bdc5668ae3138e0b54161813502a21a440ba867b0cfa3a34360819f01ea0baa790c7570d81171e2e383f703813bd64888b571e4209a460e8ef504ce282277acf2504ce0b0c77a80fb1e51321e1718c869e5326dc6e18ed49e4b099c55e4c4989263eca2e4c2d71891) (q (ReplayFast.packedGroup 6 0x180418183050efe224427484ef095d2246180878307411dfe181830509d613c425746018ac60c046f28601067210046fd45638ac60c0417f8bb51bb2372c5d9833f165a373a2f0c2ff11220c046e580e30efe1e0c6e883450bc2220c44882ff030e2d4c5a88d4496a70084007814296a304d43e0489181c6224419d87830a3e14442c48dfc9123038c18087831bbe37941a8860b1bb91e0e18087830c1237923c1c783067218243068dfa8f070bfc3048dd88eff038c18082ff0c021dfc30387831b960cfc6e7478386960cdc6ee477f86020bfc3bf8dcb068237423bfc337069a377a300c30105fe376419b8de48aff0d545fc4329865212b209ec2df027915be12e8ef08a87415482740e38f0618042b780e3080315fc5df8bc1165a37ba071c54301c60c0417f83e90706182427e40e381c622442b78b5116a610043bf4b539bce13c46fd4b5191222d442008bc5178613247554b5181c61dfe613877e81c7150c5a8848101c52d463c186018c0215bc2a1851f0a220f942c48dea96970c041828b7a919b116c1808305119a2dec46b47838c7e15bc2a184e509c6116c25e84bb097e12e41808305160e2c843c1844f0bce2cbe613878a8f07309c3c14b2187ca2c22583c301060a20945bd882e912315bc2a18563160e0f944488600873f02a41cf489185963b2c30e848b20a9158e448856305fe13ac2788bb517663aaa583c56f11230bfc6e6456f8a860b2c4488b070ade116c23f8487090a23743e088d107de2c82596c4ef09d23aaa584c3010606135c5844b21980204dc58ac67f0dd210222b7c89108b61d5c2b74b0981b20f0a2b7c70308fe15bc2704b0385ae0bba448c3cd05fe0c04331c57d0705180661387848adf12ec25f84b9079a0c041818825078603641f087828a87198c4638b030ef20f8433188c70c020c04182854309c612e425d84bd11862dec46545438c020bfc381867d1d22150c2568f910262172c21188c1112215ba581c663118e0b2c5818eca960f0e6c2b44b03897e12f440d8c551195224633e8e91095a10147c846638c02038c460851f0a220bfc2c48df30802374a071c2ff060a12c4331841f0b9604c4071466385fe0c1482e46018cc6116c30082cb0a3e14442c48ecb0c3a2f2c463873b1122232c37f84ef1c15224674484a911211bfe30884cb1d55198e22d8601118611f446384e10c7f1d5c381460186020c0c25c86010cc6230c23e88c7097e18fa331c4b906020c0c261863f90360f0c06c8c270ef1180630088c70aff13cc5ee857e8c030f342f0c2cb0de613922bfc4f309ce13b45ef8eaa8adf0bfc6e7456996de413a200c3ff0802038a2b1c2ff1bb1150e748867d05fe3e4425685cb0262100c21188c08a63014c07b835b0105016602c802b0c7d0e861d08df11bce0d046ee442d885a35bc2178de2885b10b42158d78895712ac6a283ff1aa512ae20184011ba90e861d08de9068a376a1d0c357067e377a159c4b109ed08f62c08efb0b1108a601c830e84430b2c757904e836b13dc31e408780be3e7a032c1db00c9020679d871080cb2ea486c81ed03e202041148b1d036a2c640328f0f068a2c841108b2480cb02040f890d9010e1c541148b1d00ca43420dac08103e207b458a90d9010e1c5434e8f69160608a458e80651ee22cb411e856316621cc4584806f1dfe1c5c366852d06763de42a38b25024e181458381b5165d08f60f890bb0dfe2c62114c08103e207b458a90d9010e1c5434e8f6916060efc04081f1165a07b458a85af21b106d619d8530810f02040f880871632151430a85891651021e0f881ed01022c5486c854f0a5a42ac2b98b1d069a16bc86a8b208103436404380810692015c7844081810e1a7438a86a30cbe1a7c36690d903da06d40408229074242ea114c23d0103020411482b3181e306c3008c2485673104806835d06aa16bc61a42298c26150c2eb83fd0bfe311c29683551f0902061e683070956020415985ff045112ae2a78ba31dbd06d686c81ed036a42ec11083a1874216cc60943a1982e312c2b290c4836b021c351865f21b207b40da823d847a0d6c1aa8c30847b08f460785b3186108f602b802d01060f6460b8c4b0b5e03d411e8c70836b1814043869d0e2a43642a781ed18823bac6078c2d075e42e2043c05721b207b4043835b06ba0d541a481b50742303c1108c1687433da47b883a1044230b41d78c3c844308842f043a198e2312c11ec3bf16d1088602682b105460882114cc99219e3192040c52b18ea020462d41b598363dc461a4087a1b208f404385ff188e00b42554087a1b208f42b481b5010e2f4a0dac05703da436411e8baf0e2a3dc47b48c3d16c20efc7e08c2c810f436411e85690e2e1b34620854f036a0bdc7c2808703da436411e8baf0ad21c6c32f802d039a040402b8f95017208a47b8838f074215fa2b4cc41201912ae29686130a86175c1fe830f1d76403211ec1ed047a2eba159c5450c26175c20d841316fe198c60d423d80ae43647b8823d216a08f486c805705663e8c7ca84ab008a16cc5a544ab8b6631b2159d0bb0aca430211ec0571ee243647b490bb047a1c5438d865f1f2a0acc2b284ab076a2d92255d0d900ae3cec11e42b38a8a2d447f98fc118ad08f602b8f712176151402682ff21b207cc0f6861509560acc25084990376) (ReplayFast.packedGroup 6 0x2d421e4c245079a00cc22d85190a3e16ac76384e50e063a4438083b30b2a0f2459b88bc87930c0418183c920160b5c40b430581c620020f2c4bd097e20ba019c305011a09142ca851f0a3216ac0f284d507aa05fc28885891bd62f341d9803289ab3b1c26a41e58a3e146418285ab1d8e0234122859509aa07941ea851f0a3216ac763859509de2cbc40044ef897a0f24271828b05c61c0c3b389530f99135604682450d2e232c40d82e307aa0f22242c4b51d510c160468191848a007600e8305090a064417484d90042005c0d6860b04250c1600e82e909b206b41828021002e05a2231c0d70e7111665af8702860b0074277847f09b2118c18283010bce1164112845b09b6139438686c7001e422462a8efd07d615fc3bc8b1310c1118e1e68b090bed00760108017003a058c58787a708c61e843d7446389aa1e9c25f83010606158c3468e8d0d561afc380846307860f0406580db0b2a202c3bf888d0472214a405c8750472213a3bfc77f0f770ae45c647a7901e202c40b8825057212ec5c686c50df616323d0c7a70f421eec15c8ee710b92dbe7828e8f21611dd63ba87b2806700cc7554b0f86020c1426885e708b1226625f8883857e3b2a42cce8f1de11dfe40b88af111a119481e45639de6158c16a888c88c70f341f284df08c61dd623288c28ac73bcc1bf8898803b220c58785630042005c00e87750f5e1dfc0b58163111a03ac42c8151019a34523bfc883161e1dd426a85630c2204f43bf885902fe3e3475585f30321220e1e68882961f158c46ec2bf2131234615e90a48ac7136c40b82bf1d96158c25d88251222220a3c1c2ff0f06376245ac2bf09763b2a328c651166d1f5e07187d69107135418080170606007478583c09093038c3e647fb819217cc58d45f787c20f6c3bc457f86020bfc2bf8f0d06760d2466942258c0e17dc112457f86020bfc71e857f1cb91e1637187068dd7084c83745e188ca1784782448583021212343c2e9049d178634384de8a470b7c81744858c223052205ced10dd6102a212c5cf1aa5091612282bf1169091645a8883048a415c21280e30ff6147c28c85110a460bcc1318c8b1091091628f85110a4623442eb85cf048910963c2806101c61fec0bf84250a3e14441808021002e003c181858907b2353c5e68deb07d6052425a8f35090a23742f08df30bda05a421648c782a234e23e0c4ab1a9510963e08883027223444638bb50ff6003c00b8425012604c42428b7e918f10943e081310122231c34b8883026a04e43fd8bb911a110965b7813105fe0c145878ba3084a23425d1cba30f812c3e18082ff0d2e2c3c4634bb985fe0c14212c4b50c0a10925dac7c1026a220a5d1c13911052dfe17f83051c5d2dee30e87430dc60e925bac33d19812dbe07187fa83173ab40c54b69857e2e323c1c3011bca1e0c19d8e0296c33b042724b538f221fd40a987cc960f1c0c74890668ac712e425e84bf09762c1a1ffc3d709c50e6683685d90ac5064604688b503220e6445784650f5d0e660468493116a064428f85110b120c0417f830509de113c31e88bd0bb2223472c84bd05ba18943a68e910c2e413c1ff87e3096a22a20c8cb53011a22d428f851105fe16247288c791cfa18f427788af0976137438087031d22185c82787e3096a22a41f784050922358c1cc81911a1d2d4e04683d511692d4628f851106060c142c48bcb191e12ba37fc17f09661bfa5a5c0ab1a11233607187e8912310b46b8446388c611bc3dd477f81c61f8a34bc69711220d143bf82ff0f063742448c2ff0efe0c046e5477f8d2e0ce41a883010f06377a3b0c4cd096613e234bc6970f0637c2392c63d1bf51a5e34b82ff0d970cec6e74697860237722f0c021001e0bfc18285e1029119be7f1834706ba0d4c720464189a212ba300c339068a335a2f0c41d096a050a2b1c301060a1a5a277c4d116950e161a88ce0861f12fc16d8c9c848b162470340338066091425a85110a46175a122c51f0a2200cc2c48df3096a124c04682ff1ba6381c1ff88d1048a12ec25e88cc848b3b2c15f88a883cb0c0417f83e501220e12019c24507ca0c3c071808d0ff60f54071876121a615c419a851f0a220c0400782ff003a16240608dd31bc237cc6848cc3006603ec6e085b903ca1c946d78e911dca3dbc30b430f811a0cd428f85110602003c17f838107ca13bc7a08589096e3cac1fe8dd31bc237f46848e050a5a00cc2d7830f1b821b2c0f18eff1dca36ba277c335011a147c2888301001e0bfc00e8589096e03041fe8dd31bc2349c6fe8d0900be14b42a680330c810916071808d0ff60f5418082ff070a09141c144e985ca3a62122c57100f60c046ed833509fe3ec42ca80cb01221d84337825f03aa07ac6d5408d81c6147c288830105fe431c2748563011a091427784b30b120e146e98deb07360f64684876102123ec2122c0e3218e13a42b1808d090e13a477c408d811a1fa4259824506022eec5968ef8848b023437f851f0a320c041818305099212bc7f783c30b56091486b8ba88ac702348638303060a2f7c27e84870fd212cc2b144e987c6023407190c70fd212cc181830509d2158e26484ae89d3147c28885891799023618082ff0119038e18082ff01c61784046c5630c0213a40468bb9066e1002300c30117760cec3c18bc889d3))) (q (q (ReplayFast.packedGroup 6 0x169240dc4c907c613d240bc2d104411cd610787ce88a3113c22885d9029e1cd2407c7470d8e0792161c4d105851f3e4198797026a1f3a405c0ef199120060668d268feb367c1078dc0851309cc14440dd81ba1ce23f7c4bf1d951fa63008cd0849b093462280dc8023004400380c08fc730cc25647d7a17e068a3c1c2e51d4918ce31d84cb0bce11f4319907309fa12543c147cd82a6119465b47c781b23daa3d9c2d516b91ebe172800e878b2e3c1e2814f0b2a2dca3d3ce9917e2128220bc465082d1e86395800b1df91e46264845508a60ebc24a84f48f170cac6904783875e113a2c9c5a91671062e15e818b0d491076210859308391dfe24386f28ef3029431b477587e63d5a319c4d10c651d9e16b86ff85723c4a007c4cd1d4a003c0d646f387c613f236ac47d20911b26259907c881704ec20545a38b4616741e046ab9e9a3d5a021c0990086003a34bce99053a06622f0c0530d9116062c08565078117062e0840f0bad174e6f68d2b01ee331a2d0cea716d1167e2638faa801f003c74d456d801e3eca293c00f0ba5147e00785a08a23003c2cf40e1801e0382072c00f01c9037600780dc8413003c10444a1801e15b224cc00f214112160078ed28787003c79343c1801e149a011c00f00450a6e02b829b03690ab626882ac873301041b4831a847703dc78840d180820c62059c0f901a102265088ac50e4e2bea032c511011208ec1298065073202cc03d81fe836b015c84640b3847606d41cc80b3075e1212059c1b517be02cc30583c3217a0f347dd8c53068a31a485e40b3847602240da839917be17fc2fa860b0942126438a8eff0166318460440b38782019424c87170e2a3b7434e80b317d62ff47fd8f69168e2d9408b803b211d02ce77f80b31f82300a059c06508563de478f805117c60c0c7fd8b3e811308ec12981b517be01942fa81e7016602245888b31163a14bc2a583c30c163d2c592871508563bfc781408997be06d411d82530166147c04440b385620aa4059408997be17d43058065174a2f645dd8bc50a5e02247b990ca87870f0c58e451f86ba0d243058c4e87870d141e1423b975e2f7c0da85e10a3e182c34b823b0daa07dc35546d586ba0d240158c4f075e31fc36a864f07622db236ac69f1dba070c106850d18f51aae30a8b2506a22c64594853d0b1108ee2a785730e2e1c5438d8edd0d3a197c11d81f7161908ee02b802b01724234221822701da08ea34bc1e1175117860328ba48a3f17fc250451187322f22160c2c10d811286032852f0a562fd224cd00d0ae6152c60441b597be128424c86110c1606d2242cbd10b5e2f2222ec20d0a190f2628985888787182c59243c184a601940ff43998c122f7a114c0390d9a3b7411485cf03890d7e7b987108607045c5e74301807a3bf217fc3f308ea1072143c26707c236a20b2c45d02c909160058f6082cb2bbc5798461136d038e6e984051c0d00762188ddc802f16bc1af400f8792038c0b2845b0d2e003c00b87e9003a0a1c400401782ca116c00b8485001e059400e82450786116c143c57d06020bfc1c183cd2041005e2e5801d001e186439d87450e8e3a2437d86c716d2005c25e889e802f003c0b2845b0d2e005c18082ff09c60f3414386630ee90a1e00e839907c21e2a007c16508b6038c3d787e308d6007445488bd090a12f443a85cb058a186c39d87451d1a1bec00784e282cb038c28887e3050e1c0c748851f096a22a48338874801f003c1808303079a05941e0451f8a22007414387011d12038c3f1817f09b618f428f8bdf18f9147e45e88af095222320b2c4cf09ae0592288c305002e00743c58267050e128e38686c705e50c1615f86f309450a1e00783010606138427284b9079a0f02122c7c708d6235a0f2c2b905dd05963d788bd102e13a4457408d89a6064200bc08d048a007400b863d0f05005e00b83c88043132c3194017802e228c590801d117a205c17187af001e0c0418183e517ca0f1445780cb08ca427200bc01d06020c0c28f81e5060a1ecc465881b002e0f342c685e10e02230c267900a802f206c3d9800f0602008400b830307820f1426780db02ca230c4308153050d0c160078301060a0f9427f4305803a136c182853f0a210c16180800f07ca0f1406d80cb03ca0c1228fc4d70d55144628f85110b22239a355c181003a003c0c88b211196218416b88cd0b362f4468e8eab096a0f0a352c2bd160514660658518860b212418287d7174e3242346c5891c1517de25e86d48aff0b8485345639a622a1471d42359b66383411a8d2a8a333d145f6421b8176086a277c151061d0ffe25e83fe8787116c34b83c289d30b8c1bf44d5897a428a240ceb31ddd10061f7813907f10f2604682448787230423587b2872f173c6b4419181ae13a2019ca4320fd003e00780330321084e1cd8d0880670f241e6800f00660c04010801706060bfc37f84cb0426038c3e683d102f61fa41e1848108f6032c3c887ef16a605943fa86a51ada130c1f783970d11084e00784cb0c2200cc010801703020ba40d68b2d04250f260198401048a007400743b3a02e1392007c5190a3e16ac1d9803306020c0c1e484c90786036c3068017001e121c04984d507b2100226ac77907a215fa1e4c24507aa147c2888589076618f473a43b380660ecc1e484ed09e6) (ReplayFast.packedGroup 6 0x1abe13387588baf03642d2c3e70e7d15b62ec8f5686e703041b982bf0fee2e24129825d0fa6038c3f787c886e71d74133878d05e61b1437d837301821fda1b9c3e109c613941b984bd08b611bc23587f10ffa1f943f5842f8bce1dd21edc0c10c79098621781a28467003400d80bf0fb61dbc0538834845306f40068015003e06ec00d8229046602fc0a1856d0bfe17d430483db03fe024c19a82611aa6353469f8d551a0214cc3678fea84c31f3c13087590eda04d43ae456d803e00340a181bb1b4637246ab87351a190f6e6398dc0852731cc7054229837a003400a801f0376175c119831f1b9236946e28d970bea18242998dc703fe36fc04983350d5e1c5c38a82290d3a36dc39890af1ad6151c6dc42338526030443f88450ada226c119827301c616944328709171a2eac16042938ada0f6c3cb8b370e8e1b1c61b82d505a60a4c3c9470985a20b4c2c880e310a10f6e2908513037a06ec2c5876303fe0244384883510762e3423783db1b311d8e3048e0a8e13098c6e0429381c61e6a13fc849052609fa375c27304fd175e28985250bae0ff400681bb003617fc30186050e12030c3754709837a06ec0ff8709022e380c6e485b31bdd1c2628985250bae0ff40dd86eb9f16106c6d18d0d1c0637246fd8dd9041e1c22200c18108011b0e15e8c11180918e66788d8d02da35922d2c84504aa21922c8c2d505a2203227ac4c708ea13d2071c1bd037e0b94071456d85720aec419423390fe226c3de8b49104e0ae40f2827316de054464386bf11b2238c2f382331f1a219211bc2010b3608da212c46b09c1100630882e91d610c7e18f826704c61da218fc77104ca20da150c8b10fde204a118c2311062098c42a423184b2097441b4211897e2d620c5c5950ac608c41178d2e81e70b1461440e381ae091a060c0c101c61dc483587ab10e2144c006801f0a4a175c0a480f31149038e2908513001a007c29281bb031612cc07182110bae05240cb82cd0b22353c6cf827d1c0d08460c584b3057e03042419073063e1d643c3821121622dbc35f82a10f010c7e0c5831d896641a2150c4c7178d038e0c584b301821db482890690a42144c006801f0a4a175c0a4887b1dda16440718d4e83170304289800d003e14940a1831d0bae1ed418f84010fb221ec09b8c05031619f481982a10d822134442825d185510062008139026a1faa200c015003e354c2e7882b0c761bac0b18893118e207218fc76d0eba1dec09a8424863b0304258848320e641ac3b687590eba1d9c3c342118966003400f831d090605240cb82cd056e1c7c052847d08b60844419883f08022102108c2630c3a1d0c3a386a70d8e084414a82ec863b12cc83984b31eba1e1c3b182d70ed50a8631d86ea81e704e421240eb896640a2060c0eb0c160304266818101d618ec07680f309ee0c7c15080650c7603cc290851b0a2614942b6831d21521692150c0ed001a005418f80c1099a03ac31d80f309ee0f34290851b0a26007c292801b0ada0c740b48fb5035a032c14e82cf0c722d1415046398a42144c2c481bf037608741118253014a040c335866d1d221b0c31c88a88543050c150431f81d618ec81480f38a26003418f84b1096603ca18ec00d003e006c0a4831d0e3e065c16680c28b4b0bfc2f6859e818303ac289800d0c16030418f90290182144c84d40c18b4a03ac31d80ed001a006c3ce88b910260a0442a80c1018609a4451479d81d618ec3ce85a501da1f0c006801f0036030406184b3059a065c0a485ff05fd1f0e41088068f3b1e743d58ef50f851696075863b001a007c264860b0b4a05fc259871f0c6e408c77c82a30a42144c2c48015003e058c7b38b4b0f2e20cc41088368b4b03ac305863b001a007c0a180f3054317fc21140f3803e00340a185130a4a175c3da882f01e503ae07680eb099212cc81b817f001a007c292903102921c7c1fd819705460b3469284ae81d703ac26690310dd6007c00681430f6a03cc4128d5681d703b407582a110fa0c7600f800d0286144c29285d70f6a03cc776882e8543007c00681430a36144c00a8525090611f424385d70f6a09dc049831d01e620942d28d530b9e21da079c8a5105621ea075c0ed001a005400d82a109fa121c04980c101e605ac07542a1899640c43da85130a4a175c308801f001a050c0768521037e00540dd801b07c605ac77685890182024c50b80f104e2088c14e82a1049e0ccc1fd83a9095e13b44178f5110f520be41287c08f6b20bc3da46eb802a007c26686ea91533c7443848a38a42144c44fc2cd112f162410e488d84a62d7243ec4c920611dae15f8b6305da094c12e8f230ed521d6258907290c31d5c767485385a20b4c428482b8fd61d9c4694821857220ac41088df190e225a415c2b916de20ac770880c900f21c4403887d057e2dba427c2d71093203c83343978962120c27a418b905e0e5c31d88490e4e21c40c5888490931f643ef87c90ffa0ae464387da872f20bc289852507fa175c00f800d028621241cb87d8909306f400a801f109221c440382bd180a0b5433d867d1d1a1b04436816302a22e4469d819f05d62214116816b109921262e785130a4a0ff42eb8d68905f1e74393878c904b04dc09c87d88b4b169409c88251a8e0cf46a24825994a328c19d860d194d16963b687d900fe)) (q (ReplayFast.packedGroup 6 0x3f0403840838c0a020a080c0f51b4203ec70080030a5e35540808e111dc60092080c0830a82104c776400381ea36840148dc7000607dc663400381f638040e5805706920d6c6f18ded075e000c349869d0202073a001c0831aaa009470880031c1104061d8823481eb00a40f68dc6810700a46e3808301f638040148dc7016637e40268cc706ba355429780f50cc236ca07ac02903c2371a059c54f012b07846d9408383da3682026c083005300a469580fb1c0200ee2d98ded0b5e070a014c0fb1c0200ec0148cc706f202ca014c03b066a00a46d080fb1c02355401a85e10cba382476e853d0886083475b8094807700a46d080fb1c0200ec66380531c121af468590130b6616bc1a48ded1c1a0ebc6f1403b808200ea014c0fb1c0235542a2804d005e00a46858cc703ba36cc7b486a30db203d46f180871bda0de47c3404d809a331c0ee804d198e03ec7008db31ed21a8c36c80f51bc6021c6f683791dbd03d62a28398809b151402680fb1c0203d40ed8db31ed21a8c32f81cd066a0c6a07ec343047503ee22e80f91b4203f407d8de281fb01347ef40fb81f236840fa8cc703be36cc6aa81730052015c1a38f7a81f303e40f48db281f300c40fc8dc68187048c33940b98062371c04c81f91c0102660188dc70172342c04c810b0882382205cc0cb00622f5405c8cc706b603f42d6829a817300c4041c1f71b8d01ae020836900773d7c70440318062378c0418cc70076375c03585011c0102ce2d98dec812b16bc706403b807602546f6403b807634ac0188de30b620efc7064095807634ac01880718762378a01dc0311bc6017401d80f91bda0ebc7068f710d3e3b7413280708077020c66380b91a1600ec02e822d0062378c03680c31bda16cc70080fb0a6a01c43498665016602547048e15031a14dc2fe858104ea008a07dcded0b623832061c083198e02e4685803b00ba00c46f183af022e38342a98f710d3e3b74038820d0186025435040b980ba00c46f1901f0d261a741cd8f7101f5020e0188de30056020c6eb8101069e37b41d880b91a5504062808e010106375c01580570062378c05c8d2b076237b408087d91e2a383429ac20d1eee382205cc0f5017114060188de306cf16bc2d980fb8a6a3832041c0570062378c07d8e0101063dc47b48e0d077e34aa041c69f0d3a3b740418ffb066a04460888d0a81f700ac02b80311bc60d9c07d87d31a5608b42f0865d0cb63b7434e81cf1c12140435e8fdd1a151f4e0188de307620efc6f687d91c1903ee3068df906b203ec6f640b9845a00c46f187e300e2382410680b90fa6380205cc05706aa02e434e80828fa73ddc70687d306a611723f1c0570d261a6434e865f1ee21784706834f0a6b0ebc6f640fb8062378c1d88d2b1fda342c07d820f875e383207dc5531fb500c601880fb041e331c1a3845d8c1a37e2107c1fd0061070e1da8e0c81f700c407d81fd198d03ee015820f1bda070c68580fb1f05083e01581011f05070e01580311fda375c29a8fc10d26070c0bec45d1c1100c6700820f1c02156419a834906820cec6638ded1bae00c43f1804101263fec03386931a561a740be47e39c02342c107833506920cec1a28cc71bae37e4018803b0126004464b8fff096a0b3420a8196810700ac297865b0d26020c13281c2841f14bc79f41118d7a3822018c559022e04446858d2b041e00c40be90ad0d3e375c76e837d088638023edc3b104951f6608087d3836a3c5c85b47cf82e605c46aa80431af11f26005800702d11ef616482631e511e365af86888e7f0ae45b74601868e1802357c0571f2913d625884f48b3f11d42cf42ff89620bfa043c341010d082615282088c6306045c243c985b62e4a104c2b10411087e35f81e4843b4074270418b84a6062c69b822d1c3d063635786310376094c1e4821d043e0b340c6873f0f1a1dc239fc2530f79063605283730e7e0b4c0c6473f86e6205c42846af8c62094c357873f07921ef60dd81bf04361f7c10f80a502661a143a388a88e7f06f400681bf0376094c1e4821d043e0a741668f2b048d1abe31887c9030e1ef482787450cae1cfc34886ae8f9314842898253113e0dca3dec1bf0376094c10d837304a60af43de82bd01c6218440647c385ce0ad21e4c52107911ef679090b084370b3410d463184a618c23cbc2e70f2d1ed615f879d84ba2c02346c5210a261a32317c3451c0518b62d78b5c850b12f476540f781ee383c07b81bd1b62005400f83db05ce0ba43168e0d0c5e0a140b18d768c5f0b3c4448851047f09745ae40f781ee18bc1ed40f7847e03dc0fc8e02847f0a742908513047d18c6114883681ef0a74290851301ee08fe3de85210a26225a07bc1bb1b4606f46da85210a3608fc2d582e90c6238540fb8cc900561e743da80ed04e2285c1068d2d088603dc3498def1f820ebc6f247bd8b16382a3dac1bb1b4614bc02b802b0f3a4334041479d86920d6c6f283af1bdd146628c8bed1a5208bc68c479b8fbe21c4006801f16ae1eaa3cbc5a904911e4e15c82868f1b099c12f88548f0f0b5c7fe46ab86561aaa3c0c47b20511dee16b82d310d11dd642a859b11711db644482d910a91dae1f090a68ebb0dcc3ef473f8e7e21c23acc1350fc51cfe1b9881710d91cd682b8b8c8e6318ec12746cf85a64062362c2d52031) (ReplayFast.packedGroup 6 0x30e13e8b87038900ae29585d0801b00340154043801a010a060c00d0b4502fe00687ae801f003400740b9801a0372059c00d0f4d029e006855e813300342934097801a147a04ac00d0a21022e0068630810f00340704085801a039201dc00d0941008e0068498803f00341e0401b801a008a00ac403006a030a006c00d002a006c00f803b037e06ec10d80e30461007e01d81bf001a06ec00d821b003e0054042803b0a42144c2c58e38810b136c62a863c8107179c58d401b8106006c0064083801a005401d88a3106e3b1c42a82010592020c01d85210a26021c44488710b1609cc7778c1f1e0d020e0c6820d063d007e00680c11162006e01d88a30451005601d81bf001a06ec00d821b0a42144c2c5803b1b82003400a803b037e06ec00d821b0a42144c0de801f03fe162c11882e7031a091c3fa81091a11007e006803b037e06ec00d821b0a42144c2c58762803700ec451803b0a42144c2c5831f1b8100561ed85130a4200ec00688a30b16005400f822910261eac0b1888902a23652006c75d0036003415e80831e420bc2041c03b031a0834114401b8fbe00ec29085130376006c01d820d031a1e6a00dc8370b161fd42b4400d810600ec00682d10e1208cc133876e801b00ec043800d003620dc3ef888905b60b7440988b908c6021418f80bf014d021e429876c810b00ec2908513001a06ec00d84630ed20c7c05f858b0fea340a041c083111200ec10682cf001a06fc00f82d905b60b7442a88131172093401d81bd031a37246d2862b0506000a041c373041a06343ab86c105e501c61ea90a680d7036434b403b8d1a00ec137803b07b601ac0418071106e0b2431d82a080e300ec04180711119020e06c80c10e7218f2040c2d1203101ae06d806a80eb37ac1098dd280e30b4c16a880480d706f40df82e704a1016e170876a80af0f5c3c3405587c2428a027d04120cd01362439028808b053c372403b808a00ec0268c2706e50136022804d00750116022803b0a42146c289852502fe0b342c4804f179a3ac407b805508020b9c40983711002215202ac2690ee9013e02282cd02fe094c15f804f00aa1dec82c4055857e184475882cf20b1013e1348044809b309c3ef4045852601140bf82710076094c060863d0c220b9c75882b7009a20dc45883e11d2a16545a688ab0976428a026c88d1d8e1642022c2710076030402288370e6e1f7a022c25306e61cdc42283e111a23b1c401403b8ee2094c5ae82d10edd00e61f9847508a500ae293802a806334b44058d0c805b0fcc23c84cf065e430a015c4b5090a3082014c47b1ea5009e02d80970c8d000e0158e010006375c0138355198e0d346f6833b1bc60ebc70681f70b5e371a013c0031bae00ac700852d004e15cc01d80b300aa37b2013c04d1bc6000c6eb8031198e00b40158e010e36197c01480271bd900a60188cc70e2a1a740268de3008a371c01c83b1075e078401440458e36197c0268de3000601146eb404d8006375c0188cc700563f4470040278a6234ac1df80268077000c6eb802b1c0214b47a585730076378a022c031198e00b42f083b11a5500ee0158e010a92083a01cc057012900c601881e71b6500c60188da103de371c01c8de300761b6c695403b805638040188da103de00ec6e34039806236840f78dc700560d9c70040318056380401c8717006100e60018dd7007200ac7008edd02fa110a018c0031f7e375a015c0f9009d00a66d98e0d046a3f92001c02b198e000c700802903d636ca014c0031c0200ac66381fb03ea371c0188da08007000c6d0802b198e00a41bc8ded008a378c02687151dfe021c69580991b66078c02a404d800636842978029066a01147a58de28007000c0268029066a01146f1854d0056331c1bd8df900d635e41af841880d700ac663806b03ba36ca035c02b198e00a4001812700d638442958069066a01142a38de280d7106c34d4045805601ac663402b808a3804015804f83e63682015c02b00060114700853900963f7c18d8de306ee37b40278db30ab203f405c8d2a809f01140f48e00808b000c0148335008a36cc0418de30a9a022c708807106ea37e40408da1019e1c440b887151af23bfc03a804f03b1020602281db1b6501c66f6804500e236ca022c08500ae00a419a807b000601146d081b501ea0dd41b18df91bc6022c0408e1081eb37b404c85d2808b00a419a81ed1b8e1abc68580451c1102162a78029066a000c32f808b0e363ef4708408380520d8c6f6807183c201562d98dc6809b022c708402980063a84708852b005236840dd843f07fa10540f681f103b637e46e38cc71b660d7480685af0e2a1c6438d8e0d0d3a369c32f8f690d5e34ac68583bf00861f3c2168470805301346d981e7198e07846e3802900062f5c5ec80711af20154809811080e306f4025812720f201d40b4802309a619141ca8410809b00a40018ea11c2214ac5ea854f0062371c0fb8cc70056015c0268df9201a074438b87150e363b7434e865f088607140e7808504f209ec16c820102e23f3a026cff1000500a6001804d1b6600c46e381f70051013600181e70053331c1ae8ff11bf1009e2d68e0c800700a46e380fb1c0202cc0148dc7012a355407a8da10006013466380570202011c68580831c22009434986990cbe009c7d08ded1a56))))) (q (q (q (ReplayFast.packedGroup 6 0x194c382806b09c21efa0ddc06b0f7e070c11881bb0f8908c603587bf05f20bf40e184330dde12ec17b82fb0ce205ec62e8c43190208c43ca41c3846a1f1403587bf0976070c119814f042a1f120e1c06b0f7e12ec17e82f9086a070c329817b0e0a1e5426e8c5507c21d6a11ac5db0f4908ce3ca81df85fa0bec0bd8fc8837712ec17e82f9086606ec32982972109044608884bb03be055444580eb857e0bf417d80ea84630d9410741df82220be417e84bb086a194c38284e08223044403587f9119e077c4728231105205ec2618232846301ac26c82e901660b3442387bd1165077e03588811dc222720e8c06d1fea115a0e2c1df110d04460ef806b05fa0bec4398881057e12ec075c4e11f921c3414b8afe80d701ac3d6806b03a222b408887e1046203ac450845f0389044611881d100d622b407588a108be0bdc17e823502221bbc37384088223074403588ad022222ec260823101d6228422f82fd05f210d40aa888a822308d411881d100d622b407588a108be0bdc17e8111102a085439c819910720b2420486e90e82187211ac23100d604e44394111846207440358111115908c603588a7090601ac11888bb10ea229a119c153038506ee17e82f9037508c603588730f5a074403588ad1dc2222a0e8c47d03a108a61988092820b0b640a880cd0209074603580eb11420f440e88f5d07ce12c46f387ad08da229a0e8c06b03a21dca109c2f705f6415477741d180d621cc16281d083870bf417c81c2841f1ce41df8d048073131c01c41fb89060aca0f5c065095d04166288104817f0b3431b80b7032e02f405f41df85ee0bf483385cf080d06ee07e9000822f0c6418b80071fe901ae035817b0376045a0e6c04100da024a08bc11702fb0bdc17d81cc822f045c03582d501d60f440be9051203220f208bc0eb00d6045c3ff81df0ebe07ac12e82630faa417c3e841eb8f6601aa0bec3d107b21dda035c1eb099a05f407582f705f60afc30e81df0e861b8c1ce83a307a202943f38777096601aa0f5c0eb05ee0bec40c83d1039905f60be82bd01d607ac0c883d1103223243bb82d72066217c0f7c25d20b107ae0be819101d60f4440c8c550eed064617b82fb0a85061e1338c18822f0b5480c817b05fa0bec35c8b5d098a099c12e818705ee0bec08b418790be1ddc464905f1079045e1e8854281d7045c0c380eb07d2064424382bf0c3a1d1432b84c91eba163c259881f0f9630143ca419183d603ac266819103de061c1b582cf090e175c2ca81fb047e21aa0fdc4c10c4e07d65af874c83d703ac266819103de061c0fa847b07d203640f541f591c2218c16b823e83df03ac0dec3e9037907ae19586d081d70f8c07541cf833206b20e6c2bf039d066625982cd0c6e010c0cb417d87b205f2075c487039a066407581cc83bf0afc0e8c2f705f60f640e7d0550c3903ae07581bd0ffe2e640c341cd822e1d9426681cd0b1e1df20e6c1170eca121c7aa875f030e06f43c482d70d861d6a0e5c4950f15070e07e86ef086906fe3a186e30745061e0e181170ee620541f481870fc2121c7aa41878f5a061c0e1877307d2045c40a84cd0b1e229c8198857039622ec17081cd08b6118479688ad092a06fc39d859b1d1215b431141cd83861dcc1f48117102a13342c788a7026e061c17b82fd08121ba43a081be8397070c3b9811718aa20520e2c2f705fa04dc58a85568387045c40a83e3090e3d543f0819985ee0bec1ec854282fb0bdc17d839f17010446261817b05fa0bec23086710221045e08b877e8287050c06581a50d2a1a3c2ec8753187e0f8c0b4c32b1f122f9208bc63b022e13140be87ff11760b541104117822e18ec0b48199090e03ac3f0419982f60bf417d82cb092219c433d86bf0e761a242568c010c3604c42e5819902a642c44538e971159066664a81a305aa22ea088c6ef022106362f38f56822f045c264818d07d20664243817b05fa0bec27b84b309221cec0dfd04f0fc106f62438d1e8333121c1f484fd0972130c27b8495092e066426288ba831b121c1f1902909fa125424b84b3037a131426187e1031a06661f181991159063616582f70f120f640c641bd82f60bdc17e82fb09221b7c39d904f0ebe0f641ce4117890e045c379418d81522dea08bc117090e05ec19a84db031a18ec23986f70e3606f48148495066a141c28282f906563d5c2f885731bbd06665f2862b1ead06362439029096613241f1858f02f60bf417d84c3092219ec39d8619031a18ec46a87ff080612b20c6c2fb02f60bf426186710d121d3416a82610ab5045e08b818d115a0cac24382f91bb9063624382f9031a06620dec8e1037713140ad4199890e05ec17e82fb1bf618ec47084c50d7106361958ddc82fb121c075416982f6056e17e82fb0d71050e19583c4822f130c17e82f9022e10d40ad87a4822f05ec17e82fb0ce21bba088c2fd05f2054c21a410b89a64132080c02d096a05fc1958100821300b426784b502fe11e41f9844f1eae040619880651e6a0e4c1ca800c81fb0bec17e867081f711ac83383f90e8a122437d842481f301cc39940f7897a12fc52b40f58aae11ac5b040e585761e1a071c01b0286052405b8b9681c30b340cc40dd85ce09ac3a440218c760082067c0cf01ba25a409d89ba81bb04d409c8a0c819f27e44cf81371581) (q (ReplayFast.packedGroup 6 0x2a2a17ec4bd08b2109217dc05713190be658384e285ef0cac1c342f5859a12d423c80e10076065a108c4bf0cb20842045c4d71fce022a178c4690612137c3c283a485cb02f400d42bd9d8e2a8215bcec714b505de09c81768553165c2da42a18a1e3eb2128c2d704a10a661388c2e851f0a3c2cc854b0b6d0a4e1498298853717c42bd80c116350a5e16a829e84770b5c1688ae0817f1cb414b400f801e02fc02d823b032a06fc1338b5d05ae0b5452d424185aa090205fcec7047501ae25980be804f01ac013400580d6001214cc06b0a110a5e03586ba852701ac326428f80d61cba11dc23b001d0a1e8218b5d0b2a0b3c199428595360a7a007c00f13690a0e2cd827b87b2097c74a85b5051e0a2c74e424d80fe0f4a007c00f037e309c503413385ea04ca082c1711af5003e02d800f020a065457a824d149509e673686f51c8d093612682c51575093630e824d0e7509d67ff86450e9509862798dce820b292c0df8aa105022bd412f83d9020908c606681030cd219ac74686e120722d62082ca4b0c76059c5698151020a362403f83e315cd003e763805b154206fc007825714f1003e25982cd01c2065c05280b7017a003c60382e915e9016e0df805b1e5e2bca02dc1bf07c2016c3de805b037e08c411d80e905ca098415f826716d63a5454185951dad098615f8b4f14de099c42d82d10c5a3a52128c2d3156108ee0df826716ba0b4c1688a9680b706fc118805b07c208ec53c805580aa3bbc24587430dc641da11dcb4f213e071455d405b846206fc550805b07c2097c55d82c51d2a16545fd405b95ea016c5504057857e096c02b4231837e08c44e18af314b20b5456480e704762abc0f286bf0d623e342ec83c915bd08ee15f8a5905aa096c82c42318462094411d42558e023a347798ad284a33e342fa816a84830b44520423b837e3df411d8241037e08ec7be8af5136a0f842718701049b3a345c88ad284773df45258a5b057e0b5c1434231837e08ec25f823104830b5411c423b837e292c1208a2a84730afc1434231827a2a8210fc6890d16192435a85c28387166c0b441bf92960afc39a894080e30b8403841958c7605aa0c8c2551de1063e240908082d30afc12e8e9482230af45c6406b822201ac1ea8190821714e406040b98bd2178c00f408d87e63cda035c08d00d622cc3df806b011a02e4467827f110102e6035808d0ff212d405c88b3037e065201dc18f028208c4021803b00e6042a05cc06b011a22cc035808d0ff2050409f816905ae0b5416988e5105202e443341b189a6008c0d8416980d60234440880f166d02860748738811b0284046845b0f1e11bc23584650fce1fb43f983f302d206343ff416981421e3c0e180a10ebe12f4046846b0fda11943f983f308de1f9c22d82fd05f6133c19583e50fba0b740b4874d0ce20a6422841c381421e3c25e808d08d61fb423287f307e611bc3f3845b0fba0b747ab85d90c4a1d4c37d83fe81fb127c39040eb821204047ac8d208143023405080fd038603ac3d641c388d6070a07ec45b05fa0bec07e821f0f8a1eb426c82e9047202cc3dc82cd09761e6480c82970d71087e22d846f08ca087c26c82e901660b3411c88ad0f7a210a11cc4d9013a179c1f98235841e113a10fc8c9013a238207ec2fd05f603f441688bb110e05ec25f82d50922087a07ec23305fa0bec11c817b097e124407e86bf0d1208d43dc885d0f4908e63ca8465104508d62328fb9115908ce2f38108838703ac453415b858a1fba050c08d0142056c232879f058a0a120adc8ad097a18840ad806b0c7a2f6a0bec2bf05ae12f414340a1811a116c0e1846f014211ac44a817d114d05a631286270bb216540b4417d88d611bc45f84bd05fa0be417d8b690d7e12441958bb6814312f417e82fb014205ec17186710e9a05f2050c0a105ba0b5c40a809d111d084e1398450814312f405086bf1d1205f60be86248143084c04e887903ca228204ec4d307e612d40bf80a11842065c20f81950baa0a7415183130b8206b404e80228143134c1f9813f028208c4050802300360cb4085423189a60fcc25a817f03563a6434b802305523e5a109c80903ca20520e1c3d50386084c3cc41c3811a0f540e1875b097a116c17b82fb0a7e322c24a87b708d21ec411882fd05f63a2424882970ada1892118c6df0739070e07684bd00d60bdc17e82f905f60f5c1ff870109222ec45db8bbd06c60faa046c08d038604420efc2cd209507161628eca838712f417e82fb1f920a4476541bf814a06fa0bec5d90211044603588b3113a0afc39a408d822201ac046817d116622b417e82fb038a070c40a41c58bce2c6c2ca8c551f1a1dcc42b83e104be0eca0bec06b05ee0be407588db02fa0f341e888c508fe063419584a507ea2f8471f8e630a7a0302075c3d502f9023608880eb11c201ac472808d0f120f5c17b82fb073a1b8c3a18b371175023645d806b11ca077c416808d038a2352046c08d10d60afc645884b1dde095470c41c382f612fc7e440eb8fc201ac3fc81c3097a03aa0e1c7ff03861f2c03587f903bf12fc0ef41c380d61fe41ea87e105d204443f984d100d61fe427287010e1a1aa43638739019603a43ea82390b2a179c03e41bf85ee0bec0df8b3683770b340c94111822201ac3df84bb05fa0be40dd85d90866) (ReplayFast.packedGroup 6 0xbe47ab43139b7a36b46ee8fcb1be90c3e308864085fb0fcc18782fd01250c3e020803d083d0bf6034806d20990bee1958fb085f317b421042c3899e06b4121c15f010908e661389d6846b142c2c342298f8237dc2028dce841b37743658df083af38b473785af1ce103fe4be80fe838316142d541a187e60dc20aec1c5134504f625385c7056904be3c582291a4104b676186070be21584121845481c70d741a88cd28173057c0e0405f80be380a04ec38300820e2203bc2d705a22912031c2d1053d017e19d8de4808712f4792401980823d7a008c01107e610a423c801900860cd41958f571bf6379403183251dca3c0c02f8db50aa234b480a8e0e80c71b6438d85f90bde380c3888e128087136c0314019802211e41f984db0032063431e401989b6133c0088077008602e400c4077858618f200cc4db08f202741ea83f3099e053c31e8f5b2112113c00c83c1097e138c3808e8d03463a1c071401980ee136c1f58f63025a058c04980191efd02e623c83f30c7a179c11a406387aa303202cc05900c60cec5ba40639bbe0d5465d40599b9637441a48cb880af0d2473c4037830630ea018cdb9064636fa008c04309b6051c02c813d025e11fc02184db025e0cac02c863d1bca051c6ab8dfb066a10a40088d7b024605bc03183250dae19d40ae84bf05f20dbc1b040118086136c25b812f0656016431e8de517ba2f7c6fd84cf1d720cd421480110062058c1fb844f095e0e4c05c83750a520c8c70140318086136c25b812f0656016431e8de517ba2f7c0a38d57066a133c2148ec700ae00c470a81d7089636d42578ee507260e5436980b900461b342948315006e3762018c5551e061b4c36b86cd0df206842ef4011802201bc034803080af0164763805707c20bea0d0c5030b7600dc17e412f80b2010c0a384db025e04f60a5863d1aad04be02c812f08b6136c1ea835e825f0164021814709b618f41f08dfb1aae4024067846908de25ac4e0826705961e1a02cc13d06560cd4021814709b6133c10685e708fe42241578f571f123ae409781c90e721aac68b8163079a1674060806906ea14a418981a11ff2052c69f8d4700b232820e4c12d163602141da859d01820c541ba83828343179c157847f1eae04bc0a7832b099e3ae47c49089028e136c39c8d1702c616542ce80c1002201a41ba80f103920c4c1298ff90a82068418f83791e9e08e469141a1897e068418784e3019a128c5484379863e3d3c0b9897702d225c218fca2302d228ca09ec043028e04f41ee814b1a96182c6ab414b8296242447b8135127104f6021813c860b10fc82d822283930724689423981de341a0e4cca101de340209ec4db0bce42240a383d507d637bc6a480cf096e072409e860b1bcd04f6234846f12f204f44c941c9977e184439c8b1b041e08541dd8ecd087a0e846f38683067237320ddc61104061f0a085c32b17ca2e0c085838881c70b7c494409d89b60fac1ea8de68087027402182c308f2179c26883f3089e01dc25a8567059a06ec09f80e283770b340cb4043813a179c26884db04720c1418f804307d60f541bc8077037602f47ff80931a92379c65e81c91b9906ee04e8239063e0c1402181ba86f30b34227819307ee3d3403782e48087136c0218077041e3b62021c5e709a2113c1bc804307d63d3218fc09d060a136c1f583d50c1637ba182c5e708fe0e6a11cc09d0bce136c18284d108aa0dec229833104710c161ea845b0c160c7a11cc3f70731084e12f85b4813b08e404e8213129e255c15f83cf11f611bc272870d0d8e2e344a24213813a08e41cf83a304260c1407583c1923211bc47443a385ea08e41cf809d04250e7e25e809d0472251c1e784e30e063a441cf83a301d6245a1d1c239097a02744a383cf09c61c0c74882f5073d0cb625e888284270f74182409d84720e8c109894f11f60afc04e8f65123e0b543eb81511289084e1d18567096a11fc11c82cd078215ac0cb80e3065a12f41f984cf01d6245c48a891305ae084a1e0c3a3013b11fc04e43a384720e8c1e088fb08d6256a1e0c47f073608e41d18fcd05ae12f415f85d907672df431243a388fe136c392439f9292419c49b439b86e23d5a1ccc2e501c10dee24a8fd886f31254070437785ae0792148c2910ce10b8616b82e12005028e0b080230786028a1b9c0b706e50dd62ba8579003d03ee09c80fa86e702f401141c7840609a40e343139f120e1c78c405785ae12f43c98056838f0b340e3410187e6040469042e5816e0b9211cc31304720a5c1b942f993460be44e04373897e26e41eb84e30e023a341b2cef315ad03ae23c83f301d508e6189823906c90dc6166849507ee03840cb80bd02910dbe1eb88dc86cb0c4c1b2847907ae12fc271808d0e010d96189836187fe1c04744907f0b2a156c2ec8e8d192a053c64880cb0e0e1b743818e911e3a0d821b1c06d06dd0d8655c899d1f520cac1908ab706120d8217cc3d705f108e617184bf04710c4e189836304ce0d9451c836785723ca21b2c17d06c70c4c84a81c514650d7e31e831f9bde24446fd431389b610a426982f507c218f46f783eb066a11fc1958eb91bca15f470183230a5a14ac17ecdd91e7a384a17dc4db0c7a37bc1f5847f1bf6401c26d863d0afe37bc1f58ec708fe264454f846b1bf5015e17d82fd00ae))) (q (q (ReplayFast.packedGroup 6 0x4425e809907aa057423280fb09b9057615e83d5097a136c2fb859b0ea21d4c32a86fb0556137453c8c8b02c9026625e83d501ee119404c84dd14762fbc38040f7949613bc56940af81ee02bc505863f082d02be07b80af08ca12ec27080fb8e023a2425485f71d8e2a4207bc01115ea004425e8a0707aa138c381867d01e71a4455d40af80223df40578af508ca13841d0870281d7119427087031d221f34145861c815f00447be80af08ca026427083bb0e0502be7be8a4b04aa1632024c1ab0092046a04cc2e30f99025e16f87cc80ab0b5459a404f889a11143074043873623c2018d04f13ed00460188ec7009e010c008897f065a25da016c02d0131005e0ee811a8023010c008804307aa025c00b905f0061005e021801700230f540088096802f12fc021815d07aa010c07b87011d1241fc2ca8e8d1922325438686c70e0e1b7417180ed097e00c4113805501f6005c61b87a9134a055c07580f3136626c405782f0802f3a2483f8595130a011407580f3064226244c382f3061211a400b40fb8e1a1b1c381867d05c603ec4c286a512c103ee0588c3712cd015602180f70e023a3464880cb00623a2483f859504d6092c02a81db05b903de25f858c81cb23ec5a1898a812f12fc271845906c101563818e9108b2413c4b340438086013e844803080870f5407b80430022013c5108055123d013e0218011097a138c38187070dc219b432a8097009e02ac1328107049a0e942dc80e500f6291c183857108fe0bda027c4bd09c61c34363804e812f12f404b84e281ef0f5425f80430022138c38087031d1a3a4407b8eef097e3bcc53940f7897e138c38084db00860d7c1ce83ea812f1c0c748890e809f0ddc50d404386f200c407d804f0746422407b83d50bc61764272804308b611ac1c98a5701e60cac1f280970bf20c441c143a388b2013a16ec2030435013e01883c101f628ec1bc80310e023a248448031149e425416e86250c4e17642ca80f30212402452483d5009d03de084858d01ee11ac1ea84e486ef0ddc50c40fb897e16343818e91166e12fc3808e8d01f502be057802686f300c41d183bf21120f041e183790b4229121e1c4bd0b190f062c6908921290efe1d183bf0e1a1b1c31f8b6913990efe38183bb074700c484484bf074616321ddc757139d0e8e25f87010e061c3474686c71de60e8c03b81e51d7e27d21d1c75713f90e863ab8a0a81e7036c079439f9e72064a1cec32b00890e4e4bf846f14a50dee2678ef686f3413c4eb4101815a009a022ce891d1a133c8058c950ab61294022400d82fe12d40808379062a05841ca800c820311e408041c984ce07221bcc17f1b85063623f818c80ef0b5403b43658022003a0e8c36903a107361b481cc861b133c7b3420b85aa1f5a0b1c0d90381042e267832b08fe3ae42f3818d055e3e241fb8be7021500c61ea803080fb04d481a4031806201f4105816311ba40845174163841601f401890951322058c512430b9e3a2a22105c7b50afe00c403e909509c61c04746820b06ca293a149c30d06160a4a105c07d0062082c46e857f12fd082e03e857f137101f603e88dd04150dbe3638fb88423048c013420b80fa00c41058971057e18743a286fb09ca116c237846b144e10bc514420b8f6a01f6018807d1322289425f816389c61c047468ef3152101f6018807d00223c0425f821106f501f60b1807c82fb3bbc5354163897e138c3808e8d01ea03ee77981c5156903d625f81c5133901f601889770bce01f407a904f14921d141f984790df63d5c7ea84e480fb01f44e740f387ca2de2018c0f302c6004407d8031041605f45a18a668417248426a89328063058c018868682c703cc07d8c5515362d8c1c940fb8f6a03ce079899101f6004449480ff94be058c8518eef091640aa07dcc55154a12f427190a30e06297c748904f13d2322c54f80fb151103ce079801106de03fc25e90a301e60044105892286c3428c4c240f398aa03cc26d8c6e81e703cc62a8379191615fc1b0437986f215fc82787450cae1a4455f40ff81fe253a1cdc2bb17190e4e0f28b69150d0dee851892286f315fc5054371826e2ae2147c4bd057e30a2100c023035901f626784290bce0424524846b009e122c244848d00fa0b3405d819302620fe4519407d8c42204450d850d04023bbc164825906e2382439d87430b2a165c371865500fa0e74167830b0d6e16f4147404f809e28ca1b8c2c904b23a521b0c36115ad03ce1b789b9097a2644079899c838307042f486aa86df1a1c62a803086c32bc43758abe855709642da420b802200c415581c904150aae008803105550c7e12b89908393097c1328a5e82c702ac52f40ff954a095c53e40f1877e020c31e4031899e03fc1b0847f1d720cd418f80110852136c31e85e7031a0abc1fb81c90e7212740b18be70b3a030464b83750a5203c458b803086c3136c1f583d506bf00442868dea864b17d43058454841f17d43058f8881ff0d7c1d8832b063e004426d83d50c7a0c941078b5501fd0d7e19584db07d60c7c198832b00220f541928d1b179e2d0210ec2bf04390c962868b171c590036016800c863f0044138413d827a0c3a18ac6150c5107061958fc703810c4e255831283830cac2678b7905f63d340e0418b8316158a117cffb0a9208bc58242f987e6) (ReplayFast.packedGroup 6 0xf440614191821606420d5cceb1cde0d74736419382ea059c6c38d8f06b632ba0c8c17502ce3652061ca5102f629fc5618adb154e030c574418784de1432028c0510de2169a0becc5f15d105de0b98cb4812f09cc04b4051898201420b2c55b0e9e1ad41e4415d858e420a0adc2ed0e7a0b5c5594159872a06c204bc6ad012d034e10280d282af06dc0dc86b680530f8c19584ff005104ce13b84fe824b0b2c2608c28820318ec06440ff89a60802072d0891f1a3d6c286817504da3602070c4c51851035e2e7840a81870b4c13982c1032102fe0658ea481673924735835319d102b67f4866f0fd101de4b389b302762672022c0451322099c476404584ba308a021c0a9019604ca013c045004e02fc3a386c7135a1eec4d04027804e011402182bf0c3a1d1c363856f015a02cc4c7807712e102ce8198b8d12e902b61b7874680c705fc16681ba808702b415f861d0e8e1b1c2b780b30086035c06188ed00c6263a06bc8eb00c6260a021cb430085030e15f861d0e8e1b1c3a2865700d6030c5ae82d111e22e044b240c3857e099c5c688f0816723a40318974815b0afc30e87470d8e15bc16a829f11da23c439d8e8d10ba06fc046c63b2115011601389b7008a259c61388f3011a31544bb408d984e23cc827873b1f8626141f3819d1d1a15a405289a510ba26d431d847d0bce0c9c085824f09ea1e444d8829d054a26cc7b183d1060a3932022d061011a01144c2408d91e6065418f4045899601144bb82e9039e3a92022c9a511e606544c880cd04f616540598e8d10ba0c9c4da4027804e01144e389b9057e18743a386c70ade266404682d512fe40cc03580e4811b0a7c80c88fb20a2262a022c027011a03dc4db88f3008a25dc05689851d8e0c7a056c4b300d6038460e8990808b269447983d901fe02b44c280ab04ca0b247778c8910b61cec3a180450cda0cac0838355136102b64d280ff015a02ce39d80c2815b131c022833108fa16fc1fb82e50c6d023601380f7136e12cc82889851dde1cec74489a50952424c4da4027804e02344e389b9135e0b4414f88fb16ba40cc12e8998811b023401380d7209e02b439d87471d121b1c0598b9b0ade26d2059c101095202cc4d64101938640cc4ca40d792da259c81982d716ba09744b140ada09e1d1c36380ad134a26b42b780b3a066263a056d04f0e8e1b1c03b89b7133a1c9c1f38f49136501de3dd856f134240cc4c64027804e02344dc896f11f601dc0c3408d81ee23cc6138966804f035c076808d01ae02cc07f89ab0f4625944d28b370ad21cec2ae80ad1d1a32546488159004d03fe5d680f71369035e4bb897f12be0b5c110408d816603fc31e847d01ae25944cd904f0e4e1cec04689a881af03b426280d7192a324407b8157133a1ea44b382c50ad230a408040ff81fe0f9c27a80f713662674393896681ff26dc07bc2bf01d72dc459b40d78d123a443c680c39e3a267205fcb37136d02ce4dc896f00ee0882057c533018502862548155015d025e15c82ea80a305542ed8b948057173c6a1401780562d8c00b8097005600440284097802200ac0b28b69110612fc520405198aa035a018c1c9162d00ae00b8011006203b41eb80970056003c25d846509be1c1c32a80a10a1a0f5c07680ff04e2072410980511c6500ae00b8031012e2d3c07683650056176458d8595016500ae23283d70976137c38386550e063a44185821308ca0f5c25d84df0e0e19543818e910e021bb407d886f156a05542cc825f055210dc5ca86170b720fc429580bf005502ce23283d70976137c38386550e063a44109830a81330b340594097806203b404c846507ae12ec26f87031d2203ac78e8a32806300c400b8011012e03dc25d846509c21c0c7488c551d1503de62a81be812f025c25d846509c21c0c748803102fa3bbc81e8a1a812f004455d815b149501462ca87fa8063005c0088031059a014425d846509c21c1433c8097127a24dc0aa903d02ee245c4a480b385d21364059409781ee417c04b4051806206fc02880f781760b3410a8c8b0f920e7a028c3d501ed00c6018805081d712ec075403188ca12ec27087031d2200c204bc1251466025c544412589761194270870301e73a4478e40319e3a00c2028cabb02ba03cc503401780a2005c00880ed01af05940074017832604940288011002e035c25d846509c21c043868e8d0d8e3c140d58ec714420e6c52241ab9536076206bca83057606ac11d8ae105de1afc746849b056d005e0e282cf05a22a6c03b8945040609ac06b80bb048e005c16e41c5838a076625d8465043907160df8acb191609fc57e41ab8d9e2ac20c9c12500a200440b28a15102e2b820b2c4bb08ca19420aec6850e8e3c72092c4bd110601460088051001e427c0928465129e0f5c26f87031d223c7455f40ff87ae03fa092c01100a2003c84f8465024a0ffc3808e8909521c0c7488f1d156904961ea84dd0e023a24254893c81f712ec0e240af8bb6419204cc011001d014600880af0132427c57a846507aa03ec028908714f9014684f8af50f8e053c1b5829d15ae0f5426e87031d221b9c38086ed116e02ec645815d03262bc4247838f0722187430b813103b20a9c204828d0b9a01442ee8125052505767488c8b15e218741f7829081f7004404c909f15ea03ac5274099815e)) (q (ReplayFast.packedGroup 6 0x64c1ab833f19c1064e1ad8359032506460c88c9b06ba0d1c72e41f5892a3f5a0f2cd9d006a353206acec501aa31220edcd7503b6330a0eec6430659076e0b68d4e836f35cc0b68d4c82df06dc0b7816d02e635c20b7ccbf02de32b20e2c3d106bd0706185820105be0a320bcc4971f6d058e31d84cb2061057616b83b282930fcc1fb81488147097418382050dfe034a050c0a1044e097417940a184b2098c100405198aa01440bc87b5014101460bc83e70f8e2bac050859b136201447a48ae5038a280c09b836b054a0a7406c903308fa42440b185a5092e0b2c3a18745047a1a9c32b815d031229d40528223023a00fc051405187ce2b3c2668ae700a207ec572417982f23b1c0ee417984f60afc12e82dd05b241620b1d04f1405028681980a102c631540e08aad153e2aa454a82d709521d543638111186e05e44f641c1899a0f9c0fd4163814240cc0b181db153d05e68288a6082c7028481983e7038a3d244f68817152902860138163014231540bc903303ca0f9c06c847d038207d40dac1b5180907d61fe89eb08da0c241e8827883cb058c0508c5502f20716259909282f340cc128817913de414480c8a6282f340cc36189948143315401390330c3e2a3c30f846107de40cc0508a8682c740cc4c88a89027241c4548402f82f200ba0adc153206900e64ee82bf03ea07944f380391392087c76389d902b6166c5cd89e308fa05a482181c5079a23f40b189de83cb27740f288fd04ce00e44e4821f0c7603242ca8f3083cb00e462a89c8807300e44b0414388f60f8c0a1403993ba087c1b289e30072279c31d836103ca278201cc03913b50d9639f89da83cb19dc10f4039898a0ae416a821f0e7e079410589e30d7e053c744855b0bb200e442789e086c30ff44ed81471e350d7e749904e81df330c68480ef1a4d0cb65bb8b0b02da2e2a172c273207d084617286eb01a507b6104830504d63b840f641a597ee40b478e4157802208fa017c2cb209e0ca42b4873b005e3a340ab81a304220692193c1d70b6216cc73f401180221c3a18fc011142505f6008817c809f004402740278022009a0bac01102e90c560088a5c86230044571430b80222d22183c01116790c16008894285f3004449842f380222992178c011132d0bae008894c85cb004454c42e18022280216ec01115b50b060088ad4857b004457c42bb8022256215bc01114a90ab600889be8557004457742a980222aaa153c01115010a4e0088af2852300444ea428f802228da146c01114990a2e008891c851300444db427b80222ba2135c0111275095600889a0849f0044563424d80222af2124c01112d9091e00889bc847700444934237802229c2115c011143d089e0088a7a843f00444f2421d8022282210dc011141d085600889fa842700444854209802223e2102c01113e108060088aa283df004457b41ed802225720f0c011158507760088aa6805b00b461041db87ce3d220a1c4c50285076673c8e5306763992082ccc9020a37ea00fc6130c2a007a0e7cc5917fd07260368276838b0f4474a40e79ca61bd473e401d885a007400140e58022039a016c3150059038e6ea8dff06a237da059c0e501c60714059834f1c9d07161ad88f481f70044574895504b62a9a030c01100c1011616982c503dd005e1f9841d1f35004602280fb0022005c1b288b501f5005e00b8981168623ba07dc017133a0046022801101f6003a0dfc26704c624920ddc5d9051103d603b837101af04d409c8a0480e30fbc06b4045802e01c407a804480e32264022c011002e06ec7638c55002e011400880fb00e227120ddc97b01f625ca038c011002e01c44ca4045808a25ca0dac6850e8e2cda0d8c2e1154a0b6456b413384de086a050c4c10141038e22d80e281a704cc54640b5816a034a057c47705f1028e0af80a2806b00d405741ab9d8e23fa0cfc2d305ae27ca0adc25d02b501be0378c4c815b3fa4056866f0c020e120c9c3431cc1061e7198e7b0b5e39da0bdc50f0a1617aa0adc26313b101160228017133901160228133802e2632022c13318aa0112099c017051e268a02dc4311bc9011600b804500b62d9c476405b802e01144c682d307c2136c0088ec900b504560bd8151043e067c116822b0d65042e1048248809f013c129810b157a2dac566410b84da013c129826f058a187439d87470d8e056c53d8aa315ee08dc56a40e581c6039206ac0d50265030e06485f11635013e62a81f903da061c137826d009e045408c80ed03c2064c08580c3036239bc0d58ceb06aa11e47ff8e4a8327064c0da40e38376038c05941bb86960d5c1ac8cd6809f07e402741b99be6330c0b98d4e809f09bc02741b79a9634e40b88ca0832333a464d834519b9039666a8ce6809f013c12980e4818729fc3de8ae8809f061c0f081ed03ee013c08980c30c1606446fe8cc306ba37ca061c1b7018606e415683af1bfa330c1a48de0837305d40b38d74836f0cd40c8cd271bfa367c6618d091b5e06447d041b582ea059c6bf8d7d195e363c0da81918a5e403a027c1f703da07840c380ed009e17fc30585f51c12064406183d10355064619a810b02ea059c6bf8d7d195e364c6c781b50a664332027c1f7004e061c0c880c3032606c46758e6f03560d241aa860508f2397c725804f0c8a361c0b68d5e8363) (ReplayFast.packedGroup 6 0x13143918595011a05446b5806f1db103360bf80b91d8e291c01380b704a6164c575808d17221a247488f1d156d02de05c83d901da019453a850d01560b2477782651d2a1cec3a187130b2a3a3433686e3052a13241bf810702062fdc00780cb071a122c1e583c7034610e40b88df2813f411c25980b9019a02dc14e9023014a2bac4a38c07153a3b1c523808d175a027a05bd047019a02e45758947016e3a9406580e905062a7205bc0b9208e03345758065128e12cc0bf8a470502382c54e850d04060b3431b80b7042e0ad40cb80bd173a04a40e9801a819b12cc822845b02fe02e430884cb018a251c27d83330c6a16a41da83a90bb2009c54e8739095e291c1f6843b019a05340074075814a1d2c7f88074819f120c211405180a2251a064c1cf148d03060b78026817702ec124825502760ab205dc31f0176085204fd037001d026e501809f14220b5c060809a813f030448382bf0436099c04f89d10202165482140c1811a0afc06080eb142103061688b5d203209744ef905f13d502e65b18b690119027e16a809b853e241a046c2dd01362b3c05c8a3d134e023456c8f050d8a1a2453690510eae27fa046cacf017228f416a82dd0182027c56e808d047e2a4a060c09b07ce0b7205cc05101372b3c15f893f05ba026c265863b04ce0a1a04dc09b053d027e51e84c5134e0b7416b82bf013e2dbc177815d0b922b6435f85d908fa3a3464880cb0b2a03f204fca3d098a053c105409b85a20b5c56e4097860a084c17582d104420baa033c4b30e96065c5e78067035d025615f82c9044d022602e869d0091021617380950215020e77082c080c30e340d240578322087c0c9822319bd01262a98fa6806300240188be909a60f2c10790368063002423e8009006206a401fcd21092a0c94822403180620b0c01884d302b20f2a01dc0f501ae27da018c009012e3b1c00484d3035a3a9404d802906d600ec01f81990a1a00c201fc00909a606b475283cd013600a41b58ec7011100ee00480490546134c0d68ea506d6015c004802903020eac0418301008200fc269803b09e212bc22580ce807700240c083ab01060104269803b0bf2027a02bc1810012012415184d3035a3a941d580830052018404290970d06015c66440858302002402482a309a606b475283ab010600a41b580610852009c30480ad04ea012c0924031879a02240cc803104e23702030c049054600240c080f11d4a0eac7a4405985fe012c74b404980123a9400480ff08fa03241f183e7079a3e940af80610562134c0c0842901be03a404283ab017203c4024803b0182038c0a380270bde17e40568edf02620162071c0e90111030604485f90082027e0ec862f1bc901260c0800905620eac07883e701be02e40af808501d211f41f183cd02c2134c21484f1095e112c0248edb025a142c28a8235062e027c04480ad03c60302044c0891256255c0e1894681130a146138a0280930f8c1f3804907c60f9c1808041011200fc02080cf804e000c0fe85ff041a038c23685bb03ca0d141a88dca811303ec0fb85ff0625012609a8027028e033c04480491a8e35442cd81d4826b009c0a38609024b0494098c07f0296351c1a383491ac1049630480ad1dbe17fc02c40ff9f4a002404d8ea480af015c732835d1cd1015e1a3805681f725446138a0c81e312c479a40c9812e0022061c25f04ce2a7a060cbcf1fa501860308fef00120f8c03240b9896606645a2409b8012060458d80c9088e112c79983ab09e20c3a030c18100c20ad204bc4ff2121020e276843c80c3002426981ad08fa3ae405c4059996632fc6628cbb198214cc7fb40499b5a05dc6a0403b9f5e13e2006c24d05561bac1604009808a039400680830b2a0024133836703c20afc5ad40098092011407280830b3a422400682670bce002407684d308520cd4195847f055e063475c8f89092a03041ba852900760b3428682711c6a0c8c715403b85d2060409e819b06e6026a004c04500120ba40724009808a134c004803d0096016401d832b05ee3ae403085790c7a0304061403b812e00ec12381e104f609fc15e409780b20024025803d01e202cc04b80ac81e3016407d804500c203c480240fb808a01842698eb90536039204bc4d307623a6202cc4d31d3211fc004804b007a00ec098804509a603a40d68445012e016411280e4812f03b40f0827b057a03ec16e8ea30572173c04b40098076002407f403b809211e42698141027e021425a803b0d2d03861788211055101260228ec700920854069824d01c20b2c1698a2c8093009c7638049001a046e18386fe80933b1c02440e181a6096c12640bb826e093a022c02305d609ac763804505f102d609c82e4801b0b04006821d0046023e61382ea801b008c175824d05120394308800d0dd60aaa024c23d0439008e7638023014214340278dc080473b1c62a80490046023c0708026804701241378ec7004e0384126821d209e0b1409a87450cae06243e380a501b202d4011408f840207bc14981250439012602480bb04de036405a87c70047046c0478022809314fc24980bb03be09bc06c804881c3038411ec2bf0f3a0812070c2bf0c3a0ca43a381350d8e15bc069402f85960384262802e82b72b9454e8a03148e04dc16f8ae71406130c0ad4223843e0d04676421f8322)))) (q (q (ReplayFast.packedGroup 6 0x1c627881ea809f0404279810c8057013c26483e703f600ac03880c715da009c55d86eb15a5031e063802b00e2094c1208b5c81b3023c08986831ced01c6038804f1eba09bc286804f07ce036424a814b009e0f9c03881031eae0cac087811a81b309bc63140d598ce023c63b407188fa013a01dcde9036e03142228dde80730354677402b81b209b4129802700e2013c137808102a610a401d83e7099207ec015803913d2063c505403b804e031c0c68167028e00ec69c40d9809e0364305904681ab031473140819e0a0afc74686bf1f2500ae013803b02a6130c81a84ad05c60b6c33f80810dd200ac5684081804e09bc4fb8a69157e0b1c0c68ab515723bcc7c08c0080e301c401380c7009e02044e5861f20d60352040c25302c22dac0b08027018e09bc0408a191442187c0c680d48103009c063819101aa187c0408a3083230c740274161809e031c0c8831d01a901c6063816101aa009c23080c704de064460286850e8e01c475a8a188323009c063861f14650586027848302c106360b1804e831301847af817683032f0c5d9802f029905de0bb81810192034c677418199c602b4731417799e639dc0668e6682c312c47ae804e823b04746718cef0166336208ec11d1ca20334721411d805e02e4731411381c6037c72840d9a0f6013a063c04f07ce044c0b0804f01b21f1c0488159023a09bc3e48b2b018d044e089804f1eaa121c0b0c26f0a1a052a09ec13d197902ee37a80bb029702346f540ef9cda397c7f08d86817703443418161198202ec07784f302c2034466440ef82c203447ff86f501760f9c0a58177076203ba0bbc0d102d332fc0648cba82c302ec04d83e702950536660814d197d04966ec8e0301c237ba08ccfff01a2048208ac11509e2049408c4101820205846e880b11bbd058607080bf1b95057e613815a82bb0a24100824d0a460a4a0adc2e1043a08543dd86c11d222cdc10e41019bb6373405b8de881ff040407f80b701d6389a0acc47b0205055e67a80eb19b505360758cb8828333c467a80c919c904fe65d80b3197104f66f480f51b9904d609a8cb9198202dc65d413b84ca099c113413984be27a209bc26704be080209ac1351ba202e46ef413581a603d46e5408780820c6c068850b010d046e2f880568233374408d8df08227013c25984cd0232044c34b41318906131c25884f90bfe3a5a096ca4901aa246c14f82d1147d0356524812d143a098c06a8b6b14ad035615b80d5032a28a206ac2b7037a002431d81310b2a00842f283e701a904c652482b7037a02340b4412d946a0adc82889d3149228fc16886ff12f104ae0089018825312ac114410d821a377c6f880b31ba1049609280e101d6379a092cdcf00ee373208dc00d1bd104566fd8dd901d6380a086c10d019203ac6e5410d9bba02dc6e7410b839640a2081d02907c60bea080ce251c5202cc71840ff9c46032471040fd8012039207dc01d001d00be1a9802e81eb0d5401740eb86a200ba074c3df005d038e1a7802e81c30d3401740df86b200ba06bc467005d034e1a4802e819b0d1c01740c9868a00ba062c343005d02fe1a0802e817b0cfc01740b9867a00ba05bc33b005d02ce19c802e81630cdc01740ad86ba00ba047c35b005d01de1ab802e80bb00ec03b404980ba012203fca9b0361008e259874b007a1c7a006c34b005d0026319800900460034019807f184e0a5c148407f804600cc006908904ce009c14c81a1031a00bc1f583df00fe36ec0fb8cbc801b0a240068233043a008c04740a9801a0a22011d0890152179c01180d305e2038408d81090409008e011815701530804144824d058a008c14682df0bce0b04006827302a20fcc084818d043a00bc08a8759038a0d7476a40a588da00ba04fc1a720fd007600e8890813701fc0174099864e38d40eb85ad1c6d025e059838b005d02361e8802e811737046f585b31bf9021e03683a701e209da02fc02f00be3762041c16702ea360202bc38900ae00ba03ac24d0526020c0f74061815a00ba028c309005d00ce13582eb041200cc13f82ba80670bac13582b900660a2c5b190b080670144019809703da0bd40074051812e0264019c23b05d600cc362828a80673b1c11d82eb0d9e0be2017c0b900a2251c0198ae704f600bc36a8aea80a302e413d802f15d600cc57380ed018a1cc2019c429017209ec0178aeb099600cc04d808d0c76014452380c910ba251c344867d016229d41f3905f072e056c4d84051817200bc575805118aa251a028c0b9005e2bac174803301360b2c13d810d01521a043368ec7153a02fc1b6402f817200cc0178947184e026a017c0ed017200bc0288a46805f06740768033013602e452382e3005d00ce05c827b00ca12cc05c8033153a018412b8a75059a01d45238637032e029405e8c0701160ba45754075817200cc54e806104ae29d412f83d90ef208c2030c0b900662a744a3905114ea14341648eef0e860f9c83d86a700ea41d2019c09f01723b1c5238061128e414453a850d05920f9c83d80331bd638142d686071bf901be1f98582806702e42ca85a900662baa030c17f01723b1c5238027016e13241668065096618dc0cb80a5017a01bc043812b156e0184257406f896605fc05c8ec7148e009c05b82cd032e0f6406682690172291c2c98aeb05c6) (q (ReplayFast.packedGroup 6 0x40607e83a7002103be04780ad06422f2c6368e1b1b3639cc07783bd004a159469986931ce21a7432740fb804e11147f881da81eb374c013808f015a2f2c63d8e6d01ea0e9c0788645037103d663d8bcb01fa0e9c08b84110371031e6f880bf1bcd026607e809900d600ac0a88118813301ac0cd80dc80eb3a0c74285af1c7101ce18b87290636030409887c88033053400c80f5015a373a02cc12102a639e407a8e52802300442578075015d01360808e53018e33c2018c1dd004d008e1b183030016008a00cc05902990036018809900e602a40268019001a11542f8810c801b03a411a9025001a01cc04c8031015217ac07d403181320034026823501d201a4049800b0f922f9c7638f470061026603980a30152003404c804d003208d42868065076201b40e483a7006e01c41cc808d80da109c1d780a90bfe07dc0f3812900c214644f68c27125901ce026823500e604bc00c819680e7006408186070392013a026c08d009a02a408386070dea04f2026c609009a025c0ca86f4809b17d400185ff0c12003411a8065014601340399027029a016405680f502c101666f8802f1ba1013602681890dea016400780f91be210ac6ef40f982d202b40698ddc80e703040878cff030204c437a400d80d600ac11a800d033a03e4081827700da01cc08f40f981fa0664099811502e217c422980f8833b08d400681991fc2066e09981978c120452006c199001a181c027400d8332065c0064199808e3d7a0cbcfc502f501c609580f305f90036006807081f300ac7cc80f9023d0656079812e8327035c007417d81fa03cc05740b1811a39b2006c00d00ee02c2006c17d017a0034720417d82fa39220c8c0eb1cd1063e0c780b301d635720c7cd5b0192356205bc0b7016639e20c6c0c91cad05f60598e5c816301c406480eb1c7901be09580f300dd01c60388e471c7e02fc727407180e2396c05b8e6a80e302c40708e60802301c4008404f809e004208ac115002104c6098801082b30564008403f807e0042085c10b0021021e0438010819f033c0084023804600420bdcf330021016602c801081e303c4008406780ce00420bccd1f002105d61cb801082c7058c0084143828600420b8c1f5002105ae0bc8010805300a400841678f0200420b2c27500210586130801080430084008415f8d9200420aec59f0021056e3c1801082af1d84008415585fe00420a8c2b30021052e21c8010829319dc008413fa062004209dd073002104de368801082673d74008412f9df20042096c58f002104ae2638010824f139c008411b88ea0042083c4830021040e23e801081fb132400840f389620042076c3e3002103a631d801081bb13f400840af89f20042054c4f30021028e2788010814313b4008409989d6004204ac4b3002102166ed80771bbd020e05e80c91bd1020606f8e7680fb121c00840758022121c032406b87ce0042031c63900c62fcc658406382e605c469e4061875e1f6a02ac01120a20b3403584b3038e018402a8be700d2049c049903b10360f8c19580810cc62ccc7fc8c0a80ab004403081c720a204bc0a4805480c300440e39051096601841b18ef880c30044035905102ce003c10182690f2e071c16684b303e2302c030871d02f60072030c011049640a4847405580220b34829404d870e0182022c637002100ce026801180ea0044031803320be002402281c100aa1c2c03e8063002202a4019407d804e01140ad80a3015d0156022816702ea018c019802b1ad50046637805500c600cc008802700fa011401585a902d63e34286809907ca00247ad85f302fa05d46c5405581420154022800900c6020c019405581420212008c07500120044022809502550046022809500220154013822b05e60a9c42c837e812b018c0198055012a0114041c02b0a1a020a04ad08900e9015603a8027008a0284131822b012a01542619089054d021631e80e880fb07a4042860900fa1824042804500c600cc015876301ba056c827873b1d1a03b4100828d058237246da822d02960a22076c0450022088206ec53703e603b2042c7630a6e018c0198075010a1c7406e408580c600cc0158f9d05420212076c0630066162410381328173040c65f8ddd0172373a057c15d051902a6645828902360a4a02ac0450456015411b405783fe3b0c02b407d814203a203ac0ed004e011414681ef098a0b040a880af049a02a403a816500fa1764084815a81db02bc38540e980c600cc0158dc881cb1ccc0038666815f04fc022c0630089011e0158041008d018e01380af033a018a057c0ed01fa003c797828d0582055403a8ec704020b6409b824d058a3c74821873b0b2a1ac40dd8b1a80c703b403180e4810312d405740638066057c004800f0066009c0408267026e04ec08d82cd00c615ac2e28f8c8103009c004800f01d202041b3828e81d30024007828d049a0b0442e80f30d1102ae4a480e90156301c7638a9e81d325240748265025a13144d9809b0156041c3348e8d1de62b420a9c0ad005e395a090c15719e1035606a812118d602b458f412181be01dc59340d581aa2c8a023c0470241052e16d892e828305046788683020104fe18883150519046e155861f0499043e2248cfe820704fc01780cd1b95040608080cd005e3912080cce50166336a063c0b91cc9) (ReplayFast.packedGroup 6 0x3eec0c3400b81fa000c0008011015e04ec7a18f8f009d001e001800100220082001c02b0006000400f8023002200641b1800b000e1cac0174007805601b4213801f06c607dc001802301fa17fc05180cf000d008e0158003001e007c0008011004e035c0118025801a37ca011c065002200bc6418f7500c5007e01580110002007c04b8003022e009c07e8175001e035c00680b0803f00ac00180110392003c013823501ae02c2001c0010006007c0fb801101ba0034045401f8022000c00080d5012e007c01186f50009008e07980651e69007e001801102d5005e015802d11ed000e00180171eea00ba00bc01700020044001860f003e1504039401f8022016200bc0010022000c30783af03ee00ac018853b00e9000e01583b10662000400885f50bfe028c032801700060734011808c802f00440848016800704ac1d38037004e0cbc00c81650006192c05d8b77021d000e1bd80c08003000c0008026800700ac0fe86090022000c007802701360112001c609002203742bd8577003e07cc0fe86090c0617e4013802f0022026c0018b0b19e233f466680a50b7600d4655901b02aa01340a38095021d000630480250022000406e4025805607f43048011004a003c022c0d719e10096095857b0c120094304801101ba00240fe81f903d2180c0aa80051f8a01140a0404785c6050a015c05b00d600440158ebd0122016a015c06b002205e402d80fd025a011c776802b06d204dc0bd80db1e8500ae035804700b603f40968eed0a723fe4008802b023e036c02b402f80e201bc033804b005e07dc0f881e700be0ebc03683031c0636d46e48da31c1e08bc686407183fa012a037c04b00ce07f4092406780960104008817d0631012e008804a80c703ec307404b820a009a017c0631b1203b401780111b1900be0178d9100c636245cf8ba101d603240568d831b0a021c658402f80c63624017838106fa360c0088d8d0166012c6c2402f8022018c6c480ed19622e7c5d08d8d005e03346c18d850d060394079830c80c700441e680dc809701ac6c6804b039a360c07581fd1b21012e6c68cb1005e02b46c18d912036018c013404980220184024802706320104025824502dd0186008810c80b7004404c4053828a109a024c0fd027d00f6008810a804303e46608df1019a377a000c06b00f600140fc857b0e3a0034008802103d200040318729007a02e2000c001001a011405c86830cce01bc3e4404580d600f61d88061031601fc3858928804317e4010402d805a242201dc067007a0c048478f6a80730344018c11b00e100b64a4895b0ece24e200ac0151cca06447224015816e005200dc01b0106031a00dc0851bb900560c68e52802705e4008c0110c16183403e8103020e004c6f78e0301c2023c6ec81d11991004e008860b0c1a01f46f78e03017e3792008c107020601f400a803b0142004400d802d042e409411a804504ee051400980310071006e00a807d020e040c01d850d00090046081807d002a00440098277075e182c306823500e9004603e80a1002a041c081803b024e001c0088101075e182c30683fb0a1e14742c48074802306140bf81830062051400d4007874e002c0038f6d0002004201dc0a100d607dc0e483630a2e002c10c803987f6040200ac0390bf6000c035860b02060054007403980d6183403e8103020e00e409a87c9063100e603e81030f41005602d8d7a800b001400a8039018a37aa002c0051bc100e600280150076338c67580bd0072181c67d403b802a001401d8ce319d602fc679403b8076023c0628e66807739bc0698e5e802b0054016c0a91c15005600a8df2804b04fc18b4015800a00540668de0802b01ac0028ce3002a04740bb8cef0c0617e467c8e09004a16ec21f8b3b1996012c07a40259c120574215800e802b02a467d40059986382c002802f002a02a46f94015998600140718dea800b00540028c85187214e4053400580ee00545e5802d074e374c07d8025065e03c40a580050d06046408780a30c1d00965e580fb1dbe0ec41d78079022e039408a8024800b2f2c07d8edf07620e9c078814b1ffe19143418e771a22359c70b8d351d02363c09181730366014c13e8004805b00b403b8e4b022600543068e54805b03f403b8015179600b402480f10c8a1a0c73780df01b200ec01340499796045c07280f31cde12bc06f840d1ced00b676f8077002a0ee41db802d00f2045c0728e6f01be39dc2098ff1004b385c69a8e7f1c3a3a046b380491d3e0092016c49700ee0054197802d1fc2046c7f880270d06359c0b68d8e805b2f2c01680811cdd00b6341901b005901de00a8bcb19b233cc5948539062e0c6c07980070e663cd408d83a7025d00565e580ef19b22ca40448cef00ee33ac00a8cf901f71bf407e83a7081d00560448cef00ee33ac04c8b29179603ec70483ad1eea32bc76f8ccb074e046408b8411001e32a406b801482330e9c7ba80f10183191406040fb8b760224677807719d62ca45e58edf199603ec1fe80351952045607e83a7082103ee76f8ccb011233bc32280f59952100c01a408981f601e46678b2917963b7c7f88117199632a40798413081a03f41de8cf9095e327c01283b70d26022467b40ef9796023c6e9802701ea03ec03c8edf1fe2045c0798413081a04046af816d01dd))) (q (q (ReplayFast.packedGroup 4 0x5e01580150982009c001904f05961cec6148e8d125213a47638916802b00ac0018011129e03a40af802b0006241449e82cb02c6252449b80b511e5000e0018026800f1ce45fd83b50025000e001802b166e1d1c36382bf171a3ee448a40038056001c00a8011002e242404a8002802f2cdc3a286570d22006200ac02b002a006400b8900803300ac59b87470d8e044449a401580562cdc3a28657002a1a4400b81631219000e0018156802b2cdc3a386c7057e0b5c3b382ed04ba005400bc0fd01e6000c09f4015805606aa003c1b5000e00ac59b87470d8e0afc5c689028017011c0074007812a0ff4008803300a202940b28dce800700cc015800d00760012000c0110002000c00d802b00060004008800b000e07dc0f3802701ae02940078031002e03fc00a8018802f00ac003800b004e035c01c800e802b00ac06b800f00620294004801101fe005400b80ab14ee0154029805d031d005e0158031002206fc1338055002d006601580c3125a09744a440158056256c1338af0801300ac0048193004d002e00880030002008401580110002000c0058015003201040498069007e003c00e85f500910066000800300c100560ad802b211e0104030400b800e000c0008011001603cc05180d10029002e00880010006001c0fb800b00c2) (ReplayFast.packedGroup 3 0x9c00183d901ee003c7638005005600340798095140a273c0088017014a1184005400f80060f6407b8621001a025400740179bf6028c6f3401581fa000c38582cf033e010c74c400f800a000c50589e90272418c16289f6801b00cc0004005984e000e0158003004e005c00780191292004400a80a500a2039c00680050072394200ac0fd0056005c0078011002a000c01980ed00520564195803d092a03742ca80cb089e053c2f8809f013a090c48b401981fa00ac00b800f01e6052408d8167001a0bf400240178056000c00b8905003202540194019802200ac01380d70006006400b8904803303f404a8025015d)) (q (ReplayFast.packedGroup 1 0xc13383d9000e000438582d50471000600980ed0001001e76380070029001600183d90016003400280110026005c0768008800b02540028a0a8017) (ReplayFast.packedGroup 0 0x2c0068095000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23870 : (runProg 6 (evenMask 217) (s23870,get4 s23870 0) p23870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h64 h80 h84 h92 h102 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s23870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4188,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R Z5133 u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2151,Z6422,Z2151,Z2151⟩,⟨(R u124 Z3092 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4451 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨Z2279,Z6645,Z2279,Z2279⟩,⟨Z3455,(R Z7834 u54 54),Z3455,Z3455⟩⟩,⟨⟨Z372,(R Z4755 u90 90),Z372,Z372⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5958,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3758⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4953 u76 76) u90 90),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1863,Z6194,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z7338 u54 54),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4230,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,Z5221,Z1145,Z1145⟩,⟨Z2185,Z6478,Z2185,Z2185⟩,⟨Z3211,Z7643,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z233 65),(R Z4515 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1487 93),(R Z5536 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3501⟩,⟨⟨(R Z405 u80 80),Z4799,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1765,Z6000,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3823⟩,⟨⟨(R Z746 u16 16),(R (R Z4986 u76 76) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R Z6292 u64 64),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u103 Z2829 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R (R Z4072 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4346,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1184,(R Z5252 u91 91),Z1184,Z1184⟩,⟨Z2222,Z6560,Z2222,Z2222⟩,⟨Z3318,Z7735,Z3318,Z3318⟩⟩,⟨⟨(R Z295 u102 102),Z4564,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1505 29),(R Z5610 u90 90),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3615⟩,⟨⟨Z503,(R Z4843 u91 91),Z503,Z503⟩,⟨Z1824,Z6054,Z1824,Z1824⟩,⟨(R u113 Z2556 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5041 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2024 103),(R (R Z6320 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2927 113),(R (R (R Z7429 u16 16) u54 54) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4384,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1215,Z5424,Z1215,Z1215⟩,⟨Z2246,Z6596,Z2246,Z2246⟩,⟨Z3359,Z7776,Z3359,Z3359⟩⟩,⟨⟨(R u103 Z342 103),Z4691,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1568 29),(R Z5697 u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6850,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3672⟩,⟨⟨Z556,(R Z4906 u76 76),Z556,Z556⟩,⟨Z1840,Z6132,Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z7272,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3980⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),Z5095,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u56 Z2050 56),Z6350,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3026 124),(R (R (R Z7456 u16 16) u54 54) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4147 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4203 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R Z5143 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2158 u46 46),Z6444,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (R (R Z7481 u16 16) u54 54) u80 80),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4470 u91 91) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1383 u28 28),(R (R Z5510 u90 90) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2302 45),Z6662,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3462⟩,⟨⟨Z380,Z4761,Z380,Z380⟩,⟨(R u38 Z1723 38),Z5968,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2505 49),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3762⟩,⟨⟨(R Z692 u16 16),(R Z4959 u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1869,Z6218,Z1869,Z1869⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7376 u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,Z4047⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4235,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,Z5228,Z1149,Z1149⟩,⟨Z2189,(R Z6490 u64 64),Z2189,Z2189⟩,⟨(R Z3237 u61 61),Z7654,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4528 u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u93 Z1492 93),Z5566,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z6759 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3536⟩,⟨⟨(R u65 Z440 65),(R Z4815 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1789,(R Z6012 u54 54),Z1789,Z1789⟩,⟨Z2522,(R (R Z7078 u16 16) u80 80),Z2522,Z2522⟩,Z3830⟩,⟨⟨Z767,(R (R Z4995 u76 76) u91 91),Z767,Z767⟩,⟨(R u103 Z2006 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2833 103),(R (R Z7414 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R Z4077 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,(R Z5261 u96 96),Z1196,Z1196⟩,⟨Z2230,Z6570,Z2230,Z2230⟩,⟨Z3323,Z7742,Z3323,Z3323⟩⟩,⟨⟨(R Z299 u102 102),Z4587,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5638 u90 90),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3620⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4852 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1828,Z6070,Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3880⟩,⟨⟨(R Z934 u90 90),Z5058,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u103 Z2028 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2942,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2942,Z2942⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4418,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1228 84),(R (R Z5432 u90 90) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2253,Z6604,Z2253,Z2253⟩,⟨Z3392,(R Z7786 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u103 Z346 103),(R Z4734 u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1595 93),(R Z5712 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2467,Z6857,Z2467,Z2467⟩,Z3710⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4911 u76 76),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1848,Z6140,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R Z7291 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3990⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z5104 u96 96),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z2074,Z6366,Z2074,Z2074⟩,⟨(R u124 Z3033 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4209 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u54 54),Z5156,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2171,Z6458,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7486 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4476 u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1471 29),(R (R Z5521 u91 91) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6690,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3467⟩,⟨⟨Z386,Z4770,Z386,Z386⟩,⟨Z1752,Z5976,Z1752,Z1752⟩,⟨(R u113 Z2509 113),(R Z7022 u54 54),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3771⟩,⟨⟨Z715,(R (R Z4968 u76 76) u96 96),Z715,Z715⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6246,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7387 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,(R (R Z5235 u90 90) u91 91),Z1158,Z1158⟩,⟨Z2209,Z6540,Z2209,Z2209⟩,⟨Z3255,Z7667,Z3255,Z3255⟩⟩,⟨⟨(R u38 Z267 38),(R Z4534 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u93 Z1497 93),Z5576,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z6778 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3572⟩,⟨⟨Z459,Z4821,Z459,Z459⟩,⟨(R u103 Z1809 103),Z6024,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2530 49),(R Z7117 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3854⟩,⟨⟨Z776,(R (R Z5002 u76 76) u96 96),Z776,Z776⟩,⟨(R u103 Z2010 103),(R (R Z6309 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2850 56),(R (R Z7419 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩,(R Z4083 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4374 u91 91),Z88,Z88⟩,⟨Z1200,Z5272,Z1200,Z1200⟩,⟨Z2237,Z6578,Z2237,Z2237⟩,⟨Z3331,(R Z7749 u54 54),Z3331,Z3331⟩⟩,⟨⟨(R Z323 u39 39),Z4656,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1554 29),(R (R Z5656 u91 91) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6839,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3642⟩,⟨⟨Z518,Z4861,Z518,Z518⟩,⟨Z1832,Z6088,Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3884⟩,⟨⟨(R Z960 u20 20),Z5063,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u56 (R u38 Z2042 38) 56),(R (R Z6336 u16 16) u80 80),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R Z2970 u60 60),(R (R Z7447 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4131⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4426 u90 90) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5449 u91 91),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R Z2266 u60 60),Z6616,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3403,(R Z7808 u54 54),Z3403,Z3403⟩⟩,⟨⟨Z356,(R (R Z4739 u76 76) u91 91),Z356,Z356⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5737 u96 96),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2475,(R Z6868 u64 64),Z2475,Z2475⟩,Z3719⟩,⟨⟨Z574,(R Z4923 u76 76),Z574,Z574⟩,⟨Z1852,Z6154,Z1852,Z1852⟩,⟨Z2628,(R (R Z7300 u16 16) u80 80),Z2628,Z2628⟩,(R Z4006 u96 96)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),Z5110,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u45 Z2095 45),Z6386,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3083 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4215,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,(R Z5209 u90 90),Z1140,Z1140⟩,⟨Z2180,Z6466,Z2180,Z2180⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z7577 u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4492 u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1478 29),(R Z5527 u91 91),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2316 109),(R Z6700 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3495⟩,⟨⟨Z395,Z4774,Z395,Z395⟩,⟨(R Z1760 u102 102),Z5992,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2513 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3797⟩,⟨⟨(R Z721 u80 80),(R Z4978 u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u38 Z1931 38),Z6266,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u56 Z2794 56),(R (R Z7402 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩,(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4327 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1172,(R Z5246 u90 90),Z1172,Z1172⟩,⟨Z2217,(R Z6552 u54 54),Z2217,Z2217⟩,⟨Z3263,(R (R Z7681 u54 54) u64 64),Z3263,Z3263⟩⟩,⟨⟨Z285,(R Z4550 u96 96),Z285,Z285⟩,⟨(R u29 Z1501 29),(R (R Z5601 u90 90) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R (R Z6783 u16 16) u80 80),Z2382,Z2382⟩,Z3591⟩,⟨⟨Z475,(R Z4831 u90 90),Z475,Z475⟩,⟨Z1820,(R (R Z6042 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5011 u76 76) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2016 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R Z7425 u16 16) u80 80),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩,(R Z4099 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4380 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 Z1205 56),Z5298,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2241,Z6590,Z2241,Z2241⟩,⟨Z3339,(R (R Z7762 u54 54) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u103 Z335 103),Z4674,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1564 29),(R Z5666 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),(R Z6843 u54 54),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3649⟩,⟨⟨Z525,Z4884,Z525,Z525⟩,⟨Z1836,Z6114,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z7248,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u84 Z1016 84),Z5088,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u56 (R u38 Z2046 38) 56),(R (R Z6344 u16 16) u80 80),(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨Z2999,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2999,Z2999⟩,(R Z4138 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4431 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1316,(R Z5458 u96 96),Z1316,Z1316⟩,⟨(R u124 Z2271 124),(R Z6633 u54 54),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3434,(R Z7822 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z363,(R Z4746 u76 76),Z363,Z363⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5769,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2484 u80 80),(R Z6875 u54 54),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3733⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4930 u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1857,Z6178,Z1857,Z1857⟩,⟨(R u124 Z2668 124),(R (R Z7305 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4012⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R Z5117 u90 90),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u109 Z2128 109),Z6410,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z7472 u16 16) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4194,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1070 93),(R Z5138 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2152,Z6424,Z2152,Z2152⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4452 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1378,Z5498,Z1378,Z1378⟩,⟨(R u124 Z2280 124),(R Z6650 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3456,(R (R Z7836 u54 54) u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z377 u16 16),(R Z4756 u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5960,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3759⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4954 u76 76) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1865,Z6198,Z1865,Z1865⟩,⟨(R u113 Z2713 113),(R Z7361 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4231,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R Z5222 u90 90),Z1146,Z1146⟩,⟨Z2186,Z6480,Z2186,Z2186⟩,⟨(R (R Z3233 u61 61) u64 64),Z7645,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z244,(R Z4516 u96 96),Z244,Z244⟩,⟨(R u93 Z1488 93),(R Z5537 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6754,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3505⟩,⟨⟨(R u1 Z408 1),(R Z4802 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1786 u39 39),Z6002,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2518 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3826⟩,⟨⟨(R Z747 u16 16),(R (R Z4990 u76 76) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R Z6294 u16 16) u80 80),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u103 Z2830 103),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R (R Z4073 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4347,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,(R Z5253 u91 91),Z1190,Z1190⟩,⟨Z2223,Z6561,Z2223,Z2223⟩,⟨Z3319,(R Z7736 u54 54),Z3319,Z3319⟩⟩,⟨⟨(R Z296 u102 102),Z4568,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1506 29),(R Z5612 u90 90),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3617⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4844 u91 91),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1825,Z6062,Z1825,Z1825⟩,⟨(R u113 Z2557 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3877⟩,⟨⟨(R Z906 u20 20),(R Z5042 u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z2025 103),(R (R Z6322 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2933 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4399,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u56 Z1216 56),Z5425,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2247,(R Z6598 u64 64),Z2247,Z2247⟩,⟨Z3373,(R Z7777 u54 54),Z3373,Z3373⟩⟩,⟨⟨Z343,Z4706,Z343,Z343⟩,⟨(R u29 Z1569 29),(R Z5701 u91 91),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6851 u54 54),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4907 u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1845,Z6134,Z1845,Z1845⟩,⟨(R u113 Z2612 113),(R Z7273 u54 54),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3982⟩,⟨⟨(R u84 Z1021 84),Z5096,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z2061 103),Z6352,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3028 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4148 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4204 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R Z5147 u96 96),Z1091,Z1091⟩,⟨(R Z2159 u46 46),(R Z6446 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4471 u91 91) u96 96),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u29 Z1468 29),(R Z5514 u90 90),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z6666,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3463⟩,⟨⟨Z382,Z4763,Z382,Z382⟩,⟨(R u38 Z1729 38),(R (R Z5970 u16 16) u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2506 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3763⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4965 u76 76),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1870,(R (R Z6234 u16 16) u80 80),Z1870,Z1870⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7378 u54 54),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4250,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1151,Z5229,Z1151,Z1151⟩,⟨Z2197,Z6534,Z2197,Z2197⟩,⟨Z3242,(R Z7655 u54 54),Z3242,Z3242⟩⟩,⟨⟨(R u38 Z263 38),(R Z4530 u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u93 Z1493 93),Z5567,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z6763 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3540⟩,⟨⟨(R u65 Z441 65),Z4816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u103 Z1796 103),Z6014,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3832⟩,⟨⟨(R Z772 u80 80),(R (R Z4996 u76 76) u91 91),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z2007 103),(R (R Z6301 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2835 u120 120),(R (R Z7415 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4367,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,(R Z5262 u96 96),Z1197,Z1197⟩,⟨Z2231,Z6572,Z2231,Z2231⟩,⟨Z3324,(R Z7743 u54 54),Z3324,Z3324⟩⟩,⟨⟨Z300,Z4588,Z300,Z300⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5642 u90 90),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2411 109),(R Z6801 u54 54),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3632⟩,⟨⟨(R Z510 u90 90),(R Z4853 u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1829,Z6072,Z1829,Z1829⟩,⟨(R u49 Z2577 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3881⟩,⟨⟨Z936,(R Z5060 u90 90),Z936,Z936⟩,⟨(R u103 Z2029 103),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2946,(R (R Z7444 u16 16) u80 80),Z2946,Z2946⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4419,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1230,(R (R Z5443 u91 91) u96 96),Z1230,Z1230⟩,⟨Z2255,Z6606,Z2255,Z2255⟩,⟨Z3393,Z7797,Z3393,Z3393⟩⟩,⟨⟨Z347,(R Z4736 u76 76),Z347,Z347⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5716 u96 96),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2469,(R Z6858 u54 54),Z2469,Z2469⟩,Z3715⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z4914 u76 76),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨Z1849,Z6142,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3994⟩,⟨⟨(R u84 Z1025 84),Z5105,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6368,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3051 u91 91),(R (R (R Z7463 u16 16) u54 54) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4210 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1124,Z5173,Z1124,Z1124⟩,⟨Z2176,Z6460,Z2176,Z2176⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4486 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5522 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6692,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3488⟩,⟨⟨Z389,(R Z4771 u90 90),Z389,Z389⟩,⟨Z1753,Z5978,Z1753,Z1753⟩,⟨(R u113 Z2510 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3773⟩,⟨⟨(R Z718 u80 80),(R Z4972 u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6254,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7389 u54 54),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4318 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1160,(R (R Z5236 u90 90) u96 96),Z1160,Z1160⟩,⟨Z2210,Z6542,Z2210,Z2210⟩,⟨Z3258,(R Z7668 u54 54),Z3258,Z3258⟩⟩,⟨⟨Z268,(R Z4535 u96 96),Z268,Z268⟩,⟨(R u93 Z1498 93),Z5580,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3574⟩,⟨⟨Z466,Z4825,Z466,Z466⟩,⟨Z1815,Z6030,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R Z7147 u54 54),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3855⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5005 u76 76) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2011 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 Z2859 56),(R (R Z7421 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4376 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,Z5276,Z1201,Z1201⟩,⟨Z2238,(R Z6584 u54 54),Z2238,Z2238⟩,⟨Z3333,(R Z7753 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u103 Z330 103),Z4670,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1555 29),(R (R Z5657 u91 91) u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6840,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3644⟩,⟨⟨Z519,Z4862,Z519,Z519⟩,⟨Z1833,Z6104,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3885⟩,⟨⟨(R u84 Z968 84),Z5066,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u38 Z2043 38),(R (R Z6340 u16 16) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u124 Z2975 124),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4427 u90 90) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R Z5453 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2267 u60 60),Z6618,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3417,(R Z7809 u54 54),Z3417,Z3417⟩⟩,⟨⟨Z357,(R (R Z4740 u76 76) u96 96),Z357,Z357⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5738 u96 96),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2478,(R Z6869 u54 54),Z2478,Z2478⟩,Z3722⟩,⟨⟨Z580,(R (R Z4924 u76 76) u90 90),Z580,Z580⟩,⟨Z1854,Z6156,Z1854,Z1854⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7301 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,(R Z4007 u96 96)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),Z5114,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u109 Z2110 109),Z6390,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3084 124),(R (R (R Z7469 u16 16) u54 54) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4216,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,(R Z5211 u96 96),Z1142,Z1142⟩,⟨Z2182,Z6468,Z2182,Z2182⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7607 u54 54),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4494 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5531 u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3496⟩,⟨⟨(R Z400 u80 80),Z4777,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1761 u102 102),Z5994,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2514 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3799⟩,⟨⟨Z722,(R (R (R Z4979 u76 76) u90 90) u91 91),Z722,Z722⟩,⟨(R u38 Z1937 38),Z6270,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u56 Z2796 56),(R (R Z7403 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1180,(R (R Z5247 u91 91) u96 96),Z1180,Z1180⟩,⟨Z2218,Z6554,Z2218,Z2218⟩,⟨(R u124 Z3296 124),(R Z7684 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z287,(R Z4551 u96 96),Z287,Z287⟩,⟨(R u29 Z1502 29),(R (R Z5602 u90 90) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3594⟩,⟨⟨Z478,(R Z4833 u90 90),Z478,Z478⟩,⟨Z1821,Z6046,Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z7175,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5014 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2019 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2895 49),(R (R Z7426 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4381,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1209,Z5302,Z1209,Z1209⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨Z3351,Z7769,Z3351,Z3351⟩⟩,⟨⟨(R u103 Z336 103),Z4675,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1565 29),(R Z5667 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z6847 u64 64),Z2435,Z2435⟩,Z3651⟩,⟨⟨Z531,Z4888,Z531,Z531⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z7251,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z5089 u90 90),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u56 Z2047 56),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3018,(R (R Z7453 u16 16) u80 80),Z3018,Z3018⟩,(R Z4142 u91 91)⟩⟩,⟨⟨⟨Z141,(R Z4442 u90 90),Z141,Z141⟩,⟨Z1325,(R Z5459 u96 96),Z1325,Z1325⟩,⟨Z2273,(R Z6636 u54 54),Z2273,Z2273⟩,⟨Z3451,(R Z7823 u54 54),Z3451,Z3451⟩⟩,⟨⟨Z365,(R Z4750 u76 76),Z365,Z365⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5773,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2485 u80 80),(R (R Z6877 u54 54) u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3735⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4931 u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1859,Z6182,Z1859,Z1859⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z4022⟩,⟨⟨(R u84 Z1034 84),(R Z5122 u90 90),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2133,Z6414,Z2133,Z2133⟩,⟨(R u124 (R u92 Z3088 92) 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4198,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R Z5141 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2156,Z6426,Z2156,Z2156⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (R (R Z7479 u16 16) u54 54) u80 80),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4466 u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1380,Z5502,Z1380,Z1380⟩,⟨(R u124 Z2282 124),(R Z6656 u54 54),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3458,(R (R Z7845 u54 54) u64 64),Z3458,Z3458⟩⟩,⟨⟨(R Z378 u16 16),(R Z4757 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5962,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3760⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4955 u76 76) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1866,Z6202,Z1866,Z1866⟩,⟨(R u113 Z2719 113),(R Z7369 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4032⟩⟩,⟨⟨⟨Z35,Z4232,Z35,Z35⟩,⟨Z1147,(R Z5224 u96 96),Z1147,Z1147⟩,⟨Z2187,Z6484,Z2187,Z2187⟩,⟨(R (R Z3234 u61 61) u64 64),Z7646,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z247,(R Z4526 u96 96),Z247,Z247⟩,⟨(R u93 Z1490 93),(R Z5541 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6755,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3506⟩,⟨⟨Z429,Z4806,Z429,Z429⟩,⟨(R Z1787 u39 39),Z6004,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2519 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3827⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4991 u76 76) u91 91) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R Z6296 u16 16) u80 80),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨Z2831,(R (R Z7411 u16 16) u80 80),Z2831,Z2831⟩,(R (R Z4075 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R Z5257 u91 91),Z1193,Z1193⟩,⟨Z2224,Z6562,Z2224,Z2224⟩,⟨Z3320,(R Z7740 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z297 u102 102),Z4571,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5616 u90 90),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2398 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3618⟩,⟨⟨(R Z507 u76 76),(R Z4848 u91 91),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1826,Z6066,Z1826,Z1826⟩,⟨(R u113 Z2558 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3878⟩,⟨⟨(R Z907 u20 20),(R Z5046 u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z2026 103),(R (R Z6324 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2934 113),(R (R Z7431 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4119 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4402,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 Z1217 56),Z5426,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2249,(R Z6600 u64 64),Z2249,Z2249⟩,⟨Z3382,(R Z7781 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u103 Z344 103),Z4707,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1593 93),(R Z5710 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6855 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R Z560 u76 76),(R (R Z4909 u76 76) u91 91),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1846,Z6136,Z1846,Z1846⟩,⟨(R u113 Z2613 113),(R Z7277 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3983⟩,⟨⟨(R u84 Z1022 84),Z5097,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z2063 103),Z6354,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3030 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4206 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5150,Z1095,Z1095⟩,⟨Z2164,Z6454,Z2164,Z2164⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (R Z7484 u16 16) u80 80),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4472 u91 91) u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1469 29),(R Z5516 u90 90),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),(R Z6676 u54 54),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3464⟩,⟨⟨Z383,Z4767,Z383,Z383⟩,⟨(R u38 Z1730 38),(R (R Z5972 u16 16) u80 80),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2507 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3764⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4966 u76 76) u90 90),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1871,Z6238,Z1871,Z1871⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7382 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4251,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,Z5230,Z1154,Z1154⟩,⟨Z2198,Z6536,Z2198,Z2198⟩,⟨Z3244,(R Z7662 u54 54),Z3244,Z3244⟩⟩,⟨⟨(R u38 Z265 38),(R Z4531 u96 96),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u93 Z1494 93),Z5571,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3564⟩,⟨⟨(R u65 Z446 65),Z4819,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1800,Z6016,Z1800,Z1800⟩,⟨(R u49 Z2525 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3847⟩,⟨⟨(R Z773 u80 80),(R (R Z4997 u76 76) u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z2008 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 Z2846 56),(R (R Z7416 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(R (R Z4079 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4370 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,(R Z5263 u96 96),Z1198,Z1198⟩,⟨Z2235,Z6574,Z2235,Z2235⟩,⟨Z3325,(R Z7747 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z308,Z4652,Z308,Z308⟩,⟨(R u93 Z1534 93),(R Z5646 u90 90),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R Z6805 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4854 u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1830,Z6078,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3882⟩,⟨⟨(R Z957 u20 20),(R Z5061 u91 91),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z2030,(R (R (R Z6332 u16 16) u54 54) u80 80),Z2030,Z2030⟩,⟨(R u62 Z2952 62),(R (R Z7445 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4422 u90 90) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1233 84),(R Z5444 u91 91),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2257,(R Z6612 u54 54),Z2257,Z2257⟩,⟨Z3395,(R Z7798 u54 54),Z3395,Z3395⟩⟩,⟨⟨Z353,(R Z4737 u76 76),Z353,Z353⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5732 u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2472,Z6863,Z2472,Z2472⟩,Z3716⟩,⟨⟨Z567,(R Z4916 u76 76),Z567,Z567⟩,⟨Z1850,Z6144,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z3998 u90 90)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),Z5108,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z2083,Z6374,Z2083,Z2083⟩,⟨(R u124 Z3079 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4211 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,Z5182,Z1135,Z1135⟩,⟨Z2177,Z6462,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z194,(R Z4487 u91 91),Z194,Z194⟩,⟨(R u29 Z1474 29),(R Z5525 u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z6694,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨Z391,(R Z4772 u91 91),Z391,Z391⟩,⟨Z1754,Z5984,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3793⟩,⟨⟨(R Z719 u80 80),(R Z4973 u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6258,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,(R (R Z7391 u54 54) u64 64),Z2787,Z2787⟩,(R Z4055 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4322 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,(R Z5240 u90 90),Z1167,Z1167⟩,⟨Z2211,Z6544,Z2211,Z2211⟩,⟨Z3260,(R Z7673 u54 54),Z3260,Z3260⟩⟩,⟨⟨Z276,(R Z4536 u96 96),Z276,Z276⟩,⟨(R u93 Z1499 93),(R (R (R Z5587 u90 90) u91 91) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3575⟩,⟨⟨Z471,(R (R Z4826 u90 90) u91 91),Z471,Z471⟩,⟨Z1818,Z6034,Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R Z7158 u54 54),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5006 u76 76) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2013 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩,(R Z4094 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4378 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,Z5293,Z1203,Z1203⟩,⟨Z2239,Z6586,Z2239,Z2239⟩,⟨Z3335,(R Z7754 u54 54),Z3335,Z3335⟩⟩,⟨⟨(R u103 Z333 103),Z4671,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1556 29),(R (R Z5658 u91 91) u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6841,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3645⟩,⟨⟨Z522,Z4863,Z522,Z522⟩,⟨Z1834,Z6106,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3886⟩,⟨⟨(R u84 Z972 84),Z5068,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u56 (R u38 Z2044 38) 56),(R (R Z6341 u16 16) u80 80),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u124 Z2986 124),(R (R Z7450 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4135⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4428 u90 90) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),(R Z5454 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2269,Z6620,Z2269,Z2269⟩,⟨Z3427,(R (R Z7811 u54 54) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z359,(R Z4741 u76 76),Z359,Z359⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5742 u96 96),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2482,(R Z6873 u64 64),Z2482,Z2482⟩,Z3729⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4925 u76 76) u91 91),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1855,Z6160,Z1855,Z1855⟩,⟨(R u124 Z2662 124),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z4008 u96 96)⟩,⟨⟨(R u84 Z1031 84),(R (R Z5115 u90 90) u91 91),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z2121 109),Z6392,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (R Z7470 u16 16) u80 80),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4226,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,Z5215,Z1143,Z1143⟩,⟨Z2183,Z6470,Z2183,Z2183⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R Z7618 u54 54),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4495 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1484 93),(R Z5532 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3498⟩,⟨⟨(R Z401 u80 80),Z4779,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1762,Z5996,Z1762,Z1762⟩,⟨(R u113 Z2515 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3800⟩,⟨⟨Z724,(R (R (R Z4980 u76 76) u90 90) u96 96),Z724,Z724⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z6278,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u103 Z2827 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R (R Z4070 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4331,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1181,(R Z5248 u91 91),Z1181,Z1181⟩,⟨Z2219,Z6556,Z2219,Z2219⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),Z7733,(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z290,(R Z4552 u96 96),Z290,Z290⟩,⟨(R u29 Z1503 29),(R (R Z5603 u90 90) u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3613⟩,⟨⟨Z483,(R (R Z4838 u91 91) u96 96),Z483,Z483⟩,⟨Z1822,Z6050,Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z7187 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3874⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5016 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2021 103),(R (R Z6317 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2908 49),(R (R Z7427 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4382,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u56 Z1210 56),Z5306,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2243,Z6593,Z2243,Z2243⟩,⟨Z3352,Z7770,Z3352,Z3352⟩⟩,⟨⟨Z340,Z4676,Z340,Z340⟩,⟨(R u29 Z1566 29),(R Z5671 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6848,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3656⟩,⟨⟨Z534,Z4897,Z534,Z534⟩,⟨Z1838,Z6122,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z7259,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3978⟩,⟨⟨(R u84 Z1018 84),(R Z5091 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2048,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2048,Z2048⟩,⟨Z3019,(R (R Z7454 u16 16) u80 80),Z3019,Z3019⟩,(R Z4143 u91 91)⟩⟩,⟨⟨⟨Z148,(R Z4446 u90 90),Z148,Z148⟩,⟨Z1327,(R Z5463 u96 96),Z1327,Z1327⟩,⟨(R u124 Z2274 124),Z6638,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3452,(R (R Z7826 u54 54) u64 64),Z3452,Z3452⟩⟩,⟨⟨Z366,Z4753,Z366,Z366⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5842,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2486 u80 80),(R Z6882 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3739⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4932 u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1860,Z6186,Z1860,Z1860⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7315 u54 54),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z4023⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R (R Z5127 u91 91) u96 96),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨(R u124 Z3089 124),(R (R (R Z7474 u16 16) u54 54) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4202 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R Z5142 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2157 u46 46),Z6434,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3095 124),(R (R (R Z7480 u16 16) u54 54) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4467 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1381 u28 28),(R (R Z5509 u90 90) u91 91),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u124 Z2285 124),Z6658,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3460⟩,⟨⟨(R Z379 u16 16),Z4758,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1712,Z5964,Z1712,Z1712⟩,⟨(R u49 Z2497 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3761⟩,⟨⟨Z671,(R Z4956 u76 76),Z671,Z671⟩,⟨Z1868,Z6210,Z1868,Z1868⟩,⟨(R u113 Z2720 113),(R Z7372 u54 54),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4234,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5225,Z1148,Z1148⟩,⟨Z2188,Z6486,Z2188,Z2188⟩,⟨(R (R Z3235 u61 61) u64 64),Z7653,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z261,(R Z4527 u96 96),Z261,Z261⟩,⟨(R u93 Z1491 93),Z5546,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6758,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3531⟩,⟨⟨(R u65 Z434 65),Z4808,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1788 u39 39),Z6006,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3829⟩,⟨⟨Z750,(R (R Z4992 u76 76) u91 91),Z750,Z750⟩,⟨(R u103 Z2004 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2832 103),(R (R Z7413 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4076 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4351,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,(R Z5258 u96 96),Z1195,Z1195⟩,⟨Z2225,(R Z6568 u64 64),Z2225,Z2225⟩,⟨Z3321,Z7741,Z3321,Z3321⟩⟩,⟨⟨(R Z298 u102 102),Z4572,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1508 29),(R Z5633 u90 90),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2409 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3619⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4849 u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1827,Z6068,Z1827,Z1827⟩,⟨Z2575,(R (R Z7193 u16 16) u80 80),Z2575,Z2575⟩,Z3879⟩,⟨⟨(R u84 Z921 84),(R Z5050 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z2027 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2939 113),(R (R Z7432 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4403,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 Z1221 56),Z5430,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2251,Z6602,Z2251,Z2251⟩,⟨Z3385,(R Z7782 u54 54),Z3385,Z3385⟩⟩,⟨⟨(R u103 Z345 103),(R Z4733 u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1594 93),(R Z5711 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2466,Z6856,Z2466,Z2466⟩,Z3708⟩,⟨⟨(R (R Z561 u76 76) u91 91),(R (R Z4910 u76 76) u96 96),(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨Z1847,Z6138,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z7278 u54 54),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3984⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z5101,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u103 Z2065 103),Z6362,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3031 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4208 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1107,Z5152,Z1107,Z1107⟩,⟨Z2170,Z6456,Z2170,Z2170⟩,⟨(R u124 Z3099 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4475 u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u29 Z1470 29),(R Z5520 u90 90),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),(R (R Z6688 u54 54) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3465⟩,⟨⟨Z385,Z4769,Z385,Z385⟩,⟨Z1736,Z5974,Z1736,Z1736⟩,⟨(R u113 Z2508 113),(R Z7017 u54 54),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3767⟩,⟨⟨Z714,(R (R Z4967 u76 76) u91 91),Z714,Z714⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6242,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7383 u54 54),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,(R Z4051 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4252,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,Z5234,Z1155,Z1155⟩,⟨Z2199,Z6538,Z2199,Z2199⟩,⟨Z3246,(R Z7666 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u38 Z266 38),(R Z4532 u96 96),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u93 Z1496 93),Z5572,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R Z6774 u54 54),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3566⟩,⟨⟨(R u65 Z447 65),Z4820,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u103 Z1808 103),Z6020,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2526 49),(R Z7106 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3852⟩,⟨⟨(R Z774 u80 80),(R (R Z5001 u76 76) u91 91),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z2009 103),(R (R Z6304 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2847 56),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨Z87,(R Z4372 u90 90),Z87,Z87⟩,⟨Z1199,(R Z5267 u96 96),Z1199,Z1199⟩,⟨Z2236,Z6576,Z2236,Z2236⟩,⟨Z3328,Z7748,Z3328,Z3328⟩⟩,⟨⟨Z321,Z4655,Z321,Z321⟩,⟨Z1553,(R (R Z5653 u91 91) u96 96),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6813 u54 54),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3639⟩,⟨⟨Z512,(R Z4858 u96 96),Z512,Z512⟩,⟨Z1831,Z6086,Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3883⟩,⟨⟨(R Z959 u20 20),(R Z5062 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u38 Z2041 38),(R (R Z6334 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 Z2965 62),(R (R Z7446 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4425 u90 90) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1239 84),(R Z5448 u91 91),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2260,Z6614,Z2260,Z2260⟩,⟨Z3399,(R Z7803 u54 54),Z3399,Z3399⟩⟩,⟨⟨Z354,(R (R Z4738 u76 76) u90 90),Z354,Z354⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5733 u96 96),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2473,(R Z6864 u54 54),Z2473,Z2473⟩,Z3718⟩,⟨⟨Z569,(R Z4920 u76 76),Z569,Z569⟩,⟨Z1851,Z6146,Z1851,Z1851⟩,⟨Z2626,(R (R Z7298 u16 16) u80 80),Z2626,Z2626⟩,(R Z4002 u91 91)⟩,⟨⟨(R u84 Z1027 84),Z5109,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u45 Z2084 45),Z6378,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4212 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,Z5186,Z1137,Z1137⟩,⟨Z2179,Z6464,Z2179,Z2179⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R Z7552 u54 54),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4490 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1475 29),(R Z5526 u91 91),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),(R Z6698 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3493⟩,⟨⟨Z392,(R Z4773 u96 96),Z392,Z392⟩,⟨(R Z1759 u102 102),Z5990,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2512 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3794⟩,⟨⟨(R Z720 u80 80),(R Z4974 u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u38 Z1925 38),Z6262,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u56 Z2791 56),(R (R Z7399 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4326 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1170,(R Z5242 u90 90),Z1170,Z1170⟩,⟨Z2212,Z6546,Z2212,Z2212⟩,⟨Z3261,(R Z7678 u54 54),Z3261,Z3261⟩⟩,⟨⟨Z281,(R Z4549 u96 96),Z281,Z281⟩,⟨Z1500,(R (R Z5598 u90 90) u96 96),Z1500,Z1500⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6781 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3589⟩,⟨⟨Z472,(R (R Z4827 u90 90) u96 96),Z472,Z472⟩,⟨Z1819,Z6038,Z1819,Z1819⟩,⟨(R u113 Z2549 113),(R Z7169 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5007 u76 76) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2015 103),(R (R Z6313 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7424 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩,(R Z4095 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4379 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1204,Z5297,Z1204,Z1204⟩,⟨Z2240,Z6588,Z2240,Z2240⟩,⟨Z3337,(R Z7758 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z334,Z4672,Z334,Z334⟩,⟨(R u29 Z1557 29),(R (R Z5662 u91 91) u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6842,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3647⟩,⟨⟨Z524,Z4867,Z524,Z524⟩,⟨Z1835,(R (R Z6110 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u49 Z2590 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3922 u90 90)⟩,⟨⟨(R Z988 u91 91),Z5072,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u38 Z2045 38),(R (R Z6342 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7451 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4430 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5457 u96 96),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2270,Z6630,Z2270,Z2270⟩,⟨Z3433,(R Z7818 u54 54),Z3433,Z3433⟩⟩,⟨⟨Z360,(R Z4744 u76 76),Z360,Z360⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5746 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2483 u80 80),(R Z6874 u54 54),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3730⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4926 u76 76) u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1856,(R (R Z6174 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7303 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z4011⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R (R Z5116 u90 90) u96 96),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u109 Z2122 109),Z6402,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3086 124),(R (R Z7471 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4227,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1144,Z5217,Z1144,Z1144⟩,⟨Z2184,(R Z6473 u54 54),Z2184,Z2184⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R Z7629 u64 64),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4512 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1486 93),(R Z5535 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R Z6743 u54 54),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3500⟩,⟨⟨(R Z404 u80 80),Z4783,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1763 u102 102),Z5998,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2516 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3808⟩,⟨⟨(R Z745 u16 16),(R (R Z4981 u76 76) u90 90),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z6290 u64 64),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2828,(R (R (R Z7406 u16 16) u54 54) u80 80),Z2828,Z2828⟩,(R (R Z4071 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1183,(R Z5251 u91 91),Z1183,Z1183⟩,⟨Z2220,Z6558,Z2220,Z2220⟩,⟨Z3317,Z7734,Z3317,Z3317⟩⟩,⟨⟨Z294,Z4563,Z294,Z294⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5607 u90 90) u96 96),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2386 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3614⟩,⟨⟨Z492,(R Z4839 u91 91),Z492,Z492⟩,⟨Z1823,Z6052,Z1823,Z1823⟩,⟨(R u113 Z2555 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5037 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2022 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4103 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4383,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 Z1211 56),(R Z5420 u96 96),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2244,Z6594,Z2244,Z2244⟩,⟨Z3357,(R Z7771 u54 54),Z3357,Z3357⟩⟩,⟨⟨(R u103 Z341 103),Z4690,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1567 29),(R Z5693 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6849,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3671⟩,⟨⟨Z551,(R Z4904 u76 76),Z551,Z551⟩,⟨Z1839,Z6130,Z1839,Z1839⟩,⟨(R u113 Z2604 113),(R Z7267 u54 54),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3979⟩,⟨⟨(R u84 Z1019 84),Z5092,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u56 Z2049 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3020 u60 60),(R (R Z7455 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨Z159,(R Z4450 u90 90),Z159,Z159⟩,⟨(R Z1330 u28 28),Z5468,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u124 Z2276 124),Z6640,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3454,(R Z7833 u54 54),Z3454,Z3454⟩⟩,⟨⟨Z369,Z4754,Z369,Z369⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2487 u80 80),(R (R Z6886 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3756⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4936 u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1862,Z6188,Z1862,Z1862⟩,⟨(R (R Z2705 u54 54) u61 61),(R Z7327 u54 54),(R (R Z2705 u54 54) u61 61),(R (R Z2705 u54 54) u61 61)⟩,Z4024⟩,⟨⟨(R u84 Z1038 84),(R Z5128 u91 91),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2150,Z6418,Z2150,Z2150⟩,⟨(R u124 (R u92 Z3091 92) 124),(R (R Z7476 u16 16) u80 80),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,Z4187⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23870 ok23870)
