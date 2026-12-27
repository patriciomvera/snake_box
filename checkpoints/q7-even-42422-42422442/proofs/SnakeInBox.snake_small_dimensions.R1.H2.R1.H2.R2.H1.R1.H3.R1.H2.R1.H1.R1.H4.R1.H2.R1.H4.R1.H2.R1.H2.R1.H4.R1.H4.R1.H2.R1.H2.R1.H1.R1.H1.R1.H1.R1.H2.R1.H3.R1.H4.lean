import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s38231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293463) (lf 1130522266879852612) (lf 57349)) (node (lf 990895282651873428) (lf 95668451147822) (lf 1153040263003439142) (lf 990895282651873428)) (node (lf 864792845495992488) (lf 98966515908636) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810645) (lf 105559559356480) (lf 1810645) (lf 1810645))) (node (node (lf 22541666230281) (lf 3293509) (lf 6125057697579801018376) (lf 22541666230281)) (node (lf 26940786663461) (lf 786499) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581121) (lf 819741998432305182) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1071941932593037320) (lf 16443580645) (lf 16443580645))) (node (node (lf 783713206178758790) (lf 3162487) (lf 1044913185855242254) (lf 783713206178758790)) (node (lf 130303739076749) (lf 98961281417232) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906463941) (lf 954855486422417448) (lf 15906463941) (lf 15906463941)) (node (lf 1941677) (lf 1130511268542185492) (lf 1941677) (lf 1941677))) (node (node (lf 87421443301511) (lf 89620667285532) (lf 15972810800) (lf 87421443301511)) (node (lf 134702591025331) (lf 810731501045317656) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748119) (lf 9298023799943902789678) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259798) (lf 2097179) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1597579) (lf 3178789) (lf 1130533262130511942) (lf 1597579)) (node (lf 319523) (lf 1135006070465912884) (lf 1108016358136594480) (lf 319523)) (node (lf 1564843) (lf 954848888547295260) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 14362001480) (lf 778271) (lf 778271))) (node (node (lf 92369178402948) (lf 3391829) (lf 7231952413996934955016) (lf 92369178402948)) (node (lf 31339370061833) (lf 10200743952) (lf 31339370061833) (lf 31339370061833)) (node (lf 581699) (lf 116558836432926) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 747682759690207244) (lf 7449927719) (lf 7449927719))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 972858889278455828) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 1135012667535654928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7718215763) (lf 810742496161595436) (lf 7718215763) (lf 7718215763)) (node (lf 1958125) (lf 137998776008726) (lf 1958125) (lf 1958125))) (node (node (lf 7896026205551489900678) (lf 89620801503262) (lf 135253084520516) (lf 7896026205551489900678)) (node (lf 9002857884217955877012) (lf 10201137176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 138550143057966) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 137999849750566) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 1071984265065775208) (lf 10000343173)) (node (lf 125905692598437) (lf 105564055797824) (lf 1153056757825585222) (lf 125905692598437)) (node (lf 4094074909) (lf 756691603649003550) (lf 4094074909) (lf 4094074909)) (node (lf 843843) (lf 138552693194836) (lf 843843) (lf 843843))) (node (node (lf 24740152582149) (lf 3490145) (lf 666609713886167052) (lf 24740152582149)) (node (lf 828755251310133384) (lf 86866250678288) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 47834058006599) (lf 6715398561528040243240) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139051561) (lf 1130537656284774412) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 86321931657349) (lf 4832387088) (lf 747680004737122326) (lf 86321931657349)) (node (lf 26941189333009) (lf 6641530511643681980440) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974726248130400518164) (lf 105564659515436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662515) (lf 1130538756467507222) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988168) (lf 92369916264488) (lf 17181769832) (lf 10330573028832560988168)) (node (lf 135802102669479) (lf 7895918118056491204636) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311374647448) (lf 98962489589812) (lf 119311374647448) (lf 119311374647448)) (node (lf 3219847) (lf 140754334040102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 639585917098639368) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 10939531342) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 6641611579735509680158) (lf 4362592311) (lf 4362592311)) (node (lf 1925283) (lf 1130493675550572552) (lf 1925283) (lf 1925283))) (node (node (lf 43432789811215) (lf 3195245) (lf 675618012652552206) (lf 43432789811215)) (node (lf 1417261) (lf 94562832187408) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 100066832859176) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1130531059349127182) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 819738699561877528) (lf 11140464678) (lf 1237015)) (node (lf 12282388627) (lf 6641602569237720039448) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1135001672419639340) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 16845946950) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 972878684850667656) (lf 94568939372588) (lf 1098968476816900132) (lf 972878684850667656)) (node (lf 35737953542185) (lf 774704903049543708) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 954863182198456374) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 17180262427) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 1130533261996294212) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 13087653934) (lf 1044936275599491120) (lf 10551960965571011592206)) (node (lf 864792845361676440) (lf 7896026204447548293148) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810589) (lf 954868680561950784) (lf 1810589) (lf 1810589))) (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 1153011673687425032) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 16912449603) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047702576) (lf 864777995108745246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 1107970729612066824) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175837705) (lf 3342711) (lf 675621311187435540) (lf 26939175837705)) (node (lf 1062952877763674252) (lf 1135006070465789968) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1810573) (lf 117659019165736) (lf 1810573) (lf 1810573)) (node (lf 1957999) (lf 1044920335634071572) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879239) (lf 10940022812) (lf 107764488110136) (lf 118207768879239)) (node (lf 103916265447589) (lf 9297969744653746339864) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 963865983540903982) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805122822326) (lf 1130494776941264932) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1089541) (lf 3309861) (lf 1107994370387132486) (lf 1089541)) (node (lf 1368227) (lf 954863182198366262) (lf 8560172056890246201400) (lf 1368227)) (node (lf 1466523) (lf 1134992876326469660) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 116554675683406) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5033287691) (lf 3490135) (lf 9076626821371245559816) (lf 5033287691)) (node (lf 89462576903014139050622984) (lf 783712100156669968) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1630403) (lf 1134993975838244894) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1130504670935449612) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 3539327) (lf 91269531746326) (lf 29139004497941)) (node (lf 131403384938639) (lf 116553870327824) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 98967589650476) (lf 16309199059) (lf 16309199059)) (node (lf 17248919785) (lf 891797948437413910) (lf 17248919785) (lf 17248919785))) (node (node (lf 31337759301653) (lf 107212987695134) (lf 134153707094086) (lf 31337759301653)) (node (lf 31339772698647) (lf 116558433779736) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 100067638165556) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986864223) (lf 891803996086911014) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 1130538761970434152) (lf 11074117765)) (node (lf 125906229502117) (lf 12885450816) (lf 1153055659521900632) (lf 125906229502117)) (node (lf 8389107741) (lf 92369580261406) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 137997836312584) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652990688889487364) (lf 3195235) (lf 101164465455116) (lf 9887652990688889487364)) (node (lf 1044936279962468488) (lf 783718697226534928) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127008023044231) (lf 783718700582027304) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282128667113555558440) (lf 1130485979371716622) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108257235077) (lf 13086867472) (lf 1153056754604359702) (lf 117108257235077)) (node (lf 35737416605713) (lf 702645111196188696) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112149942421) (lf 954857684640317484) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415253) (lf 16845668388) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 119307280507029) (lf 13087604776) (lf 135255903092846) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 6346436651858344083484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 116560312827956) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 138001863180336) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 675614714117668872) (lf 4765048839)) (node (lf 100616656707719) (lf 138546787237955) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309039) (lf 783713201815928862) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 828747552714588168) (lf 1876069) (lf 1876069))) (node (node (lf 43432789794823) (lf 3162479) (lf 101164599672846) (lf 43432789794823)) (node (lf 59926403964965) (lf 11543085072) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101460469257547055112) (lf 7822284270745919422504) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13429788191944845590572) (lf 1107970730014720014) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 47830433718279) (lf 89620398997528) (lf 127554489745446) (lf 47830433718279)) (node (lf 31339638579221) (lf 7822194189957278826520) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 98967723868206) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 15570526312) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1286299) (lf 11543085091) (lf 1153022670682914852) (lf 1286299)) (node (lf 11511025036863824265240) (lf 94568469331996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056403) (lf 1135007169977630774) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 1130512370469748792) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 1130538759554515012) (lf 1335429)) (node (lf 105014031999119) (lf 98960878886964) (lf 1044942872669356080) (lf 105014031999119)) (node (lf 417835) (lf 864776895597117468) (lf 417835) (lf 417835)) (node (lf 6510338127) (lf 117660629778496) (lf 6510338127) (lf 6510338127))) (node (node (lf 79791760605869320014209028) (lf 3457353) (lf 9002758780282980319240) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 774702701744422928) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197728441) (lf 86866653675550) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 698139315498287116) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225005488064806920) (lf 3375485) (lf 107762072190996) (lf 1225005488064806920)) (node (lf 61026184060971) (lf 100062001020944) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970471896088716) (lf 7084333445201925619756) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449927727) (lf 1130537656821645332) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782145171) (lf 756691603313459230) (lf 129754720993336) (lf 118209782145171)) (node (lf 134702591025301) (lf 100065759117336) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653068487) (lf 954858784957300782) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 891802896575283236) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 1130531064315183192) (lf 4630585349)) (node (lf 29140078370853) (lf 13087719478) (lf 1153056756886061112) (lf 29140078370853)) (node (lf 2056347) (lf 963856088607408156) (lf 2056347) (lf 2056347)) (node (lf 193520556802136) (lf 14362001486) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 13624254603) (lf 3359067) (lf 8560172030501967134728) (lf 13624254603)) (node (lf 128104447402149) (lf 85767141687312) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940565910847266882) (lf 6715389554328785485864) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577847527) (lf 1130512367516958732) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190509573) (lf 94560953065488) (lf 108861718052886) (lf 46731190509573)) (node (lf 1071952929991475342) (lf 1135023662652096528) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 7896026213243641315372) (lf 1744981) (lf 1744981)) (node (lf 140753462198504) (lf 1044920335768289302) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 48932092846103) (lf 13087522846) (lf 129756868477016) (lf 48932092846103)) (node (lf 65424633258007) (lf 138548666662936) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332377) (lf 7822284277342989189172) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640521278) (lf 1130531060959739942) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 140754334613612) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 117660831105096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980123837) (lf 6715389548831227346974) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 1130481580922486792) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3342691) (lf 127552744914956) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 92363808899088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 7896017203845363302440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 85221681004558) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136348821) (lf 548880) (lf 107763145932836) (lf 117110136348821)) (node (lf 11215908654132681310224) (lf 7084261376612771282968) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134704738771141) (lf 1135001672419491884) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936101522781667380) (lf 2056240) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 101715094446217) (lf 878297596391964716) (lf 17181884534) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 7822176177757792567324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 12080382004) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 127553751547952) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 101164197019656) (lf 13355786375)) (node (lf 127005875364007) (lf 14228414548) (lf 127005875364007) (lf 127005875364007)) (node (lf 516143) (lf 95668115193886) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 891797947497889800) (lf 7047258149) (lf 7047258149))) (node (node (lf 81605370723245044590043142) (lf 3342703) (lf 129751902421006) (lf 81605370723245044590043142)) (node (lf 59926672416805) (lf 95662343831568) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214667) (lf 963862685005971496) (lf 5302214667) (lf 5302214667)) (node (lf 16980484331) (lf 9932333076) (lf 16980484331) (lf 16980484331))) (node (node (lf 47832446984211) (lf 10201096216) (lf 135251071254566) (lf 47832446984211)) (node (lf 64325255864357) (lf 6641611576436974796824) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 819750796135940142) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 15973179502) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1135001672419213347) (lf 1153040262869221412) (lf 1286173)) (node (lf 106115288719529) (lf 783712102304301084) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956932425629850) (lf 963870382258569270) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490065) (lf 1130533261190987832) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1130522267014070342) (lf 1335431)) (node (lf 999903581552459926) (lf 107214464090164) (lf 1044953867785797680) (lf 999903581552459926)) (node (lf 1548459) (lf 105563585773596) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 639048) (lf 778327) (lf 778327))) (node (node (lf 83572078723204) (lf 3359055) (lf 972852292208689160) (lf 83572078723204)) (node (lf 57727649128485) (lf 864774695634010128) (lf 57727649128485) (lf 57727649128485)) (node (lf 140750441922748) (lf 86867861684254) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 10403020812) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 3506557) (lf 134150351650836) (lf 10134659219)) (node (lf 61026049777679) (lf 105558351282192) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322848423038629232654) (lf 783720899605282860) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911023) (lf 16845553686) (lf 16040911023) (lf 16040911023))) (node (node (lf 6715326495144419672198) (lf 810737553727979550) (lf 108864805060676) (lf 6715326495144419672198)) (node (lf 6936804533563976614036) (lf 105563317338136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 117659421818926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585663037500) (lf 1062939682415673380) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 1130538760896692312) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 105558351282211) (lf 1153040265016705092) (lf 88255274414891845003001860)) (node (lf 4362575917) (lf 138548935098396) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 16912449614) (lf 827459) (lf 827459))) (node (node (lf 1155085) (lf 3375457) (lf 1153040260990173192) (lf 1155085)) (node (lf 101716168319113) (lf 756691601501437968) (lf 101716168319113) (lf 101716168319113)) (node (lf 15369674949) (lf 7895981175048344272936) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 1130533258238197772) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 100059182293008) (lf 17181098006) (lf 99516071190675)) (node (lf 26941189365801) (lf 16912449552) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 864785691690139692) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 1130534358420930582) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092846089) (lf 878296496611885096) (lf 17181638744) (lf 48932092846089)) (node (lf 135802102669491) (lf 7084261378811794538524) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691760790363645214744) (lf 9298023803242437673012) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249042624) (lf 1130534359494672422) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 1543577607) (lf 3211577) (lf 1130538762775740532) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 1597512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12684992669) (lf 7895981169550786134046) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 1130485978969063432) (lf 1892547) (lf 1892547))) (node (node (lf 774704907278172292) (lf 3260777) (lf 9002749775282748817420) (lf 774704907278172292)) (node (lf 11745452171) (lf 783720896249823248) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 819747495990444072) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 1130512367651176462) (lf 7449960523) (lf 7449960523))) (node (node (lf 7822230220957885309074) (lf 138551552344080) (lf 129753378816036) (lf 7822230220957885309074)) (node (lf 92487031301390908245950482) (lf 7895963151853741735960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 9298113870836938735660) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 13154607172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 828746454143238280) (lf 864785690750451747) (lf 9002758795676143108132) (lf 828746454143238280)) (node (lf 31339772813337) (lf 6420241642551826022428) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 7822284278442500816950) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 130852286480432) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 127552476479496) (lf 11208417415)) (node (lf 8486285992611741450374) (lf 14362001475) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575583) (lf 7822230222052832739358) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 1044920334828765192) (lf 7852564549) (lf 7852564549))) (node (node (lf 86871016292486) (lf 3228021) (lf 17181032462) (lf 86871016292486)) (node (lf 90671650296583557193433100) (lf 1135002771930857488) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 954855485617061928) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 85222083657748) (lf 16980484325) (lf 16980484325))) (node (node (lf 84023517546408279781031942) (lf 878296495806578716) (lf 13288128560) (lf 84023517546408279781031942)) (node (lf 93091568025198314593337380) (lf 95667712540696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151174) (lf 7822284274044454305838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 16846323828) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478164998020038606860) (lf 819750800632234030) (lf 1098969576328527910) (lf 10478164998020038606860)) (node (lf 106115288703129) (lf 95667980976156) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321693) (lf 138550679928886) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 1130538758749208632) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3326231) (lf 1044942876092203076) (lf 90117)) (node (lf 990895282651873420) (lf 107214061436974) (lf 1153049059096592422) (lf 990895282651873420)) (node (lf 864792845495992472) (lf 9297969746852769595420) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353237) (lf 12885540928) (lf 16980353237) (lf 16980353237))) (node (node (lf 40133852274697) (lf 3342661) (lf 6789140484234552836104) (lf 40133852274697)) (node (lf 31338833174565) (lf 1597536) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568176) (lf 819742000042917918) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1130534357481406472) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3211639) (lf 1098956382188994574) (lf 9346855575561)) (node (lf 846771849111306380) (lf 954862082686615568) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1810629) (lf 116559507521576) (lf 1810629) (lf 1810629)) (node (lf 16980484325) (lf 891797948303196180) (lf 16980484325) (lf 16980484325))) (node (node (lf 100615985504407) (lf 954870333855924252) (lf 16375513136) (lf 100615985504407)) (node (lf 99517816152213) (lf 7822230218754297856024) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 95662746697774) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259766) (lf 2097307) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1335443) (lf 3195173) (lf 1071965573368102982) (lf 1335443)) (node (lf 352291) (lf 864791188308672547) (lf 140753863868464) (lf 352291)) (node (lf 1564827) (lf 963856087936253980) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 786504) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3424597) (lf 7305739390291907379208) (lf 1138699)) (node (lf 57728186064937) (lf 1134990677302771728) (lf 57728186064937) (lf 57728186064937)) (node (lf 614467) (lf 9298113863140357341214) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 85221546786828) (lf 7986798663) (lf 7986798663))) (node (node (lf 1220629) (lf 3441023) (lf 140747420860436) (lf 1220629)) (node (lf 91277957943849737030778894) (lf 5235081232) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933395) (lf 7822230229749414133804) (lf 5704933395) (lf 5704933395)) (node (lf 17248936169) (lf 1130504671606538262) (lf 17248936169) (lf 17248936169))) (node (node (lf 7896026205551422750854) (lf 86866653634590) (lf 17181474884) (lf 7896026205551422750854)) (node (lf 9002857885867424645268) (lf 10201186328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 7084369478396991160372) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 1130504672680280102) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 1130534363923857512) (lf 11074084997)) (node (lf 99517145063557) (lf 107215269396544) (lf 1153051261475323992) (lf 99517145063557)) (node (lf 8389107765) (lf 756691604051656734) (lf 8389107765) (lf 8389107765)) (node (lf 876611) (lf 14362083414) (lf 876611) (lf 876611))) (node (node (lf 24740957921293) (lf 3514795) (lf 90169349013516) (lf 24740957921293)) (node (lf 1044936279962468516) (lf 10603446288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 98531217785703672605851654) (lf 7084333443002902364200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621353597059760200) (lf 1107970729880502284) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339658901) (lf 13086818320) (lf 828744798566744086) (lf 99516339658901)) (node (lf 35737416622097) (lf 6715317487938654404632) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307530437) (lf 9298023798844391161900) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 140754333909014) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028832560971784) (lf 107213658783784) (lf 134156257230956) (lf 10330573028832560971784)) (node (lf 135802102669463) (lf 711654509474201628) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311374647448) (lf 12080234548) (lf 119311374647448) (lf 119311374647448)) (node (lf 3260675) (lf 101165472088112) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 81372987424776) (lf 4764852231)) (node (lf 100617059377319) (lf 639011) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592303) (lf 6715398556030482104350) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 747682759421771784) (lf 1990851) (lf 1990851))) (node (node (lf 43433863553039) (lf 3244397) (lf 90169483231246) (lf 43433863553039)) (node (lf 26941055131685) (lf 94563234840592) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 9297978760649094119464) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478765) (lf 1062934733740933134) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 17044108140563) (lf 864774695835664408) (lf 101166210285606) (lf 17044108140563)) (node (lf 16308953267) (lf 6715389545532692463640) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 138550008840236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 14496235547) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972878684850651272) (lf 954857684640227372) (lf 140748494602276) (lf 972878684850651272)) (node (lf 35737953542169) (lf 7822194192156302082076) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 963870381587415094) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 17181925424) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1071964473856475204) (lf 1106053)) (node (lf 10551960982613777399830) (lf 1135002771931029550) (lf 140749836845104) (lf 10551960982613777399830)) (node (lf 516157) (lf 819740900531290140) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 116561118134336) (lf 16980353181) (lf 16980353181))) (node (node (lf 79791760605864921497911300) (lf 3260743) (lf 747672308155727880) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 16913031292) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047669808) (lf 7822284265248361283614) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 1130538755527983112) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035244958226898321416) (lf 3449251) (lf 90169885884436) (lf 10035244958226898321416)) (node (lf 8707709974640019669132) (lf 864791188308672528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1941645) (lf 11275075624) (lf 1941645) (lf 1941645)) (node (lf 7449960527) (lf 1130531059751780372) (lf 7449960527) (lf 7449960527))) (node (node (lf 118209782161559) (lf 10469531676) (lf 108863999754296) (lf 118209782161559)) (node (lf 103916265447573) (lf 7084369463003828371480) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 95663954706478) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 90170355744804) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3326245) (lf 1130538759688732742) (lf 872488965)) (node (lf 1400995) (lf 107214598307894) (lf 8560181064089500958776) (lf 1400995)) (node (lf 2056371) (lf 954848889352650780) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348696) (lf 14227767374) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 80396297311661228071944203) (lf 3178841) (lf 1153022668803866632) (lf 80396297311661228071944203)) (node (lf 89464347826477860678582308) (lf 810733698323546128) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1663171) (lf 138549069316126) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 882790748511567884) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190542357) (lf 83567380201488) (lf 10066722838) (lf 46731190542357)) (node (lf 131404458745999) (lf 638992) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 9297969755648862617644) (lf 14295916691) (lf 14295916691)) (node (lf 1941737) (lf 1130512368188047382) (lf 1941737) (lf 1941737))) (node (node (lf 48929945346069) (lf 10603487262) (lf 135253218738246) (lf 48929945346069)) (node (lf 65424767508519) (lf 9298113859841822457880) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 9297978767246163886132) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986864191) (lf 1130512369261789222) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13221601413) (lf 3211569) (lf 140754334580840) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 13087801408) (lf 1153056759033544792) (lf 6641602578041397330052)) (node (lf 12953559221) (lf 9297915704756752678942) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 698134917183275016) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 3228003) (lf 107761535320076) (lf 95118293049483)) (node (lf 1044936279962452104) (lf 810740295393411088) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 126458200121538) (lf 95668786282536) (lf 126458200121538) (lf 126458200121538)) (node (lf 1621353597059530792) (lf 10403037198) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 117110136316053) (lf 116553870237712) (lf 91270471270436) (lf 117110136316053)) (node (lf 35737416572945) (lf 85772107743256) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470319253) (lf 963864884029276204) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329415221) (lf 11141341222) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101715094462601) (lf 1134999473395925027) (lf 17181818990) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 6715371533333206204444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 9298113875234985246772) (lf 761939) (lf 761939)) (node (lf 3416479) (lf 108862053597232) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 90169080578056) (lf 9597689991)) (node (lf 127005875314855) (lf 963886874261880899) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309023) (lf 7822203200455068467230) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 1130504670667014152) (lf 7315726437) (lf 7315726437))) (node (node (lf 43433863667727) (lf 3211631) (lf 107761669537806) (lf 43433863667727)) (node (lf 59926403964941) (lf 1135001672419213328) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532535098123534344) (lf 864783493874843688) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1639370194860933164) (lf 140754333843470) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 47832447000599) (lf 107212585041944) (lf 129753513033766) (lf 47832447000599)) (node (lf 29140480991253) (lf 774702705234247704) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254355) (lf 819750794927980590) (lf 65426915254355) (lf 65426915254355)) (node (lf 1103514964915290292) (lf 16846225512) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302683) (lf 11544059948) (lf 7969885242734605287460) (lf 1302683)) (node (lf 106115288719541) (lf 9297933718055750565916) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 954863183003811894) (lf 1728667) (lf 1728667)) (node (lf 3326223) (lf 1130522266074546232) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 140750642962500) (lf 1597573)) (node (lf 122606218043535) (lf 98961281417251) (lf 972886377069330480) (lf 122606218043535)) (node (lf 11584834534455200006170) (lf 7822284264148849655836) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 794719) (lf 12885688384) (lf 794719) (lf 794719))) (node (node (lf 92919001325703) (lf 3195211) (lf 1153012773199069192) (lf 92919001325703)) (node (lf 57727112241161) (lf 783709901133381648) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624304824) (lf 10603790366) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 1130484879725854732) (lf 1892455) (lf 1892455))) (node (node (lf 1225005488064790536) (lf 3391869) (lf 108861583835156) (lf 1225005488064790536)) (node (lf 26941189316623) (lf 12214255632) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556295) (lf 783720898397323308) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 1130538756333289492) (lf 7449731119) (lf 7449731119))) (node (node (lf 100615985488007) (lf 774708756708950046) (lf 134152767569976) (lf 100615985488007)) (node (lf 134702859460773) (lf 9297978751853001097240) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 116559910174766) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 1130512369127571492) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 1130533263338471512) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 1135007169977540662) (lf 7969885260326791331908) (lf 88253503491431971867082756)) (node (lf 9224227824150015983770) (lf 117658213859356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1135024762163740750) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3391835) (lf 7969885227341442498568) (lf 11476787339)) (node (lf 101716168335497) (lf 954848888546885648) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940559313576148996) (lf 7084324435803647606824) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 1044920335097200652) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 94568939094032) (lf 118757322850326) (lf 46732801187861)) (node (lf 1071961176664260750) (lf 14362001424) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 819749696624312364) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 1130531059885998102) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 1134993975838007326) (lf 130856380121176) (lf 31337759285257)) (node (lf 34638307581975) (lf 6198817663272125448220) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 7896071253637961613364) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014103650366) (lf 1062940781927301158) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 1130537662861443182) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 589859) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 7084324430306089467934) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 698139315229851656) (lf 1876131) (lf 1876131))) (node (node (lf 10537246853) (lf 3178857) (lf 129751768203276) (lf 10537246853)) (node (lf 11745468587) (lf 92365419511824) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 810740298346299432) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 882790748645785614) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117110136283269) (lf 1597456) (lf 108862657576996) (lf 117110136283269)) (node (lf 1466419) (lf 711652310450946072) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 7896161321232462676012) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724904574675183108148) (lf 12349300792) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 119307280490633) (lf 810742501865848876) (lf 747687701318516772) (lf 119307280490633)) (node (lf 1515577) (lf 7895963154052764991516) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 1135006070466150452) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 138004279394352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 107761266884616) (lf 10134610055)) (node (lf 127005338427527) (lf 14227767363) (lf 127005338427527) (lf 127005338427527)) (node (lf 516127) (lf 9297942726354516951070) (lf 516127) (lf 516127)) (node (lf 7852630117) (lf 1130512367248523272) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938911371) (lf 3482023) (lf 130851414065166) (lf 96217938911371)) (node (lf 59927477755949) (lf 954858784151683088) (lf 59927477755949) (lf 59927477755949)) (node (lf 12175328513094792527882) (lf 92365419773992) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 16845537300) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447049751) (lf 13087473688) (lf 17181229094) (lf 47832447049751)) (node (lf 64325255864341) (lf 783709903281045528) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 100067235512366) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896983) (lf 16846274670) (lf 7986896983) (lf 7986896983))) (node (node (lf 10478020865789331144716) (lf 1135001672419401772) (lf 1153049058962374692) (lf 10478020865789331144716)) (node (lf 106115288719513) (lf 7822203199355556839452) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 117659958689846) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 1130534360702631992) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 1044943975603830854) (lf 1597575)) (node (lf 999903581552459918) (lf 12080021539) (lf 1098997064119550000) (lf 999903581552459918)) (node (lf 1548443) (lf 9298023790048298139676) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 138546787237960) (lf 6376054815) (lf 6376054815))) (node (node (lf 92368171745412) (lf 3457359) (lf 1044909887320358920) (lf 92368171745412)) (node (lf 31338833158153) (lf 83567715745808) (lf 31338833158153) (lf 31338833158153)) (node (lf 140750441922744) (lf 10603839518) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274535) (lf 16845471756) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 3539325) (lf 135249863294996) (lf 12013707411)) (node (lf 91276186993368266130636814) (lf 954868679756480528) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879339945998) (lf 95669054717996) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131407344877742) (lf 747682760361295894) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7895918115861830975622) (lf 810734798842003486) (lf 118760409858116) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 9298023787849274884120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 9298122879135705120814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585662906428) (lf 1130533259848810532) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 140754334449752) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 105564055650368) (lf 8560262136579375169606) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 6346436652957855711262) (lf 4362575901) (lf 4362575901)) (node (lf 827427) (lf 117661971955796) (lf 827427) (lf 827427))) (node (node (lf 15944059559947) (lf 3408225) (lf 1153049057083326472) (lf 15944059559947)) (node (lf 128105521160357) (lf 774706000279355408) (lf 128105521160357) (lf 128105521160357)) (node (lf 14295801989) (lf 774711501327269928) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 1071941932861472780) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235091) (lf 100060054863888) (lf 7305649325995941199894) (lf 117108257235091)) (node (lf 35737416622125) (lf 6198808653873847435288) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 7822284272944942678060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986896947) (lf 1098963531296833558) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330428896601853558792) (lf 864783498371137576) (lf 130857453863016) (lf 10330428896601853558792)) (node (lf 105015777091735) (lf 711654507863588892) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764505) (lf 12080185396) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 1098969578946330662) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 140754334679156) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 138546787188803) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16980091053) (lf 774706003769131038) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 10402988040) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3309929) (lf 1098955282677366796) (lf 1171471)) (node (lf 15772016811) (lf 810742494416699408) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 819747496393097256) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 972862741193359374) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230218758660702340) (lf 711652308504789016) (lf 134151425392676) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 756688306724732952) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 963864884700430380) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 16845930564) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 972861642219094152) (lf 864785697394393132) (lf 1153012775078117412) (lf 972861642219094152)) (node (lf 35737953558569) (lf 6641602571436743295004) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 864791190456238134) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 138004682096688) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 134149546344456) (lf 13355901063)) (node (lf 8486322021408760414342) (lf 14362894422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 810734800788160542) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 1130531058946473992) (lf 7852564517) (lf 7852564517))) (node (node (lf 95667109314694) (lf 3277173) (lf 738668407435853838) (lf 95667109314694)) (node (lf 90673421238059478307651620) (lf 819754091852234768) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663173) (lf 963862685006020648) (lf 1663173) (lf 1663173)) (node (lf 15906676909) (lf 137998641790996) (lf 15906676909) (lf 15906676909))) (node (node (lf 87421443301523) (lf 783715955829489692) (lf 14496235568) (lf 87421443301523)) (node (lf 93091568025198314593337364) (lf 9297942723055982067736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 7896071250339426730030) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798700558169410289718) (lf 16509747227) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 103914386137229) (lf 864786796906020910) (lf 140748628820006) (lf 103914386137229)) (node (lf 101716973658265) (lf 9297942725255005323292) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369941) (lf 12885491776) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 891820488761327684) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 1130531062973005892) (lf 155653)) (node (lf 8117414155484147122316) (lf 11677319203) (lf 891813885987192880) (lf 8117414155484147122316)) (node (lf 833265998702641304) (lf 7084369465202851627036) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832803997) (lf 1135012667535769664) (lf 14832803997) (lf 14832803997))) (node (node (lf 40134926016521) (lf 3162439) (lf 8560027915313891016712) (lf 40134926016521)) (node (lf 22542605918217) (lf 138549404860512) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 100066161770526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 1098963530357309448) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854093) (lf 3252619) (lf 1107963581577953294) (lf 26939175854093)) (node (lf 1062952877763674276) (lf 98962489376784) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1941701) (lf 9298113868637915480104) (lf 1941701) (lf 1941701)) (node (lf 139104127590573) (lf 1130512368053829652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171548823) (lf 89620667432988) (lf 16509747248) (lf 118208171548823)) (node (lf 134702322573477) (lf 810731502253277208) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653084887) (lf 11677532206) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805928128694) (lf 2097403) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1597587) (lf 3227941) (lf 1130534361642156102) (lf 1597587)) (node (lf 417827) (lf 107214598111286) (lf 140753998102576) (lf 417827)) (node (lf 2056383) (lf 85768350056476) (lf 2056383) (lf 2056383)) (node (lf 14967029918) (lf 16912449608) (lf 14967029918) (lf 14967029918))) (node (node (lf 1006739467) (lf 3359063) (lf 7969822176946659196936) (lf 1006739467)) (node (lf 57727649128457) (lf 756690501989793808) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 117658348077086) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 137998104920076) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944596496403) (lf 3473791) (lf 9002983966861419020308) (lf 15944596496403)) (node (lf 96218744414351) (lf 116553870278672) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 7896017206044386557996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1958121) (lf 882790749182656534) (lf 1958121) (lf 1958121))) (node (node (lf 1253401) (lf 107212987547678) (lf 118760544075846) (lf 1253401)) (node (lf 1499191) (lf 1134990677303214104) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 7896026217641687826484) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513899808129212) (lf 882796796832153638) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 1130537662458789992) (lf 13221568645)) (node (lf 125906229469349) (lf 12885426211) (lf 9076870059731589120088) (lf 125906229469349)) (node (lf 4094009373) (lf 7822176178857304195102) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 138552827412566) (lf 942147) (lf 942147))) (node (node (lf 24740957888517) (lf 3539297) (lf 91268860657676) (lf 24740957888517)) (node (lf 1044928033423917192) (lf 1134993975837704208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 98531217821732469624815622) (lf 783718698971414568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760168) (lf 1130538755796418572) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 117108525703317) (lf 5234778128) (lf 972859988790083606) (lf 117108525703317)) (node (lf 35737416605737) (lf 7084252369413516525592) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771155) (lf 94563235069996) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 11006148635) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 11274616867) (lf 135255768875116) (lf 84122774184073)) (node (lf 135801968320663) (lf 86871887822876) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564376728) (lf 1135006070466002996) (lf 14564376728) (lf 14564376728)) (node (lf 3293443) (lf 138001057775664) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 666607514862911496) (lf 2617434119)) (node (lf 96218610196615) (lf 1335374) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592287) (lf 7084333437505344225310) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 1130494775062216712) (lf 1990819) (lf 1990819))) (node (node (lf 25840603750411) (lf 3309933) (lf 91268994875406) (lf 25840603750411)) (node (lf 26941055131661) (lf 954857684640038928) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 864783492264230952) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 1071941932995690510) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 30238650343447) (lf 83567716098072) (lf 107763280150566) (lf 30238650343447)) (node (lf 8929043885775664726162) (lf 7084324427007554584600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 6715425586424339398702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 14496784472) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 237595) (lf 94568939520044) (lf 8560118002699601379364) (lf 237595)) (node (lf 31339638497305) (lf 7895981168451274506268) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 100062001217590) (lf 1826971) (lf 1826971)) (node (lf 3162383) (lf 1130511270958104632) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1130534361507938372) (lf 1138821)) (node (lf 10551960982613777399822) (lf 864790095440904244) (lf 891820483057057840) (lf 10551960982613777399822)) (node (lf 499739) (lf 100066027552796) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 9298113881832055013440) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869319544422404) (lf 3293511) (lf 6789149491433807593480) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 702645106632753168) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187618913452080) (lf 864777996316704798) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 140754333794312) (lf 16443547845) (lf 16443547845))) (node (node (lf 1224988445433233416) (lf 3187075) (lf 9932505108) (lf 1224988445433233416)) (node (lf 1062952877763625100) (lf 100060793061392) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906611397) (lf 1134999473396383784) (lf 15906611397) (lf 15906611397)) (node (lf 7449960495) (lf 1130533258775068692) (lf 7449960495) (lf 7449960495))) (node (node (lf 100615985488019) (lf 13087506460) (lf 118759604551736) (lf 100615985488019)) (node (lf 101716973625493) (lf 7822239225953552613400) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 11677581358) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 882795697320525860) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 140754334302278) (lf 1409359877)) (node (lf 1466531) (lf 12215148598) (lf 8560262128882793775160) (lf 1466531)) (node (lf 1400987) (lf 116558702215196) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 1135023662652096590) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 9597722763) (lf 3211609) (lf 7305793433487435923464) (lf 9597722763)) (node (lf 101716168335525) (lf 819740897712504848) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728707) (lf 6420241649148895789096) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1130511268005314572) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801155093) (lf 89620801110032) (lf 101165136543766) (lf 46732801155093)) (node (lf 855780147877691534) (lf 138546787237904) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 7084369473998944649260) (lf 16309215443) (lf 16309215443)) (node (lf 2105581) (lf 972862741730230294) (lf 2105581) (lf 2105581))) (node (node (lf 31337759301641) (lf 10940039198) (lf 17181491270) (lf 31337759301641)) (node (lf 65424767508503) (lf 117657945423896) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 864790089333997620) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640652382) (lf 1130522264866586662) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 11074183301) (lf 3244337) (lf 1130534364192292972) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 1135012667535679552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559213) (lf 6420241643651337650206) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1130480481410842632) (lf 1925349) (lf 1925349))) (node (node (lf 10537246859) (lf 3260771) (lf 108861046964236) (lf 10537246859)) (node (lf 1400875) (lf 819747494782369808) (lf 1400875) (lf 1400875)) (node (lf 117661100425350) (lf 9297942731852075089960) (lf 117661100425350) (lf 117661100425350)) (node (lf 1621353596925313064) (lf 16845488142) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 99516339626117) (lf 13087014928) (lf 11006246948) (lf 99516339626117)) (node (lf 11215908654132681343016) (lf 9297861658262689251352) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510599237829) (lf 94564443078700) (lf 121510599237829) (lf 121510599237829)) (node (lf 68727329300533) (lf 16845684774) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 119307280507017) (lf 1134999476013858856) (lf 135256305746036) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 7084306414808068325404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 963869282746941492) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 138001997414448) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 91268592222216) (lf 10134560903)) (node (lf 127004935774343) (lf 116561319559252) (lf 127004935774343) (lf 127004935774343)) (node (lf 516151) (lf 7895990176750040891422) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 882790748243132424) (lf 7852597349) (lf 7852597349))) (node (node (lf 81604190059559036492267526) (lf 3244399) (lf 118756785979406) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 819750793317302288) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101532535098123517960) (lf 105564391079976) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1639378441399517228) (lf 698140415546802196) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 30238650327059) (lf 10200834072) (lf 130853024677926) (lf 30238650327059)) (node (lf 64324987412517) (lf 94568200896536) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 7822239238048180518958) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298262528114529304756) (lf 15838961772) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269907) (lf 11543273516) (lf 9076689887159191650340) (lf 1269907)) (node (lf 101717107974313) (lf 6715398554930970476572) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 116560447045686) (lf 2056395) (lf 2056395)) (node (lf 3408145) (lf 1044936279022436408) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 140754334285892) (lf 1138823)) (node (lf 855771350710796430) (lf 954862082686738484) (lf 1044943972181000240) (lf 855771350710796430)) (node (lf 1564861) (lf 7896071240443822080028) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1135012667535917120) (lf 6510338079) (lf 6510338079))) (node (node (lf 92919001325701) (lf 3244363) (lf 882780298319101960) (lf 92919001325701)) (node (lf 31339370061861) (lf 810731499300257808) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620231151800) (lf 1134993975838048286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 698140415009931276) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3416479) (lf 118757188632596) (lf 1543675923)) (node (lf 61026184060967) (lf 1135007169977434128) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 7822203208151649861676) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503516619794991923246) (lf 140754333892628) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118208171532423) (lf 774706001822973982) (lf 135252279214136) (lf 118208171532423)) (node (lf 134702859460757) (lf 7822284261949826400280) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 9298113871936450363438) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 1130522264732368932) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 1130534362850115672) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 105557948653632) (lf 8560181070686570725444) (lf 88255274414894044227608610)) (node (lf 1548349) (lf 10469769244) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 786510) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3440987) (lf 8560181037701221892104) (lf 13624270987)) (node (lf 128105521160359) (lf 10469212176) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115941660810297348) (lf 774711499716657192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 1130531059214909452) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980840614172431630340) (lf 95668450738192) (lf 127553416003606) (lf 83418980840614172431630340)) (node (lf 1071961176664227982) (lf 786448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 100067101294636) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913395) (lf 1130533258909286422) (lf 7986913395) (lf 7986913395))) (node (node (lf 48929945329673) (lf 1135014319085289502) (lf 134154915053656) (lf 48929945329673)) (node (lf 65424633159703) (lf 6641539521041959993372) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 864790090944610356) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720439936224313406) (lf 1130533259983028262) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1130538762373087342) (lf 1105927)) (node (lf 1368103) (lf 1335368) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 774706002561171486) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 1130484879457419272) (lf 1925351) (lf 1925351))) (node (node (lf 11610988677) (lf 3211625) (lf 134149814779916) (lf 11610988677)) (node (lf 11611234443) (lf 11274616848) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 98967321215016) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 1130511268139532302) (lf 7449976939) (lf 7449976939))) (node (node (lf 6641530511650192507012) (lf 138549404860432) (lf 118758262374436) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 86871619387416) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 954857685445673004) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936101521842143284) (lf 16845832248) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 119309428007061) (lf 810742495423397932) (lf 6789149506826970382372) (lf 119309428007061)) (node (lf 35737953558581) (lf 756690505747988508) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765570287955020955674) (lf 138550545711156) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178761) (lf 129752774836272) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 108860778528776) (lf 11208351879)) (node (lf 6715398561535624495238) (lf 14228676692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575607) (lf 7084360459103108497438) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 972862740790706184) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 3178869) (lf 134149948997646) (lf 96217938911367)) (node (lf 59926672416781) (lf 95663954444304) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925323) (lf 11274879016) (lf 1925323) (lf 1925323)) (node (lf 16980484331) (lf 747682760227078164) (lf 16980484331) (lf 16980484331))) (node (node (lf 84023517438318590189256710) (lf 734173611149213724) (lf 12348489776) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 7822203197156533583896) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003799) (lf 9297978763947629002798) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896951) (lf 16375513115) (lf 7986896951) (lf 7986896951))) (node (node (lf 10478164980977407000588) (lf 1135014320024813612) (lf 828753594659766310) (lf 10478164980977407000588)) (node (lf 101717107875993) (lf 7895990175650529263644) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 9298122883533751631926) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 1130537659237564472) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 1130531063107223622) (lf 1204363)) (node (lf 8191210140077751713934) (lf 12080930868) (lf 1099005860212703280) (lf 8191210140077751713934)) (node (lf 2056381) (lf 10469572636) (lf 2056381) (lf 2056381)) (node (lf 778319) (lf 963886874261880904) (lf 778319) (lf 778319))) (node (node (lf 756688309476966532) (lf 3277139) (lf 1098953083654111240) (lf 756688309476966532)) (node (lf 57728185999397) (lf 83568118398992) (lf 57728185999397) (lf 57728185999397)) (node (lf 140750441906360) (lf 1134993975838097438) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986864231) (lf 738675560435449868) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013723795) (lf 3359103) (lf 17181081620) (lf 12013723795)) (node (lf 91277957943850287122169894) (lf 105559559241744) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 6715425585324827770924) (lf 1728595) (lf 1728595)) (node (lf 16040960233) (lf 1130494776001740822) (lf 16040960233) (lf 16040960233))) (node (node (lf 7896026205551489900690) (lf 819741998096760862) (lf 127556503011396) (lf 7896026205551489900690)) (node (lf 9002857885867424759956) (lf 83568118792216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 11677728814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585126035516) (lf 1071946881670430756) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 1062977065811017832) (lf 4630814725)) (node (lf 99517413531813) (lf 954868679756505152) (lf 9076770970644182138950) (lf 99517413531813)) (node (lf 8389140541) (lf 6715371534432717832222) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 9298122900026426048596) (lf 876647) (lf 876647))) (node (node (lf 24740957888523) (lf 3440993) (lf 78074720927756) (lf 24740957888523)) (node (lf 128104447385737) (lf 783713199668314128) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026937276495052932) (lf 94569274638376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 1130534357749841932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 105557613084688) (lf 7969732112650693017622) (lf 99516339626131)) (node (lf 26941189365777) (lf 6346382606463792283672) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762089264516544363790356) (lf 7896071249239915102252) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 1130537656955863062) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573011789929414664) (lf 107213658587176) (lf 134155988795496) (lf 10330573011789929414664)) (node (lf 135802505339063) (lf 711654508266242076) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564376788) (lf 954862082686828596) (lf 14564376788) (lf 14564376788)) (node (lf 3187075) (lf 1130537658029604902) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 76974940848136) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 138551552344136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091037) (lf 94568603549726) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 16845438984) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204107) (lf 3342697) (lf 9076626823570268815372) (lf 17043571204107)) (node (lf 15771984011) (lf 819749693805658128) (lf 15771984011) (lf 15771984011)) (node (lf 48933166964745) (lf 7896026211044618059816) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 1130522263255973902) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957683957892) (lf 756694357796782104) (lf 135250937036836) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 92369177608216) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 117659287601196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 13288128539) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878684850667668) (lf 94562832375852) (lf 828752495148138532) (lf 972878684850667668)) (node (lf 35737953558553) (lf 6715389547731715719196) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 105565330604086) (lf 1810587) (lf 1810587)) (node (lf 3457291) (lf 138005084799024) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 135249057988616) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 1135024762163740739) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292319) (lf 98966650126366) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 1062934733338279944) (lf 6778560549) (lf 6778560549))) (node (node (lf 95668115988618) (lf 3309941) (lf 747675606690611214) (lf 95668115988618)) (node (lf 90673421238059478307651596) (lf 864790088797028368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1941707) (lf 92365419823144) (lf 1941707) (lf 1941707)) (node (lf 2072813) (lf 1130504671472320532) (lf 2072813) (lf 2072813))) (node (node (lf 100615582834835) (lf 878297595318222876) (lf 15570108464) (lf 100615582834835)) (node (lf 101716973740197) (lf 7084360455804573614104) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 864786792409727022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 16510050422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 846763051944411276) (lf 107214061289518) (lf 8560118003799113007142) (lf 846763051944411276)) (node (lf 106115288604825) (lf 6715425576528734748700) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820701) (lf 954868679756595264) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 1130512371275055172) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3424537) (lf 1062957274601717828) (lf 90119)) (node (lf 1302559) (lf 11678277678) (lf 972878680487821360) (lf 1302559)) (node (lf 864792845495894168) (lf 7822239228152575868956) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2072797) (lf 7896161332227578953792) (lf 2072797) (lf 2072797))) (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 9002749773083725561864) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 16912769148) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 864777994706092062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1130537656016338952) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 3277175) (lf 82473304375316) (lf 26939175854089)) (node (lf 1062944631225090188) (lf 12080021520) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1613965) (lf 963862685677174824) (lf 1613965) (lf 1613965)) (node (lf 16980484269) (lf 1130522263658627092) (lf 16980484269) (lf 16980484269))) (node (node (lf 100615582834823) (lf 10469269532) (lf 2097200) (lf 100615582834823)) (node (lf 134702322573461) (lf 98966247473176) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 954858784151945262) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 747687708499165220) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 1130537660177088582) (lf 7158066364012550996100)) (node (lf 1351843) (lf 100066497511478) (lf 7305793459875714990136) (lf 1351843)) (node (lf 1466539) (lf 10469621788) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 963886874261880910) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885787659) (lf 3424599) (lf 8560117987306438590472) (lf 2885787659)) (node (lf 57728185999369) (lf 774704900767711248) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 10603986974) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 828747552983023628) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465171) (lf 3506559) (lf 1153040261795479572) (lf 29139004465171)) (node (lf 131403384971407) (lf 589840) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150867) (lf 810742497369554988) (lf 14430150867) (lf 14430150867)) (node (lf 2105583) (lf 1130511268676403222) (lf 2105583) (lf 2105583))) (node (node (lf 13745439023113) (lf 954849988058832926) (lf 127556637229126) (lf 13745439023113)) (node (lf 31339772796951) (lf 954846690329395224) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603545) (lf 819754094670823476) (lf 48934106603545) (lf 48934106603545)) (node (lf 9335178535360133824700) (lf 1130511269750145062) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 1108013062084804712) (lf 10000375941)) (node (lf 99517413499013) (lf 12886237248) (lf 1153052360986968152) (lf 99517413499013)) (node (lf 8389107757) (lf 756691605259616286) (lf 8389107757) (lf 8389107757)) (node (lf 942115) (lf 16912449632) (lf 942115) (lf 942115))) (node (node (lf 80999653353768227677749252) (lf 3162467) (lf 9395634188) (lf 80999653353768227677749252)) (node (lf 8560118005452542083208) (lf 774711497837576208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 98531217821735768159698950) (lf 7822203205952626606120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282128667113555558440) (lf 698140415144149006) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190661) (lf 10939383824) (lf 1098960780235505686) (lf 99516071190661)) (node (lf 26941055115281) (lf 7822122132363240767512) (lf 26941055115281) (lf 26941055115281)) (node (lf 134704470319301) (lf 11543314476) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 11007123492) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462613) (lf 11275624488) (lf 17181802604) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 9297870667660967264284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564360344) (lf 954862083492184116) (lf 14564360344) (lf 14564360344)) (node (lf 3318163) (lf 107762541953072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 82472499068936) (lf 4764917767)) (node (lf 127005338443943) (lf 1597518) (lf 127005338443943) (lf 127005338443943)) (node (lf 532543) (lf 783713201413275678) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 137997836484616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750407) (lf 3342701) (lf 9529851918) (lf 25840603750407)) (node (lf 59926672416811) (lf 94564442800144) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333745161) (lf 864783492666884136) (lf 57730333745161) (lf 57730333745161)) (node (lf 1639378441399517284) (lf 1130534357884059662) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 47830836387863) (lf 954846689523949592) (lf 118758396592166) (lf 47830836387863)) (node (lf 1482805) (lf 774702704026288152) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 810743596881182766) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 16846094424) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 253979) (lf 107213927219244) (lf 9076626836764408348708) (lf 253979)) (node (lf 35737953443865) (lf 774704904257503260) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 12214452278) (lf 1728715) (lf 1728715)) (node (lf 3211535) (lf 891813891691561016) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1130537660042870852) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 864790088998453300) (lf 972885277557686320) (lf 86441664369572064459407374)) (node (lf 516123) (lf 9297978754052024352796) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 963875879816708160) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605869320014209030) (lf 3342663) (lf 8560036922513145774088) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 711652306021711888) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744825) (lf 105563719991326) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 698136016963354636) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225005488064806924) (lf 3219847) (lf 101165002326036) (lf 1225005488064806924)) (node (lf 1433647) (lf 954863182198259728) (lf 1433647) (lf 1433647)) (node (lf 15906414733) (lf 138549740404776) (lf 15906414733) (lf 15906414733)) (node (lf 7449927759) (lf 1130534358286712852) (lf 7449927759) (lf 7449927759))) (node (node (lf 118208171532435) (lf 1135014318951071772) (lf 127555697705016) (lf 118208171532435)) (node (lf 134702591025317) (lf 819738701508034584) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 1135002771931119662) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 1130511269615927332) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1044953871208480856) (lf 2483101701)) (node (lf 1351717) (lf 12214362166) (lf 1153049060304551992) (lf 1351717)) (node (lf 2056363) (lf 9298113862040845713436) (lf 2056363) (lf 2056363)) (node (lf 193520556818520) (lf 117654187327566) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 11476770955) (lf 3277145) (lf 7969876220142187741192) (lf 11476770955)) (node (lf 92919941079177) (lf 864776894657298448) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 6641602578033813061672) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 891797947766325260) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465157) (lf 86865915133968) (lf 107762206408726) (lf 29139004465157)) (node (lf 1071961176664260774) (lf 14227767312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 7822239236948668891180) (lf 14430134419) (lf 14430134419)) (node (lf 2105577) (lf 1130522263792844822) (lf 2105577) (lf 2105577))) (node (node (lf 48929945346057) (lf 10603749406) (lf 127557845188696) (lf 48929945346057)) (node (lf 30239992635415) (lf 10201333784) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 864790089736650804) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640652350) (lf 1044926383417786406) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 1130537662727225452) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 116553870278723) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559197) (lf 6641602572536254922782) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 698136016694919176) (lf 1990885) (lf 1990885))) (node (node (lf 11610988683) (lf 3309923) (lf 118756651761676) (lf 11610988683)) (node (lf 3154485291) (lf 864783491727163408) (lf 3154485291) (lf 3154485291)) (node (lf 126457193447558) (lf 810740296735686696) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257833) (lf 747682759824424974) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525670533) (lf 1335312) (lf 101166076067876) (lf 117108525670533)) (node (lf 11215841098488869093392) (lf 6420178589958019465240) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007239381) (lf 11543363628) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727329169461) (lf 1269808) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007063) (lf 783720904101576748) (lf 17181868148) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 756690504137375772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 117659824472116) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 138003205521456) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 9127198728) (lf 11208302727)) (node (lf 100617059360903) (lf 14227767331) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 783713203023888414) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 1130511267736879112) (lf 7047258181) (lf 7047258181))) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 127552879132686) (lf 81605370723237347941498886)) (node (lf 26941055082509) (lf 864786790262095888) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 954855485617012776) (lf 1663051) (lf 1663051)) (node (lf 1639378441399468076) (lf 1130485979774369812) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 47830836371475) (lf 10939990040) (lf 134151559610406) (lf 47830836371475)) (node (lf 31339638464533) (lf 9297933715856727310360) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 7896026214343152943150) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 16846258284) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269899) (lf 13087637548) (lf 9076770951952484466724) (lf 1269899)) (node (lf 101717107974297) (lf 7084333436405832597532) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 9298113876334496874550) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 1130531062167699512) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 972886381565771846) (lf 1204359)) (node (lf 999886538786652302) (lf 98966986031156) (lf 1098987168514752560) (lf 999886538786652302)) (node (lf 1548467) (lf 864776896805077020) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 138551351017536) (lf 6376054863) (lf 6376054863))) (node (node (lf 756688309476966532) (lf 3293515) (lf 891787497708060680) (lf 756688309476966532)) (node (lf 26940786647049) (lf 819738698689216528) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231151800) (lf 963857187447881758) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986815079) (lf 1130485979237498892) (lf 7986815079) (lf 7986815079))) (node (node (lf 3422724115) (lf 3441021) (lf 127553281785876) (lf 3422724115)) (node (lf 61026184060943) (lf 105557948629008) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197523471) (lf 7895990184446622285868) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943791) (lf 10066550806) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782210711) (lf 783715955963707422) (lf 17181376568) (lf 118209782210711)) (node (lf 134702322458773) (lf 864774697781821464) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 963865984212058158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366077) (lf 1044925283906158628) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 1130537661385048152) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 107215269199936) (lf 8560262135479863541828) (lf 88255274378863047984037892)) (node (lf 4362575925) (lf 1134992876326617116) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 138546787385422) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 8560262102494514708488) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 1134992876326060048) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940565910645915652) (lf 7822194198753371848744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1062934733606715404) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321931657363) (lf 98960543219728) (lf 135249997512726) (lf 86321931657363)) (node (lf 8781505959233624260750) (lf 138546787385360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 9297978762848117375020) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 1071941933532561430) (lf 7852679251) (lf 7852679251))) (node (node (lf 48932092846101) (lf 774711505823563816) (lf 135254426697816) (lf 48932092846101)) (node (lf 93696104730989123407855638) (lf 6715326497336932417564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565960) (lf 105565196386356) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249050817) (lf 1071947981182058534) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1006706695) (lf 3178809) (lf 140754334629998) (lf 1006706695)) (node (lf 30239724216359) (lf 589891) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 7822194193255813709854) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 698140414741495816) (lf 1990887) (lf 1990887))) (node (node (lf 11611119757) (lf 3228009) (lf 135249326424076) (lf 11611119757)) (node (lf 15772000427) (lf 1134999473395925008) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 9297969753449839362088) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 891797947900542990) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822122132367603810436) (lf 138546787147792) (lf 127554355527716) (lf 7822122132367603810436)) (node (lf 7717953587) (lf 756688305114120216) (lf 7717953587) (lf 7717953587)) (node (lf 134705007206597) (lf 116559775957036) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 13153894427) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119309428007049) (lf 878300894926897196) (lf 8560036937906308562980) (lf 119309428007049)) (node (lf 31339772813353) (lf 92369446043676) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 864791189248278582) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 138004547862576) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 118756383326216) (lf 13355835527)) (node (lf 8486322024707362447522) (lf 1135023662652096579) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575599) (lf 810734799580200990) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 1130522262853320712) (lf 7315693605) (lf 7315693605))) (node (node (lf 783713206178758790) (lf 3195253) (lf 135249460641806) (lf 783713206178758790)) (node (lf 59926403915789) (lf 11677319184) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 1134999473396187176) (lf 1663115) (lf 1663115)) (node (lf 15906726061) (lf 1130494775867523092) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517546404981246148614) (lf 878288799225069596) (lf 13153894448) (lf 84023517546404981246148614)) (node (lf 93089501971846011145191444) (lf 783709904489005080) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 864786791201767470) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 16375832692) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164998020038606868) (lf 810743601377476654) (lf 1044926379994775590) (lf 10478164998020038606868)) (node (lf 106115288703145) (lf 783712103512260636) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 12214599734) (lf 8389402717) (lf 8389402717)) (node (lf 3195157) (lf 1107986671322202139) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 1062958374113345606) (lf 1335435)) (node (lf 303139) (lf 13087703092) (lf 140753058463792) (lf 303139)) (node (lf 1564851) (lf 1134992876326420508) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 14227767368) (lf 6375989279) (lf 6375989279))) (node (node (lf 92369178402950) (lf 3375445) (lf 140746615554056) (lf 92369178402950)) (node (lf 57727112224777) (lf 954846689523597328) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 954849988864278558) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1130493675819008012) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161207443) (lf 3383707) (lf 828743699055116308) (lf 14161207443)) (node (lf 91277957943850287122169870) (lf 12885426192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 7084360466799689891884) (lf 5839167571) (lf 5839167571)) (node (lf 17248936173) (lf 85222217875478) (lf 17248936173) (lf 17248936173))) (node (node (lf 7896026202252887867526) (lf 864777994370547742) (lf 134153572876356) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 954846689523990552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1135002771931267118) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719085) (lf 91269867372582) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 1130533264412213352) (lf 9463472261)) (node (lf 95119098552453) (lf 963875879145439267) (lf 1153040265150922822) (lf 95119098552453)) (node (lf 4094074925) (lf 7084306415907579953182) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 14227865684) (lf 942183) (lf 942183))) (node (node (lf 15944059559941) (lf 3473761) (lf 81373255860236) (lf 15944059559941)) (node (lf 128105521160329) (lf 864777994168942608) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 9297933724652820332584) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1098963530625744908) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670547) (lf 10939334672) (lf 9076536757075279380502) (lf 117108525670547)) (node (lf 35737416622121) (lf 6420169582758764707864) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 864785692898099244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 1107970730551590934) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028832560988180) (lf 92365419511843) (lf 135255500439656) (lf 10330573028832560988180)) (node (lf 101717107859607) (lf 7822131141761518780444) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374647448) (lf 963869282075787316) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195139) (lf 1130538757541249062) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 78074452492296) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 116553870327875) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 9297933719155262193694) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 738675560167014408) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 3178861) (lf 81373390077966) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 864785690750451728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 819747497601056808) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 1044920335231418382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957885309060) (lf 810731500307120152) (lf 17181212708) (lf 7822230220957885309060)) (node (lf 16308936883) (lf 9297915701458217795608) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 11543511084) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 13288824902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7969822186296669536392) (lf 107213927022636) (lf 1044925280483147812) (lf 7969822186296669536392)) (node (lf 31339772715033) (lf 7084324429206577840156) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827027) (lf 12214403126) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 138005219033136) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3260741) (lf 17180983304) (lf 1122313)) (node (lf 1384489) (lf 1335392) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 9297969747952281223198) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 1130533257969762312) (lf 15906709733) (lf 15906709733))) (node (node (lf 95668115988614) (lf 3342709) (lf 828740400520232974) (lf 95668115988614)) (node (lf 95119232770189) (lf 98960878764048) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663117) (lf 11274928168) (lf 1663117) (lf 1663117)) (node (lf 16980484269) (lf 882790749048438804) (lf 16980484269) (lf 16980484269))) (node (node (lf 118207768879251) (lf 107212853280796) (lf 15838576688) (lf 118207768879251)) (node (lf 101716973740181) (lf 810731500642664472) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 105564793733166) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805189939383) (lf 16846340214) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 990878240020267148) (lf 954858784151855150) (lf 1153022670817132582) (lf 990878240020267148)) (node (lf 7084382990303170461848) (lf 810733701276532764) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8389369885) (lf 963875879145553984) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 972885282054144068) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p38231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4640aa47698ede193c3b4528d803a0334946483f91e620fa9dbc6990d914ed6348825287870f141e182c2a76715242f853b1815a03629d7c73d0ecd0ef639e868d0ecd0ee61de83b908654eb623d83c6a75704640cd5281a5020c7a9d4c86911b908de10f803505ee08da9d3c11902b54e960a8839ca74702b407d53a1815a03da3c4c78d0f711e163c286570f114a860f592a10be14bd609f93a084fb08a435c827c924711dc97a48678832108424c4855882621dc43343b7876e248c4858854a7431814246420383d2080a9cfc5290e8923de48788f6a73b02b407c539b84560b54013537580ba4dd29ccd26707fa05529cbc3ab04bd4e5623b8492a727006433353918d4e130e25084c2a71f128403484c4a71b209c47dc8ef11f54e2e1ad8432a713106c2168302a70f08a435a8666a70b097c9c1c8c70fa94e06045882390464dfe48787d6a6fb235c426c90510994dee363937984ba4dde46388d29093243442453758942130c0459373910a24343ea5371802e007407c536f85a60cb29b6c53b26d7245c451c90b11454da62539367808a12f23a1c6670f1e1d0c2f8491388c612123e5c9130f9622ec31544b3893e12ca9b2c90d11094d8e9b1936522d20a048ab536585320a348a55363a29a45f41439160a6c3087c11b535f80da026239fc78f0e7d4d763f188248e7f1cfc2f8535b86de19c401c8238a6b319bc27086c8a6af0fa4416890d10ad4d563b087a2a6a704640ab5351830a188c10e528788fa4a1a9a2d3450c554d3e0f3846b02ca082a9a6c1e708de03ac106532788c64c9a9a5c75d0eae199a9a4c43d0bee183c9a3c62d268b12249a1c8c1118621ca10cc1eb04314d062d786268f4b15f43e688188d0f0794315853703ed127630387a482bf1e343d187a50e7a1a1c333415982b2003c0af449b844e010c347838f05720942050c49d082a126a04fc0a10016027a99fc52f004a005c2cd85990d6e133a3e0c0090f821efa269c07b09a54cf6316933b8f664ce648e88b8a66f22f4403c90b100d134e25485950d6e134a99ac229077e0ad413d53338d2a1b2a3fdc05d02121fec8bc53318ce208da989c4a926251fee084805b00aa4bec8b047c78f8e1fea2abc5470aae17c2997c6af04f51e1e1e28786a65b0d8c219532b86b60f22994c04f02b54c9e21e8488a64b4c5c42c5323921a234a990c119033d216e477885a899b12a4266531f894e089c0288026a63b149c2f847f7921e1fda474c90d11d14c6e3e388fc9dcf3b9c77285f0a63322dc4405317921e208a3c3c73d0f0d13362c584cca62b1ab498553138b1613425cfc535173d4c4608d8432a61f0464026839702b520ae2c487868f931f2441540b783de02da457c8ef115d488634a869724414c3625484cca61712a426753098d664c1635d832ea5f712a4982481f847e009a3e9c81f0c5a1f4c4624815a5f62052983c709066549fe28c87cf1035226e93f889aa60b1aec26753038d7209ea980c22904f94bfe08c8198a5fb1164100489991324bee48f88b8a5f3053c09f8026a5ef04ec0a48026a5eb0b4c19942018c0a0802979c6010abd4bc625484d2a5df22a431652ed89521aec26952db83d24b6a975c2290d7609f2974c5270ac921f643e87e3920a1f8a973c45109314b660f492d8a5cb247c44c487f826a21fc3fcc8ef0ff1238e48288e2a5c71e343d252e1921e21ea96fc6bb04f5229648f88a4a5bb202c45d47cf8f9e226a41ec915107922a693888ba914f230c45447cd8f9a229a966c1e925994b6e30492d9889e080a96bc881116e20a296ac44d255d49663049258a5a7214c485880ca59b182c96652d190f6243c46a52cf83d607bc07c52cd88ba080a965c8531216245a964c2d3065d4b1e3258782a58b494c48c52c381721b8495752c18d621e0a95fc08120dd32062398c80a57b113424952bb87fa124a95cc3f924c94ade1e892b5884e0cda959c0d304054ac6115822d08654abe1698308a55b1e3422d87070f4d4aae9488486a5531f3c3f7810ea54f21b4405c91510151fc694884848fa31f443f852a5880645d2951c23d08a60c0a10dc0f504354a8608f8218a53f0dec94ec86d10a324544284943895612b42f8493f928624fc01347ed888e17fc3f6529b81aa091c185529982461d1c2b0529786b64a56169845308654a4e0f285ff03ed4a46938886ca51f11540a1848ca51b080c0ff845502b54a2e2ff879aa513052c0f1528783d6060c10c52858d1a12f2941c821118f243441640ff81be439a07ec0fd002a03fa43ac7d310e91ef63de88c70c914a0693d87b2a4ff23cc492527d87ea024c0c381e0a4f72494422c8f3108949e66ef83d51b75210648f8840a4ef0464013527583d6086a939c5270ac149c648a8912a4df21ac936c91f102949ae493881d9186207248ec91f123949a605c8308a4cf0fdc932c44b0925498e2338488a4c3114c182525f8c92234c48688c6a4bb122492dc91d123e21aa92cc1e901ae116410152578c22185464d525588c610ec0f2833b0912030c43981f924a71f4440847ed83ca030c0fc810f101624543f652518c2218b2927c65d0c9a1174305848d04021e9c0a1876a840307a40a28200891b07a4100448b891a102c245463183ca17e421d81f68c5f079c30a84650415172631885c90c5d49361ee84610915) (ReplayFast.packedGroup 6 0x243c42f47e1921e1f823ddc90d0f7519264688648912b233c3244893919a1922432c8cb0c91175645a85d490c722c42ea486191661752292c89d0a4913ce44a84f290bf224c279484f912e13ca209c865082520ee43084128fbb218c20947c390be104a1acc84f06b10b4641d82d081571f7405540098f8600223ddc7bb00111f163e28008a84307a4a10543580c650d29e6c1d727994ff603493fc879f12a41e7540f89ba503a1d1c4a907454ed611393b4a73f1e3c9cf42378cee08da9c8c06927214d460f59350893b1e3424e534d8c3e4d329adc29d26b54af623b92bc899b01ec266531380f64c4a090c1ed02411d163c7874485bf08ac16f4279845209e213bc22904ed07f60f481fc83ff07a40ff420583d20812129c22704a509461138250849b089c126424f844e093a13ac22904e91b7e3c886de8f471e343d147a18f1a1e821b2c22d06c9092e113824a842f07ac10b421d83d6087210ac1eb04291e9e3c687a6a5171124945530380f24c0a99ac07926694bae03e92eaa7a7181c9564901884e10841e447bf82f6009a186c4e127a5097e34d822126ee097a183c30708320c32323c8d511a6243c48687bf12020024323877aa7c300ec9f0547f82aa007406c537b851a4deaa3ec07128f71acc9855323895216241e7482d8d3220b499193b6a52f11ec94b48119022104c4618864a8f30d9c0ad547780de0acca03483790d220da442c2a30d8d0e2e148838a905b0884250882d110a097c26283a50ad2067a9bcc28d04424ccc18a9378a8eb1cd42bb83b510054dee110831526f551ce05a80faa7a700ec9ac92d127c1242614893d2900705dc3bd8909100551c6148809126ef4ddc364546f812e51b600680faa60708a41e29302a8d708a41e086b904ed4a36304928ca80f08a4a0353c78d6e4f1aa34c53b28cf22ec450c915114151961b38134a7c3127c33793e0a8c74a9c2415459894251629d9c07d25d915662ac93b2896b127c25a54618cda1b22a2fc22104bd0e2e110869b0715517622b8432a8b7040c04552df84524b7aa2cc56f09894fae11093eaa5bf0efc96f54578d364feaa2ac0b10be1514e33794518d2a1b1aa27c1090115513633693b6a72f1cf43469396a80f1ae4a0353a98fb64ea4363544ba7521f6aa24c87b011950ee0e8943a8b234e0c043458f8b22163aa14c8370c9221a446848c98e2a1924475890f11914f4603293d0a67b18042b048f18d5a133e2548071099d23b616086d291130a3c02d86a528511fae309933c898f16bc5d440f186261a9c11084a10a2e512447688f1120a21a444488310fd6131c130817301e1512628b94478daa1c52470c90f11c1511633c85390ea51f9648687e4a8872414476544185ea19d4a0c543f90920d3aa1ec01d02014f3e1da8577279e4ff21a8c22106a150ee020809ca7ff1a0c9ff48ff906e1d4c43488fea7ff154c9ff485d923e217420953fb84420a2c9fd543981ae055aa1bc73d0f0150962b79424a86b1a7c28b84c2a84b128414786a7284a50ce1d493fca863074ca17c041013150b6442890d115616e2a15c22925bd50a604887350ef6242441b5427838a0272997c5550b8d159e114932e8ac7158c2ec8566a83701a4a0d44bd894e12f2a12d3f30989508e26187e981de1fa444454218c0a07fa1a8c25d06a22126424882ca83f11d41e384170925507635782b7281118ee31d863307170ea412f437f87160dfc219541ba7ee4fcc048c2210121506636a86eaa82f0e440ac54158cb2196c0135413861e03eaa08c4a1076a4f749fe93f3a7e622322c7c58f0be1503e02e93f6921321a4484531b921e2324324427b845209ea440d31b110150363bd88f52817243448054098d061b4a9cbc55b07221daa048c6a5272d023e04780010121501e1e0827aa80b127c01884b4a7ff129c9ff54039016205a9bfc2db086521ee9bf887aa80300c49b353ff809e12f29fec2210d4e097a99ac6af26694e1611081ad07524e1404753fb862609729fcc30f02014fde25086a30ada131246ec8dd106d4f4e1d4837326ae4f4a9fac5550722056a9f9c8b710694fbe44693ef0d854fc633586c88b0f1ac43c5865d0e3516062c385810be14fbe45b88daa7db4d9446953eb862a09729b3c49f0cf214cc25a459f89524d9a2cec59d0bbe167a9f4c07d25f54f9e2dd93e58a4e166a9f1c73d0d1a199a9f0c53509694da6346855126d14a162539284a7bf0ed49e948dd90d223743624175894213140ba87ff11154f76351857709894f6e9db805d27b3236c04687d9916e1f62268c1cd00da02721e7c6b700e213421e6c3cd083e0f3a9adc21f26b54f4e11093d28fd324143f453d7801e002c0cc53d58016066a9e9c69b00ca097a265c4a909954f46110811503520ea412f93cf82ee20cc3ffc8ef0ffd4f3615f809e874701dc267439f8746105c1cf52df80fa4b7a9e5c1850c46166a9e4c1450c0a15829e3c58909954f169e18db9088e347a9e1c43d086e10e469541a18342443c0da918c834306cc0dc9114833b068400b819ca7834f049e191570536463a9e1c29f054e453a9e0d07920e20a74835511da39e457c1ba911ca77f418c83d837520d54ef6113804904954eee232861526894ee65c383e71b6d441e8839115231a06a48995107a772443c0d89106a77306dc0d5912c8edf)) (q (ReplayFast.packedGroup 6 0x8f41cd558d889a55baac5c5270b3156263a3839cab0f052c1ce558580ea009aac1c0930595560615c9568aaff11cc3d8957da4d60832abdc73f0ed555e638987b2aaef04a40fb52cba5960dea44dc7b31136146aabac421060955ce0a8848caae3228c29d556f88ee12622a2c5450be155b63bc87b0aad720140dd556980860272453c8a7124d559e35b84ceaacb1dc43d855638d1e0932402c80b1009558623a83eb24c9557e026824aaabb05843b883caaab7098c19655598d0a0932aabc07b261952ee23a83f3092d4dce3f7881aa64b016c26e86a7011a4dcc2624a8f8cfa53ca3eeca9d152603ac54744f18d0a0ece021824e875f544c1b8932485db015c083808682e304640e48047297502ae10f84a10fae1f5498b88c726ca4d849fe84c3098a0bb417183b3075e05c43ee87c109e202aa93bc07324ed5556353825ca8bb1dac3b2835b28b94e06a7981092701023e3ec808e865301d4194543d80e650f40d15553805e04249c0953c8ff702343fd808eaaa301dca3d548b8a72522aa44c569074a5222aa7d2e12a9b00c4a8f513f80ea44faaa5c69b0d9155262278492aa8f0124127423386de08caa94c6912a5155164118238aa3b0134a8e54798cfa51e2aa1c62324e90d963a08364aa8301e41df827aaa7f0134347839704a154f633894f2aa7711d495c55398fb25352a9bc86d090d54d634c84df005e19c4a9346dd8dba0b7aa99c031011954c632e864d0ed554be338869529ae53caa2dc02b00ae516aa96c119071a056aa95c2ad25bd54a602884bcaa4f4ea4045457f8b0615fc2f8552589f617c2a5ed4bd0471548e3ec88db2665548617f8432aa3f19bc25954cf80a2533aa19c04f2865533e15894cea7d71a849f5551d85761a14a8dc38d04a1546603e9314aa2f1a84465551386e2544aa8ac6ad07455426350802b02065422a89c67b0471544633e84b2aa1f13d436f550d86b60f2a992d32507d152f6a5e8134aa171fe441955098632022ca83d38304b9541634286d2aa071abc369550180f2533aa7fc6bb04f153f6037809ca9f751b404c54f98f761f7c06454f7839a4d7aa7ac06b015a504aa79c03505de4d82a78c03b06de08e2a77c0650752517aa76c58b284953ae45185d4a9d31a3c12854bfa97e2352a73c35b08f60f2a9bec34f26fa18caa72c5d70b35538e325930aa9c3192c12754df88a64aba939c14b24e553760bf8120a9b71a1412754d988ee499aa6bd31711aa1b1aa6ac8db0c65220e01e867d29a60dbc44187c90471534e29a84b4a9a319f49b092d70969533e3578685299b09ec13c8251252e093aa65c69104a15326022809aa98f1a4412754c5a8b215bca1654c380da072c04b54c18086092aa5fd317047152f63fc882699bb0f4c1e683a919b952ee2aa815aa973050ca5bc4550c121232a5ac6c72967235497084b2a8f300f425a82390a6251e2a58c69b05260972a09c6a700d2231ca09825ca95f2ccc59a924f8b4a2cba194c3290d6a4c0289fc329249d44f689e856f227d516603394588f0f1ae43c354ad87e6124aa1ac62b10c222ea3f4c063286a0c5c3f454ab86b60e62a54c6b904f1529e3bd889711b152962d58b32a9470b6c33354a191aa1b0a89dc6dd015f02bc16f46cb8d9644eaa4fd2d10d85527623c8498a93714c42e0487d8cea029401b82f5019221f425954998aba056aa4bc60928e105d608a8174a92b4a5c2035493901618c21c5c065071552461c8855ca91f1acc978548d91a64edaa45c67909695226a2f93f30989521e0b584c4a90b19bc486548386260972a40c6ab0da551c6227848ca3df11e410a513f8aee47ba89ed13d0ada44faa2bc47d042951361ae8120a3db36240b98d6aa3bb1aaca1b51d3a3a647948ea828d23b91b3630481fe8d9715bc2b891ec8c671b3431986caa867156c942542580e24c32a08ce2102e6377a9fdc4f7016d3e467c88f930be14ade23d92b6a7eb109c1e847c58f8a20d29f1d3db0cde00ec46a92e109694f8633686c4a7bb0184189869b04b94f6e33786c6a79f234c3625385a7224dee9f993fca6f30b941b487c2a3bf477c9c853558cda1b32998c7450ccd4ace1d2878aa3bf223c41b825ca3a7474c8ef828923ad474e14882a323a5493e35a8278923f1fe400446878bf21a1a078c06101e105d60338174922b137c9ed490f851e4e12486c69b26f52216335888492171a6c9bc49078d3651c2482c069279d23ce034942491df1e4492748d183aa4fd2467c4db2899233602b945691130eac44448cb80b64fea31dc0650c75230e25393e2918301a4a0848b789424f7245ac069286522ce10f933091631e349aa41f783ca07da106c1e70419227630492b2846b087c11a423b843e08ea119c21f046508e610f823883f307940fc41f383ca07ca0fac1e503e912c624f84b0896f127c25b420f83ce083a105c1e7041508260f3820884c30884130425984420962262c4a109890976110825c84b7088412d421b88fe086a43bc4e127c1204e43b88128fe721dc3f9486991862302168c86905a11f6e43487da909f22dc42747c5916e1f12446c8b71119200645b8800815723cc055489191e6224241cc8f310711fbe47987ee90a7242c4294861922a21823e1c9150f85218e48f88628a4b23bc292435991de0d6244bc8ef120d13ce48284f290bf) (q (ReplayFast.packedGroup 6 0x9aa16c03103721feca1654918db64e1a0abc1ed03d217742f5815729220552b25c6970d9159161238302ac7b017402d80591f963e7c96f8f1eaa4f09fc153829f1f86546c7c5541580ba0a6ca0a5503851e50560dc808ca7f307b40f794149fcf1a0ca8140879046021a43ecf4f10fa3db27d4c059034e021a4c9c0a5020a032243ec99310fa4fe472d49d19ebe135c7b4487d9d3227444c98029021259147d4887d1faa4b3c76f4fd580ba19ac15284df0d32549a43ec05d0942042417a8029014a3f5443e900300a2013c7cb8f09043e0a5c11b8821104a20a43dd87e30fb2031c092808690fb042426c887c9fab19ac15284df0d324ea4a2d4fa9805251ec08482f520360a94b2587d7105e212c1a7830f2c7a013c7818fd51dae4f741768fa9034e06cc35a93011e520efc7f3564b8cd617bc0f685e50bba17ac0f792e1262e08dc7c8931f1ff613942595649aa72516ab22c72513a1590eb2288e4ac7b17bc2ee8510a7f317bc2ee93f8a8974c5c42549d193a210b421192cf06652746b2189d11e8d401e30a95f89cf3512c04549d1ac7a590c4e8827f200e0a5c14c82790d5e39e24e8d6492c863dc44e88237104a21347cc81ef03d604047655649ac7a264cb218f7113a2392c36a8e9d0cee00a414b9361104a238c375563d8bba17bc4c993f9808a14427ccc317020a0d3a75bc84904b939f62c483ca9327590c4c949d19f3258f475b49939cfa264c20d842d061217bc0f684230bba07bc28884a7004e08a41978fd52c8e27447cc93f91d6d3e6617782f51f31591eb23831706263edab23c5ef0bca17742f58ecf1dcf0c547734fd583de07ac0804e7d9326106c21683090bde07b421185dd03de07ac7ea8ea31fb23e2c17b8511094e009c114832f1f3e274418c81011da1264e20d842d061217bc0f685dd03de07ac73e8fd51d46590c7c582f70a22129c01382290cb6264c7cf964704fe4c2c11b8fcb10421a9c03488c704ba0c3c08089e101d63b42b23c2291f3e26dc14387251fa1590e2f781ed0bba07bcb2153f99d423a3c74e831305e227427d9c1ed03de4fe273ece7d0bde07b42ee81ef1f660bc417a8e9d2c874c7c2884fb38bde17747d98510a7f3093c1138651004d40f621d901f88ca121a803d00705020a5c73150079f0e0a2c72f4fb3883610b418481ef03da129c0138e7d2c86108c80f903d1f663a849679633200e3a3a81ec29905021c947d7501f83de07b498f8f46a00f0c4c4e84fb383de07b4253802703d6264c4f084230cee08dc412931711c6235439292cf2c66274407586eb1dbe3b8e31e86c49cfb590c0f681ef1d6e3ecc73e8027044e196c7cc82812616407c771882f262e54f4392903c9dc707bc0f586a700d23b8a73ec41b085a0c24b218fb31d6e07bc0f584a70952401c80f80370d4e01a473e8f9905de19f414093612c8e208273ecfb30952407c03486a7094e401c01b865103de07ac127827f27f240f415e8e7d0212136404587d52c8f231c771d4831dc54fe613f8fb30952407c2539007006e135c33793f92c8b4c6425953f980d21a9c0f781eb106a4f74771c25d27f23b8ab21c5ef03da17740f78229004e129c28856418532535c459563fa62e235436249d183da07bc4e889cf004d58f61788e9ca85b07bc0f582ed01f23a3a458c60308ae22c29fbc56d285a4fdab1dc38f049958e613183f5059158de2d78b26ac6b099c35e5633845608a419656318bf255dab17d2cd008e5762b16c18f032a009ab15c61303ca17e443056298b3a168429385c6ac4f0e5caed562585b20cca378c6f90de2199ab11c7590ebe199ab10c3470102044ab09c2cf01c6584ab0fc47d0c46065c10c561d8cae192c3b5561b8bf257d2b0cc47d03060852b0bc623030a085ab0ac623030a0862b09c33d08e21c4c940561188fa064c10a560f8dfa1442b06c723065d582e2fc95f52c134b7431556078c2258162fc95f52c074b74316560181c2083440a85c8abff172408787f38fe62312afec68d286612f4afdc0d3040957e610695f7902a18aaafac445018607e2af9c263066109a613483ccabe311743d155ef8a3e169c29f55ad8c1656b2aecc60b2bb157b60a1839eabd701dc2d055db8d1e094a19ac60b2bb50cc619a8421066157a60a29420ab7f1154adf55e784c60f32af2c5331c3d578e3b49222abc311ecaefc2632bbb240419755db8286576622e848cabaf1174966850b09390c7e389831eabab496c3d855d390820c6aae8c6b904ed573e2978120ab9b11dc95d55cb889e52b2ae4c0410135571e22892e2ab8b112c1fc8496ab8701d413a491789a64bb41e448a39146245aae0c4730c421ecaadfc14303f956f6345824eab13048cac455bb88ee4ae2adcc26504de1012adbc3bf00f24bfa983c0db260d211e423831eab6b1a2c1264847903a211a208c41106f156ce131832eab631edc05055af8d1e1a2c3d355ad88ba4b8aabdc4ff2af556ae22e82009147228c29f55a984de4eb2ad3c6fb0de6199aad2c4670f6152b623a94ac914f110c3a7879a8afb229c2be55a387e2124aad0c35b0739567e34484bc8fe31fc43cd559da5221e72965c44325961e6aacdc6b504ed566603a8332ab2f14ac090420f8c3e03ac107559587fa024c0f05593889217fc370879cab23050c1ce479f847a563c3cf8304ab1f) (ReplayFast.packedGroup 6 0x1d403c842d0bca108c2f58089054a406c7988edf0fce03bc73a833320821684823831727f11f9e80d85170db71c8482040898e5610a479d827f098635bc080807500f23f2c76880890a2e1c847ec44c389863f4414f8f8a89870a9414b8f968853274472d40ef8db61cac13f84290bd63cec35a8e572a820224152829720363b7c7cb805d020e1a2c6b781011d66006c005802b014a4e1c128824f071e0b843a2946b061e03bc75587e681131cac72b827f1f763c7c7e58fd12c7a0a7c34c8f8b09861a2c6b7888f02020ca475187db001600ac0449527034e3be272bce57054e0a947e14e579cae3f426b7c0491add39d6216842328d65664a034881910251126f1c18b03b935be3458301049d27466b78f4b00de274413f8f4f02023a0473a4d6f93a23d4c1448f4e93a3274413f9417013527469e381cb03ae09fc035806f00e23d642f285eb0b3210b421184290cfe1c74a40833707a227447a58de31dae40a4811901706320ed42b88d6e9bc73dc40f58c691db63ba42b783b51ade1c4c6f14c698632145c8f68c6893a317942168423066e17ac2cc8f2d1d8e3c6c7948f371e7e15b418c89d0a85b00fc04e4e8186023a02a11c00b282f00fc08053f98aee36229e3c27f013d4df633d837529794d761458313035a0ea4176938304b14c1602380d8a5db00fc04d47e5850a022a0b6c38d0ac103b611087e5118e097412c80ed0c8205b43dd52dfa7f24c2a933c6210419404e33582930d8d3ffe2ff84490f393fee93784869ed33da427284df1fdb14147fd4fbb9fa2137c7e54fb38a0a3f1a7c8c4e509ce3ffa7c6c07d29fd3d9641f88709ebf396c7a782a51ed13d667a78f69051a3d2a79dcf3b1f3e0a947d74f3b85160a4c7e8434f9dda512c1a74eab8fc2264a747c315287e4faa731c3c705120ea4660491f923e04d2729c505061132d6968946093bf217445c49d18a2e3622479c4dd11e524fe0d7856f264921f61fb809e865304047a78e99020a0424765806b1cb5040643e870110fa0ca428281011e9e07b421181ef13a2089c3458043057a094c01384a9127e499c74e8a370692277a49fc4a90a0a07b40f78e9d127d274643e85051eb23d3c43e8505020209fc74c80371e8e0bbc54788250fc6264c9678eca82033aac20d842d06523a3c02183031cc6394c7a78f3b1d323d641778eed104a213465a89d128f604047b88f991d953cee0218f469d570ca474780431cc63d3c14c8f469d3b27447ac4e8f81360ca2744ceed0ce2535a740c0431f6539e675982ef1f2d08ce1198eaa9ceb3d1c14a8f529ce33b7c1898fae84670bbc7c64087810e08ca736c08b27064faa2c8c05b0b224faa194c3291cc7394c7b44e5f83da07a4026838d03aa055272bc2a11fd9394e395887c9c9f00ac0188eaa9c974d740644ae1a5064faa323c02f00563a722f7c04d2c4d0ca643e83290bde1414a3d864709ca137c73c46479ce2135c73645ef86523d3c43e86471c96139426f8ae10bde3dc408082a50a0a3e3476982ef2a7a512c7cc45ef854a17bc2f285dd0bd63e4481186712a7a1a54b1f4e4b8c8e3d3c7258e811cbe1a5433882992c7e54f2323c3291e9e10b40f6842303de4c7c7478e4b1d0239b434a84d709c239c473a81011c9e0ccc323827f051a53fc731464783de07b411384a9004e013472980a5263e39b401b866f093e4f1c266930d26163a2472b85690d76017c08a8e630d8a0ed43234e8f83de07b498f887d09ca1cb48094101885a108c0f781eb02024c141d14e79a8f63fea570c5051d550ca672d8f4f06522b840848e9895c321f43908f4f054a17bc2f285dd0bd62b847478e791f2254bc8114e7980560a9402e8e790116548c7ce4e8f9d3a3abc73cc05d2a692b8643e87211e9e0a940f681ef263e2b847558ebb1d5e00c4a29805d1cf12b860f781ed263e0a94747900b20461a645704e8f83de07b498f82a50d2a3d64570c02b27b6236c3ec808b00ba3d7a194cf4f1cb60a941948f6510fa1c849678f4f085a106c211842906663a3c5688af12c8e1aec98092ed262616241e582ad07e20c0c58b833b15c13a3e08381091d1d3c0e034890c8fd3029408285170fd13bd603194229ddb0a64a9e432986523d64282887c9d0b013c3b7432986523d3a734c05d09890ca619482a52a720ca4152942d1cd24b84b284e69854a00c433784af10ee12d49b385311ea63bb408487fb01160694734805b03d23eeca0b8ef49cd33bb4084808b00ba1fec0d781a503da07bc1148e69055a3a1478180532c993a160f481eb1d093bb60f48e911d7e0e440ac81a5038e023402c8e949cd307a40f581090ff6022c0d281af00ba39a4742d5b702b20e4479d4e699e064b7c7764329a85a19bc7258e69006e0ca413f8299051a397c731937d10ee4d9c729953f1d094df6a038e890d2e527a194d64f0d261a5434b869b1d023a2473183c1280e4c0419482ad061e393c72f810505de4df2b27c0370cde07b40f486c9061a235472992e1262e12d49b38a8f0a623a1472f8391009a0572a16c66f03da07a4151964f0d920c3446a88db25c24c5c3ec942d1c96394c01b8a8f096a4d9c72f85311d0a01341cb815cac9f0a8cb27965191aa18cab27c69b0d320a8c0f681ef25c24c5c43b863311b61f64a168e4b1ce2398c7298a8f0452397c026964d8952)))) (q (q (ReplayFast.packedGroup 6 0x21caab9c32f2a6a0ccaa51d2b1294610caab6cde501c2320aaadc46508c2320aaaac34306923462aa9cde501c635c2a91c4632a4554f6a938d9caa6b01d413d552fa54e122aa93c25706824582a91c4611ae1545e1a18d9caa230d7c219550981be0832998c227071e0924998550388664ac416b8666aa0303f4a7f545b88a6516aa7fd0e729a7534c6c580e118dd53c668594d781022ebaa69c0df01c63262a68cffb269d531e16a80faa97b086493a94b380e603eaa58d26f0905522e00e819ea90b0d2c1a18cc8a90741bc8b0947980de09d2a35c0e10c3e0832a2dc30528970df421954478ea623ec449544582a20812a1fc343264d3cfe3028f3ea8470b5ca8752ab88c24aaaa0bc875090d505630d820ca80f119410653f988b2035c1844f9788aa3e5a9eec1730c36082a9e3c45302a2035c10253b58bfe57d29cbc3e709154e4e1228666a713109c18547498e924c6a9c0c45509194d76229824925bf0b4c182528d8e2e1c6433351ed852e4e0274ac4d71d291fa627187e88b230a2c2c851df80b64d72809c69b202543ee3089600a08f016ca81504189ba5052817c2992aa540a61589500a04700349464e758d2a39d280dc66d2c95405e30e96129f5300b47d4500b8c0e583a801c6212afd3fb622a95909fb31104abb47fb80561fea7e8c4532b1d3f2e01e94d09f8f00eca694fc380c2520a292c4a50a490d66112835885a3088c16844f3894613ca42fc4a310bd213e251884e921306a44844f3b8c423cea794c46d1e513a9e2248ea69f7701c49764fb7807a54427d9c0692aa93ebe347963a914f17ec4534fa589c650027cfc03b29153e760e395b69f2f1814ab947878b1a1e1a7c8c28d27b922de03388b69f17145c34f8317288d22760f4889c843707ac10d4f87889e0802180c68b06010d961c383649ee30144a634f6d8c1657c2278c2bd09e13da602893b49e9711cc936891d1e953d6623c96149e97188479d820b0ee205842cd441188220be279fc48d040602b497c4f3b88e61ec279bc4490bfe202c93881f72b124a2a798c5fb025611240fb4f2d84c64eb2794c6192ad93c9621c834909053c7e30495fc9e3717f4afa4f098c4249b448e820b075a1ec277fc6130c553be677486670f1e0d7c94a4ee984ce1c649644ee5917218aa76fc60f0bf218aa3d2c7a504153b6e20a83049daf0f6c2454ed3841a4dcc0884ed188aa080248fc0a50066247a767c61b02ce082a765c5ab0b9132062368c809d8f1edc9734ec38c563afe99c87b09d7711ecaad4eb3830611f41e34eaf884e105c11e83049d570cbc19980ad2b093a9e2ff81f89d471c041844ea18c12080a286c70709390c06024830104a51406280850d0be13a56018866f122a1a6433793b70062235446992e126ca12d42d38e689d2300bc338891486cb046c1b24e8180b652c273cd2e1262e51e273ac66b0d8539c601e867d096939b60368119038a067a72fc34121f643f414290609caf332c1a18cec8c8f07b40f786469c9f1dcc98d4b9fa6ee09724e8c3a904bd02265cf808900e2508c96f490f8132026c0eb82c28113022472d89d11eda10b421185050a16243c080806f00d60cb472b8e4f1e9d395e0358eca9c9f01bc74e8f4b06262bc2465c06911952e7e0448e5a951b00f433e936093a31cac7b6490f8a160ca2044cf6d0e560222466c01b2725232e35391de8fd306d45cf47e78cfa53c236dc6db152a04ac55546db826604b45464647844e012401344c3820e022a214c0310467514c077c66f29650226044850b1ed902260448f6d02020ca402a8233085201d40778f6909863a84015808b0fb2236c28289d089870224080842900ea03bc7b682331ed2191c039805506521a6c36d8e4f005600b47518eaf1d2a130c75d8e911e06243c3368ea7272e3afa36dc69b0202015419480891eda022c3ea87d9118e236ca5886db062a14149ed8fc68db7040402a80890652022c3eb8f6d0a0a553c8054647820201541948fd11d663ebc820802b1cd9130e7598e951d423b0c26f88c0885308cc214901b1d5e3b5c7b684c301125922214c4291eda191c2828e4e8c8f040426f805506520224a9c808a8bcb1a9c46544299fa23b7c7598f6d08521fa436d44c389ca3fb2214c4df09b21414801423380fe040403e8429058a108c03b842d065a01540448f6d0e4214141198faf1f0e3e7c75084c31f4908ce080805504663f648208f9d1d76402c261c4e52aa508ce32393890202015419484c3106a1f6404587e7063232b42f2823309ca39e22f2cfd109ca3f1a261c6a127d6097418c8ed08853040403b807d00f60154194807f01123db421482c90e4214142618fd91f8e3e7c7688fd11d461394a8444c3811217942618ee51dbe3b3ca428ed28987130c3ea87d9118e236c4e888cd2a2e41024e8cfaf1f6e514c7d245e581123db42828e4f0fce17942728f911f4a3c9472f88cd1dfe20d43ec8fa88bcb1f9c7278eb31e623ebc7389003014a138c2f247e79dbe139476945e581da40bc3ea8e5f1f523c22261d45b1d3110a62148fd11d46040403b8ed100fa3e7c02a80891eda130ca8480ef1fb1130e2728fb2885304042118077085a01f41968329011203bcb238ac881df1c847b640899eda09fc39584291e76130c6b7810100fa09fc3958429098635bc0808e571e76) (q (ReplayFast.packedGroup 6 0x10f43cd4839975e0f9c685479f8f72465a0bac7891f09029e05381748ddf0b4c22b86ff0f4e0e3c182417582ea5a0cb5381750556115c23386070dfa1e9c3b0848910da202cb548c34855710ec21c8be682eb05d41a582ab07f6342a155c1752d4e115c28686ff0686115c9e9969f047a0c84b5d830507321e7c06a80cf04560b5c09c8a032c46009c367958282eb5a9c37f817527a60e3c3b083d3091621b440596b3060e02e4155417582ea052c2338123186a10ec24492a704f11bb6a3181f284f330d471f85fd03ed05d60ba89e52d4e115c0ba835b073208f41ce875f0eb21e3413c95008c6b1bbc31a86ec82eb05d416996a708ae59bc11e8707060905d6b53845702ea08f41cc83218dfe3aba0bac3212cca5a9c0d2848b10da202c0ba8c0b087607e42fe93d30ec237aa0bad665091621ac93684671b3a5424b32848b10da202cb598175073e1d84155cc3505535a8471f4175845e5994245886b123a3ca443888391a16095c15582a9010a447c8fa942b2b36574413a8079240a48840ba914286435a9cb32848b10d6247405c84670dfe4e24b4e8d9d091608bc43888390642038c0818cfd04ae0aa2190c86b1082119c68582572d320c82b5fc47b06651ed63b887090f695af605c96baa713114c9c48398ad7708f418356b987de378ab5bc6e105f95ad6a3580e12551029e0a180a72bb2391ab59c43b18691e7e16984570f3d5ac606190c6ad5f090c1cc56ad845e0e6ab55d191229e0bdc86456a99abe3c6c71f54ffab8653fab53c0a71c8d09e60f581831d6611f421983cb0d720b5c4668278ad4b49b4a3556a388a63464686449d8dfa1272b50c5fd03f1029e05387930f720fec8c3969f8696342ab4ecd711bca55e630e9578ad3710f41a59577264e2f52b4cc7131c695a5e06d810ead2b332406f8c46ad2701ac03981daad23073c10c564f88ca51aaab2c2d908650b46a0b8928814f52e405382d1087a119cb27835b08f6559424483492aee098c79683c91d6605843b88c5b0c425a3e79d967da4d6082aab2c47b10d621b4936891d10165594b4086212abb3cecaae820aaacb21b4405886b123a11ec0c195652cf95a36a94968b8bb2179c2885687abe60cbc16c80f8acef202c1a49676ac9f029cb2796838692357ab27c0a72c9d59de4368488acdf59948ba4799845a5662053c2d10f320d2cb37846708a610f4053835b2cee08f41318f2d07320714160567788f60d6c1698bd5264e248440b9677188e4c1eae0930724cd59de23d81832aca33f2053c2d308a6029c68cc23d0e020c12053c467061e10f45ea80a72cca121a3ccc2d108ce0c3c68c8c3503d21e64ae9d2970f123f8a3ccc43d08ce122443692710f3230d24f2cf5113c955961e5861d2ac94c9e938880b0bfe3a9c3ce80b90dc2537a68cc43d014e12224f2cf4f252d0b4699382d12aaa10f4233848910da202c68c94b908ce555421e848910d649b4a84886d10165a04aaa843d08ce1224435891d06b611f4759818304aa08a41e587710d721ec43d7860d0c321c2410e80db00ea574c13c8d5b0efa2792168c2d12cdf114c0a196848f7f17cc94742d1a64e0d6c21e87bf17ee119c2ff80a7091252141688fd102461d1cb3747bf8f7e4c9ab2fc79105ae10ca3dfc4630686114c1ad843d091221ac436926d123a3cdcb2f96830f7d597e1ad847d03060f2c3b887af0e26309268ccd19276a52e45fb5327a9724c9aa84c6212a114c9eb2f93271b3958f67849416a64f10f41a1932710da49c4b1e879982861e64b3b47bfa4ce2f0a0c0c1810f7d59de3c987b92cca482a168c23d08a60e643808eae814f17fc22982e110da59dc40592711d4e4a2c3ce80a70ce60b42b1ec43d06864c9c436880b2c7a0d0c993886d24e210f43cc9686ad1301ac04d479988a608f43cc56878f261ee4b329196ad0b035c0fe56839786037c5fb49e5aaaa10f423195d3264e2f9c435886d0bfe210440592711e6e0c6c0fb879b0f3a106409187470dc2543c1cf824513c94aa6954881aad03316c9da8bc2accf599c699567f82f6565ab3ecd4d276a3092b3dc4c10a311e661cc839f1d5e1d1c3708798acf303f487353c98b76149c9e446d78bfe1e72168c6d705a2239c375567790da21ac0f28f3706a62172b3ac46f041959ce0f6835d252959c62ff84492cdf59ac0fb55fd81ea57f2b36c14d2bf543fe87f95c323e9505606f846f282959ae962928aacd320fc407565590d649b4b2a5667a76a302ab32cd0b07b637da4f2c9e50cce0b3c5015663a4ea02b4a5e55d388c64c9c16795d310d5598672185a71c7d597e6ce8d5f186a17fc92a565d8866596e93a80b3297959663b2839cacaf04f40a68026acab320c6f2861f190655b4106564f9abe10f46fb8c3508c2593ab29cdf707ba2ebab27d3b5254e1222b26d26f091159263a393a588aa4e92b23d26f041958f60919293186958eeb168218ac4f13dca5e5439808e50e2b09c0b91d4d583e2138419085a528ab00c42708320e6aafec0f3004d4a8610c92a1033d22064408f9eabe30e6c1ce89e7809a093a4f2c9e513ce199aadbcd3307ba2daaaccc35d004d5646229929525620d7c3335589902e562460b4847a69a11bc423558f888e17fc9da92c50f39562640593b4ab0b099407a8330aaff04f4013557786960d2465d47d18fa2) (ReplayFast.packedGroup 6 0x44a6310847306b60f245bb8f5f8ee20584b4746bd84ee114c2d9c7b7093909de2d986bd04ee11dc7094e5f810205941ef912d271241c2491c80924da248a68cc5e1019602da664c71321e5270e224929284ef16cc70986bd08ea11e413b83f71a1636741a094ff0d7a11d413b83f91b3a0fdc68592bf04ee0fe41fb86bd08f211d4685842100fe422c4e18df684ef1af421084531a321af423a8cc908f251e413b4cc98d7a10842298cc9047a0c1416187290141332635e847908ea117c2108e4708a633246b88cdf19060d0406f9509102e206c40587ef1ebe397c0a181fd22ea458405c828f0215397e66f842108a62e3c0408e5f02153d7e6058ea71cbf02e47514cc9aa7a342a35ec6bd2d85248ea358e008d7b332435e82d32a024cc466483f707f2397c35e82d31c8e3d7c35a82730d5e248c84580db1a1644a40408e5b252944a69938b529ebf114c35e9331199212641f583f71cbe08a41698e4704f655cc00d806f225256443918f5ea6631af472f8cc907ee07ac1f583f905a6342c99882730d5e422ca6b9295a0de397483c929505320df4835508b88a650b48455331aa8254d410a532788e6499c40b90e1186944a66238cdf17aa33f4235844928d64c9c40b50fd88e65a72870c449264d422eb2280969cbf1af496484530e4e1262664d2bd0d792dde1ad83c68d7b16ccb6c86bd1c260fe41fb83eb28f209d4ae180792d42531c68583411bee2ebca698ca702ca438235ec5b30d7a384a4e1cd9d29a60d0412b89c300d643f2501d26d2a6d270e1a0825721151af6b6c86bd1386114c24c83eb07ee0fe45018e5f199235c45bb8c6f02ca44ac894828d0e5e44d272fd6db271a01ac873969501be549c6414a03893201b40398e5e9387114c24c83eb07ee0fe4998946f13864e84a168a03298f33246b88b7718de02040b29066a8df114c1fc83f707d64cc424c8247012e5b7c9c6d2bf2db62d6c66f938d188d4cc624c93d70332025c00e80f71cbf5b7c501d2bf2db65a5487346bdadb20fac1fb83f91406441431193311cbe0df435e5331a8de342c95f8d7116ee365c040816b20cd397e03680731b3a342ca9395531cbd270e39683068d7b441422981eb2cbe0fac31187850bbe0fdc4e1849907f24cc435e946f2dbe342c95fd52706824afc5c746bd80f61cbc39386bca20b08640399274940707acb6c83f707d6270c229849907f2280c88294c72a425974b6e92b108664e6c09e81fd220259744e1965b1b395b767a88f4d1cba5b741458cc8acbb114c0a680d103f9596e16a84532a423e5c9cd962d027a1704b6d916120de4534886917b050a06d45ad5521812e50b402081fca98f114c24c96d907ee0fe4123838d012e07f4b6f96dd2a41441622991052cb6085488094c70605596e6ce9105140607acb6c83f707d6270c229849907f2391cb2e96dd256210ccb71800f2cb55b8e16a8453273658b408c83a10e8e5b8c1a08cdf17aa341c9458911123a3ca2b71d16120de45341428d0aacbb114c04b942d001e0c0cb2dc19f0c46596a882ca0303d65b641fb83eb1386114c24c83f9048e0e3404b96df2dba10cc9cd91050242177c10c51059406114cb6c849907ee0fe412380972dbe0fac4e191052cba49d431187850e5e1c9caab86bcadc34584873831923015b7e6648b77010241b4837828d0e5e41e2b2ec213140607ac22984992cba5b767a88f4d062a57463938f72a20b091c124822708a607acb2f83eb0cce1e3c21982d5273658b408f87852661280eb6c83eb08a60fe4213835d06fa0c0c5019101a7460852501c19f0c46598a4e1ca031456549c4e150ffa0c239ac1518e7aa0c3399c7e282a71fa509de12a82772ba209d4ae186af00f23674b6d906119be5a5487090ff075a4412830d4d320c243fc1539100adb70d0468556d98b665b5aa41c25504ee520c35782a722f95b5e22984931c255b5601f8098a78f18149e356d381020f7c83856d192423ca2b67c6ab0f055b3600680f6acfb186c2398f2902e659f2b65d6cb05360a3c8a556cba0da0a0c83556c9ad920a441479078ad9345a4153906caad71124ab59292ad8f0f7c5d7546f842a01aca37538988a601b49c48096ad8b47fc849829b23b54e261239388ad8716cc70956c180da067ab59c03f06055a76169832d2592036c384969d24cd5aa6138832ea95301bca5456a786660cb435a96a380de09eaac8d2a30e2e1c64ac8928cad4309d4ae18079042956463c79590ad3b49acae045b3890216cab4dc5370f35574e1a983a0aa03114cb4280d7071a0c0a9aed3d729854a8e37d935c8b6716cc16995d32a02035c95155d3ad3e029c41c85b32a0207a405395d2ad33035c181566f81a20c0aae9d5d3080e45d2b32c8e911bd545e06b96ba8b67545c0539501175e3e5c2e38e230b6645eaacdce230b6716cc71f54458c0a5112a9bc621269d54065f3834b2a0254dc685847b05a6114c11e83ed04c60c14964871d058554de1ad834308a652146cf8bf7047a0fb421e839b07321d1c091966b252554065f3834b2a020b4cb51950105a62f9c22980a7087a119c3808305047a5a6c9109536ab0711841ee8486aa03545c5f3538d82ca44aa9c4c0410731488691083e707ba337a910cb8f07b62d6a902d38d0ea5450e24584890876447e5a483dd18152f9e3dc91869083))) (q (ReplayFast.packedGroup 6 0x447c93295f1014e11fc11d91750692376c7008c1708da187406193b52662432440487472d5e247406c93b12c4a1eca845d667047649948455667a4ca51baadbc4552b6d4996af880a708fe4992a90d52101ea01b410a5653ada6010c1cc40a7814e391a9aed3a122e920e65cb967919d5029e11d96531072029c1f68c9faaee2f9a053c0a72ca620e411d8c9f26ba316c646965586922f9a9aed5f108f6599a64fd6532be220e423d835b047655dc9ae81e908aa595462d8c8d16a6311c223926307ce21b47aa883d24e210cc1668c9eacab57c41ad847b047655dcb2a844708aa08ecabb95f108f60d6c894955d04de21aca9092632d1e41ba9aed6b118b63234b40844726b95ac6b2a955d088e202443593b524c6305ab3cc0812aee45d483783e7285a5ac460b56559a7e10f423284892aba21aa053d6531072029c64680a72be211ec1ad823b2caa305c22a95b72ccf098c8945655814e08ec69f95f108f60d6c9da955d1011594eab08838ab6f050ca6b95beab13020c83b4839907208ecac4559bab362ebaac4cd5f2adb56dc5f3535da54e498a41cc83907ee0fe4225823b1abe5b8c9ae967920de5624a90806b2ada439aac4d67920de302ca1696b0a6bb08ec1fc83f72dc6329c685935d175d54de40493b4a6bb0594040912b26ba41ba9afd175223f594c7094b6ba7ae4d7a41cc8392de62dac6418c8d16a60f743cf4b6bade608ec5b58d331bb6111c23383492caa498a5b5c8392de65bd411d8b6b088e57c488f84552b120594a9b881d124e3cecadb917522560eac8b0860904ca4bfc24655b78692384aac4c46b172e5b9c8ba92631e1221aa88fd11f1a66599c6ed846710160d244369142a23f2dac88f91752dce0d24ac49536a23f11ac7848809276a447c60b4b6b88d634fcadb8b6b087a5bde243926f2a6d5bd6b7988390476422eabb908b22e95bceaf896f188964e5241cd4b9047620e495c95f1047611dc41cc0a71a7e376c6468c1710724ed2849c29121255bbe16c80cd27f55bb62308482add7036ca6956e98d0a1a041cf56e7972e0d245b55577aaee5b7c69f56e58e12036c19856e39a160d1c6af55a9832656a2b6fc34719d5482eb2983492415596eb2d8ddaadbb0b443d956db845608a4197568784c65a1ab6cc26f2b5201cc198557dab8211cc310957cac6703e4b1956d78d1a1442b69c3992aaa093ab64c26706614dfe3c8937e876324741d887092b810ec623581e724da247493383b101b621741668332ad8f064c0c68026ac4b1c24b1256c388d651aab00c2432c010ec623686211e760ec410555118f1e5442b57c04700920e7ab56c42705b2036402396aead435a54863531d8c024c72b4fc00b01f55a761c895528dbb02cc36e56959abe030c61a568f972e0204675542da85a00fc00a80d8acf32e3c0408cdeacdb182422a966cacdf202cafa566b8a1e1592b34c52f0be1053622a814d2d5d56deadb8d3eacbf0eb40de565d88721222abfc16104aa0f1a0dfc819100e06fa9c0cf9708aa07a430494b9113a408cabf9380abdf1d1c09195eeacb72e5c7048e0f0c321de479485a70a3e05ac2be54d7aaaa551c1cc4c9f9f2e115464f85fb0c121e6c10187470172535ab22cd3f202e3802af8c23b1b3a357c80b8e34aabb1884239926d123a5572aaac3990d1e0e72a9ed5552a7a35f29c9c151274a0e7c1af9392ab870e6c34595f08377206440381baa6030b0c165806f2601564606f900282174dcc08555538c0e54d2a9ec343067a34faa9ac6fd0f4d549e30387a6aa47247479d42fdacd20bf2a80c255079153fe0398198a9af5ab417c54d38c460872a4ad29109115216948928a863f11c4071831ea90711e493a54798c46065c10e54398d721e0a9c6d253124d4cc6b3593b4a3ef08ec6af508f88f24ae2846c29d23ed42068469081053a423a94acc5b01862f0a910c5d70abd0c862f485db0abd0b5eb64907122c60a4c8c7427782c206fa11dd25904764f4c13b423b84ee1c1c229823b047a4b7ca4282d707da548c1e982770ec25aec05c82a9986a10ec243886d10160aa216bc277047651e43b0823d08a60c84b5d8399060a0354a1c822b05ae009400b96230d9e026416549e5a54e121a3d2c61b0f49248e5cb9221182d20e62358922900b20140e146bd8bfa279211dc23b28f220e435e82770f1a4a54370808929294a5611d82d328f220e435e8277266211ec203423b84ee1c1c13b93d30d7a4e2441c917f04ee1e4c170836707220e3c886914d007219dc11d882511c645fc1708634a44304ac704489b8c3a226a46bc8e311ad422e910929519d5397e2fe843b13cb04ac0fb48398d7a09dc3c6938d1cbe51e48459483252e27947a98e5b054220e46755483a71a397ca3c908b0d7a520c6758b972da6376a845c2d32116531e035806f0659521635e8e129cbf4e3420f847f08f651e472f9483a4425a7c8ba4e5f8d7a33ac5cb8ddb1cbe3232a3cc6bd28df029c709545b830e56a29c6c6bd27124e34b6b9175014e20e29c6c6bd271245d49c693a19072384a9c6c6bd271245d49c6847d014e35f464680df2cf14e369c680a724414e369c48ceb1afa376ca419526a713521467583411af94cc63c6845328b60c142ee838f0f4d427e84f91fb050a478a993c453048e59ba95fce3f025630d294ad6c71bed) (q (ReplayFast.packedGroup 6 0x10e469347af8d421a943d75429844250a412d5723887a1e72b90d6670e7a3db2b8fc52725e51d0e35b8742ac4f1784b13571d87fa56c2b8dd14312215c66167843f0f855c5e38093f8a73b005c9ce5715abb258bc0ad549d88ba5272b40c0db2d013d7e23d826308e618847968f5f0791540640b881b0f8621141a9950106355c4e227949cae23007c00c9632ae1f1c24b7f570d88b610ca961c26307ea3aca949d2c325255c2e346876a935302e44d45709803e006407b5707803a005c07d483b8dc20c1a1bbc1290882079441d83768bdf110409485ef1fb15c1622d870704764f4ab47ce132d1e37dab7bc4732ded5c0e1b183c8ae03098c23d90fc86f30d541bc56ff84c611ec96456dd88ce5b72b7ed6150f095bee8c390f9020e41fa8a1d26d123a450a965c74f0bf604b49654e2f8c32187471756f98e121eb2b7ac3d906ed568e23a95a28a1b116c28656f3825a30aab73d295258a229ab69c4492da55b8e1f189e51fb15b6646b86eaada724844949417a59e505ab58c22704520b0ab57c23f01aa0c1ab56c1590256443a95dc47925750ede0b583b6ad430d841e5569d88f25a5e2268498ad2b1bf43d0568f87aa37423e2c4a10f895a1e3b88623030a4f9a792d26d1e49402e25384ab24ca402aa65c2c329960b22b40c1610ee21c2495b567988ee568ab33c73d0f054b4e96981f2892b11d41f88494acb71ab433353058e8e4c12b12c417079551e623e947890a71cf4b0e87829077214c41d5601902207ca1b5c36b05f157c693790c0abbb098c95b47c580d21f147d94f2590d63c92ae2c47b04c60fc4ae2881d124e3cecae087710e125772ae2c3f108e61884520820b01b60584ad4cebb084e3cb2a3fc04728fd4b3e22492ceaaef0d8479646dd864e1b72ab6c3f1014155ae19784190925559606d8ebaa997010caed546f8306507a1dbc46d0ef20edc794542d85c6104a9eec26f06594e863428250a6bf49b448e955d084e450a9aec2d31ea6248440b9142a60f04a4ab55305845e0de2967c80b24e24a4c1b9928aa5870dd49455295888217f409981f6a41711842434f53889217fc40592711ea5450e2399306a25301040aa50c188d64f727b6c64b0ecd3d4e75392c30f3926a616683089247202c0fb480d80a2532a2f7c80d10a60dda1ebc041002e05521e1c6810ecd0aa61548da707c2376a154c3d707b636d213cc4770929025e0078017012d08ee184830502bf0124a7440a7814e115c13c95d92d3a08ec053845704f257c4154847b06b61e340f4843305b257649bf92b121823cb413183c902be554c23d835b04c60f2479685ef0e5e0f0a0afd5d9027a58bc30584571eda17bc541815f004e1aac03682c68ea312b4253855c865301349a942ab8092011c1cc4279abe20aa4053823b0eaa0ca41f695772d42029c22b823b2aa61d84af887550ea20aa419483ed285a0e4449182ab07a655dc245886d101609e2491c9232d1e418a194c0a70ea257c4154847b06b6115c3c6823b1ea6554c3ac875f21823cb4131832907924ac44d4961f2b5247741e182c9048602624d4c26308f60d6c4d4928d2db25a1a860c0a70ea257c43aa823b2aee4d727a9c75508f60d6c22b878d2aa61d843ac875f1ea6482cb56800b28ba4b3c75d4f53a7423d4c98242a98552029c19a95f104761d5488f95c48553029c22b955328de1d4489482a9014e08ec3b083911c265a0c8605129a8de1d4488f82a904764324b00968322e90e0622b849c855351bc3a8911f0476499405c95f1055211fc05384570f1a07ac95895530eb21d7c709928d2d06122c43887ef2286101c1c091292945450e3a8946f26bd302e6fb8a038ef2390a154c751014e55b4966823b0552559494a955b1abe5a0c8a180c310d6302c5018b48ac0334fc0618c16aadb1d44a37911f014e55b411d95c5ab86576422b969d22e9570eb418e129457142c3d34279945609e2ab6c0b905531d44a37911f014e115caa987612aca556c1545523aa4621aaab2ce1328df029caf8875588ee3b1a3a8d56528dd18de3aa86370ea1559605395f12a4311dc3db95c4a60b559498242fb88720bea894c2672d2e0cc2860d695145643024d4d129135153c622b95c30f4d535e9a996d2a60b4c14a6b52bf80820b02933c333065e01d49ce52318f0a48c2932c02100260362905d6ad01b207bc21951f78c4211cc105508b88ae1d8430187a6993f11cc7844a4188e6499a515d2bf175d20e625d815325e5029e8fb956d107257c4053844b07f20fdc5158a41148653c48374a4388fe5482520ca2b10720fdc1fc823b1a162ebc040906f285a5a82515c83907ee08ecb7145e78c0214442f385649073391c8fb8839069249945f34839abe228ac1ad80a7107256a49329680907349948fb965524ca305c8fb93310e8e4ed4404891d2be2029c700861d1482290c64f8a2b06b611fc11d883904c63cb41e4818d0ee21eb438495f3065e5804afe4c9f94560d6c93295f1014e08ec0c18f2d193d28ae93280a72be208ecb33908b1abe58947cb8a2b01ea086cac296790c461c8c905965a94574994515917506925a02515c4552be2029c23f81eb2d020d247a892b12d5e0f745159380ad5f25ac9c05681948629049c0567988aa11fc93a82150bae188c2468e6d027a0b24132819eac4b599c11d8d5f24ca) (ReplayFast.packedGroup 6 0x513a3f2c02f0fc9590e02d828b01154e3e353938ea88300dcb219440afbf1d4c31f94eeafbb453c8b1828520e15f6e2d28edeabab119c30c95d524c55f6603783c6ae975d2cad25741882a105c26993b3078d4ce630a862d26723ceaae4d7412b914bb600a92ecafaf4c6425b4ebf8c263afabeac6010ab94b5e96b84b6afa7519c314563b88f258eabe8c16508d6512a454c5ff0c4e22a494557cf9386500c10543b786aa0edaac3c35b07de561abe6c44d29595f2e2fc8ab4af934d0c2e445b388a216cabe3c3d509095f1699c85c88deb1bd4a8757c38e061d743d348a3914e1d3c45157c1888207dabdfc4711d8542de85b84e509be4832bdec9030ef551be1f9946e9d230a7c7485041805e4102811c1e920455e9e21d97a6aaef0fd4abb4e2f8c2638bab3fc13b2cfd55e62389578ac631104b18441b885a0224370841b061102ae03480aa905b01a44164eabadb63aaa208c43f082103b602f80ec99bb058466e547580d251d248bc07b122d5dee21d977a9987119c2388cc2a677184c99d862aaf772db42d58d5c898f16d426357b9888e1e6abdbc44503f14e369c68630af6b10541e557a7888a5e9abcfc17d02415dee4f281f886bb04e41ae575781be5d5ab9bc4651d9d4eae03c93aaaceb202c75380b908a60c242138f36a4d33cdc753842724d157de06f9674802b005400580d8a45757dc31652298d76199a903c6152c05428e45d862c95375cdcbbd905f021242f236fd79f15350b7616e86dea143428426b90a2a16f484426c9214a14b48a426c922aa133429490c9099054e481a857d233215d42ce21d9346a15f42bc85990b6af67426c84a84d7212d5d2eba589269d7f3afc3164cbf997e0d2456b57b1883e10541cd57af8c26119c9a3576d844e5db2bd6c60b0f4d5eae1498fa0a1ff119c3f55061a1fe4182059c0b308655ea62fb85f9183d55ce213835b2ae55e9e2248d42a88b1154a224935926a2c9abd2c08303815e8e837917d05264582ba6c35f2e992c9637f908a95372c9454d50ffa1fe0a841528feeaf43595c246577f8fa6290291dc4ad0cc619643c185a0a46f10ec0fc5233a46648dc26c923aaedb08ac18250b389ae42ca919c4df09ca48cabb1d60b17712ae6bb18ab906965dfa931c43d24c52ae6bb68ab8af3f16d42d78a9eaf3b1b84044435d8a5e0d72bcdd79b17be0d0c5ec579b86920cf45f7522d83162dda852d0a505420a8c85b50a5a14a0a9491657998d021a141cd57978bee17d470657958ef23842bc9d26f2cb95e4621d843917d15e3e2339494af1b11d423b92eaaf1732842d28ca4937726dc1a489baaf13115cb1187a69d87184c7615787875633823ccc4550f320e741cd82272cad5e16bbc901eaf0711849a2577d844e5df249ac5b5154124cea6e8935067624caa6ec3490686273aa08c5a928210ece34583b286bb0d74a6e57818ec60e6abbfcabb068a5d8aba6c75b273d3886ba685ab0b6a3882a52cf710abe0e5c2ae454fa94a2a822a2c54f0a8921ee43d9046aa07114ca814c2f8bee17e42fa8c2eaefb08a4160575d991e5d74624577b820e041482e5779887610e421e8beaaeef01c4b23c043013557de40a820aa8971854afb820aa3cb1194b2351d780865a221c4c389289547566968b0b2c163012842c60f0c55420e0ed838d03c1420684291d521060a1c14f9080a3ab421415382912101420e841829323a9421684291d705060a6c84051d7a3fa0a148535085a3ca475c1479084aeeb2d742da8cf4aee75d145d685a517515d0e55e9742aea35d4470857718b6216d470f576f80e601d45bb576d869230ea659c33d1af52b265648cb2aed711540f49599a56256642195753862e0c4c8b6574b90d218b2b1bd637165d5d0e6298c65067a2afa659d74b2e865d4c659574b9a22330c1a38aee95935d2c5645495887a5254420576996aa16c46504abd957a31341a18aba957b0cec1a48abcaecf185423297658c5a20541065763987e314c1a38abeaec300ac0848fd4aebf382c2d78dfaaebb0f6c642575b973216c470557599ff60832babc46f200d5d562308d72aea70ce419e8aceaea3169470555f98c2a1194afc574f87ce0f74566574d975a16a45d05659873a1cf48a2d5552cb144868a29099034e4482ba2c5ab0b6238ea564d74515b20d14564574b86920d0c1a58cac964b16c45925749887210f457544e98b6a020c27457478c1e15e2a45c01529155d1619d833f158d5d0e1a0833915bd5d0600b800b02b920ee33186510ed50c7619c82cf06391e8e301934b0f451b5e224880b24e23a9c36b80b910755cfe1aa9718ae7b4ef4aaf81fcae771a3c3b34823811a208c9b04021ae12008433356cd80d65b3404c54ff81ee53fa154c2a919be334c1ea8ceaae7318142af414181a205040fe5737a18e41bc08190e6ad3f0034b4f573583960862b99c00d001603e2b60c0972d8103de00e801701ed0086466802101ed5cc61fd8243012a0b02a65c23119d547768ee94caae5f180c2ae572d81b658620ffc609028207faabbc17d2aed58ee311963aad0b1164b42535d889a11dc9ae572b87c2384ab94c0df1da554262389508ade704a4b7953e58c464f929afc47b26bd558eab195b5277a3da4aaf85e6837711b431081650376082ab93c23122990dee21b837a83ff034c0ff5725886e))))) (q (q (q (ReplayFast.packedGroup 6 0x16247894fbf93a23d02789c78f0bc617a43c1859a9ddf37d43c78f332092401482281ad0f1600c404685890fae40c49708fa49beb1e3c6fa9049200a1e2c2718589206137d63c784e709ca4044415900094a3137c2728ffc91ff19ac362425ba062137c73b40b781220b243678227085610941e3809105921a1405b87910f1e600433384a9085610941e3825b11fe2944745902b09b24042528ca3107560ed479148ff9cca3eac26c8fa68b0f0eac518425b8bc617a425485a1085610941e38a2514a21de47fc8fbf07523d0212cc2591cee406426c900084b3096473784dd1ff9096626a84e31ce502de3c796ce812309fc15782b904b2161c12d80912ace02dc2158425078e178c2f485990f0920ce7f584db1fd102de99180b7300254a49b4855310663fa47d597ef1e5520ce99180b70aa64da42ca86b12ff210ac21283c70f0a15a42dd88331f423f1477d93d11e4120cebfc88dd083a10ac1ce88ff10663c7477b8fbd03520dcc5c348ff9f463fccc0893ea906701a445a8f2127d63ce205bc42b084a0f1c05b84d71e4e3e9c7f283a91f923e9c217878f084a4b041979499201902debfc8df48123096c2c3825905720abc13f80b72ff2024441988ff1beb3fa47d58f2b1ffa4f3c1c548ff89ae3d6a419c5e30bd21684021841d08561a44a9493690a62154c1ce82532d0a20cc7fc8fbf1e823c4c484905890671074215839d2ff210941e388331f463c8c7f48efd1fea0ed42bb811528ea36940948c0890675fe44198f1d1f563bdc7de83ad0aee0dcc6d24833875620cc79e8eef1e5619b41b9873511fe4ff2419c38b1066225c6fa85772fdf409c4848f049beb0eac3c693d11bea36943bd874b1e2102462f185e90b425fe42158425078e506c04890191fd23eac795902b075215c46f940b784b6178c2f480b7291f166ca1240b780e212a412d8587055e010c13f842f0bda178c212842b0bd2089ca3d832f2862048410c802701fa02dc2838f7f2fde3d6c34b93cf918e19bc9e7425ba91e133412c948f09a601b42c382b9055e09fcbff98071f5a1a6ca3d825ab00f13847ad425b9f5a3f3c7f59039206a40041d583150cde237412d57ff884a523cc0086b305720af420e850509261cc63c48730affb0eaca4cc3151ae5523e12c8587291e3d567aa8f60a91f010ca7b409189b63eb47f590392fe201a4048866b11b9506ea0d84d709b64002a0dd01909c23ff27aac4db1ecd1656335866d2fe65fb22c3c2bd1ed5096615e941b0b0e096480e4587a8360af413f9807118e0abc7d88fd326ca01a47d993fd271e4fac18783a51eaa15a42c3904284b3506c15e827f300e231c15c8fef055e3ec47e9948f1e661e3ca4c8ee1062601847e1825901221a4c1d285952091526615e82af0572506c7e9827f300e231c7f78fb1291e3ccc021842f084a5544197980ea91f1e4403294ef07524fac34982592ffa410aa0dd80726ca231c15c82af04fe1e44212842b1ea218cc46a92e129320f1cc09869b1f226054c05878f0bc617a47918ec91e5e01aca0d8f41291e3cac2cc80690f164fac3588f38a91f1e442f684310bc6176c11384a90d6e1d0cc00868b0d1e3c9c79a97ff1e79506e79785e30bd21dc41d5941b0b36096c7958315291e3ce2c0acf910d3660547918ec9302e3d041d593fd04b63cac18a95511e71605e9918f2b00d23ecc9c793eb061e15a42c38f38b02b1a6c3c8980b80ca53bc9ef825d27d63fcc7fc830f3005526613f82af0c662354970980b0d261a6ca4c97f8b01709fcc038f51118e1e3cc05981328be0e947aa98150d6e16562ca878ab02b4d9413f88c727d6517c1d2825d061e1e143c88569098a60527aac2b91eaa09fcc0388c701223dfac09c2af1e9952662158425055e0ae4c0983c90952010c3c8878f0bb617a411398010cce3e9c34782451f7a3e7c77b8e6d038a04642c59498b02712a43c885ed0862178c2ed82270d6e4c8c3a198011f5a1a2c3478fa71f6a5ffc7de580bb016134cc095815b0064092c09c2af1ec201a47a658119fd201a47d1580b855e0ae4c058f4d1eaa0eac7bf580f80da03f404c96152aad6036359871ab0170abc15c842b084a0f246ef5809838a4e9ac03c2bd04fe234c3198f6ab00b192c3c058038d621c6ac00c7910f1e089c25386910ccd5ffe339853309615ff6187871aa6674ccc282904ca6ab4d547d18fe50d364f6a9aac4a90f221e3c11393550cce1a4c35993db26664032bfdd04d28a640229aac68b0d1e5fec34d93551f795fee4429461209d5fe634c869b1f555fde2828fb4afeb14148e257f38a0a413abf8c50520655fbe7a68f511f223b32bf6c66f0cda403a941c6a705023f0c9418a8cafd70bc49b057e991ba3e42bf3c06f00860abc04d57e58cde135c9db41fd889e07f2bf1c56d0d461dea5cfc69b173d5f7e77f934324155f6e2328615268d5f5e07097668d0f1a1c94556c58256270c96e97daa84f00c433a84b490470bc414b882282bf0e3c0af53d980620a9c34c93d927b523de2de8531096122b6a62856f0c7e16e43a988f71159215e0368041284d18ee1d483e910ae5b14463863aad8b216442b88f7118e5f7a4c9c63f0ea51f8e7e189930fc620c29abd35727f94226b62828f05064222424c069062a4fac424834c91cb5f5c47257e180d60262a27c02b0516) (ReplayFast.packedGroup 6 0x10ac0b681d703a63f94419d369073905b62c385db0bd2506c4199529093605b2124c78b084a01ac2f1806d00de161c217842b0bd20cb41248f6b0d561aa43edc3d10b4210942f1821d1e9a3b347b98c691e311f167998fb1084a10ac7318fee84931094217878b00d601bc196801b01221e443c782270cce1a141248fd325722b223c5c0912c8d1b0611087c48b0f161c65a888e8b0f1f6c41586c1200a20ac04885871ee11b063ed84e70d821e2c1528293198239669f48fa69983089c34883c51f4123d603e947a8f1712a404887910bda10c42f185db044e1e2c7b88691101a6004a9482e1078a1d0c1b386930d6614c46608e59206a41542a890530e6a1d4c47a88c727be133479c4e59b0021a4c36280911ee20b8446a88d311c2231ca0c85e30952089c2ed87910bda10c434887430a0a471481993df099a3cd2660cfbf1f721b54b6c88fe8f1702448008cc1201e1e2c7d3942b00fa4ecc1d2947b0ad2162480690110d2a1b1439a94a68f171a6c02d86c511a6231ca2f83a5099a1e2c79383b52021330625484bf01221e442f684310bc610942ed842b044e1a3c9bd83c50e8651d41e48fe52f0e3e9a360c7db09521e442f684310bc6176c11386690d8219ac1e287431f7e3304729d0090e5a4052660c091084a10ac406952926460e3c2a883c91fd65e1c81c488f8fb639bc41bc091144a3dc23edc88f09ca089c41b83c509c232d4732878f0f2212a433386b30bc6176c2f684310e863a2c73b8091084a10ac2668e5907a20ed47418e65085e10941978e67051a1f6a65ac0912eed20de44784e109ca1926347868b0c9619bc24f83a329c6015403d807d00e239647328e771cfe3a1c728869b24f23a0c36a83190c92394c745464984421cd41da8649106e0982447cf6b1057089c34294988fb70c54660478b8f1e1adc41540b7a85639f49d94091816e4fa4048474980b206b4777409181223d821e2c7910f1e12a4914430191c21d243734171806e547a048c0911cba05c405b82b11ed509b620e842509261e220b8c0b704fe1e443c7869909be05c42538691270e09b49f8933284db0c0405b8171300209b4135827f1ea2137c34c88d326ca39a42b488db0fb201741e2802b0a0e3a6a1e2c08d011606940d981ad0212141c74993211d2d0c0605b8171055a3f1428385051d525d847f8417189be1a6405b82ad04fe05c47f293f327b505c626f827f02e200c407797e482e332d48078171034a06e40d981ad20023c047938555261d05c665a900f1f92137c34c805d04fe0c040b88e688603223c44687db11b602343fd8885005a3ab48048f01072e0c020b8c569196a403c05b84df00ba09fca098f27078a4044a0790010f163ab431988db0fb202340168f01072e05c23c5c4df2a721fea1e2c78f0d720f143c554138ad21e3c45b9413202132d67ad827f196a137caa654898f1e504a65ac4df0d3232d2a09c6b90f014f3e026952c9ca71e3c72940b79e9a024405b8e5c9d8b135c7cf4e538d6e16243c047318cde1394a0240b78e62231c4698e530d3602dc13f937b1d8a4c8c3624ec5816e4dec39888c711a6394c34d97ed04fe1b12398c05b1ca602dc15d827f1d8a139426f93cf047a0fdc3988fc91ffa4faca0947318a0a141ca44873124f2408475882f502122ba2a44cfcd24f21cc29e7d489279e3f22a44d3eb279e3ff4a09d27920194f3e7b48a25885e107451253238cd619b4bf94ec5816e1e3c3c693231ca63b149e7948900b609fc7298ec51ea2236c3ec944f11a64fac7c88e81061e403476a8ead015a52cc9ef8f2700e654cca098ffcaa671e44c0654b3a01a1e44c019010a913394c76293cf27e7553c46a53cfafda09fcaa5537b8f1e1e349914ec59d8a3d42991c38f2e753b1613f805b27d6394c7c898011d020c3c99188db0fb2513c9bd86b30d623b1476c902b1d624f7c05694b31e553b16c00827f1ca61a6c02d93eb2646234c46d87d9289e4dec358936528be4e3c28387791d894dee2838ebca64709fc3198e52a4f31e4421784250d665544196871a9ca702dc15d8f6a944b141c72945878b0e141c75a4587885e107405c8e5287571e3c3c087830ad20e949bd40b7816e024416440b78d9e02da12cd2791bf502de113868529324c8c9e780b701221e443c784250856600433393f31f560eac12c8a250792161c8154a258f1e5b3a1d5c78f07561e043c1858d0316522480c43ab9f56109421583c920560eac51253f3a7e6136452c5489837225ca9bdd37b271d4fce13f878f1f4e1a9ca4490110f021e0c2b4858d074a09649fe93f31cd15226a998fa6a6474c8c9e780b70122089c73d86852cb66004a44565b9cca399c217842508561aac35483c91d160cbcbfe8e82a91352647398e650f221e3c333965b1d16522412c96cf8b1a1e02a44c6a700d209fc3c7878129121e0ab2dce652a671094215877107560f2451854998f221e3c254965aa8eb1e442f684310bc6176c8088ffd09521d0aa24d44928094f4635682c8a79f4f3c7f2980126461b3c7f753cf81220b240488e6b279e3fa426c82270d0a1b3c3c8878f14b2199a9e7c7910f1e089c25493231fde1a14b2d532381221afc16452c18aa21d927dfd7f71f4d3c4e02d89069ddf1394a994df580b612a43c8878f044e600433386690d1e37d47778fbf0f16)) (q (ReplayFast.packedGroup 6 0x24498194770a273c8c1518f2082f315bc2db8e3d02f217dc99c44c583625312130c3a50ad239b2031c51310c500ee3ca803b00c605b43c68e231c4a19b434c84a10bee184c31388b91176247493887b10f5a102c20784710f3a1b5473a88d311d21c5428988630e6e294c3de403b8f2a00ec337866b1ca500ee13088d511a64b843d58f7926ca018c0b68091044e1a3c01d84c5202213469b288c70f221e3c4de86670d721ac47d3900d27221c4c7d944c58d1e1a640b6878f0f1a1d9429884b5000213142b488f684c31eac34c826102da2034364803b812254fc347869904c2018c0b6878f0f1a22dc7fc8fe51dfa00ec3b28531096a21e49b284d10f0e5224791856900ce1312268c699097e05b40488425085660447d184c5052615a4735878509a20f1a45bc2a31ea120360b68ff50d921f6e1518fdc84c3018c124816d26f6098482290590d325fb44198fbd0fb6234c363828d1fb91f6e4198fbd00d21a643c79365098a15a43c086b120a63c0c7ee426180c63dfc406824902da024441987db1f620984785879703aa192c04f83ab137e39ea130c26120091f6e3ed8f4d10671e3c35c83c10f051f6e9bd97ed02da02443ed8727116e20cc1468f03075640343258ec50f2e3c3a419c16d01223f247628efb0f2e0754325809f1066399a45bc69925c22354363828d1ea11f6e9bd97ed0d3205b445b89c5271e15a43c283a50fb64ff41468efb1f92527c76249c5afda1a649f747db905e4b843ed42619f3e21e44639365138a1a4c35c86b11f62410c034938f272215a41308784938b1e3c3c087830ad20f049c78fb0916f09240b680910f2e0e340ea864b080a0f0404f88b71cf63ec41d589bf85163f4a45bce8d1f8220ce14983aa901b09248188699101909861d2871304c120369bd9037200240c40b688b7101a3c1c73b816d0122176c3c685e92a7e0e342ae90371066233667b8cef0e9e333a406d00102da02442ed85e90086126c2ae9037116e203478348b78cde2712447c043101b0e340e886a3812e056a031c0630d4609240b680910bb617a4406937b111e4014bf686c311a64d9445b8f2709a239bc73488cd0aca1e5c32595411f4e0a4c67a48cd8ad2073c2e1488fa6f6092444781cf119a14c49e78f790a723bca466c8cd0d4626fa4e2d49f1f3d26fe0b684b18cde1b0c46a92e109612336124888f039e0244268937b0d4612840b685db0bd2411473d86790e6a233443c93651cd215a42df85650f2e192c3459541207e3ec411087bd0daa410c483c7272095233633c816d1f3e50147858531279d223e7b5816d0d4619bc36188d326ca22dc78c480d8d4609240b69031200219bc4068f2f27de22da406d001049240c4031880d1cee05b404888330bc612fc3b885e90b2e1a8c9ed8cf111a61de446393fd19b20efc7d64833854a3f3a031c24902da024403190311fd633d41518fce8f5740dc2c3c68f0b0d1ea6a208eb480c7018c3cac2491ed5018e3d5866f00c61a8c124816d0d86234c9b288b7119a4182031c6a302da02449ed88d511a64b849b288b700c63c8c268954d1cd5018e7c286a302da4f6c46d87d911a64d9445b866f1066018c3d488cd09421cb44478794919b02442688f188f2b05b49ed88d50cde02443c7841d0f1a10ac7248e7f1cce51043ca8e4d1d0e0124347953f04a239548a2853127c5223e35193db11a64d9446a92e100ba4f647348731034a15a4a4d4063aba205b404890571e863f04268913f1fc63a3477580630062130a3d5cfe50f564052442c2a31f911eae124900520021a8c250816d01221cb439390091f92403433586d5110a0a8c46a88d326ca22dc79384d11cde39a44e28e4e8f2b1b5439a931b044608944df89cb0f561e52419c069120d203602190010cde1a8c0b685db0bd2126c2ae90370d86235446992e126ca3b1445b8f071e5e0e34c0440638122017403380631dba394476484d1808613423edd05b202a3b1478a4797809a546a3cac7950f2e277c31347c58bd2176c2ae85e3097e1dc42cb8fc91f9e1e2c7ee458781221e3c3c6953f0b0d1a16829953f1e1d0ed680a903b2802416a124c3b5012205b467a872f04921abc7e0828b1fc50ed61da8685097e02443c8842f0f1e178c212842b0bd2010c39291d7013601b4bf38337119a1aac3ed478b8a6615b471d458786421d921dac72f1d190926048950482db09240b68507076905b60b685871ec2397426c8f5a876b02442f685db076a3dc43958510876b10bc20e8ea2849309247b543a994a239cc26b8e6e8493161c0b68f6109be39720b6c5870122010c3c5816d27422034124901d2836027c037806d1e563eac0358ed90bc6109421581d707523fa2124c09102da203402193a10f1601ac036806f013e3d6c212842f065a135c26a8fd31dc23ec4818831303ae1f120b6c091013e10943c5806b0bc601b410e806f0036161c3c8842f0f1e10ac11382491db23eac795816d203a1a14333832d1f9a1aac18983d120560ed46b58aed01c2318a0b6c78b00da161c795806f1f5601ac76c80910bc6109421583a91fd2075c0b643a9843a0f4c14883a9078e2b3461e80e119b509263c581a506ce01b4037824909b6135c44783d3196a31a420e842b1e5e20cc7934cb5883a10ac7d68fa71067074c4194c6987520a449ab488f883a) (q (ReplayFast.packedGroup 6 0x3f4c05b904302da0244217842527d209247d8417190563f4c14593e91f6102de045882b120d022e04580b7201a1c9c80a40b7811602dc0028f6101de3a0c3938e8c81df51f47b940b7811602dc00290250e4e40b205bc08b000e19ac0b68091016e4dec0b89053006219ac0bc8fb901de404a0bcd42b074a0f0482a86970e6a1b0c469940b0ef615a49d941718f221acc38d830f27d205c415297aa82e305b47a6805b173d02de04580070cd605c41d986bf02da0244212842b1fe60a9c0bc9313016e0f1c79c8fb919b20eb46fa41798d761adc7dc8f1320a905c603f808b0d7e05b4048906102f21a6c34b823325c218cc46d87d902e23fac7d690390e924c0c79742338d7e01fc830816d2ca105e635f807f20c2001c0b6817925c223549f841798d7e01fc83084a9000e19ac0b687910f1e089c36388db0fb205c481a86b30cce1a3c39383b482e305b40188fa510ee05e482381711ef1022e0458f5082e30244113868f2a7e05c20bcc0911fca3fac7fa88772a7e3bf2063c0430e1205b4048842f0bc61094bf3968901363eac76c833700da0c646c18af1043a0384633408b8122022cbbb808b0d2a001c335816d018e39bc15286c711a6231c72c815f862a3a02063c08b0d2a001c335816d0122510406381791c9a057c743949f0d2a05b40488f9f1caa1e5c3248533096105e60b6866b28821b8404882a528a6235497094270a6205e40af8f7902da3e7c779816d01221e341c688cc82f305b4048842f083a0c247d78ec11f3e3a4c1c6955e818f05b435f906128a6234c474808b0d2a001c36a8091085e10940bc8233018e1c52119c30f062a3e34732417982da10a20b8c3c51ded031e384871327d20cbc662408b800a3d82003c00502da02440b88ffd20421a2c7e6872b203a001c739804304a20d9c04582a31fd2126c1c6902702f23c12045c0911ade3ac401b872b203a1c84812816d0465001e0488d6f1d621cac80e8fcd02da0a94084800728a61c8481240078cde02446b78eb1006e05b446a88db25c21f843ec84cd096a1fec04582e10a6206940038059018e3cac0f8812b06523c120b8c16d01221e443c78227095220ac0b89005207e35bc3458eb5078a199c7e980371f621a4c3599043062a12ccbbb8e7a89670a2c084805b2a0e590a0b8c4a90f221e3c11381710d66199c345872720a10ece9f4927882e305c49f48f5106430a347a64171896605c41d98fd706424b4426643b382da0244268904d1ade0ecc75e8e8302122b42268c16d0122514c46a88db25c21f6426684d1006200dc73f8fbb1d711346266866f02da024425a84d1049e092c325868f209e3e7c9b38f0d20660e349898ff10c921d2479a44d182da024420e85db008601340248e7f1e1a081475c87fb02562f3a266c16d012256f4014951e896705b4048842f084a089c804900d1f921a2c1e28fa704930cbc1244171895205b43c885ed0862178c2ed822702e20c84bfd94530d160f143a1935520aa4dec80d9052864319bc0b694511fb505c60b6809111aa4b841908fd71ade05c4752432191a6231c46a92e1095205b404887910bda10c42f185db044e0c848268d6f0d163af41e28743006e3ee482a93df1e72133481a887726ce1a12190c8d3118e4fa4048842f083a109419783210e5a0c247da8fbb062a3a0473f432182da02447e08249862a33120bcc66f1f3e2204970863f294100ee01b84b2800b00ec2d185870f2a1a64002803b0b4605b4048878f0bb61e342f482270aba5fb4190900f0d92234c46c936510b6516479382490a6e3c040bc8e6f119a503c7348367071a40442b485a71fca13441f4864b256509262d185e90bb6157412443218f2a001401d8e950d3205b419085330a6a3a1c788817926b23cf4469936528b10c8601d85a30bd2176c2ae80050493024468140058076168c124816d01221e3c3c680050a26401473d805d0b6e1a3ca9f83211e161db43f481b50a6a0e3c0ef93f71fde412414793031f6116de1248513200a00ec2d1816d0bb617a42ae95e52089144e00285131cde0a947e44513849200ec2d1800501221e3c3c690610a261a3ca9f838f06421db2289c03b0b4617a42ed855d000a05b4af28e87054a3f72002c03b0b46161c12480051ed505e60368091038a55a2002c03b0b4617a42ed855d008605b404886992fda0014807817928b23cf4a6180050a2505e60b6888725c23f1c78881790a271f6c7fa41798122223a002c03b0b4617a42ed855d097e178c002817902c215bc2cc8513007605b434c85b71f463e9c29984c482f300140bc85b71f460a8c7d045b785220a347e2417982f23c741468f2082f3010c04894c2800b00ec34c85a30bd2176c2ae816d012200140bc94591116225c2db85330a6e404478087352fc60e941d696a31fca192c3cb45b78ade178c25f85a30bd2165c71d41798bc612fc01d85a30bd2176c2ae80050b2e010c048817929863d042b685138f1a391471d874f0a6614dc6e7838d1e0105e601d85a30bd2176c2ae80050a260a8c0bc45138bc612fc2d185e90b2e3fe43c58fe482f31f147ef40058d3200ec0b6809128ee4c0c00294590a25001604886b92d460e942f484bf0bc600ec2d193030b3251dc3b8816d0f1a221c44592e10ffe22bc2db80670e6e14cc9b3800502f11cde4428fe48b6f) (ReplayFast.packedGroup 6 0x197c32c86510cc600844bb8a9b0c2a01fc01b897d12f20cf44ef40378bf200dcb018ad0856f0ff4050847707fa2a0c3db95490d860adc2d184b513ea2564726898e9cc739247614e5983ae072c2ce4e559516287c3a78a749ca716cc3c34e5188e643ea727d62529593936309960a93fb25cc2d88a74913711c438980e3113526d63e5879c934b10bc4da49498a2e26944fe80df12913926518877914f502460488a829c7b47d414392089beb0fcc95e4a5d8bae168251bd1e323e60a348ed497faaea5a5a47bc4a7095a051447b47e988da1faa194c7e92c6102464bf87270cb2197c38d83290e4e1c84ad6870914ba17dc3f58467012228da4bfc97f0e4e29b24bfc7271bea02444bf4df5806e29760488a5c9adf113495d4d6b81b655f267bce9122bd336e2318488936b00141824977936a25da66cc44505ea07e2667c005085e107418247518c0a1d42662c43d26893306b9b926f203d32d60b3913898d317e421d97da98c717dc21e97da8123129c04891a2930717e42fa8982936b00dc4da4b9f868a5972578c5c7056d2b869a1848695a32564b0d89f494db14348054a5394ce26c49a68a0894a3184430a89a4943318042b2449787d6125a2f7c3550bdd277e237972893af25cc2d58a7a9397194433189c58ece3e5c3b248b78952188c0c2961f24751e5645b90a5214d12ae25584a70e021e52423c2cf01d6211a4dfc6030f6e1bfcae349bd8dfe4b7a4b5c7b71161253622e87669237129c2569738920f117410248f78c0a1592411c44b1045233622b839c916f428426f84e5244d22a625384ad0ec2180c2b2488fa31641c426f918e9117136483c4885a3c24764145908691030fe405047f1887a1fc243fc4a7095a180c2af485b8f1a07a43058942906f3abc7e8482ba54e07da411c35b07d60e72409c43d2b0520361ad83eb08ea0f1a048c4a9235a024426b91c08fd34b742e447db88e24cea3e2d2e11f6d1eae0b087710b391ea6b6597dc8f2b182406b85108f2322ec93888a68f17184cad24787896a2a2a3a4c4b512b11b0e52e803712fd1a2e15b8a588cf311e4aa1464988ee4dba15bc2b70d16136c33c8649094e1cbc8ce468b894e19e425491988cf30adc26a84e1095202448d34649856e12a48d684a709aa468a268c6772fd50ade3c3867909a21b0c15e91f10d160adc034917b0f0e19e4361864904fe129c91c92430e92208446393eb0e4a491a15bc78709a219e436182b724011e1e39786c28e930bc4546474388fe585239bc8dd04b91ba62eb848c8c93192439591ae8d8746bc324c68b094e1922345c4a923491a1634292128cf312a433c91a48d0b486426b920e8cf3196432886d3094e46bc324c4d7233518fe91984dd09ce138c91a463389aa136c8584513894e12b4b9744d189a2144c26e84d5094e41ca2a2c4e12169144e26885130952129c27191988a2712a483a44d18952129c8cd91a509b241da25bc61508d648aa25ac037131902de23f9274806f296432c86510952006c00984a701223a7401b8f5b2332467426f84db20e6466c26884b50b9222ec405927113864a2c01984b7034a075c0e69189225e24248b28513299a5a8c8a883a522ee02dc1d74513894e00dc254919914b202448ce84db096a172445d880b1386137c839919b09a249c47ff928b0e8e12dc0eb9189039a44bc484916506e6048c15791770dae0e7c17a89d6896f006c0098098896b144c01b84a70952466452c8091233a136c8cd84df20e607c43c98367096e444409484b512d6075c8c444b7804a004c0e98154896b0d9c3288663094e0dcc3b3919e806f2964048801b0a8a136426a84d7235e41e4319918f006e02e475394311016204c88b88bb1236172494583730a2500de52c854509ae024426a91af09b241e4319918f0036004c8688037286253dc04c9117226a069408a84b51176172428983672dce18fc53644b5896a4b3c43f9271096a4a2c33c84b68c67006c00981d70131151652c84a90122469c27091a51ec2129c74e87930ca212ac33186330e8e1d942a2860d11522a0a319ca59095202448d384e11506172445d880b096a3a9c53a80b90c65024625480910e5e46b2048c64909b21cbc83f86510cb2461c369872b04fe0afc15e82b70e4a471c8cb915f22e6472c33a803d00d22b840484649894e1cbc8d1463f8f26194433187670c6712ac25384ad0c02159428881230dc2133626689c28b6f0fbc9164587844608943e1456d81c22902268ca830bfe3a9c40588bb09a218b224cc44b093114d6268862a8a67119c2434513929a029c50c44d18c22299a266d2c51ffd12d64059271138614e494544b18cee208a214c06f28750f164639365290e517a1e0c6710d8d0ed633b88e1262e1ba411a879306ce1d9a1c6c5272442562a19bd15522f60a5c83b4329889e55ba18cd17b20ee041c8764249a16e5eca119c7612b0d05e62278f3e807719d401d417182e244c42b891aa82e315bc2b6913682db05b48888533223105b629b8535233d03be8d7917b05464632063c0b722fa0a748ba40b785320a548c7409185e20a549b04005906e0012045c7972679001e0eb809c800b00140b68091000e022c05b80c7203a401473d86751ea23eec3d480ee818f20ac7398725018e409205bc08b000a02dc80e872f205902de04581711056)))) (q (q (ReplayFast.packedGroup 6 0x2894282868d0aa63ed41d08fbd1dee0bc41ba8d2884bf3d4418683ab1ec23d347a8830d06421e3c3c6806919ea0f043bc825f1bbe19a42ca83ed0ecd0f069c7888d29a90eae19080051efe3d341d586710cde19ac7c785051f350eae7b083ab1e061ac47b9430d9ea20c341e08e5c875339cc2508697000a3984338821f0752136c73b868d0e4e1cb47438e831cfe1cd447f86d524bd0f067c28f5127d20c3443f8833000a0f041d484e709be289480c8f9320561a3410f86710d2e1c9c3969027204a408439a82f111fe1b544f6925e87833d44186887f10660f042b48f7f1ec223dc2bb8f19039e17121e0cf51061a21fc41983c091ef00147a48f7f1ec23d9c338940f27da592a1e0c0051e923dfc7b0869707824fb473448b785e232f243fc00505320a94730430d90660014159842910fe027c0eb8f491efe3d9c7798f5b05321a5c186487f856601bca64468d8f1e1e3434692c090b7344c56c80e1189917b62f685e30bb617a41898ee69077001473082f11cfd1eb6002883b0f5a3e6a41dc2f105de3ae240fc675007a0bc4b2047ad85ea3a7a3c3c72f1f090d3e082834e8e93071404c46c3887617e490381f88d170f8c660441b80260c2418280ad103d0aae009847b05a60d6c94b967303de106c15580272ede4f721dac2f107691966213841907310d3e14c82ef069d19465ae864799aa0f8c67644ad8a1e5c2c3d341018026191c08040039dea000c9ba44a9801e4f52048c73d2e050096bd1802520f20a2c8b44025854a0a34836402187c20d1424540138e92004c32c86510d161dc4010809112ee119c5418025095212b453a85f52896058452e928e80271964328868b0ee200844bb84671506004c5288025130618aca2588b9118a0584936887514a62634331897d1e1228c2345c0910d160092328c091004a1944345c5bb0d1519463b88651150625dc5188a75143e17d421b83d52fbd194604880250952062c2ce85bb0ca21b0a3a8d57924d64d32361c97708ce2a0c53a8a67141217d44dc4651812212a4012818b0b3a16ec010897708ce2a0c0098a5114ea287c2fa84370c5622e446288750ca1198e1f794e68123004c04889b08cb32a0c4bb801314a25f14ad2409194f62a0c52c85a90122254a328c48707a64d7a048c97708ce21fc54140638696122a010c0131361006e1a4965c80272a0c031878d03d6008430189430c4625dc32885f90e92009404886590036004c33184671dfe2b4476188b911760f4c3c08a671c922474405957908fa060c3188a090246577c361406380c61e1a328c98d00c7018c01042b788fa060c1f7950c804300845418983004a22dc3a8865108fa4a1c0c185d7131a2a0c4c1865112ee0adc32c86630f022b441e983cb2a1a105c41d95348ea300843c346c381360762328c97708ce0adc7314021804a008422e86c28043009445b8021004a196432886630f021ee43b291d1239e392472a835b07de3fb2289c35b2ab9018e7cb80250ca2198c100894d11ed00de30c851f0bea189c45c891d114a1ec43d68579081e018a012ca83004a263428985a3006e1d444fe40378a26168c01b89fd02a2246a01bc9770a26194433189d70ece25e442d8623006e287c4d8926d086e21ac80f48a988ca43ea289c0210a26292a43fd0fb14cd14d623386130bee3312289c025131a254c4b981e90a6a2a2c3c6845d0a2629d42fa8eff1172231448e887510fe10dc21c8a1f13de22a49268a31252e2824abc8a6691530d0c1a58a09139208f44de487f92a625cc29a8a8b0a2629d42fa8eff118a21d43c68025131a07a42338613268a121c1a1834912f20f7450489ef252e28c229ac4670c2602442fb843d1dfe4d14462834306960d2443a8a09139227bc40996ff1461144e012898d08ce277c4bc8a1f086e5f242434025804207c453680250a6a22ec4058a4b0f0e2b443188979024622a2012c5a30f0e0094009887f0a261d840aa45358bf214d2568c5f91dfe4d0c4be4a6d92e629b40958a7494db25dc4fe85f90c62202c45d853493eb524c45d49df82a222a24e5c43713951eae936891d0c5e1eacad249cb87c6121a4dcc7132675263e21e93ba92fb10ec2994979804225cc52583e3143d25de0108a4a9293036c4a444a788ea129a4acc3eb26552526ba996e08957059425b4021804212ac72940218b6600843c347498b461a2a35ec4450d79129e1f5950c806f299c4a9856d13610086010803715e22962124c4731d9d008622782492e2655bc01042498c0a3e5c3288663094e12b4124855d0b661d9a124c6051f2e4b64285872f089e12342aa87a70b4600dc009801b013219441298a830952129c2e488bb14b249c4545824913de17dc223879d05e2454c8a884d722ad197eb3788ba8507474c141829505320a048fe42839c7a0a0c84642b794ea169453d40378026194415b824f006e3e1c3a489cb0cbe39540098651049e473c8ad89490e5e26e48c18299237925268e7915b0e5a460c17891c28cbf0fe4af64037931a2a0c01b87b714d900de3098036896b03e419842b7896a0adc32c8651002652e412983fd2b96028439793008043196432f86630ca2008404884a9239646b44a490f88e933e1c22786c3a59a182c19a850b10761e9a25ac2b70d865c7423c84b515051b0e1fe849308a21e1a25ac74924ca) (q (ReplayFast.packedGroup 6 0x21be114916f08fa11ecb8483bb21e9152e4cc80df13ed0ee6081827f0182194c33283a507da0fc44cb886f07721d9c2a5961f08fa089c8ad8011003e03641158f7903d208b421981fb223200e48c1822922de089c8ad865b00324bc48d493fd105e4c5c268850b2385152e08186530cca0fb41dc876710de007c1f880190a9611ecb19454b845245bcb8490f523060eee499831313f50ee6008801f0182040c1f683f107ea265c06c860903d208ac011878d2bb21174b8a92b1077211f41dd89b7145626842a584ff0c4a17c24d0c011003e268406c4a2b8cb60064985859c936f5764008802311a2268622e955290df004400f80c102060fc44cb80d90c121d1c437845d145521be3a38011003e030408183ed07e20fd44cb80d912de27ac5438a1d148e111c1a4886f14aa16d453f486f87a6004400c8227013229540418e5d277e07a409181fb0386201c958886f08be120a4cbc9eb148e0d2486341038206399c4db497583d239ba081ce6b138d030673689c71cee25d4103970913d6030c06080b9002200644cb90e90206037c838897b1cea02624cbce7712ea081cb8480b9002200641fa8099153525d673b89eb018602e400f8975132e52f42eb8e6501724b3496c96551476405c4fd4997932e405c4d04975882a11f475089749cef11ec4f582290456089c3b68721065d25768f2848a818327ac06082270edb10ac8ac82ef22fd10ae17b82f52299030673680c1075e1db408483d30452089c39582c122c245348be895d010610aa3b6c22720d60bbc83743af8022006404c40c19cca39b43b680b907a608a41168eb3034a030400c8227003e0e941d78e7520d6040c07c90e29ceb08a411686090d9a080c0e28e73882a0f1a3b6c0b92b7e194c33292cd2bd21db4113915b05de460a737c475089e4ac2736ce671cd70d1c7354e67845208ac11393631cd60d0473389cf08fa1c941974e6b84524584113914d04fe004400c8285013641ba733c34b0682276c4e784772e2139964c480c313d5398e3b092729cc3098c995478986661e241964e5582221fcc3164e538c6642b2724c3332db621fa71ecffb041533161ad83ef0739330638393f8995b11941a1964d2bed1bd616d86f495e316a42e44ad982ce16aca254a8b813241c2541c33b122529ee2b6881524a129d62d5862a94db49d4882883294cf183c4bc4a5d817204322cdc52f031e166a52cc5ab1dbd0bf606182fd2c35294e21e959d0911294621d80c32cee5eda525c45d0c16053cafd4a318c261f2e2fa87cb114d28962d2851f0c52519c29f482b887620ac4be4a1f8ac23a142ae47d18fa2044a504d26d0c5d27f623384370bfe5b8a0dfc1bf041527be405927113864a643cd49eda4da4d324efc4671d85275e14593ea939350f410994730aad032617a80c8936b02b40238012936349d420a8202934b0e7c7b885e693270d24a9795f4931b10248ba44c385a63b6c964405780ae130a4c1c07726190bb67c8938305d925e62fa862a923f270c48f8ea68027004c93b4179802605e24bbc0132c7525ce00997a08f33004c3cc49538026540a4a6c0132f11250e00995989237004cbb547a380261e8a47bc0132cad22de00996c68303004c0c048a380264e02446c013272521fe00995fc9093004ca51483b8026583a419c0131e7d1f960098eaa8f5b004c77c4789802652423c3c0132b4d1bc6009928c8d63004cb16469780264bda346c0130de119a600996228ccf004c97c45ed80264e6a2f4c013270d1656009934a8b1b004c33340278026009a215c69b00b619c414d802f0856517c2c6808d07b252fcaa5458d8ce24ea2215c69b0ce20a6c9bb441d8cda264ca3043c18d2e4f82136c5f70c2626d212dcf8504b609b21d9c5fb11450eae48883a9923a55e21a8c119038a010473c434f90ea0ca61ea920a86430f74b7b425b84b61e1c7b5430d89020d4212dc7871f0a00147a8830d04b601fc16287270e5a0014217841d060a1094197832106523e2445b8fb486530ca418a8f7286530014217841d060a32b47a482f11edd097e02d87e484b7096c7c287871ea20c341d9825f085e10941978321000a107473282c51d060c543968305107632b212fc30d1ea2178c2f4956704be072c0eb948e84bf10bc21283b3065e097c03896d5000a3d3474d8f491d9a17b41a7425f80e253ea12dc3291efe3e1412f8f51061a0c842ca83a909b61c9c26b878707821e141d5858d04b6506c03681cb008a02621d5c42f084a0cbc2f185e904321664396878909020eac0eb8f731e9a01a442493eb0f5a20c428394432d9a40247c58ed487833e147a8830d064216541d48727083a1cb43c48481295a0fc404f83ab9cca3a0c41d884887531c9c1e08fab085e109421543299f0a3d4412f8595061a0c84217842507520eac19483c10e4e10ae1979025062a346a1e0c0051f260bc417790210a163ac2194c7711ea23e142f185e909b60ca41e081d708550f060028f9505e20f02194cf551f0a16540eb83288b2b107439689a488571cb42e287ad0b4201b4b6a43c1afe2506a194c4db1ea20c343b883210bc617a465e83290b2e35742608d4e86533e14194878907ee34a2194cb6d1f0a178c2ed85e90f1217146af85a1065201b45f496d525b10eae002841d08563e247d584db09ae3eb47d381d70b8e) (ReplayFast.packedGroup 6 0x8ae3c6970c80330064523886f13d500664f58019050608ac113829509231c049304295943a0f8c4b74283844e0c2c14181f10456089c380830724c202e424885f908ce5dea141c22b044e0a544c4401993d60a0c31a82290456089c18589890e02130cbb692610e121054b88866500321c94b584665939a27042ff90fe80332874240865b0ca608a400c8665044e1ee43b3961522be45cc88e92f1038e25d40ea91ad227241fc8dc802f127d18d61158227052b1164b4c4283845208ac113834b0616255421e8467050624b423f832f128e1c2430e87b3125221d431a8486850708a41138981132e10541e98289052a5db4141872923b5265e4db901e930308a4115832f065a1c246b5497b94820c5cae0491b806a392c9b048ed929228aa3ccc06527d647249ef91ba8e3708a44cb86618cc247ec143921e8cc30a0414c92028c6b0a54144914a875f246c0114011929e28b40088a4682170f541aa837a8023042c1a4801108ba18d44f5410b80221e6422f92cd0172042cb5a8a648217042c1d746358dfe5db21d7c0110f32496422f89eb2cba21ac48e83af140d042e008879908fe26b2060c611268d007e3099602802328b406082270616004400f80d9061e1e4c32d822900321bf433089bb04fe399486290d3021618d446f88c726163ecc8664661844e03041858e650022007c11380c106160364863430b88b626f2060c011003e23b4516830b0182198438d89810c22038c4fd897b13f2537423089da930328ec4f08981144e11842fc8a508e3728040718a608cc30c2c330865b0032089c00f86fd01f643c487190bd05ee1c6c4e78cc913c10c2e115822708b61bfc1854a2d90de008a515d0e521e60c5487349db8bf242ca4ddc9bb06960d1c4ed4a1788f60f42476c8ed01b128360e7840693ef16a476f49d3832e4f92275c08309d527161f68e60936f21ac936891d120d10ae3b690d3021710ac08590c293430d5496549998c2a4d3a4c2c5f7108125a6a428486920f2904b7295c08ecb184c3d94491942e261454289fd12d10ce62d88978845b494ca1640898c16241a011c08908ea2664248847708f20064011822d07ee0fe40cc83390452271c4d68a0712de095c0b291408673281c4f58339138d08b61138089082a1244116839902460e6c3a386530cca56c43b28151150e59c44c44999811211d45164933923a217418887b2910b17dcbdc44918112124423c89ac892302242488477140d1246442808908ea28b4044845f143a079c24848858112117c3108817041a11dc330865b04521c6c4a4449186aa5c644f543bb8c2a57da1d7d57914c9022612d85b309220ebc24883bb1332113c225897513d6022432d86530452199411381d707fa1d9c44289c71266158ca049362910b194c33287670022089c00f80d9110926664f58089045608b421982271e8e0bc47a749758022008c0e88154877727ac2498229044e0eec141872f01410eee044844b089e271c33296b10786262450e8011044e007c06c8885129e030c1dd4885910a0bdc17a91e0910b436417890da89230224248822713d6461c178915e89230224115822d092210cc1138f471e9e0bc44f544918922221411382290f5124ce543897514392216248977d138d21ee442887b23f20a1484e4089811224cc95849978452089c51b4933889624cc50e822704524d8c11589eb046245648a6871d06720cbc50349758e9e29c2499c9c7089e112c4ba8011003e5ac406c893292eb113c2258011004612449cc8a1d0ca619943b38227223924ce05087290cca089c869919122b21db41e189d306e2470a48dc22b045a1134bb6979d086523b6383845b2ed921ee14b8281212121be22687012ed91b2e4059271259e4a4c8a7454b88ce229c94889ca87733c94a354395a36e15dc8994103a27a1b2c8f540f982c247da060c22900220064116822707720e543a3810301820f1c07c8749073d042e17890c681f303e450e40c181f2040c03f83950e8e0ee4060822708ea11f423d97b1141a26642a589f713a60d2408595088f3307a43c6845d25610eee8618371219103e608183b90452004400c822d003e026475980f9077208b411483950206004400c80991d66089c1dd89ad01c229921ddd0e906e2438a081c10307725df21cac3b9020603043cc839508ea11f423d9709082a21bc32d86530452089c1dd88ed058d0eee11480110032007c04c8201077521beb84841510de194c11480110032199400f876b2efa02640a183bb81b2431485e83bb218d21beb848653002219941168227003e0e643b395d901b2430c86490bd217e0dbc2a543958f320ee4081827f0182194c1148011045619941168227003e0e941e483c710de036474d90c3218a3a64864945d072a15542a890bf21961f9c41088c727fa134c86643958182004400f879910de036474c822b0cca194c74d83a502060ee4116822907920f1c219945d2192431411390c304fe433c1ca90bf06de06dc4b7818b03c60f3c9ab90cc872b14c41ca855b0ede432c0e2803d0cfa4174271887b280921be11483b9045a0f24329866510de1e344e2486f83d2194c008822b003208b400f891b086611749d7479987720304008822b003208b4113801f21aa3ddc8c98f7922b603644ba8799230621bc21981fb22320dbc4e983491419))) (q (ReplayFast.packedGroup 6 0xa6428541a78ce21a6436240038006457404391bf223600e405591710366435c0d3825da7d246aa0d9c2990ce209720d3c699053219c428791c52c7e1342001d11b000600cc064c50721ad000e001907d2fce021c8df91711f2220bc3f085050a0e471486b8105014a0322001c69100a2021c8df911b1efa3dfc08382a505da06cc0d381b5232a44dc8db800322e23e4441a87d92c86137c28191ab0b06555a001c3bf055a54ac03c827504f646ac18786930d6a137c001851723910bb615282ed22e2041c9f491ab1faa5fd2043d11b010e43dc8c283b5235623c483e802d020e54648b880ab0516457402893152a5201ec2989137034e04548ef8fa9232a1f5c15d87f728ca4e821dad185010e43dc88d850721ae00cc28390d7014a041428291c501921f7c47487251f164722130c8e311f1021e88d808700e601ac03a913720fa45c412f915d230a00b408a81a700aa002c14595290a6209848ca82bb28124e843548367239204d4a8593ea810f446c7be808722ba27448b89185076a0af415d907d232a098601682610a0e435c084859107890ed6043915d00a20ed48db91851efa27448b89315235601a4a6d82e10e42472435685072d12435c83e81091d1d1ab6144828b0d591c8635494088d5b41f4003c00723290ed698a91ab230a021c8ae83b520fa3df44e891710516446c0da802d00b6137404687d5118e27341e243b580a20af4b444087a236097c8b891850a0e545486b91ab05de00e4a0e907d052e042402e8fe7056a46540438261837206cc8db93ff2235097e055918484ab16ec4c140ed85e24712055c0ed20fa02ac8d588f1237e1a6c338828104aa5fa487b425581da41f405591ab28fa472412f91a10a0a471436a88f1008a01c4140822f04aa5a241d182c3121e0264a1286570c9607440e5859f226e149c3cc933d076a20ba12fc25f21ee00f4076907d015646ac140951528fa46fc8e482611166208498b88c711aa1e64a29913709c253b48db426185e20bbc3f3425f807a03b483e826121ae018405591ab050251f48e493eb105e4c5c12f42618cfa0a0412ec2ef020a029448d4237a8fa4722076c0ab235600bc11b91a10e4246fc356826109c646dc9899515226e43dc12e810701da435a130c721237e08dc8d0867d005e016c05591ab12ea435c12e82608e4308dc8d0867d00b61a6c272881f121a4714353c721239108de02d80ab23560a0411b91bf0d4e4fac7c891c92aa243da353c02f105e4c5c285ceed09a20c4e86b850f23890986a8a90f684bb02ac8d5828104ba097e268850a84bb0c4c02d8f7d1efe208441488c70fb2097402b869309c646dc27f84cb0a1215fa076c03d06260a0454780a501da208211bc0ab2356545487b828111e2141c83e90d7005e0bbc1e286a10fc502ae14080690156097c11b907d09b2468428390d705de04243928e8f239108de12f80ab0d4e01a41408237234200f433e84d5236e4f348ca8261105e4c5ca7984d10fcf435c285c50b2389098612e8fc329de0c3c87b913700d651b4a7b4237815601a4140823684bf02ac034828104be468411bc5050a0e471486b82370fce208212fc0ab04be41f425f8281116a09848ca82bf0396027a12fc0ab00d221e486b8975021219dc12f91c50e3a472243cc0ab0502141c8d0888310f23eda441c0690fcf231c9f583c58e4a4722055d1bf078a1a9c50380aa878b46fc3538281045e095426f84d709b641f48d091b7015601144878eed00d6208487b88c71f8502ae8df90d70156135c28391a08157435c33886a700d20a047bd87e720fa00bc44188c70bca3a0487b830f015a03ec0399137078a02ac04648838ce2234c36347e78ce20a04a468351918e53d47c890f684c3098488d87e71106208441491b726ca4c649c78e710ad214c40e685c284c31a9c0348351105e221ca2f8261271d22d68d58281116a0afc9e691b70b3a05c467848b5a26e0a048ca88b50f8a20ba12fc25f27062732530d365271d28ee0da81af223626d489b4a3788ba5eb22a1c3f30f09140e25e850309f6150c2f84a2d80625122515c00f0016067a513c115075a06a40bb4a1d808653f2045c49b0572022a503c2991d112806b1892dd14b127ee21d934493f322e431649ed887621ac436926d101618bc0d581f6935b01944d649eb8b76398a345c4370d1518ce26e863293c319aca0c49d780b6513a1dbc3d9076d23fe34a88fe93a30014a6749cf800a40a24e6c05b13ad166e311859a92b311d44ac423388ae08ca214c2b30851270630397c2937b1a049d7483b884220ea37bc6f7284502ae14080aa9377441495047ada5461eb24dbc569282126b614889d09313095466e497388aa25ca4c0c41f2ae5185e30b967a92eb00d48f64389800a0e2241dc42f107525be2da85c8927f21bc56a492d88ea3b1a437c92d12de19942fc85f5127e21bc33295d91f2e11740d284090c8e554cbba932f231924fe49f8bd092df16cc332495586c61d124a3d53f060d24fe22e85b32aa633a449f8cb72d0a54fc67c830b0ea2331a49fc46506925974435926d0ada33e2496c5f51a062d7433285b310de051497e8089017233b465e846506925ad467f486f8bf22f5a3b3c465003519962fb8d0e8c6b0b4cb8b429595c218aa141c9ed117100664f5886f0032291c5038343129d) (q (ReplayFast.packedGroup 6 0x1c021915c80770004034403586c2573a000c02b237e00041469184800300d48e2802b237e000c8d0866f230a00048d58f030d4d00068c2803b000243da01dc003234200ac8df866f00c2243411b4001a30a00ac8df869b0006468433795512392243400094b4806b097c8ae8043044e00ac8df869b0006468433786c711aa234c97088c70076435c01a91ab1f760ae48c291951f220e2c87b9137136a53dc88d8877236d00d600191a1005646fc34d866f0d8e2354970803b21ae234c1a89184805f01cc05194fe80571cbc8e84003805641f401a91bf000650748b84003a30a00bc0018035237e4ffc8db802b20fa01ec42b81710b3a44dc055915d2a3a4654144898880f700d48df802b20fa0af4064402f805641f44788035237d00ae01a91bf010e44dc01591ab00f64c52015c003006a46fc017915d2a3a46547be804f010e44dc4e79171051e04649ff91b70372089c7bf84dd011643dc03989b50026435c05a802b0ff64c943ea8569118e4ff41d281a304261564a94408b805e457401a91bf1efa000c0278087226e273c8b893ff236e1374a8e9195051e06e48c285e5020e023c41a4087800600d48df93ff236e00bc8ae951d232a06e403f816103c2021c8d5859d02e223cc8b882b116b20a848c24087800600d48df93ff005e4574a8e807f02c207848db919503721a0c02793152a3250cc25e801722e24734298828f0c760d9c7b4925902a900be01a91bf005e46aca8c80b2805f022c0018035237e4ffc8db84dd00ba00bc0439137035e02343eb87d5262e4d94a2c869f2392461438e84d12389021e12f9171000600d48df93ff236e4cd48ca808728664732045c2972309021e33d802f20820dc414d954480b30a948c240358006013ca1991cd0cda021c02c808b006a41f404e915d005e544c98b88d501da567c8e288ff239204bc9db8126825f137c093c8f5235503b604e915d00b2000ca1991cd010e00d483e802f2a264c5c46a882711f60dc42988553083a139c8db409d806a41f40458229000650cc8e68059010e19b402795290a62154c9f491b72356139c0dc8699298a24545d09137005604ec0a5807921ae009c0678f68806b022c001804f00de00d48ae86912a520abc128814b013900d609391b701160164043800328664734336812f000650cc8e683712a2608d401a90d70a1e03b48c2412fa62e2354467825c824f000ca1991cd00b2021c336804f0aa654a4acf918522ba47141788371046a209498b88e311aa3b8c375408ba2e2000c04585532a52032612f915c811745c40018059010e013c8db808b09ce136c83e91ab00e21414a3e91c5239223fc46988c707161d2489b408b80b21afc001943322e21a6c8e680870cda013c7be8f7f28c226b452a88d3226e231c08c808b20fa01b40e28027105a04bc8d591851f2243dc27b89830b261562045c3d319ea01fc1644059810e000ca1991cd0cda465402c915d044e54a404585310aa60ae415691b7230a41f48b884e700b6552c48688d311b2236c8e488c7115e1f647c889d721ee435caa889b5147605c42dc4059a32a021c0019433239a19b402780c9024e097c8b882b3230a41f401780590aa6567c8e284d105e2209498b88e311aa1bac31e86c680b30324159907d005e46140938003236e069c89b8059035e40bc2588312834f08a402781191f3a071c03c83bf033e009c311812f0a924fa42cb412f809e408c9a94127819202cc159812f20f90326064907d04be45c4093812f89be0972093c08719e9032600184290167097c8b84087800609fc04391950116457414f828720fa10a48b8408b8d221e5a043c27f0006013c153829d052241f48ae9171143a1a44a94814b04a1000e001918480d34fa48b8405191aa23fa001c1b32356021c8df8003236e136c03485690192069c8ae8691223654a412a85310116465415181b719ea16e415788ab14c245c2001c00321ee03240d3915d00a2021c8df80b3223501a606481a722ba014400190f7010e46fc88d806901674da48e6968905720abca7b919522e2242489b400784fe0a8c00340a381f608440594069836646ac04391bf236e136c34c80c9034e45743488051044e000c87b911b1efa3dfca9485310c0209542b0808b232a0a8c0db84c5226e33d4157917100d2242c8e482751ed249640358ba1183a36ec093812f05da0c3c95e86c104b2028cabb802685db2c9c6c289c906865f346fd4275aa5233d40358367047a0e4c1c293570dba10cc1d2832b139109560d3915d2a5214c40d991ab010e46fc8db84db000643dc064806b0d22014488d852b0a8e4c7c8e680ad0cda435ca1082550572530c128809d226e0d9c0d288ac84ab46fc8e6919505460dcc67a8c1d1b7608f459380c31a8d06ce06481a722ba000c87b8f7d1efe1a442cf806b00a25a2427d82b90132509412a81dd0b26149c2ab933c8193069c8ae800321ee021c8df911b1efa3dfc83e802d036603248d5827509ce54a48db854d09f615fc4c14275a2e241f48df83a304ea1acc8e440c9a0fa021c8df911b005a141406491c484eb1a6c02d8315121a12cc33583128367021c8df911b005a14148e281b3235603267ea8109019106ce001827521ed069e00190f7010e446c01c80ab22e246fc14c81b3262e235413a81a7235509d603a92fa8367) (ReplayFast.packedGroup 6 0x24da25eca810c1e1a4c2f28609097a269ca5c925903fe28544f184430b2228f4a3892d9026e033452f81810d06405c4ff45918bee12942518349286a103c9a244bd9502183c34985e50c1e182492c94b903fe16442fb849f0ca612f43a78f57250a3dd2329c49f094a283ca3881230ca516462fb84a50946196c2c89435118a27542078875003517964d98a7712ae52e42fa9259144227cc21f85e514661a5c52683492f051a5e0ff85f50c12127c25284a1094651c496c8123019a29a429e8181113e47bc97280db0a3117962fa84a10946586453480db0bc91a4e5408a8903ce183c348c4a3094a17dca1a468dad260852341c47f03660852337c5fb0b2112f624f84a5094617ec3a784bc8ccf17d4329d7d30a79156624f84a5094617d42ac463b950218ec307845d093e1294aa9874714e617d4a34862a8c7756ac04e45bf8bea29ca04ec971013a262a0bcc4a5094618ac0bc88b9081a218a04ec65302ce2a04307863b0ad2027452485bf14e626bc0b58161151228bc33394568b7f127c25284a30bee10f4a1a81790b7e3d5c7b181a90aa63bc2334c4a50942128ca1a89831eb9199e22e95d9034e01dc33345d5886e0f8c0bcc4a509460a542079434813b113c0b38161013a12343028629134d02760b0816702f2113c0a78047134e080c23c809c82f3048c0b08167089e05ac307817923de269c497899d0c0a3e5c97a92d91336033401385c9094a128445c88bd114a201cba384b10ee226441f8826882f3128425180db0cd205e452f85d50b9119a60b0801700ee01d4333815b101a28a2333c49f094246642a991a48cc3156c8cd46538ca62a0232dc5f70c55194e25084a50c1e15ec3e688bd0b9118f605a942084bf113c23c825e8c772a0431d85f50c32129425194348c7714c42b485bf8b7e3d8a314c479013a51c22f2c6290bab226428c45d1a9723e5c4b345718ae23cea285c9b30a1629a22e1c5990b731adc1d1459f90ea25f22cac00b29c5164624f84a5114e1d3c9b6450b81c2142a2bcc7710af11636aec8a888a930e942a445838f0a00022acd4eb0a79155e22a95a08a9b011403880988a931e143bc80008a8f0d0c489450b8942128c30f927f0419131621e901e897b55c42ea44b38c46562a258c08107ca070a214c44b271510760d9821c8837029c59b44118b921fccb1043c586b656841d083ed2a8d0efe91790bb051e480a1dac2d3082e0d8418292af0092009a1d7c47b04c60cbc4cb842707a63d7a1c9d26d123a25ea1c5c35b11990e1614f85cd11350d4625184a510c10cae21b812913ca07ca189c5b1114e0ecc48c85d110d20ce2178d189231e135c8c542ef887a4aac42042ed85da0f641ee8db685db2e1c1ea8b988587374471f874f1c8d0ac61088218855711d479695e704c6109c3b896f9065d0a8e92b862c853f11c414ec7130fd50a6638092d4852f10e4bd74291883e4ad2144c87310d2184c143c5f70c5908e6902823884eb0a6411c4011802226d212fc01114d9097600882aa84b3004420d40138022004a0bcc01102f109560088976846f00444b9423580222532114c0110f45089e00888f68423004445b4181802206020dcc011114506d6008888c8367004443f41a7802220ca0b8c0110f5905b6008878682bf0044378412f80221ac2093c0110d2d03b6008868c8193004433440b58022199a059c011118502ae0088594811700442c64027804e0046008872f0115028e1188410813b175c10c408f8e26211a046c6072d290046008827f0cb6194c369871a81170044113822926c5021e0d581b520d1008e21b97ae803311c49404011938e08a4113801100461134170976d00323d448c383af091e1ca41614011948e00444a78be70692006203dd34f24de4932039d08923fe47a414290aa80d319848af405d8c2a32b202cc5f724a1015e1aa87c2807717dc529403188fe08aa015c24125bd000e1648043058500068c28031005646fc00191a10002139483e84d7235601c42708073236d00c601591bf0006468400084d7235600ec33788dd005646fc00191a10002139483e84d7235600c48ae918528fa13848db80570b1644dc3cc97e722e1015e01591bf0006468400084e520fa135ca1291aa8063015c8ca80010006468401591bf09ae46ac01d84e1236e139483e8031039a074c89b911b26b6208446394ef00d100c60008003234200ac8df84d72356139483e80712daa435c8c2802b237e000c8d0800109ca41f426b91ab28fa4724337803080af00ac8df800323420004272907d09ae46aca3e91c900e213848db866f03ae5b548c290d72b024574018d4f301560bbc4129171109a1aec7cc83a321ed001e3748218800300ac8df800120fa016402e918511b61f6446988c7000e46ac00191a1000241f4018802b237e015c87b95510746472435d815f22e1001e00191a1000241f401591bf1d2a5f948db88d525c21cc4298800680bb000c8d0802b237e19bc9db86c9235600ee01591bf0d3601a2003c69900ba234c46d93650fb239a47778569034a170a000c001000e33d2000c007007646ac0009171055e457401591bf00064684bf287c511a9001e01591bf000e457414c9184800f09fc01d800122e201bc01591bf0006010c8c282a3000e46548db849b298610a40b8856302da167470e40738532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc62fb8d170dd30a7c6a546dd8bee30545f286c986920a5a246c48d1c851b1e3b491b48d8311343608c328d873d4c45d8058891b12345d646b581ea069a246cb330d6a391432986c324b21232362d2db113a4bd406682110d05123622785f71c62357402c88bb117e49c43f792db0c1202e4066848d2c423424a6c86411b9e37cc45387e91c761c24ac280b48d872ccc61986bf089a1b067a988bb0cd11afe71896071ab91aee3b4921a8d6b3914358c5f71b320a7c718436d8096247419e8471059e21743d987b105f2089439d871106da511a354c6130c59194e7218b331c8a329435486528d5b0f74a6846a98bee5f5c71846538ca63842353d0e11b650986a0c82610ea51a7e025844708e617dc31687eb117222ec936891d24e215b479d97b90f3a1cd434e86730dc6232202ec43d00b91a663618c690d2f0414bb346818d0231b2349c34919651a0614f8c968ca7194c721466fae7a1a02329cb330cde194c6524691923a3cec3b8926d23ee05841e6826f2aba0d842744681868e5c9a329cbad0d0218d434084730ca61a3430292d901725ad4718468daee617048bd46818d0239149ae8c328d03185461996051ab919fe7a988ba8cdf2ccc652866f194a366c3a88e328cdf19a445c926d2a123662334c0591c61199e23981e72a12037c16790030ee25402329cca50ca639142fb84ab1be5194eae286459aba0d1c684464382da0ed2320c47507e2552231dc5c12371067e08e819e8c73576409b92cd2c5e1a0c06681808bcb119c21c9579067649720cfc079033d16fe40585be8bab119419d9793269917463a3933c8b7f012c22485ff138607e408a803329f116461ad83ed1ebd1636169847b252e43f4a888ccf04e205b22c5c5ff1012244466c8ffe8aaf0b4c66044a5ae7a4532144c28924c5128e23a83eb0a2512862d181dc80972a04309804b0bf21294251962b2145127e30180ab0f410ee61f596f0875b10ec0b9861b1c79012e0258a8086df11e4311863b0cf10d460ff80cd09d2060434641fb812a55dc0498026829f0f8c23283b8802307ec0a7809d0022069c03b84b285df188c097821c82f34a74085404b9316012c1d682ef00960eb41b783ad0b7e012c0bc83ad0aae095424f84a12bb24b34b17813706a2585c056802700ee46621a8c613135e079c1a888bb0545155e53b85af14b5095622e86691e3e0954044453d83124b34274c0cd01a6009a207c6810cfe28da206c201082a58521d6c1791512012cad589710b6a295a177c9710b6229ca0bcc04b02f20bba1b7ca790b4a29ca177ca790b5216942d582ef075a25c2177ca790b5616942d485d10bee119c1778a4f12ca496424f8f571ed23d140a28ef112822774508836f06ea0d243f842ef85de25021d6ca731f0e28d2177c43d08ce184c2fb84a50c8218e432184a310c6218443588b912222484931943f00b21e743d983490e2a5994a0c417982f2184c2fb84a509460bbc10093c9082a10d43a396150f36244448c886310d2079c02c89a285df012c53985af14ad097e1ea82ee82f3012c4b885b114e61e4c7cb8179135e188cb0f825f145e1ee4524840307ba465a0bcc6130bee129425181e710c627e204ec6230a4e18140f4821724ea26c4097842528a9012e04e898b150214f42fb8a79009610340bc85e512b505e620685f70c46587c4b0817912c611e412f910512ce19bc0dc895e82f311b430984a50942128ca1a8ec302f23d8c7ae83ad0b163c5a206c5f70f26184c25284a3081a26bc7ac8696881b17dc2f2404b94f217dc30984a50946179420694350bee18ac45f8891081e012c4d7440f8246199c24f84a11eae3d8c2a9894b09d2293a206c58d149217dc252849f0c2618ac45d88a10a761d1c4628875094650d4206826d081e3b0c3338123034a1914320817910260f4c3bd890311c2155c31c86430b221baa2abc6910aae24ea2c6c5f70c26127c250862b117e22442c68a3509d224f22c6c5f7094a128c3099435081a18ac45d92710f36231443a840f1d86191432086390baa204ca0687528ab30d249a2453d813a29e429e85b3151114f654485591502262c2c68a49093e128429e86530b9222fc462889110ea1a4c4af893709d22842349c467139625c2348c467126e272c495453d8b92048c45d88a114e6127c25285f50a7919a602794332b3e28da2c6d5d9131515664c5858d0cd2292404e8a791502184c091898b028a3d6453989af03ce1562334ca810902184c4c5809d094a128c33486912bb21a4c53b85f50d2f50d43dc8f808d275764287c5bb0a1d1a463098123028605143338a15086e49644f1894b08ce0d24be484888ccf127c25286668cd3127c2528a7d2bb256ac091866714d519862aa86608ca7149c302876121160544b3594448a1f1ee48dc42558a1e28da025c623093e128433c847903fa02b410c82550096466c2c591988c77004410c45e5894a128c0f386152869142e297818f027a513225ec6110a3102764c5809d0c762a0430785e5097a079c34844bd8bca081c25e8f8712ae2934232850a8bcb12f454085e51366255c10081ff2bd2105c066967f030229a434183851415179625e92fd1f0e2a0430785690bee25442f2899f132a10f42c845e5840207fcaf48415019a06043348214897b2a0430786930bca12f44a594b90cde) (ReplayFast.packedGroup 6 0x223644680cf004d1b6e36d8ab3153e04a458148db88060bb48c648c78c2a5d92176c8c705da377246cd2511935234e5bc85b11b25233e1a18d92919b0eec464d7d71b19231e1768b9107c636a2461c3131c1523066db8e170e9e382a45bc8b3165522d6abc8b2a91671d4457b48af88ce22e4b1e88c4915b0f6c54b48ab8bb25392451cb07114e2cba44fc35b07a122364468026913717dc2fa8b309133119c4e548978e2643fa406c80d077d22561ad877f12a5107623f841c862704b418948938b921fcc089488d8bda4fea443d3e92aa24b2243fc5a110fe1662441c0410111215e42b8dfc90ff168c3b889de90f30d2c76b48779b86379c194c43706511fa60c487e881a3032c06848658dfe4aba42bc8a71c09213e71585b1174508ae1b0822a908f29ec7014833870a326a416cb79070a2e8a414c421220a17b2413c62308fe49d410c818f036520861c28dc2902b0e1471547ff99421d3c63e47e982fe009a1d5c3ab114d1f9e0bf813703b91f5e3a78ba88fa70f644d047bd8e6214340a047978c2a1f4c1dd473182821edc31c4721802e002c0ad46a380821a8a376c1410b6618e2374c26307ea5c0a360c35b04e2285a35fc4092ab91a5e1f181290dd91a4e070895c8d0309bc95b419f833e0cb231cce430c721a4c3408b328c731a4c7088b330c721cc423387e90d2d18e670886930d822ccc35f81410c7238842e446c190422cca349cb330282384492c88210d521a4c2fc8c328d534f4c185868f08b61bf4957804905a607ac3a4847f29d208ac774874102be1bdc045469396661a4c35446bf88ce231443a87310d2f59746ae436b907a10dc23182cf06d65c62068c0d1004d1a0635f8c328c8b1ffc00441c181020f940e0434f8ede443a10fc437069d05060a08e44838f11ecad941419c862ccc1b681c702821a0434b821f089e573432246978d2e356c19e8d968d2f36642fb833d0dd11a06721925902821b0492c8141038e0db459986970e4217dc3408a41103a1e5c49387d517e91a5e6b786968f2f18542fb92071d4e0414bbf46979b320d0468441718c221f2a0a0c14102e2071c5998e111c8617dc3cb97d70d2e481c7538c228f2f325c02c86938fce22e20b8c141038e2ccc0b88e11069231646ad8d4b0b3f17dcbeb41718c6a05040e38b331c220d0c6cb8c6d0bee5f5c6c44141838e0db459981410d2605c42cf87318692357236bc6730f2d167e7078d3d182a581c6ff41719c220d2c0b88c311a0e029c2338e2f1b9a5b4c3d995a50e125bfc5018df082e30b4c23f81eb186605c4380859f2d5e38c402c88bb24e23d4c36b8985082e09043a387bd258659fc3c28e49273e057a2cfccd119f6016445d88c5259e167a361d2cf12f905c61b384530d8605c2349c7311c2105060e38b3302820d24708414186da1a4c6ae847f05a611640a080070d0606cc0c08d1924e9001e0bd8137000d1a4e0e38b330e622ccc0e3869324b234f21bdd29d06f519a622081f8838f39143348481038d1ef640a8dce8da31b440fd96388cd3390c708866924c5050622c81408f2f1f5ca0c428589d24b6a0e3c2851c22390c1b68b330f7a071c599821f8bee1aa445d880b0f2e30ca0e3c477061e113caa492b92b9a129410f81c6902b1d3c71d41c79aba184c34f81c719491ef631a86c08d63213c3de4543a4a22054b6142858d62390a0e8c80b24d1071e1fc83fd089e182496d854328e2000409b81c703aa074427491ef00ea01dc252912b22f641bc8b09179050a1374460482588f25522410cd99070a38c2390c72118da038c64b481fa806586a406c2a721251fee161876923051fde0a181dc8fd321ac3f3d26d194a1194652946b1c611f8e38a94430f811f8630e96dc8fbf19cc3a9c75311f61e8a3c7c78f26591f6611e92608ef71dec44b87a28dd71bac3ebc8e30f811f56abc8c228097012c48f430180960c023e2c04b2851002602580088f77012c3dd47c1809621923dec04b11291eb6025931a8f47012c44947a180961ef23ccc04b0f811e5e9da8d5c8f0f020c088474988fe07ac380845305a64a8ca6f9511199e03540af96731c911c8606f80e11b111c7652086a7a6e60432329d2a9148112362ff8fd886db390c5d68e4506da194c2468b330bee1b24599871d05120d2c6ae85f70d4e1aa4462887508ce17dc40989cb1b4a3344b8790fe8e3b2ccc398843d0bee366423193470de71844718448d891a3842353c2d308b211fc0f592a32a224c9c0af83331c9203d407986a72ce51bc60d996ee8d4f176c11b466990e621a4334436d975a39142468b330ca60db40f586f10e4211fc35385f713fa1d241a5817100b243fc45c88bb118a1c2448e8f5310ea1e2c229897d10261dc466883d32bbe36920b8cdbf19f6114c0b8823d0de64b7a353c6131bfe1c7402c96310d4e22ea390c7210e621d262fb84492f5d1cc61a18d988e4317dc6bd829f1bfd1c762fb96028de317dc60a843d0de22fd461180592f5e43fc462834b0e1221d45e988132dfe3022378c43d0bee1b761a197ae86db17dc36e836d08fe1bc4b038dff0e37119c52846f1889217dc69e8d4b13fa016469297af117223141a5891d10ea32e43c588130ee22714698436d8de24ed440588bb10da203c41f958f0dc64cc433988090d26030c22481e50c26498c19c836d1af5)) (q (ReplayFast.packedGroup 6 0x4d3c6b28d6d062635d2139c27318d50a865ba8b7114622dea139cc7318c20c4c5a741ad8886110460d40f188ca0d0ca5883ba812303c458f850d0a4e14c413980f10122114c38086011f0a3e0c8e3882d0b3e0b4c95792970fb2461c182850709fe468c33a86f70b7616042bf8407013e44e48d6919720fe019c15081ad09b228b237bd7d5072e4bca286c0f1163e09cc07892590a1a30bc37b882d81e202443a4882c8def211c647459f81fa126c87c42738122167c0788b1f112e0b4c078809108a64a8c380874929be1f6446c9261199e033c3dc860727a61bbc3ac839704ba057c37b92670116117cbaf85c9117249b445685c706ba1fa401381d904e65a2419848ada31a1cbcbae80ef28d6339a44bc0f1112e2c7a1d4c62b075222e244bc0f110591b7619c92dd1e610a0e14192508a6f180c4f5449b8936235c644449b81c2038c63240f18122114c92c849b2f961b7416988ad1f063e1494b8701230e537c8e387d9060a236430980b9019e14dc3f4889706ba44e42d18027210601ac03897e721f246b48b980f121fd2366229929a915b1b7424d809108a649643dc8b2510ca02e43099637112f5f2c31588bb101648dc55a489590520c2236ed25909365f2c595889715ed1a6645b8ac28b3f2c943dc4537880e465cba788ad15a9126e048845324b2126c59287010a6e0b4ca6f83050f7202e411e91870696184c332862d1176202c91b8bd68a6f024424d92590a6e2c942cf85d08a6f02440ba87010c02149c22981eb0c461d242f884f7297a108427f830889370244229849b0bf21a6429b86dd05a605d438094df060a02e411e9237101622ec92888d90f72181c377825d112923668c3834b18852256233975d2ef51b7629b849b0bf21a6421d86dd093617e443988690a6e1a6446c46dd918231c229bc0910e92126c21d85f90a6e49444628875118222ec40592370172024438096bb0dba1e349e9875f0eb224340f58489091623ec22f83d3032e2254a8646dd887617e492888c510ea230445d845312fa5ebc1e9834b0db924361a58cca91f72304baa84888dbb0744666453781221d2424d85f908761b746c6449ba4b2126c29b809124b21d2447d490b870a2fca47dc38517f123e65fc83bb178923d62fa8c2091e7181c11a48cfa4b650fa466cc1d0b5e30b2460c34319b5126e24d8bc4803f007c94a4537a4b2309a048c091163e496404897cb0a6e1854bb3862d01b622e4462926d10ea18bc0b08b07086e0ca480f8b1316560f4c1f080eb15aa56a457b453781222b0c29b925901222ad412d88c111f658dc2e488bb10164a5459748c1af962cac308862d1176231440588f310ea58c42938329118223342dd85c2919b587c54b48c1a8f22c4a29bcb07012349640488537183221de2fc88468a6f024429b8c8e8123496404884650d1e21dc87d8c2690ef167c22d868f08ca18546138c1d18025f5c070946b086e173440d8cad0fde1f3c5fc851910ca137452e459f8d1e30e42cf8c268123496429b809110ee2f1243fcc77070a31822e8c5d1193521de21d85f908b6326c92888bb101607e405c88650ba30e1463840918122149c92c8537178a17442e488bb101618c463e812905c22d542dd8701119d17462fc85a31936494445d880b24e218c40918cab0ba22102048d2590a6e0244baf85c9117222ec936880b10ee15b447a8dfc81234964048849b0d1f17e434c449b984e5f5c0b8c5f5185902460b892590a6e1bfc22d8bc50bf210ec15188bb118a202c43a92370172181c9e992af2c3a03f447c8309060e2a6c21082d52a521a3c24d97e7008614443b582510bc20244233848705da1fa4049930b10fd21de6458c75252a2ee23ffd7d70d32309a0b8c7691182496429b8c2f054622e4462926d10ea05c4beb84652ece23343f580db10ee0b4c38496be82e330bc0b88cab0ffe4a2c48c8869054505c65df8bbb178e2ef45da85af02e11ffe3ff8caa920717dc2fc8c1a91ff17e42fa8c1291eb304494a8dae91af037c6bb48cfa37246c4393872f22f646cc8d7834b13c2235c47f45378a6e149c31181eb04b623ec46785bb030a170c9e584b328f21adcb3388f491f7149c31181eb0c0617c422d86ff0c4613fc35484f706121084a5e48f58c025494bea48cf8f7223a2416ce03070a35fa29bc537105a4f4c303845b0dfe188c0f588cf08425852467c30506121a3cabd482d8a6e171cb0f88db0d525dc441645378ed214dc460c8c10f72473a29bd2590a6e061461786230e02233c23f9351110e21fc311852f11f5233e92c88cf0b4623d2467c769119e5d7c46087b92491233e92c85371206233c47a49098c265d2a29bc5c72c3e14da481c1850e02188c23f93510b864cfc47dc8f901aa107247cd68d060d170e0c286230b864f2a018c2d30061233e61788cf1b7623e470f96e71c4923e621b8bf90686118c244886d24e230b42d788a7183d23de5979295156923a6b0f840305da465a467c5af119e23a229bc76902b2100c17688db221e464cbb8853717061f5c5d548f58b9222ec462880b24e221d447a88f71baa4a5461c48f7a87e229c6b448f59c8250fc6c948f3901649c44518ab716624a54584488b91e623d426b888a91eb469c272907491e746648ce84df20e523a6baf85af0046372246ec1ed2cd1223e447804505e1) (q (ReplayFast.packedGroup 6 0x407a485c4072eba465a328c409232e19441f293b891f716c46e44783989208c462e431d82ca11ac3c1425788d2095c18e48f98b5e1f2a408c1e5102257d2470c1e52bea111440848d788e25cfa465c33925ba1af2456d2570c55225e5b685b11aad0dfe1bf9548912b324c2da8b548a1314245bc488397f2581c68d44c7aee2131c5d041a9835227d21d6c46b07590cae1f1832a90ff17e44f648378c1e20da3fbc3f90fed1ba623d86e88a7b1694533417f82fe14f213ac67104e910a623a84288a9315a42a441ad886e06b2432c45b10c91ef601287bc90df0b4c75d486788f62712365c4490d950c063398300909710ec4b448378bea2892416c4651c7900de2d280368f57184c3d5482980724df217ec44505f92036232944a84bb114c12e47f98bee10f414a47f38bf210ec14a478382525f3a114c22901561c7c51b476f87a620da37bc611193500263fc80088d3316c46164687867e4e5a324c34915ed190e6a7860d88c60cecb2e45f188722a0a27cc3490686346a16ec4f905b9174611380888b430424838449384a601340248088884b00fc4414091aef206b49e2402581220094212958c88470b4c21144258122109401242ff965a2a741898b00831f2aa43a88ab0804b009434c818f05fe02420e8d27103a10bfe23c86870c4607ac2268679220a124cb31969f0bda0bfa0c7c18f004a1a622c2c7511655063e048844d005e024423c8701031d14b6236852c8b032c343898aec8a5f2bdc9a68b2a851745ec8b3828b20ed0746ac981d08a5b11c457643bf88f2063a0d5c77d2e05009604880252b1a06aa128c6010972157a0d5c3bf0a5a0094048844d013e52ec38081ab04a10efe1df80fd004a5bea296c701077e03f4048844d004a0284433830505725bea1dfc025077d14262da8d84891f123c2ce425181421134128897e89234cdcbd2442384de108c0808432804b024401284258e024b5406a82d308ee209c393926688470d8c1388642881750e42d0438d84de1922181c12703c50bfe1c48302859316c46f6427d96ba16c468141578e0e251c9e940258122113401280fd2e0e5a7c31184790e02598c44a402f88f23d64b0f8405092500960178091004a027c7ac92590f6e0c540ab425180860fe472c825104e7193c963415784e607d42e84025805e024433c8a9b01ae141c3db872f0e4e055c0128f8d11165ea413e83410f2e460487391790a2e324213ecd8314f6319a0abc67902ad09ce3cb85d083eb29ec6c641ab9f765ddc18341998bf221bc5d941578cca332c3cb8c48805f0244226802f092610840ab823d0921055e0cc8091005e1134249841f084211e423a95b108be10940d5807f0a5a1cb439393f906120c1406784ff0a0e02e428482af03ea005c049807102aa09cc2d1810d02ae25242fb85f917f509ce2ce838d0ee230bc205827283eb03f404c888d2b9e237409181270c1a30bc15182ff11721744b528d8c83570664048802f089a124c210847908ea56c407e8a9b0e5a1cbc05c850727f20b2406a978d11165ea40ab85a304fa56540d5801702aa5c7a0ccc091005e11342498421033208f4396926083330244017844d0926108423c847501fa0664296806d16d605fc4464199812200bc2268493084211e423a80fd084a108c54d872d0e5e141c28493f90592035406784ff00f21fa42c0819925fe07d4297855e8a5b08fcb59410d8b921fcc08644eb8b6a13aa247c52d0f050c562fb85f918710bfe31687971176202c5e297c110fd0186296806082af172445c88bb24da202c0ab866911f106469f49567079900d60c8803480c31df44aa405b8e460b22017c09104fe113424082e107fa0fc4247802f0b460bfc298852704b61edc396872f0e4e172445f87ef031e496430096af01fa016c03f82b305720264183830500aa02e427f842d021a224c2f889490b0a0d34000884b062a23848b6916b13c245a202dc5a304b609fc54d84ff0a0e1dbc44597a919023b0c02d82ad00c1016e02d86f68edf1624975857f0002016c7a7406180c21dbc7e59073020e43aa3b7d06b020e438a030d1771f96453202dc06120be439402d831480c3041c836806106290bfe017809107fa171a0c7c44d0c4619e48828219031e5a7c150c5ed04b1055e6b4975718f900be048848f24b20a84396872f07e20ff4226815701fa333c0f58623220a08640c78259084e00ba0abcccf089a0fdc1f883fd2d5e055c15c8099060e005c03680710a0e4e641c641578a4e2a6c28397d525e60d943b7815702aa10cc00b82ff04fa0b120d5c67903550a86048848f0e5a1134b5782a101fa5c1c311910510520962150c09124b21edc39696af185e0fdc1fe82e10cf20a8c0fa88b905660ae404c926d060e01c41508507234a45ec876915522ce4a0c8cd440baed2213c070871c83eb0c640d5884f0bf217d448541ab86322a6cbb480b90c2a1e5c31688b9117649b440588f903f207d42058441041606ac5b843158d4a0c5475b834c862b252418a90f28def5b848b0918122f2439c28b88ca85435da42b6884e84e75efc13982a08d0f0074007970705dd0a368d79167051a45ea1dfd69d01210a4e1df880d21560a4c8ff41a18342418c83881b720ed167e40b926d101649c445c86868a1b07b4988427da5d609f42ce42738b9222e493682730c2a) (ReplayFast.packedGroup 6 0x1b5e30985f90c5622ec938880b03e2582c4fd84490f361cd436b41178bf211c499d87110e1a5efc3b98855165a045c36b48558c26582c71c86d78c2617e431588bb24e24cec0f2844904da1e6c2c386d6822f11c416784450bf2079476f933b2f7e09b445c88bb118a1c343bc86e510ba202c2c38855022e07da375c6730dd51f562d28dc88edf3664379c5491ae514ee30786f2851324f43ea41b78bf2184c99d96dd0eca06dc9c640c1818235a4060828915ed12be66c895e85130304144876f0f7a36344dc833517f217e492888bb1016228491b80b90c0e4f4c38387470ec2364c2d2851f0a7612bc28884ef2c5526e65bc8ecb27a622ec3a387611016364c72f883713d62fe23b7cd1b08720d24bd7833f8bea1bf48458d92851303046d08d8d00b222ec462927110ea257c4c286e10e8e0cfc21e8481051214cc1a5876f1cad0cfe6d085f70d92346a060c0c110422c1a0abc5f70bf2300a060c33f0182055c4ff8025066a5f2c2318b251371283eb5e923693732caca5789b882af27fc0ab80250a9e120431c860f2f9618ac45d880b164a2ad45508e5f165d27fe59585e515d127debe589e5268a10e4553433f867e1ef406089f7066a2c941a18463070a183c61389ff1c5527de19f834313ee03020abc6ff01ae5a14b5d815693ef0094592868c867f03044fb83350686118c2409791118221cc434833f0a6e18e430785c9268e16a42fc8c1c940f355c2d78d46940700fc9d849f781820744501860d10e621a44fb85f51029280e1c28d4e93ef49444278efe867f5e440b888c110e621a49288c2724aa353a0e8c4570ec2554a0b8c5f902e1030650180c103a252e4012854f0282183c22a846316722a842fb843d12aa4d1416d93c711760cfc56a8b13165e228411e41d1a9725d242318b3916562ba42fb8611067624d49a240c194062ce423180c10f7a282c19f81d10f7a009430784530a9e196c3fc88bb07a6281a060c0c106762ba2060cb3908c610f4be580c11655074622987bd156a2b541fd81d1164e22ec4fb4a0b8c1e10f4be59345141316a45934a0783a22ad2501c34309022f9a4ffc5a513c927ee6a8961b185127e66b1961b187127d65d8816b1bf127ce71085c523711c6e2fc871a93df21a429e403b88ce17dc29a85a5007509860e888ba807710f43078489292a00ec435891d0ce657543d9877304c127b67948b0e93d7048cb4249e58bf227ea4f1c7012a2d27860b097a485b7183c230843d0bee0f7416d47398e72089430987b306721c443a943038b760c0a107c46f041d27762dd8de293af1c2c38787ac935b4ef44d649d582fa5a824d7c417024116b662d89af18f506be2d68e42810f44840439109035e41924e8c00b02a9273e210842707ea0f1a4e6c78912412726301875725591e9e30187a6938f21ac5cf48818f6e220212bd27b04ad27160559552936b105c739413b86c204ecacb47b5aa4625f2165cf6905950f16239926d123a29048fb80db02c257cc3da83c49367334c1aa8cde9363235c49045ad8b5a388a4d7c231188d26b67b495b50a21269e13894369347202c1b581f2934312044c5c98b1ba11c0e38188f285f70b3c3068f6505f5267e1f1929f12b5254624982ca878b11ec1e2449388ba182cad784928f1321443e182cd12a10d7e213835f0f1126763c28c0b0001266e428886d0be125c621d897086f30f541bc49958586578a4c8c35b2b6d262eb958d0a92a3116c4a849898272051c0134009801204d2111c223044a21724c1c779172125fe22484471679091e123802690b32a7c1a48b6887d321641f4497ba80657da4bbcb3b07c22d022c6c4530b1925d622489ee92e70f6c5c846b38d66132a4b8d29507c2518a168c2d12b4925a61ea8b428f4f116c3d3908b0475259e8bd917d09c245da382c45b0e0a00aa4b2c54917211ace4c186b284570b4c23d822a92c742bc31f8e5292c32d145ca813316f91ace35993e90661015e221805680970454025495f8bee5c8a0b5c5ab0c2611b43bc816b0b963b0a2bec19d220d05ae794816b0af925763db949c892f112c24b485588e25efc42a87730eee0d624adc3e3086e120a22cc2ed080644b20b6c47d08b207ac169816c92af1c24af049558c1e29d24a9c3ed16ed254618293050f4d253e315894d917249b4297494b8b82449a37dc2d90ba10b6e2d582948453098c22e8ebb06621be416d8228847b0d6c1f6823d073257bc7e846ef90ce31221cec42708320e721acc3590f4517763c6929704ba17743774423adfe335a1dad6ff15950b5605c82d482db0ed43c786fb02da057cb5443b585a611f422c81e9255e0c1466780cb084610cc19680f5076915f63bc857c92933ca458942d586120c1c21382d5047e08441e549478ef23b0a4a0d7951bb924f67948bed127755e46134937ac5e4e9caec492f88e62b62495cd7f2af2380a48fcf291909246e2378ad8922b31c43898c9a8b1721ac2c5965c922717d414a490f8e6a0c04bde41b188ca1ab20d4c43b0bf2185423281b10c560a540d4944a8cbf197c2e4490d8a3a218a43fd5e715950aae1f882aa8df31c64b6445d188f64e2a1e2c26327ea3aea064c78d03d2117423d835b08660b649bf860b04e209bc11a80c90ba2089c37c83c4836310ec486887f203e20240d88a08921b18c421d887f036e)))) (q (q (ReplayFast.packedGroup 6 0x38c03d8283a70a0c6a130c91b0506278c617423d8b3e0bf423185ab0c1e08f47cb891312aa22ec462880b10ea1a1c35e870105b609845e242db9896283c5e3423d8b3e0bf423185ab0c1e234c4aa88bb118a202c45088750d0e1af492c823d194609845df423d88a6397c5e38bb305b608f45db46bd8b3e220417ecc8f12360bf4481459f88ae554c3b0859f24b21af40b8891a8d7b16ac4758a3a8b3f115caa987610b3e118c35e891b1d9e17d4936886b0c1a355a35ec4572aa61d842cf8abd0f5a21cc434853d1941167e647891b094717d4705428388de3b3c93688b910d6246c29e85f72f2e18346ac41bf98a6322c35e8bb8831f048c237860f0ad2246c0b385cb037e1e941e987712a1a4eac995408f940a023c2d98140811f128c324890f140a0094a5c85b3011e149c30085bb031e17e43a8828312ea205c1dd8b2a831f18540c795f7103a249c49d42838c2a28a44bd89fa811f52e42d98025185e28f4047859f0505023e5148d63067a023c71c4a3d985e1e5c55a42838f2e0a0c594459f8c2a167c1dd852e8947128c48747dd8ea22e8a251ca05017a19242d98a3d145217dc49a86150c56128c3ee4a3d8b661854afb926d11721e5c2fb8a2512de1d4470d47dd88de401c07587dd2fa22c3212bc47104ae1d9251acac5146a317a51dc9150fb528e655d838518a928d65e39607193928ce23786150c5627dc1c988b8945f112430a9007289618ac96e804a84c31fcc1e982608b3f11242cf4a2d96de06a45f54a298ea22cb2513c7511c5928963a88ba4940b281448786490f7a1d4430a8b2b0e2a353a502c90f0c9226e63a88e02931f240c2378615200e18aca2580eb117630447028a3910165e9c025490f8c9202f448749138bee17e45e3491180b2326a487c833158523ae2fc85f5177d238e2fa8ca091a717dc2fa8ca29197350c5cd8e0d1196306a464c73b185122063068c5c90bf17dc2fa8e2c8f5b118cb2e8c5c8ea727dc58c4715887232b2324c1311ad10fa6457862c867f1dd43a9426188a6098432d42f38f5a0fa2098c2f302621924a5c8a24826302f46388d7f026217dc19f404b80be012c0fb413185e604c44408da082630bcc05e813118e2368438a8d990b4a364c119967d1ae51c5629b8d930b5e361219fc8c915ed04c605e813118e20cfc6d040098066002219fc2f31afe366419f84650c2a079cafc944b02e635cc1198d931d864cec28f8777286a02a436c85150c8b1c5442f88ea826302f46388da10c2a15a41798537140a35fc6c984650bea3b0c31595f9289622ec02f880b066a2fe43f98631246e04545138131014a191242dc5f90bea2fca34ac43912250bce1798d6889371b8c48742f3817a126c17944a3894622e224dcb7909361924512449b8b6631c46d085f7093616cc6d085f70c2a1a546b9835b07d6216c45c891106725ee4b248d9290b711d4aae46958bee12aa324c0252ac21dba24dcd1b125e1ef217cc5f70bea3652179c0bd05e600944f980bd0f720bcc3de82f9004a2c942e080fd21da26e424d42f38a121a547cb82f30b9222e445d88c524da202c43a88d32ef2119c24497430c92185442d820c91a72bbc6888d81276a2fba39dc5f7131d1a562e48a2111725d0c93686151afe1194106864910b50bce0e888d30f26115c24e86fd03a20bca24dc49b15dd0bce2e488b911762474510974303ce171c8d887270e5e03f48d991af21da1b5434a866b10b61b9c2398f3b05e60b9c471858710ba1cec3e04a218b8e45ea1cac39523490db62bb800085f316ac5bc40c18ef200da05ec0c1017a0be46b4908f1afd0be605e8a211ad216cc6d08b790bee16cc514836d05f2255445d8a2f0e022fe4b3a83eb145928be2d5860f17f22bdcb058d1a85f306e417c8a2d8f0a00043bc8d729453112c1128025144b2fe457b8d1b2c0e3632510c0bd018235fa3c3c0830f0e0bd408646578cae3db250ec785142f000450ac7791b512846b038dc29043581c6d740bd817a2c1c05e882093ff16cc6db49eba74e1c8488049a580ea58424a2c8bb0a79237e69686bd1bb10916122978090ab3084b058d48907f16ac5cc4811a9b61ea23d1ce1106ff16a46fd40bd817a0304847837e8f431694b0547398b52189a388c5a518591b5e80b8c10853f1de460640bd817a030414f85b306fd0a7e14f837f963e0dbe1c28e0285fb17dc2fa8f971c19038e07195fe853f0a7c5a5925917462a8480b8b6c853f112c23c81eb053e3e5c92c81b90c1251c410182252ee6170488281410bc60be43c2836f0e260e141bf82fd24890dfe89d837e86df05040b58de685f311e41f5976f2c210a7e14f802505f10a7e14f814085fb1de458942f9984e2fa480b8ab4853f16ac61397c52af10896304947106de080a092d2711016112475389c30f3a02e409186e11349045e7948b8a817b02f42fc829e817b030405e85b31c0502f605e81170f7a04941128a9d0b6a2c8a112c2cf088a11c430985f92c36030c19e88111012203c40582fd044a247441f88bb0f621d9417c869d0e761c3433b87a111be1b9c9988739174504965b385b51a89045e2d585a9173902f623886130bf2079499d97bf0c561c3438888bb101649c408b87bd0dae2a744a28b2d15c6112413686dd1d4e270c3cd86e5017a049439a85258f461f0429284f32869) (q (ReplayFast.packedGroup 6 0x2c4c53d8de6838755840e1853104c217dc1b380030c2618ac45d927118ba26ac64284472f7211b41368c9b26763b0c33986e30e1e0cfa0e1c2450c1209842fb844b0006184c561862b117622fc45e92711122201c6508c5d1356321422397b908da09b499d8ec30dc61a7418088d51926020c0e181230a72081427680b908220f020e1d65f03850916ab0828b0b6a09f413085b3051a307430085b50b56168c2fb81410a4e25d41228dde851b17dc25582c8851755841b3801d08ee098413e86150bee18ac45c891d24da22ecbe881e708e6450c8fb95c11e760b340b18c0d05031a74938928b0e6a49c42248fff2516161c42e86730daa0d6213ec003112a5584130827d0a6217dc1b380030dee18ac45d9271190a31744d58bc508da22147ff933b1d861b94371869d067d09f60018bc519421bdc36e426184c255842d9827504fa26649368e25117225ba13ecb151ca237a213ac5b51c4909862d980031955091640b8998848759f46034237980a0bbc696423591be301210dc77f2655084e44b975b068a09f2108d167051a0a2c14084f122a906e6325864d0e0506760ce8cb512c906de2d58964836b204416b419f88ce06da0a9cf710aa60e7a08fc9231175036685789630c7e18cc2a2405380f2159a001c0530ad2000c4f9406d8df2115402a832d06661c5c2f487630369000e001806d2ac20362036c00300da03660e887b880db000c3008367003a014c307856908fe07ac3db94d90f0a000403680f301ea0364710825b0d66027c7b191a50aee15cc8998213033e26ec19284ef05161994a1a40d980a615a42e2406d80a60d9c00e874908fe49d410a85df00d901ee2a48c0e80db15a4a458a2b1f2e180430796c101b22a6c2a797cb0c5622e448e821b0b8a529419b4055884e091441d400386ce007402a80f308fe01b403d826307da254c10882432c1a000a03dc06d2ac2014c2b4868d06ce007402a80f503725dcc2e0872f0b921acc04f91af1176469483b880b054a137c13a406d80a615a41b3801d00da01ec396872f0e4e1acc3dc86070dea1e14b1a823480f701b41b3801d00aa03d40dc80530ad25dcc2e084070e5e1724359809f235e426445d91a520ee137c405827480db014c2b4868d06ce007402a80f503725dcc2e087490f6e5364397811f013e098202ac15306ce0074b77966d0c12115402985692ee6170423f81eb061e085411b868d0422015403c806d00f61e14198916705160c649bf80010d4a0c3438c871f11e61ee20a9c367003a1d24029856908fe085414987b908ae554c3af875902be0ccc198883b0df209c40a942938d1a5dcc2e08367003a5364ab087b72d8241dc397811f054a46ba039c29329b601ca177c4450bf207da16fc3ed2b51054e203815284eb2d5c6728cef1cbe2f3a121c243257e196210dcf291599067e2258943085228aa0a9ca2b29ae01ee213819e80a70d9c00e807b089655bc398807b06ce0074a6c8367003a086c13a807b013e07ac311825b263a180423f84fb09fe0864079844b025e4e540a9805325d109d603d8367003a112cab78367003a01eca6c807b004a112c11281a10b661cbc2e3809f023e2884130d1af054a41da08fc5c91176202c6178b5d023e2f5a10dc67900f5068636f8897109e581c34c8b4a831f123c2cc4053871e014a08fc11f0256340a08fcbd703ee111465e40ef85b24fea03dc367003a18e4012807b104e063c07785a303361b7c44b884f2c0e2d2a077c367003a01ec311847f24ea209c10d80f301de05d408f802901b600940f587b92372172445c88bb25ca49c42e38ba30a624c7430081530976184427792e92346146c3a382df12fe1e6a077c1d1098e1bf41b3801d03a2115caa9875f0eb2057c2e383810f26003c8d891b304c21b5437388e70f9200a41b3872f235e45ec13a9155071e090c0778b5c831f0d9c00e863900f6209c012818f0b4616c40cd8e2b165e30b4b038d56831f0d9c00e807b031e05d441380290c4600940f587b9034214c498e860102a612ec97491a30e8e1d8c3ad815f2396184c16f85f70c5622ec938928b2f7226145ef42df85b613f48e342db8cea1b5447286e683431ee42e391b8831f0d9c00e807b104e00940e8818f08ae554c1b3801d0ebe1d640af81d10dfa0e043c981a084c319d433b919b263e45520d0c02906ce1cbc2e3917b235e46c48d9866b0daa1b9c47387c904ea45541c78397008606820cdc5271071063e34c86df112e581c427407b88fe142cb3681b32dde0bba00ec07b2ac2007208fc5f70bf22d3200ec0bd011e00745aa967d1721038e307862d0bee2ec200ec08f00f6192405e85ab089615a4130846f02ce246c2e585f70bf21e943b882db08ea0d6c1f5818f094e2564ad08399095201e4002819b003a07b44a180e30ec230e49e3811e81c70fac1ad844b0b6617cc617968501c50b6e130891b0bee16cc4fa411f87d60d6c300844b03d251140a893a5019a52ac002842905be19542e29437094e256403c819b0a0e047c2af4261aac205ac642423d9172247448f40e3840a451432e80ae80f701ec32480bd0fba2d5203dc08f0c9202f42d5860f0b3e0bf4231823d02ce246c76781a90b9617dc40d881924da21143e6886b117215ec30686870cca09847cb8a2d0e021f64b5d82cd01722adc1a1896f01be) (ReplayFast.packedGroup 6 0x1a520f1c34b04c1072607088c680e703241fc83ef07a601cc0a3c1470c2a18ac45c926d036a380c58f81bfad8637720dac6150c56231443a8465052a018cba4407381920fbc1fc812124ae01ca0ccc60f03322c4cba4817310590666beb80632be2379a09cc14102721694bc59751295e39041408c628273183c0398139028f5e5c44d88a910bd04e630780730c5622e4462926d10ea43046ee82eb08ca1fe40df40739572234c31588c510ea0bac64740538cca2b546248ced2fae33fa024c4391961003e09080c9009207840f18139028e066402981c90f1a115c03c800f031206d413d864b0d5e279c9e040538332032402481e30286051c94481e1237241fc8cb8073044e0a9c02941998242032402481e302860662113c47b0316125c14541c9ade21ee20ccc199056e0a8a0ccc1992f95054e3db827882035e2c2d2967d1bd901e61ad945b03de2622007c1a3001e01e440840498b460484b78810102a60e0406482270392058409085a32de204040a98335051a16ec0c4827d01920484b788153066a0124b7487230da61abc3d483312e66536a024d3c105ae0a9413d864b049e0124b998a9b2f962c5c4068ac0844f04842d196f10202054c1c080c903b2051c0a581210b465bc40808153066a0a3413e8457044e1c8ca6d87a90d5e2604bcc86d2844f4f0416b839713ce0e0ca1594f10c9e17642eb840a82a703243dc907f232e5d740a981d902c2089c14782a722e6014e02991c0844f1994239944a82a7185406481230296051c0a18c2f0c5622ec462880b10ea054c153829b2382536c8af415399da32f4318876715690406b788175024203241ad945b02a6115c0f78989071652acaaa875902be11ec080884904e212d20f7c1ef0df5054e064899106b611ec2d181210f7241fc8cb8227029616ec0a981d90c26245c8d18161235a1364bd4862b117249b4186828f054e45cc8e082712dd21b4a113c0c91322168c0908c2f0f72461c1138ab885d70bac245400fa7820b5c03c81a304f6003ca7041538aa2054a186cc410c5e339217ec63115690baebae83db0e7637e2164c9f916710ade45d880b046b32f45eb961b15a9048606494b908fe032411a835b03060adc1f7945b275a09c4b0a92872c32177c079898903b204843418043286e0e7a152d3c105ae3dc4a15888a85273ca46f74235846a11fc0649615051b084c31c428b8c725d4438885a508ce17e4a578a511aad0a061a3834b1a8109f613e9637119a5d7c38d8cbc84fb172446288751176202c65e8ad52c3609f4b0d8349179909f65e58bcd179211b4b2e4261868a2ba211ac47f25720322109c549181a067669a8b132c0e379a064c0c906ce00740ce817504264a5c7c185dd0f71084e06487bd000625920cec0c90f7a000c1b3801d07722592001c0c908a60d9c00e82d300061c043de80250fb223649579261199e084c11a87b91f0617440ce890a846b4a8c16984772de20ee4b398389071e0df43c287e50bd61d140af421385a61c0493084532aa62c942ee838f072e17042be4151a6763b0c8039681289502a60f3862b117249b445d847326763b0c52091f70b0e1b5434e87730aea1f04a1a8515015213ca064c23503a2084c2d180c917622db42238e2103a22ec42fb800316aa1804293826124e225d43cd8b4b0e8e05442b042618c2a428a11ac4c70425089e30a862b26be22e2109c0c900062d542398ba321f62a82108c5f51751070e108917a837f2c5469b834719c5032600181c3044e52dc7cb8455037e03241b3801d112a225c30a846508721ab4164859104265ebc6318234844f06fc06480030b6a22540d48c1c837f070c06481b98b6a37ea064c1bf03ce18540648465037217dc21e865b2fa22b6445d92710b0e257c4c2867313be4cec34e87350daa1dea0dcc0c9037e0d9c00e81b908aa3e5ca5b8227046b17d42328e411aae554c21c838707220c846f6847b0b2255744e3893e844f0d9c00e81bf019206e4a5b84650c2a5f4431589df2bf2512c462877101b6058443a96ef044e09f469a8767162506e60d481b902e2074461c41b983521854be8862b118a21d460684650b222f5c5cf8be8819306fc30a80c90bee18ac45d9271117249b4be881e703860d9c00e8473125e4cec76191f714821dc434e816102c6036c0dc8f97296e5bbc113827d1a5a288c6ec8447110a126c13641b9a4e2202c1b38c1903723502064c1bf038603247cb84a32fa20982064c1c30192086e2fc8c18819306fcbe8892f019106e61408ea705d63ffa064c1bf03860d9c00e823503d211547cb94b704c217d4bcb8dd91c0e1e34aa981b9019211ec1ad87590722086c4244261a96e04f4b36847306ce0074a2590071d86058406d87712dde009c130827d88f609bc44f42619bae29ec5854235837e18540e1823503a2350c60d960b164108d60df84730c2a070c1b3801d119623fc37e862b28964cec76188bb02c21c243b8880b0dea08d436088f2837f06fc0e185f70c2618ac462887500060d9c00e8c8f18ba14d44ef8813068a1dc43778c84837f000c0df8f9711c6184c00181c30c56231443a8c8f18ba119c122c01b158506fe0e18003037e074465541bf8c2623ac31588bb101606fc5e28e5f1941070e13085f7038616d40018895126a29ec70c41c3aac209840e185f72fa2))) (q (ReplayFast.packedGroup 6 0x49b40f38465277657e43fc862f068a0b9c06d816117ae217416f83a71819014e02480c900a656ec61784450c2a18ac45d880b24e21e7466c8be680a730bc02480530c2a18ac22288b908ca1fcc1e988af26be37e2029c0c92b76385a024d637005b00b40248c2f0192014c0d1824f0336050423b819904a1068e0248c2f034629ec61341a380921a3c029812103465d440a095c50201068e06480530092581c3478c2f2bea20247018477033211141d8819c824b11845284049824231745e29607193500b6617800f009211dc01686150c5622e445d880b024a582c4fc8591088e0ec4606419984c616da092cbe9185e00b430a862b1176012422580c9001e0fec6b18f3706b609f2024cc2f005a185431588c510ea066c3b38198805b048437b81b518b9003e064800f005a1e3422b8125009214dc45886030e624a3c10940498346032401683352c6e0324016845700920fe40a9404983465f2c02486150c56231443a8ae9163e2b542328b9e809301240d1c0c9005a0cd4064800f005a1e3422b8125034618540b8825104f6581461342798e2230ca10dc24f1ab906feba886390d1e1c420d1c00f00fe048462e8c49178a0d1c061961b101e1fbc089419b97d21a3c6a0412586b60fbc10d402d824a00b40cd412580a63e5c09241399f0e1e8a092c053024a00b41478139037e03240a585a30f465ae4481827903450a3e016828d837e3502140c5f70bf22faa13ec31504a1089e9288c5480a7014c0df822684f70724b03846b181909c62d2871104c3581c71542519a6a11ac0e48d4e849f16946ab4227827230bc0168846824b00b4092819b837e2c7a092c19b1f2e066c0168121037e04920dad60b1789051e0908c5c824b240c1138615036a051c30a862b117649c42988367019206944ec8bdf145e4a2c235874723aa0fbc092422798a639345dc419b805a06fc0cd8e16837f56ec064419b827218542fb862b117249b4064800f0336089c01681bf1c05089e0a1845506b60fbcb29419b82721854617862b1176202c0cd89f8843701e4b2941b59836582c6a1419b82721854617862b117249b4016800f0332066cb6181b52c16309a0dac19b01920fe42258615185e18ac45d81b51e6e2fa20dacc2f08d6401c06d83a508ee109cb53419b88ee03241fc844b0c2a30bc31588bb24e222e40cd960b2f721d1c606835b10460e6c00280788337144c69a41999a82051eb058c1880d304840344139805a03be09080c900d356ec647402d805a014ea5c80c880870d2c1a48cbc805b120400780c9005a168c021805308ca03bcb1b814b0a4e066c3008251294a026c0c4807100de077472c87b915aa520403440ef890218e456a8b3903c6282a029c04900875de402984650d1e010c244807390d649b4b278c2680a704845e2871b18b900b6bbc802d2f96012430a93bb0c5622ec405927103c62b5c55284af158d01260908ac2805b0124309802c8093119434790fb1192010e1a58349179100b6240800f02422ae4489862b11762314938887509160f4cbae8a3512be2614370874701920d6ca2d807f1126395405c80db01de26241cf80431ee2009cb45979e801f032400783f900e62c7c02980c9001e0fe41f7802d009214dc0398ddd08d60cd447f813880e7014c30a80c9005a012419a800f07de0f4c23280730b46051c5748439090e20b443681611016076c09182fc828f032401680490a6e0cd40b880c900920cd43ff805280e7119430a87f300e62a9c4fb8345154901ce30a84650fe6032429b90fb11ea1fcc3158295118a10e443a8cbd10f22f72029c0c9005a012429b8335001e0fe41e9812111d609c2024c0c92972014c2d180c9001e0fbc1fc83d300921854039814b03b605840a38b1f0192052c0ed81611206066425b81a3980a581c6eb41999a5a150c69c4147aef220b2039c04900a6032400783ef07f20f4c617807304f504e60e48e0280e730bc30a85a32ef25e14416886d02c2202c0ed81230c622ad4beb8c268093032400783f907a6048402440538192003c1fc83d300a604e49478f970be6051c0398cec828f185431588c510ea06d424584c5197d04e601680c9001e0fe428780530c2a032400783ef07f20f4c617862b118a21d4bc2814719d9014e01680c9001e0fe40908ab9027252e40294139819216ec8bd40538192003c1fc812107a6184c09c402d8192003c1f783f907a6048431c805308ae0cd401685a3009206640a5908b0ec2180c0ed85630ac23dc4344852b0742068c20f969306bd06662d287112ea20eb46f64049978a17e4138402d81920cd41fc86390c1e0fbc1e98049005a06648ea846b02e6086ca2541998c1e11943f98c0d0c1e05ccbc8882c805b1d840a585310f260fe41f781a506ce2ae48c1917b221a41bc506802d2256045409a87c711fa18da024c60f009204e40cc88ff0c5622e493690c11bb90666307846504c2093c24587f310e627bc6034139957223ac31588c510ea122c11340538192003c1fc83ef07a6048431c805302723e5c18a8271033209ee6ee8b1f04f3150c7014271978a2b0c647899318b9089e6299763157d01263078049044d0986232860f218205cc936944b105a21ac2fa843900c62b92127c34b068a2b72024cced0c1e24fc232944b052a05cc0244227987e311461d8c3d08c2) (q (ReplayFast.packedGroup 6 0x5edc0628054801f03240168ed10466003c5ee405392d600b61b380c9000a02f4016805329722f12029c12500d20d9c002808f0c1e15a40988053027252bc2d2975100ba3902029c0532f2e1c5444d413986ce0014098808f024a183c3159757118a2c7c43a81358c1a2ba2092c367019201a409c802d000a023c09a812482731efc61741358ad252e413c412586ce0324002813108de00b404785692eae512c55a81610b7a1fda034c367000a02f4034802d01920cd45e24069805a0d9c0028131019201a419a81250bea23fc5f1860d10d649b49a68c20824b0d9c002808f0ad200b4064833504f201a4098846f0c1e401c31580eb118a21d4092860d182104961b38005011e15a401680c9066a09e4098846f200e03ac5f041218bea23fc38a8ab280d3001401680c9066a05c41b3808f026211bc090847506b615a413c80c907f2183c034862a824315a413c8171289605cc60640ef88de512cbab81731559003e1b38005011e04c423785f9001d017e40f9414805b0d9c002808f0c1e15a405e802d2f1604d462e402d8bf207c41b38005011e15a4098802d02420a2c5198b1e805b0d9c0028131011e17e4016805f01920fbc1ad80ee805b0d9c002808f0ad202f4016978b047a3b7a090c5f903e206fcbab402d86ce0014098808f0bf200b42b48121295e11bc803944b01d605cc58641218bf207c4138975681df11d4222856901de52bc07cc33d0ccd03be76f8069aaba22e202fc56904365d5c5744049800a02f462e402d88de15a410d800faeae512c0b98adc800b0124064802d02960484007812500be00145e2405f80be01a424080f90c7203bc0248121190a2b0c655846106924d2207cc125009204845e2800f019203e4016412581de0d9c064800f07f609fc0348481009204840d2805f024a0e941ad826310ce3cb426987b9232e46b49ab9172824b17e46428125158504d6b058ac280db183cb028ac280d30324024806880bf01240a34055841a082c02f8115026a1fd43dd8a2302e628fa025d26d03ce0834111804a809303bc064802d0296003c0248005029a1bb402a806d027217dc0a18d628273119430a862b0b52351c4db820b24da21ac3b38b2680db01542328049029a1bb4064802d0296003c00283fb01de185445c88bb118a49b493888752182083406d87852e9a01b420f8fed0e8e261469b876716290156024814d019200b47c380ef0c2a015409c81998bee385a09cc1390c55053601680490192003c07cc3fb0b760662024c00f01de185401680f908ca053440b926d101621ac0248141036a0a0400d97ca836b22e431585a90592351c2c58c1c809303240078049005a03bc07c814d24da21ac40b880b08ca06d400d82c90b162ad20a6c0c908ca12041fd8615029618bc0a6820d02c2036c0ee81d90df216ec04992f102821ee43c2836d235903e6077831500aa18543164055801e03bc30a80c9117249b407c8141218205346ee800f01920fec016814b00a905361fd814c81f322e4936800f019200b42dd83fb029603e40ee405588ee112c48e926d2286241c1338054836b09f4574414d86b611ec131957728b60f1cb98802702c20b64ab28208828737e4860926d10d61d9c59c41018bee358a002c45507f6053400294aa80ab01543ad839c81df074401640338b523072016c121020200cc46980ef019200b40a18455001e0fec0da8c8508c2094462e82452f1642143764251824200b408080ef0066003c13d825118b909ee06483fb05190946230824511a622b2122c8c510ea09120a6c3fb08aa0d6cabb81ef28b6053401340ef81de0406019800f29b2094408087b90b7a46e2128c27b005a032400783fb04a20a342fa8b2f08ca43ec7154251801e03241fd802d04a20a362d1819884a30324007804904a209ec21c86150c564eec1a488af162509ee00794d9163e032401694d90f7e211a128c033001e0a340298615140e18ac2c88d63087a22bc69a424fa4de1d9a0ccc35d02861154b368609040a033427487e9033106d61ad965910cd0406090800f0c721644080419b811205fc27481998126077a052c4e90409014e2fb85f51ab100ce0648335005b04840298c5d00a6281c029802d17d218542fc862b118a21d445d880b117249b4064952108ae00cc6a0862f0c6240f40cc816102460f4c0cd8d34806718542fc862b1176202c45c926d019254840d285691a8257e43178631246e066402f8115006602940bb87fd13d21e620ccc43b115d014e02981990242014c475802d024206d42338a51158506d60649521191d06660908bc480a7014c4668053185a014c0cc8465087218542fa8979052a22e41e988af26be30320ccc02d0192548460c40538332014c347800f0b222c4a0cdc35b08f6331433189a7078d066601680c92a425d7c06495210c2a582c58f40538bf210e430a83e8809311ec0cc402d8092051c0248be90092355c617802d0092014c146819b0c2a428c0d1c449101649c4b4d81f683371194224861503ce18acafc944b1176017c405858703f202942df40539ac601260908053178a014c0248c2f0242066c0d18ca1036a22ec37b8978836b111440592712f6e1e7417a853483470324add80530242323a0cdc053024232aa029c049185e03240298c392b76306430a862b117649c4223879d1172) (ReplayFast.packedGroup 6 0x303200fc01f15d101a621f8467052e4de4299401f8032007c23c86010ad2039c7948b1303064a1c09d85df165655e40348af681cf5f2c307892710d2282431340918b662ce2034c68301ca51bc0a484bb0d7250dc2b2402d962a00b457c401f800a007c0488b1f0c1e5f2c31688c510ea22ec938880b08ce0a5c2998ab503ca0bbcbdb8cd905ca1e743e183691611007e00280192f96180437e8a09156a3b7c45d880b2f6e02e410992870bc214447b4876c8033007c00c80e700d2364c80b8e2a81cf0064597401f800e007a02ac52d1e5216043b24019803e0694002860903fe001c05e801901ce15a43118f592c2e0614b0a961f2e0e105422f820309d201d403580770f7201542d1818f0b3a192c3558253238241fc67b91ac80ab1ee400287690bea015430980052786277c14a91cf20fe22248b940e78032007c00380bd0c121bb42d2851f01ce0494a3881230766368428f85a50766184c2fa83a91c71049607785a50bea119c518933b1c721c4c6d040e796562bdc1d58b3880ab184c2fa87cb1b020ea47024019803e001c0ff80052bb24b34249845d026e0334274818100aa1bb43118f592c2e587c03a806b00ee00640778aef15be2c64585871304ae2b3c16282c12aa61b3c468818e8033007c02a86ed2c3e585c0ff92cd019a0604aec813709d2039c2d1801882430d2469a40e780ee1174002859d10a6554a00cc019003d0156003805501ce16cc077ce031afe405c6a040e7800e169430985f516560ea457b40558b4a006600380bd0c2617d42338437003213e49a240198c26001c05e92cd017257640918b2b15ee2ba402a871306760b3c589972d0031001e0ff800702f61bc40c0400788fe1a0c10c8137000e177c4d74055859e0cec21b83d5133617c4085886d0e8e20f4b5b8a3680a7581c6a04037826a2bda010c0051a51007e00f802100a63d6402a803701ce03ba02ac053030a3d64010801f006e03bc30985f9000a119c38d8d231a92494448490b3118a1dc41a58875196e0ca402e8d2e80a7008400f812100a601a4b038e270c2609c4b054053824202f402980210bf2079400f800515e62ccc5728b1b00aa060c1f9961916525c1cb4f871302ba12843ed412180a6008400f803701de14ec0908d491c4e09c442a412188fe17e4002960724a2354c69188b91176110448e880b1e5207dc697812303060fcc0ec82ab29821b2c7638d5881df34ecb038dfc81cf1c6c034cd15070a3522029c021003e00dc38d8d56806f007c5974021985a007e2fa802100d2007c3098005017a11fc09080ef00a6060c0728771024a00dc0738140806f184c00285a52c1600dc6904125966600dc5804121800a3d6457e80c19042347a029c00500a6030469296071b7d030630980050b4a582c69080c11a39014e0298b3281df001431c8afd0f42347a073c73108a252ea034c0210bea01a400f80bc80d300842fa80690306184c07396032529039e23386130bea0014073871b121242cc3b8834b00ba32ba073c5f5000a2b6c07385af15fd039e233861315a2277c4f283d30ee20d1443f40698bea01a4099882b07aa0672034c4670bea00140348a511a5101a60028b068043039c01080bd0bea184c077806d1eb209e4090862b117649c4453804900d22faa090c0210c2617d413c862b11722474144893d17e903be2fa8ab1155e2aa43898f5904f21f6a073c02108ce02f421b84810bea184c073979b268d039e5538ab10bca2aa202ec3f52bcd00863a1802100ba18e2010c5f50e8609e41098021183211fc0c180e50ee200dc61340e587e6393a010cbe9000a039421b81830e8614ec31588c510ea008423389df0a66006c3b883d32bce2a92072cbdb0d922aaa062cf2924b60ca2036cbdf0dae2fba034cab717f6405c614405f800a300202ecf591865015658789b113d9014e57d80c11601012622894ac805b235cb68400f84da1b94054400982422f8a002c02d001e00241b38005011e02f4024806d1789012e2d48c9280930d9c0248009801200b4007ced1019100261b38005011e00242d48053001e04c4025805f088e183c02e805480bf385c2ea8e3880ab2ad46568c1880970d9c002808f00aa0026064802d1da200242fc85f700a6003c1b380050262240c140860d10d649b49a68c28801300b40648ed106ce0014047860f0c56231443a88bb101604c4237944b02de22e480380e701ca03ac029800f005a14c406481a500be11bc1b380c9034a2f84bd3804b03ee07e44f8800880bf18344c74053801e00b41b380c9000a023c02981311f0e0c542d4846f00aa017455a81c9184d017602f8b2680ab16a46a34053819200b47c3800f062a0d9c002808f0c1e18ac45d9271026211bc80380eb2eae0324225802d1f0e003c29881a500a6561c3a380552f722cb202acaeb154e24c4517405388de512c0b99757162a03bc49c8a2e801f0d9c0028131005a023c064823300a6015400785a900ba0dfc306886b24da43046ef405d86ce001404780c9005a08ccb3e8d3480ab0d9c064802d1da2014c84586e10ec2115c002813108de079c0a585f918322fa4167860d067610e417d886b10ba08bcae9400f86ce03240168ed100a608cc002813108de14c4047860f0ad20694803862b2896039445c88bb118a05cc936880b10ea003c3068c05046e))))) (q (q (q (ReplayFast.packedGroup 6 0x6645618b070c2a23e459c4055800a01542d7818f1b7501560cd81990bea197c02a861500be1f2c080419b8032001455a84451586047c58341998b66008208fc5f50266047a0c7c5f5183a4a5440588bb02f3494470c415d978216945df411f8c2a047c3154139a2863b92080c615185e30e47209609252903a630a87970d3d0396309818e80d305e423097c6806f31fc1188c4a8043008403480e5117200dc6a180591a710396010801900d2314c2398adf24da51ac69c4069803200843098069000a00dc07281990c59039658f8613117222ec936891d24e2323cafb8a410ada3cecae080dd0d3a012c07280e927921d1c4428e0481d3247493691f71e76079c31c857510c217dc70240e5a4e2215c6d7404b8db2191201bc06900422c7c01b804b08e603940a280891bf6380c05c80e128d6494487d871d1036173426e87cf0979039670585f5108d012e01b8021163e22e4936856d1c0500de00c8c8f004300dc00c80e518ba185401081010c59008600c8069006e03a40258c5d08ba2704aa98757004210dc0ae84650c2a32b424481e300420ca468d8d35197a057c1d740e9806e039400c813901d10576435926d2c9e353a09cc6151aae17d49a08d4681d3315c2fa822681cb012c01b801911723174936964f006e353a025cae9006f012c0348005006e03941a48c6281cb17dc30a80e501d205142dd81b50c5903a62fb861525de228a072c6150c720574504865a806f012c01b876710d6039407485bb0f564fa43b3886b24da593c48e84390c2a32b44838d8c81d300dc025876710d649b4b27887310d2006409c8e2a81cb1d9c435926d10e621a448e80e50c7100de0258465087201a400c80e9028a06742dd81bf10d6407c24483d3068a2ce456a817f0112066c9ce8005160e2b541948036837f05142dd85272792119430a926d123a1eac7a5820d0eca164c06d870927d22ce429780890dea0a4405595cf099213a20dac43911722314457926d123a21d4317901f0c1a05841e987ab03be4fa40c8890715d900de58995a9006d0676025863900d203a40ce8b2a82bb10e445c88c510ea18340ae419d88ca185421c819d036a21ac2448345141218ac0df893f103a249c4a4817b006d06fe30a8465041a036cb3e862b127e2ce42978229162506d6936891d01cb03942e4419d917223149368875269a0572074c04b033a15a459581a501d2006409c8b2e81d310e445c88af165e1854232926d041a24743b285150f161a740f380e90c5e17d443185230a42200a0cec4390c7252bc0ce8b2f0bea14f49dd88c5067621d40ae419d917214f4597415d923a407c1e9894926be2bda087c7910a79012e00c804b02ba1b242fb8caa809700640348ac302de0d2421c8ca1028a022405c8467091221ac4388873123a1fbc434878b0eca043c2e4877101b6168c025863902fe16749f48709066224520c7c467052905be2fa86c8827317d415141358e9e229c9b5854080d304d40b785f900d2036c23988c6826b04e409a416f983204e60c780690272036c2fc97668273063c0b7813882fb0064650413b82fa04ea0c7c06900aa185406d8465041a49b4435818f033a2f643a88be0833b18345fc418f81b62fa430a8465041a2074493926d10d6001421c965d068a30041948c0d17ae05eeae08709075d0526490881711760394315405380a6380a060c005018101a600c80691832052443b8b1e80e711cc2fc81e50fd618b446388b911761454486897480d3006403985f9087601a40bd868f15d105ee0028c4f147231542338c4d24a21facbd788c50e122ae443a95f306523142034c07302f61854002818f0bf2079431688bb118a202c43a863100d248da0c7c68f160d05ee039816f8e36057600c8ac280e72fa402a807315690536127964e8293314c6449607157d01ce0398766828f34443a88d38801f16a4007414382c220b209cc01918b904d600c8c8e826349b448e80e58ae247da02ac0191789007e5dc92951915006600c8479003e3d6439892e70281006600c801f0c72585c2dd85270b8500b62dd85270c4606142cc93e70d6e07ac3c6931d09ea02acbea85c30a02534c20a9526803f006400f8201082e59fcaf480b9082a05143028f872b5607fc00380cd09d20d443dc9627030202f42d1821501b601ac03a81d9005a03946a080c51a6900b60ec87b9005a01540ec80e587ea2b248c340558de60cf4aff402d87a61ee402a83f5005901560028ac9135a448c8f1909f06ea19945678ad719861fc2016c60f00aa249c43486270b9e17dc016401f826217e4072860f0032001431688b9117624744059271003e04d422097c10cd2048c05c8f2902723ffc3cd86e11a6a1d1c1f985e71ed21b2a09cc5b31ac504d60728131003e16cc2fc860f0c5a22ec938880b1172247400c8005017a34ac2248fff1d4e270c3cd821328de1b8405c81230e8e060c1f982ab134a0764a6485e6803f04c42fc860f003e18b446288751172247407280051a5211047948d411a6a2424bd788c10a66060c3b8834b1a360f4caf38cbc82632fa4072c01f0c1e581409881350bee307423c860f0b52189c45c891d25ca22947948c0d0306586461380db0982185c2e9857901c904d62d98c388263007c30796051832183cb028467003621cc43480330b91049660c80e7818a) (ReplayFast.packedGroup 6 0x59e00480bd00321ef4be58613156a05745048efe82bb079421b8471117222ec462880b10ea5f04244820b090d053e00c87bd155e007458d4149828e0e141478ba2828f0a3c550413188f2182422792db28e222744f5410f825a20da00ec26925290026004801d18e103c65a88a0118e902ee0ae8947176d007600e80091065007656180098c2a002400e810f026202ec07885f7028e1ef453d8bf12c0a344a0a3c5f714f624bc5b940f197f617e453d8d8e817704c405d87bd01e102ee05d8131821e007430a97cb0b0a19245548a932c0658c2087c0090c2a00643de88b7026219242398da10bee29ec087862c826322dc00c87bd01770074004861503ce11bc1dd80df102e2074493875120061ecc3bb87730e1a38e42fb97570ad62184019927110161124753928b1ffe161c05d411f8c2a052200ec009003a2bdc2398da10bee0a92087c4430c2a079c45c88bb123a04c411192710f661ec4136879b0eee1dcc36a874d0fc5007600e87bd0b0a03c61dd926d117200643a88ba300db25bc70c401da4b200640028009003a01b45c38dd50bee08ca036c3bb2cfa1d4493688b915e220643e688071036211400c80df08de18545d185ab1236059c2e585f70af607046b1833d059e0a0a00ec00904ce2a82004c01d001216cc57b82791afd002600e80090b661d4407883bb102e49b4405886b0c8601b4b0d814681e31d4400c846f0c2a5f2c49a900726760c5c3a94009803a002430a89bf164a16141dd881d124e24ac656868f011f10dc600401d80120074148847315ee142487d8d8c807b00f416d401d8b6616141dd881d124e0024148801d070a2e8c49580f11b850026004814f185e07bc0478a7b021e047c0cd8d14823f0a343de410f8c92043c3de80191b1e0c4cb738b3e821f192408f810e811f07bc004814f185e11bc1dd97570392205c047884f185e5d5c1dd881710162074493861508de1ecc38680df20061a7493881c903ce00643de87730ad62184720871114de3a9c9458fff017702ec33986b0811f49c42d285b1011e1ef400c8a250346229c5a041ef848e053e004814f03de0be453d828f1b0e19246c7831316e507be004814f070a0a3c00e81ef144e17dc427975683df0a3c1dd926d1172205c93883850c2a0ce451288a71701053e004828f003a053c3248af315260c4c57c414f8ea20bfc5944009829e0a5c0f785b30012216c0fa4009803218541dd838524da22e4427975712f217e400441ef8b661ef414683bb24da22e429e81ef1c150a5e0a782478c2a5f2c12380190dbe253a123d7cb0f7a091c57b414f8dfa16cc51b8747052e006414d82a30c9207d42fa8b751b0e35e40a78d14854b07246c642a3803216cc30a83bb070a49b4427886b117225e46a7860d1bf90a6e45986fd146e1d1c14b80190dbe2ca430a894d12f10a5e3de9685024620dc59788151b250a363248bf9023e364a123c46f2cfa1854589924f051a2ad4803944b1d864cec58381610ee20c5c25389e5163d012e239861503ce17d42d2851f14f63b0c803933b286a1ddc06e804a821f19245fd810f17e505ce00287bd162605cc504944a83df05c4beb8e2a80f3114c1f781ef00f20d6ca55945b048d0a560018db6823f169408f4291a5fa0062147d2590031014e60c8b1f14021ef4029428d965e09a447b428b973230647058019252a1ef4134c80b1289061e1fa89d501a2061c134428980322d94b058b44850f01647154281978a053c613427d8c1e0a1a13dc21b00b2363213ccc710d1e2fe2039c0731ac509c67a98c0c84cf2bdc48d85f7167109860648a94840713a4101425d83722e6212bc0e10d4e5b0a128c5ab09220942102d3bd2abe081200ac0152da909463078738849f152458940f1886e0f8c0784249886e0f841a58482848b10dcb76423d882e5ed211cc129025a304a11bca0117f108ce001892f18f908ae1248bc4844f30641f180e4844b226443988691d95038e2338bb10436038a105c3690415086e22088bb282e231209cc6130bf204e2109cc8f0d8632aa105c471126508261f7825c83f31bfc3d341358bf604d203cc3ef00f1068e2ff81a283db15a44a041e3886e0de20efd7452cc10766263959a82a711440a941d1889e08920dfc1ed045500c60f58030833b19246b3400f85c2003a001c1a5000500761b3801c811f0d9c04741998c421a7a0bcc47b0d21015619d836a804319ec11c4019804200640078c5d0bf2063a010c00f004201547c38be880e705e459c400f837e003c59396071c31003e0ce81bf00aa06643c986152c0a11142fc8601001e05042dd8073165506660ce8615037e58140cc8b38837f06fc2fb819d004201547c38ab5130e03a20dfc02100aa3e1c0cc8c38833b008402a8f870032184c0becac32c0a2f1202ac0551aae05f42fa8055031f2ba453d8d4e823f110408f417d8032317402ac055031e06640ce817c836b0d1c8a6419d9c8217dc53d8e2a82fb01540be419b84c230bc53d8c20831f0154597417f80b2309a0bcd6071c71040653d8dc480bf05fc0f04055800a01540cc85f51b763894453891910d205e202ac05f004201542fa80050b5e066408097570bea185431388b9031e10fc3e58da108ee572c1d88df8831f375450d80e8820300140cc85af003232ac63e92570f95017e5938019000a)) (q (ReplayFast.packedGroup 6 0x1dc4074800300121ee402840e988ba554caec86f50aaa02d405284c90f55029622e89c4812300dc23280230c2a0f8c21b901f10e621a419c97590362029401b802307c610dc80f886b123a1854ad287712dba1c24232975901b620b40b0848100060694004805101224b343dc40a5961e03846f04091abe610240bc4051834a19448cb95dd080500de004802301d2043c37681d1014a024401b84430bee18d400181a5190a317456189ab193611b40b780590fd609fc45d88bf1d7e49c43f788910eea1e6c3ce889519261d3402887870a2e13aa087c10f014a024401180370bee03a400485ab076e255445e8807190a113c3049471104a227497a812307a609dc341410f814a02440118037062603a46f6816b0dda074465040a5812200dc011831301d2002431a8003021e029409f813102c605be2278c490f0607ba0b1c64101d104fe22780230c12000c0d28009194207443208a432ee6170410283371a0502965618131165d024601b80090c6a02442fb8a7b00120c3c0c78a63033102460488023006e17dc2558b128123002401180e9006e17dc49786ed062618d422780032b8a063c0488a7b0cde33fa048c5f70c26008c0d28009165e029445c89350c5500de07485b3027e00dc0e88caa806f03a401185b30dda0edc6fc802301d204fc04880090b6618d4304800302c604c43208c5f089e081462580370369058e0748009089e008c37685ab0b6618d43048003034a1704a3886410d46081419b8d0e827f024407480230b6609d423985b321f638e2048c09101d10376309862b1172247493681e708e643ec52091f72b823cec11180dd02c61a7436a8524821f355c0988c5c814b24749368609148247dcae08f3b01b6058438487712dde1a0405a8035014903a601186090012043c3c985f708862c7c07485a30b5616d40a088c30a4e380c02c8a7b117649c43cd87472faa158464384bb027e188c0b7841c81d32c7c087844304da184c2fb862b117a201c45f87ef0012008c31a8793000606943dc8d4101d211fc7018dfb010605740a086230f0e036ca3c821d05da27820aec5690b8a130485c9425247d03a652285f701d2323a087ce17021e002401186350006117437e9553092627043ab815f037200f6aec85550a6219848aa91b1007a46ca087c10f00460694bad80030b8e236a087ce17163e382c309802308ba554c08786ed037a0574a3c80db0c46065c45d88a111724b940d2975b0e8e17d4096853f0ba614747018519097e171c2cc41bd80460694bad85c882bb008c00181a52e2a0d84bad88b924da323c0a3856d1bf9043e3a3810f1c15051e239800908f6184c00181a50bea0ce40a888b904c61afa077c08304a20dcc0de4023851e03245c3828f028e00240778023039217dc31a86130c5a1b24462821f16c5008e0e485f70046184c14781470c5a05743de814117320744105415d91722474077828f1e522e42077c28f028e057407781c90bee1b245b6420b8bee2db44b6820a81df072422185f702ba184c1478147001218b445d92710f3603bc3eb8b6d12da04c4105c0e916a907be1a384a483930a3c0118bb082bb18d40044131889e1b12011c613051e051c00481310aae008c0a4886b10e649b448e88692b4a1dc44c186ed02ba292c5d1856d0b92168c44a93e50b3605be0d996ef025d05760a4887310d2184c108862c804700240a3855702620a3c011814988ce006c5b64023804604c4309828f028e21ac439926d123a21a4ad285c90ee2168c7108ba30ada274c44a40238012051c2ab8131051e03240118b6102de2e0a011c009028e155c098828f00460d245b64023851e04c41088022826303bc086c755001103be1478b98817b1524642406d8dfe4ab416996ff047500260f780ef00da363400487bd1105002600480bd00da057411b80ef82ba002405e836701de0694098844f25ea182496c84e903a201b43b7961101b607bc37685ab017204340408641199503be036815d001202f40a4889910da202cb188bf9039205740d2806d001202f43de80ef113221cc43485090b9101464eb8050839349640ae8009017a0894077c06d01de2bda0aec1c902ba07d63de8018839301b45bc81c9003211342b4806d295a1dba0e4c06d16f2072400480bd0032052423380c50e0207bc0fa820b00da002405e827b1b41082e0368bf883eb00640368009017a116c5fc8d731b1a17e423e92511212008c45d87710696202c72b866907ea0b520f7c06d15ed0726147815d80da2de20a4cd7f00db05240ae838500da07062da8e1880db01b40a4800902ba0e1405e8613184e2804b0587bd1a9d01b6004806d02ba052405e860903a251c437681230b5616cc1c281c112aa17dc71c41c1876e22f440384b11bce190467f41a3af922262036c14902ba0e1400480bd00da231443a88991c0505760a48009017a057430997cb0c5a22e445d891d101655e4b188ab082bb05240ae800903a22ccc2d597c51169057600480bd029222d4494887511322c7a0a4c149070a2e8c0ae8019089a05243de83850a9252b46f341678a921e14000829f003a37b20a4c14902ce11c4be5829d1539066e5a692951755059e0ae8019089a1ef4a56824e82bb05240ae836f0c2611c41a1838513b6309a0aec009017a052458f81670c262d2c2fc815d0c59) (q (ReplayFast.packedGroup 6 0x3b7c46288750bf20024048846715a2277c10d933b04920f4c3b887092bc2343a048c037003a00f42fc81f51dbe22ec40597c1024619a405c88c510ea49c4004801905a604ec3098003035a11ec048826d25161b843a3874d0bce02a425d821303664f744464091807a385a028c1f51dbe2c7c233821b167100de01e80510c26000c004803708ce30e418a85350ff2277c99d834b07a61dc438495e117ad00f62d980cf0c26000c01e80910bf218ac45d88c5101621d4b18866901720354b0580e505120ca45b140e590ca002206aca9906522a5a048c003019e02442e488c510ea22640294091812200f6004801903ea03542fc803c81ab07d40018124819f043406a86130006033c07285f90c5622ec462880b10ea58c40808149051104062fc86130c5622ec40597c10cd258c4462887510d211040f28a911532119c568965d06d20b9420940e581aa00dc233800316965f244e5406d88b6180c03640d58032033e22d801d0c060024036d3d313821d5c0af806c80a3000c55a403d9dbe22ec405803c80571c14b7f89c902bd00760018009003a30bc06786130c5622e445d88c5123a202c43a8051088200acb188669252a3ca405c8b8d0526006413692cf0dc225f496a8dd8819f000c00e8c2f0012184c31588bb118a202c43a8051088258c433497c1252a02e4067819b0db609b496793b50dc225f45b492d512c1033e001801d185e184c31588bb1016014494a84410012006401180cf08ce039499d821b07c21c24b7f8d04819f000c00e8c2f0c2618ac45d880b00a258c41454051800630b400e8003146230e200fc1eb08f60b4c22692d508660354067836103660e34013401d8006184c00e801f03ea00ac028843701d25f2429940e987c625a2028c00300a216cc47f4051803a007c0fa861300561ef404885b300062f7c21f8226803f15a40018166803b184c001801d03ea1ef4015801f0902119c07486390bea5f2cb0f88eb21f62152015c7bd03ea000c2fc862b1176202cb1897c1252a1b6cb058b68803f00740fa8003003e17d447f97cb168e172445c88bd123a201c080401f803a184c31588b9117a2474403802b003e0144080c00303ea056461687bd03ea184c0018009025a12c40808be917ae5714155819702f90406398894a80a307d4048401f8c2618ac45e88071176202c0fa8003001218e45a2961f0472007c258847302a2098c5e6402b800622ec40588f6803b184c015846700a200640808a01003a21644f241018006006407485f503462d1a074c467086e000c00489df01ca4cec3b883d307c6255c4bb4051800605c400482d308ce4cec38496ff2e0900ae309802b01d2280400e8a9f172a582c0288b6881d300ac00181590ad2000c2e08c2d012204b488a409180062d2a028c45100120b4cad19704806f000c60c402b8ad2184c0018009003200ac47f862b1176202c01b803d8cd202e443240378c26000c0048569005623fc31588bb1016053c00c830f18261aa4025801e8057114400c82d327a61c1cb0e823b005650dc374876a804700246fa8018800700dc0118003012200f4011805108ce002431a80370006043a028c051006e008c001810100a2008c01b800301d204fc02880370046000c0048569025e04c450e412f8046000c01b812f007a36bc0d287b91b5a020c0ae413f806e008c00188fb00a2008c01b800301d204bc00480230c6a014423f80370c12000c0d2830f0ad205ac09f844f28e222743b4868d0b824e9c0ad91b51ece44cc10a850d02d20c9c19291b322ce070c11086a127d620bc418884d069a051c223826d0dc60c046e441479b56190466b413f804600dc14a412f804600dc00189fe821f17244628875003634a2080c5ab01d31bb40e88db6816b108c6d540518046000c01b8c7d007a00240118635006e000c18780510bee29ec6908a130331014601b802300060144048c5b51b750146011809108ca014401e80090c6a00dc00190fb1b8a348422e95532bb20d242aa917a812300f401180370006024401b8023000636dc2d98dd480a300f400480230c6a00dc0018051016a31e4627861308ce17d42d884390ab102d60288465007a00dc0118003016a23ec87d40b58046000c01b80511b7a185401e8009004618d401b80030672231443a87671a4101460118037000631f401e8023006e000c02880918bee29ec6e14051807a00dc011800300a216cc6e585f50201014601b8023000606946dc8db12bb25c542fa85b102365f440a38da2807b00dc0118003160d00de0118009006e0f8c07480510122184c233889910d621b4439891d24e221a4ad28771007a17dc3fc884112aa168c3a386ed27ca149c0ca80b5267900f601b8023113221cc434803d04ea1722028c051006e008c44c887310d224440118037113221cc434896f007a014464a403d8012008c01b8613113221ac439891d10d256943b880e91496043c376803d012204bc9f285a30b9100f601180e9006e184c1f184372dba1c2400180090c6a124c22e95530dfa1e4c02881a5112a00f2087c023001200dc30983e3086e5b7438480e9000618d4249845d2aa61bf43c985ab007903a601197710046068c01b409181e65bba028c0910012008c30a8037086e0f8c232975901b65bbc80f886b123a20b40b0868b09021bb4b6e95a50e12) (ReplayFast.packedGroup 6 0x72018c019004b16cc0044023800638fa00ec003166900660018e12801f000c70040098006391a002c60b255a05b41b280308007002400780050e92003c06481f5000a00242298019004a000c00e8f531242247a00ec0230007003c00280c90012000c01280190bee07d4229967d04e2047a00cc00f019207d400c801d017a0096007800501920024add8175041100762fc800f019207d400280092b7611ccb3e801d1bba1a3c0b9401d8b1a10c41044019801e0014064802503ea0024add8003003a2f1c5dc8019164a119c47580ba803b003c0028009019207d4001830f2cfa1c046678209181e2ab4592804b048500663c681bf00f1003e00e803300a62844007801d1a51003e00c800f003a1ef401d803d01ba01642d48b7e807b000c00e801900121d540ab87bd001e2e24497816b0e0231fc00f8daa8077000c00e801900121d540ab87bd001e2d04497816b0e022ed45fe801f999e007a00cc01d00660064029807b007900660198019089217e40f2801d05c21ef4039806d08ce00ec1a580512d8a16ac52c819f13be09b445c88bb0daa1ddc3b9822324e21f7c9454051803a0142039c7bd00660064224800f003a00241308afd0b5605ac0cf8ad115f61c241f383b4803300cc00e801900a601cc03dc71b1a5101ce019801900a600f600e80c0803300cc007801d00121ef400c803d0d1e31f43548dd4807b17e45be8db9125e1aa407840198066003c00e800904c22bf458481a90d522b0a007c01d003207d4012803d001d014623384490bf2079430790ff121218b434e87790ee622e445d88c5044649c443a928b1ffe25f433986d505e5003e00c800f03ea00cc02880530bf2002400e806d00760d2c66a90ff12121c24b7f8a1480db00746db4051806617e40fa8019003a002402980511b7210ec87f89092f5e1c243bc834b01690146019800900320b4c01281f5003a1aa49e9805100da2872028c01d00121f54b0e8051286e11ec50b40598f7a16ac06e4053803a2c1a028c01d001204e463e403d889a52b450e4033803a000c600401d807a00742d1803300a217e430980590f7a050402986010a4e01cc4ba90a280b315a4710405180062d2c2da8c1c806700cc01e801d001200640fa844d0b5201447128f53117609f2028c00303ea006461c817f089a22e448e8f29295a3032019c03d003a168c04880330bf20144300807b0f7a0504293807312ea22ec02c81c1174501ee2d580e3107d0146019803d000606b400e801903ea0094028827d1176231496788750a661e8a028c1f50b523892019c03d0f720074001803300f61ef40a088e900a100ce00e8003006607d2048c01d012202a4bad86df2ee61c6c012889681530074048803d003207d401285a52ea23904233821b050d024600188cc80f716ac5a5403d821a00f2029c003034100f6001801d007a014c03d84370c261e4c00482ed08065b740db87bd0c721bf48c881a1126a024441380a900a10246298802909760b6c8c4407b803207d406280030012039c589868f0d523212029c03d003a097400c81f5004a07b42c1403d80a600f400e800904ba01ec04886392c3e24d4054c68f112902462b4854f0e3601b4bdd407b8dbe5dcc347961f2ed1014e00e81f5003200f4004805300da1694927868f0d523282029c019034a000c004806d051500f601e81f50f7a18e4b0f805180062fa40288b4b05022ad2028c00300a62d1201ec01d000616ac5a58019003a000c004806d0e2100de2e091148047000c5e2401d807a008c0288613003a17e431588bb101658c401b807b01ba033c550407b8c2617e431588b9123a2a8c5c9960b1e521ef45b740378c2617e431588bb101658c446288751172247400180d5006e4b3c5688289022e1ef201bcb9b17260f54568401d803a00f401180370c2602442fb862b1176110c938879b02821ef43a5874d117a201c45f87ef04da002403d847700a214c40018ab5181a2fa45a580a9183a0f64bd281612dd61e1a01bc03d004602442fb86130c5622e448e8003006d02460018c3880f7184c0288003035a01ec2fb862b118a21d460c800301d214ca03dc003169a068c60d4051801200640fa80510bf23b7c45d880b0cd202e414c81f500a23b7c45c891d1e5222ec03d92cf15a2377203dc1f500a23b7c45c891d1e5237e2028c1f50c1e000c02881f5000601ea028c5f70c5622e448e80379e523032011c03d006e008c048805081bb00243de844d0cfe3b7a048c4410bf20024048861304da18ac37088bb101658c433480b915424b54067d60b16d902462fc86130c5622ec40596311761014602885f70886007401e80370046184c31588bb24e21e6c3a5874d1172247413685310006002455a8b4b0152024415580cf032e0502048c0510bee007401b80230c2618ac45d8003156a2d2c221826d0dc222e4936809117d2202cab18235010208c404f906a819f01442fb80370046184c31588bb24e2000c55a8b4b088622e4004879b117a201c48e82ab02c203bc60e40a98c2618ac45c926d000608ac06e8bc48123000c00487bd199e007c1154051800600f461c4023804600de004803d0c26014401b85f90c5622ec40596310122119c56889df04364cec1e983e10ee21c24af08b5e812317e4309862b1176202cb188b9880a300f401b805103ea)))) (q (q (ReplayFast.packedGroup 6 0x6a40da80a70332272c435926d2c9e03a20b8c019003a029c02584370641058e0b881c102c610dc0d8861f020108ce3db8008845b079421b822c812f41bc04b910c845b030c4d141f388da035c11681f2845704a4061910d28fe431a10dc26307e211ec05095a30832086a113d57900750896984930a8443193cc02421f8cae50da10dc727065d08661fb83988427059c0b881870fa60652108c46708e2038a0cec19d0686059a095c12b02d1082e19a805e8413006c21d8487040b21b44058131a52a008a086c10d026204dc087813f022606dc94a92a7048907460e88cec83d30f9c1ef8ddc83a30f9c1ee8ce08297052c4ee41b388761a5a09ec06d0462012a08ec055000e032206bc12925a60812056d10f20e2025e04b9128800f0744003401383be055a003c0cb0dda001c23c844f03d247bc31482190bae4b6402380ad12ba035c0b686b5036659e45218013027a4ef419281c30ed221ec08e814481af07a423c82190bae4b6406b801d00da00ec80b80d083d306340c98284823b17040ef81c30d8d004e23c844f03d20824a418219023a004c21985db28e1082623c844f0bae178c2869470840b0d5409496f481471ee405141c983fe055a00dc01b037b01440de401b83fe055c00c8051003a017c064843b03ca0724025820500da0d24061801b00760b3c4d18843063e034200dc06d08ce0f4c07980550c420f14435801a840b0f4c102803b01e65c0402a42058686118c21d848910d6080648e957901a103ce23d826303064b0cad489cf06c603ccad986d102bd07fe00c83e300a507d63c287b9006645220f7c1b5037a121a0f6c4cb27664f420eec1a503e25ab2001c0032de5072600189a0835f000c0d741c5800626ca0e1c00305850706001841a837f000c15441bd80065a3a0dcc003223d06de0019388836b000caad41ad80062d4a0d4c0031621068e0018c6e8343000c6cf419f800630da0cdc0031ae106660018da6832b000c6ed418f80062e9a0c4c0031bd5061e0018e088303000c6c8417f80062f0a0bec003190505e60018c7a82eb000c646417380062e5a0b8c0031c2905be0018d2682d7000c5c241698006371a0b3c0031b69058e0018dd282bb000c5c7415b80062d220abc003175d05460018d32829f000c6b0414d8006316a0a4c0031a99051e0018d3e828b000c5ad413f8006334a09cc003197504de0018cde8263000c675412f80063432092c003182d047e0018bfe822f000c615411380063402087c00317a904360018ad28203000c71b40f180063092077c0031c5103a60018de481cf000c67e40e580062fda071c0031af9037e0018c9881bb000c6e040d1800638d2067c003195103368ba85a12191029e00180a68197000c4ce40c9800630d203ec0031a4e35844538d5480f31884a03405f800e1bb402f807d0196032405193c9137a23c472c80788197001c37695d92b56074c0e295d7081e1ca40658a3680fb001c37680cd019201f405140cdabae0326397805e8163000c3fd407d828a16ec0ff81db0d9a03343f4405f80fa496400386ed00be1034067407d800e1bb402f8079828a57a42dd87e703ba0624274405f800601e402f807c8147000c03ec2c30ed2473a03cc7b900bf576402f81d52b56095492c801900e6007405e896680bf4b3405c92590926117402f807f00fa01e406484670146554a03ed5d900be04dc966809309d1017e00386ed00be001c37692592bb204dcad582552c5e124c966860b0f1a07a44a8807901a21e542bf80b1004e01f406ad0810061034600193c119e5033e00c83d3019d028e03c87470122121c436887101461fbc0218112819303248a740cf803a02f405440a380062b9c051834515a502a60018ca7015238d2065d61d0ed61cf4267859c8193000c69f94cb1b69030600195c3003902f6001968280eb01d405dc0032a7902d600185ac8153188434940a38006214441e8b0515ce028c569409180065c9203dc0031a7e5b7c58e40798006262a03ac003163a2b9c19d8af480e7000c7114069800637da003c0030ad2001c4ce40318006342a003d5cb000600c431a800700d101b60018d5e80d3006400e8ca71abe000c0a68e3480b3119c16840558006329a018c03100a7012c028c003014e2cd2025c0031ba100c60018d9d00a21e4c0188569009612043dc801d0686014c3c280332449014e001834309021e4c3dc844306ce58640298201028a4bf4af4841701724e8c4d2806b1d660f4c1fa85472ac621b47f09123213e015465d405380060d0c24087930f720d9c4ca404b800600742b4804b0006014a028c00300a23672029d2592c890146001801d00a2391c0018031090210dc1b3856900b2014c019968f0a8e21ac48e86192b49014eaec8123259a56ac22e878d086e0d9c0f4847d0306586488080750dfa554c47787472c3a02bca1b8433079a0d4c1e9805280b3000caec81232b56182c1a1843706ce15a495687472c3a01a4a1b8df70006182c95687472c5e4b3406581812bb204dc0688123086e0d9c23e89a5030e0f444d0835300a70dec2a34051803a000c723800324b216ccb2240318006329c001803100a2110c30d8b35195a3672028c019000615a4025d5cb133900f600180e101be362a01dc0031b3900ce0018c0a8063000c6ce80030062329c21b861b195a) (q (ReplayFast.packedGroup 6 0x149c1298f69009a1592047c0330d6611fc05b9615016500ce05b847f00660144201808f00025bf42014033800a007405b80a707a602a400387930176180406987850065034e3c980070176081c06985a3003a04740ab804b0bfe020c7ec8129100902960028793016e021c07a847f01f602943c282730c465cd404f8099285e02cc022800707ee02ec9d780f281f703d423f86b307460894311842708325cd4ac0809f285e153405980070432195c05d80f38a4e2862052c0050f2602dc043847f014a1ee402884030396075c0478e5903ea492c920856f0281029605292b910f90296003807f07a603cc01986232c5205840648157260e012a019c793028200cc05240f38f26072c0eb8e5901560ff40a091d70242040a05bc0b701e602a40de40f3816e0724b7880d980d2055c1ec804a81a7149c31184b30b2e5c8450f40bb83b2171c3b481590386000c89240b7810e03d423f80050f26465c397872d01761ee4b7892bd272a106411287950a0e3da405b40bba32e1cb43938087000a1e4c23f87b9000e4af49ca8a0308320cbcbf380b7ad5601b2043c0b7010e18e435980050f2600cc3c287b9248213040684087815202dc04385b302821acc0198785014b03442e284c1014a48f2043c087016701442014087816e00143c98086815f02bc0f48973173102be0e88b5c814b06bc0ab4089911601ca043c7b9037200cc918406f87ea03ca013c793000a11f40ab845d0c1607ac0289553093a0294b0e9531004e1c840c980892d0a13fc03784ad01661d043c783cb07a256e4057406f80a21c843c980050f1a0074397872700e6171c0ec808700e201bc0358685066202ea043c073003a021c06c80430176132c2c780772bb9009e028845d2aa60294b0e8793000a11f40ab878d023e178427b8125286e034c04480270a1a04641b0821d07a20c9407d40d388fa034c15841258f26587c002402781121174aa9961d093a009c99484250e5e01cc2e3930b01b1047e37e845d2aa6182c0f580510f1a047c31188dd0e7e13a4b6b876a823f014422e95532c3a1bb42e081df286e24dc9788394814b11743c980050c1602940c9818d04050296052845d02ae007408f81a700d601cc0d785c52b11047e3c994570009029622e95530f2600140f5878d28f2065c3118527263a047c27a932f014a022401a877f2bd613a2090c13d0061047e0cb9479096616e49f2410d87fe41c2078c64707ce0f940b340038006056c0b58133031d000e001812b023d039e467957881af01b4055d2592f9a039c05580d700a9039e055805501ce00ea055cf590155039e3a880d081af00149ae80c8816b089c06840abaf9a032a054cf590195003e05a80e101ce03741188148800b00140078156805b00b40b3843b023d00b621b84410249003e00780090b66007401680a7037e035c018834b015100b605385b3005a035c0df805f08ce02ac35481b7021a122c435891d004603c44b8804a81e3089c07840ab88ce06fc02180ab00da120c436880b00463c6c064402d81ae16cc05381bf00be1bf4016840108ce18e40198785238a3fdc09080430156558c24191e710d601b403982f705d2437442e92ed038a021485441218b6606fc35481b7091621ac48e8f290241003e004801d00f2003c23f81370b061d0c0074137ac2a00ca06bc5b3003102ae04881250882059a047c7710066061431196910b39003e06b85b300361bf430380ab0422029c0478195001e0494071816706aa079422089cd2af1023e0538011026e10ec04741378422006c064848510d62474090804b03ca121443683550f1102ae2d980bb014e032c01680190096006c245886b123a0844113820901e101e600e80090b66029c02f86fd026e02ac06d80790e8e5ccc0538019027e0c2c117804b00d2078c94e8328827f4ec4aed842b00d901e605385b32aa610d400c81ef10d649b403c8054815702acaa9808d082a1064393833281571be42d9801b028e1cbc393807306621bd49f480ab027d051e37c85b300361bf424e841508320ccc38b849f0e4a0cb4132822500e604fe09f82b31536141c445413f85e2223c9424137803a00242d980fd007a439c085c0110031039607e90e7007b00f402a40d7ae3a082a05ec14d067a068a012c03b067a01b2008c3430075001600e8025000a004400c407b814e012a008c0a70096029c1f181a525490016004802502c6001400880bd06960d0c072807b02fa066c06b813681cb029c0bc819d027e035e085830a80f7118437f845b01ae08bc03d817f021e0394085c23f104e032a06bc4610dfe0c2c18380e501720caa05ec6ff08b6029c0ca8175024a059c0f2844102520d5435480e308d201ec1178305060e0b3405c960080f70d541ec844106ee26a406b4011814e01ec0088355017a051c092843f03ca030c09481f2800b001404ec0bd003100460b3834902dd001630592ad0e8e042c008809d000a576204ec0a7033900461b3860b255a0694aec92cd0196027400297072e2a1554008410b82ea05f40da95d9014e048c0bc810b253a272a090c22701d102760d280cb2c5e188c04e8937042d01ee09081948087010c03d40b78c4602da0b1c02502e201a40b18165040e014400d81a508b2100c9eb804b0332575c0644199834a07c4094834e82e3081c1198171032a) (ReplayFast.packedGroup 6 0x1bf44dc8042819b028c00e801b0dfa010c0258467086e121c435926d2a12015205ec0112572070c35d40938386170400980928177007407e8011007a440a05bc1c30ed202ec0089182804b014401240a59ee25564126824b0b2a0292057c01d013e05c48384025800e007401280af00362632057c00700bd029684a9097027e426a04dc09b0191027620c81a6813704a403d409188de03ac3899579124a249c422881d064655fc1074043803a1e4c02895ad24b200ec3db80050036017c02180190122119c243886b123a026c1a4817b0299026e51b87472b5a496401d87b7003245fc0288493229a19dc3c98005003a006c02f804304c6458413f95d902460e94048848b08ce21ac48e809b02f206b409287af06ae1f1436a87e101bd026e02880910f26001400e801b00be010c1318996808710240219174812b568c0a240938ed2000c0ac9124811b1a74385928b1ffe4ed4375408981b6029409f8163242501e600d917480ef3b1c004406781c20342032c3f104c602da02ec2e311c100d623d82d3298d00960858025028a0d2c0b9402580a2010c01a8531036e042c01280f100ba05b4087840903b900d601a805d8696006201ac035036e010c089812f05a607e201ac10b16ba1e4c085805103fe10243cf4025806a0094008817100a2043201ac011015d009604f801182fa0004055806d0002004401d847707fa55240648035000a00949da880924da00e6239946b01a100d60088025000200ecae2817c804b042c02a4011867a035c000c0190022014402f80010216009400287930036014401680cb0032032402a86210286047a012c03500360144000813b02fa49f41fa82630f3e009437e803900ba106416c89012a4e07ec18191dc80bb1c9c0e34039893a023420c87570eba057c0e34035803201440be803500f21e4c051403586920144000927d2aee028c036802585a621bc22d86ff04b1000601a85bb00a20004055810b004a0fccae5892d0386016c036833d068e00ec998803880b7053c19e83470342054c06795c5025d00e608795c502fd009601a85bb000200e402880050f26070c055810b00aa009423b93952a9210d420c81172e361e6a01cc00107fa05f201ac001006a0fcc0654035806a000405080510156032ca568475082e0f241e593b3039a05f439782cb011100d606580010b7a014405594ad08a25d0401a8221043e520401c81d3039a507c35c87810a5252a41378a190976026a01cc051049a02249e085070a0a10ac09c4035800252b420c8417014200d41318f2d038e073402d403580021dc4055810b017a564401d4001813a042c0be805104fe00d400d825b00720fd40e780050f26019c833800120ea017483c93e920da019434d80770b76024c83d866d00320d0c39b40938cae132a03bc1c3026d00060e7906703aa418c1fa80050f2601440d2800120f204fc8398077055a141c282830680ef41e409f90731cb60b1411f82412a52140c2dd86248003045413f82b5057641b48358905000226f483d80930385019e0be80350216027400d80390212019c03b82b505761cac39284c301fa23b401d40938a6220a203bc18d0a0e0582033c107013a042c0be803500ba019c54d90ef02ca141c8754067874601dc07e973326e23ba43808415054101760be8035003600e415a95150e4a23b4198803a807341c4066810721d2141c8c4814702ca462ca8a918e806b05f401a801b01a500d62dd801b006a014407a4035803615a413f81d7039a074c0d28793225a443c03c8115074a00d402e877f0b121df48c5806701da05dc8c887fd10024c5c41a93fd22c60abc8a7803909a1017604a809300ba0f3403a82af08b61bfc2f6830480f3042c03c40f583ae1da407a40d383ae07348968639030a0f3c8c580d301a106160008577284a075c00d918a821706140c980ab0215064e0c28024818b1e4c00d8051003201a406880c90096119c42580c50c3a5b4c3d881c32d0e18e20c2c18500de05f20b0c161233a051c8d3416182c205948cc418da19a058486841858e86032a0bec031003a0d2c1a380d7003105c604280830289056e05c80c325b6067a09bc76920f50446abc814880c7018c1a587d081b7484490a813724310296907815b241901fe00e80a507e60064018834b07de012c03f8467049221ac438926d0fde044406d961902d70154b2780d0823f1ed481e80a30ee221b4293811e814b00740b58031015602941fc80ab298204f6018813d229905ae0538400823f22ac08f407389c601ca0b2c4e500e5058e2708072810b0214039416189be01ca0adc4db00e5051e26c8072827f135c039413789aa01ca095c4e700e5049621b899e823f17fc4ba411d8c420f1200bc01713a104661098172822f17ec2ff811682070b4c22684770865020e041807281f707c408e40f58386464a079d42503d9034e2608072816f11ecab540b3806202961a3806c803f16cc226801f00aa568c03d8129014e07c40d2800900624d7401d80810682025a00fc5b300f6007c01d8009091a0804404408f810200c200fc701003d0056039808305c2029c0f881a502520054831947f20b9005600a90bf010f0f5ca17403380e600143c9801d016e021c07a847f014a00cc98a93e9110e1acc1d1808f000e3d64053864b0cae101405d82c50c02))) (q (ReplayFast.packedGroup 6 0x2a6ca3f886f010600f482f40238002029c01481570032026c00b8409004600aa016c00102ae026c00b80a7081200a4043802b8106418c15f97e10132445c88690df00e2041488990bf027e141c8884029800614c400081570192029c00b8409004e00a4005827f0136020c83182b9057e5b54022910b222e443485f91110ce24b5c5474027805209fc0238041009e0134041905d20e641ac061867d25ae2a3200bc00102ae026c00d910f002e01040419070802f0004053801b02ae026c887801701062a2a00cc007000a1e4c00080a70806006c3cf4001814e017c0008007000a001c06240018032017c01680010036119c241886b24da05aa011d37102a9008600e86fd00860c3c03a80e4802b008c0108015003a1cbc008906f22fa04ac8bd40158042008c00a85a30b76001c0018475003a1cbc3db800f0022572c95c80c9038605e465080cf213a48740998165026900860118015004216ec0e9800310460074a4b87b7016d00860c5802b0322008c00a80610b3a1dfc01085272b16175c2b0855d0a0a00ac25c872701160b74a878127084e1084bec4021800654ec01180070056000c00a818b1bc61edcae5941f03860084ae44023803a00448c3402184c602ea00ac18b003a004402880310b76005400d91750056008a00ac05100620fcc23a802103161edc013819127d206ac00a40278b76062c013859c806300843b487b7000500ae1fa807e8043062c01083f307ea01fc00e8003002216ec011c1db0ab645ec837807322ed0086010800308ea126402487688043062c2dd802127d21674ac5877d0efe175c00e8011004e008c22880788043062c4da83cd0efa1dfc2dd80212b16175c01180278b761df400e801102960ef41e18088804703b49714021831616ec0c881e0802b0f0cb9d82c701a9004e310831c801f034400e85b3001e0054055801101c2194c05c92db0026032200ac0ab002204040a780e102b6194a007c01d00a6003c40b8038801f16cc004800f084e11cc011400f88e6202c00a8027040e0084310801d001e00acab6872700ca00f401d8ed3062255f2015c1e708861f0c1a9801d001e0fc423a95c50076024407c8148804f0074012c08302ad008e010801d0832008c04280830129008e01084190c4200741038023001e12543938065007a00ec1068ed3103a0cf44938110801f0144310801d013e02cc1038ed3014a003c8a64023883210bc2168621003a081c081803d00763b4c1a080312b4600860288621003a079c002847302ae008c40b880b00420054166804b00ae01a2010c01d0c4211cc0ab8023102e202c041800500a200840a4816f02a2123412b83d90376032405c812303f9008ea35934f01d10086002844708e601440f380210f86012c1aa80688043055c00e808300420b94033871c8043007404184730c42019c76940158e021134b8b83092c260322009c7ed00d9001e01080230026001c064801d02ae01ec03680c3002900860118013000e0324013801c8027008c23e8183042a007400880ab1eb200941f8827f00a2001c06480130a623b1c03795a328de45d4b4f823d04d64ec411093af0f02431c12991830e6602fc8a68371004100960288023003a004c01280ab00220fcc0509563229a1cbc0638030804b008c00380c9003a0094013c01f02ad00960288025003a0484059914c804b558c0094023804600740098025003201440258027019227f4004803706920d0c036802b007500de011801d00a2012c00c8027019227f4004846712b606cc43580c3123a016403640278046069401b803b01a2007400c80e7004d00de00c8051009610dc012801b00260344131847d0fc21c2419795f32b0a0272012c023034a006c00e802501360144204808f0159008e00c8051004600dc0ab801d0022006c064897d10d6247443680510096016403680c3045a00ec0378031010a018a02cc6a9016900de0288467003a006c01b80c9005a07944be886b10da088c40592710012212c068861d0fc2023402c403780a2008e02f81568027004c03b803700461e4cb0f80928027008c01b95612c3e1e4c3dc80130c7501de0038002806f11f4b0a8037211e000a01bc02303061e4c23e800328de4ecc3b481c3003a05040089217228e15bc2de80bc8047000c23e80768007014402580190146055c01180cd01460144001812d00fa0564b0f86390b4e00da03ec00300fa028c013c027001101f606680a300a2000c00e879301a6063c23389fd13960324436927101de039c0c0816d00fa070c3b487b90692488a069c0a30a96055a066c0a3000a03340698005019a008c2fd874f04bd034e0c4854b02b90336002879300a20464051c01900a20074008805f005a028c025801b042203241028482814700640018051003a017c01680c90022119c051801b090621b440586a9026205a478d816e8147119c06481e50022002408b978f24c60344435886d0c3a2474111880b24e256943d9808d8e6a0232001c0510146033401680c9003a006c00180110032119c241886b10da49b440580d32c9e037494a80ee81a7328494a817880071e4c002802d0192000c0ac910f0812034c02a846701ae07dc2fe802281af1e4c0028809101621b42418343023a00ea069c167030e05d494a8621101249b408e95f701c5033606681750146) (q (ReplayFast.packedGroup 4 0xc06480a70012001c002800b015611340ab80cb013600bc26686e100660efa005c0030192002400380050bfe029c005801102ae01ec06c806900da17bc236835500b9002e0048007000202a4006400980060324000800b002202ac00783fd22ea0024002805500d201b464f953680130004005800f07fa00448ba80030156029c2d980c9002a005c8a6804b0012004c03640179ed245dc0799179028e04fc83782bd22f9004e1b89330801f0004053800b002202ac2d980b12ac604f2005c003019200040ab800b003e004a005c00f0166002a007c00302ae01ec0648001001e004c496801f07e2016c02a848d043620241c9803a8027000c03d80c9000a01540098068801f000400181570136029c0648f4f1ea244340ac8531004e055408d800d020600ec07b80ff00a90036053800302ae01ec064822b00d9002e00181570136029c03d80c90456025c04081388007000400780fb0003000c00080a7002e008c012801b0806002c035800d006a08a43dc80c1230d0036011800b00d6005c00c803d21ce496403a400b8002008c001801701320034005803f0c79006e00d8017003200843cf4025803600040538409015d008692c80208047008c0008024804741bc0609259002f000400c80a702ae026c00b8403081200a4015802d0046) (ReplayFast.packedGroup 0 0x1d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38231 : (runProg 6 (evenMask 217) (s38231,get4 s38231 0) p38231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h80 h88 h102 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3428,Z6544,(R u1 Z3 1)⟩,⟨(R Z720 u80 80),(R Z4402 u112 112),(R Z7617 u64 64),(R Z720 u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z5124 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z5727 u103 103) u112 112),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z158,Z3639,Z6793,Z158⟩,⟨Z990,(R (R (R Z4699 u60 60) u112 112) u124 124),Z990,Z990⟩,⟨Z1606,(R Z5248 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6014,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3850,(R Z7112 u88 88),(R Z352 u103 103)⟩,⟨Z1140,(R (R Z4830 u72 72) u103 103),Z1140,Z1140⟩,⟨(R u102 Z1956 102),(R Z5398 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6196,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z543,(R Z4158 u103 103),(R (R (R Z7430 u16 16) u80 80) u88 88),Z543⟩,⟨Z1337,(R Z4983 u103 103),Z1337,Z1337⟩,⟨Z2219,Z5540,Z2219,Z2219⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z6584,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4463,(R Z7683 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1490 93),(R Z5165 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3708,Z6829,(R (R Z193 u72 72) u100 100)⟩,⟨Z1006,(R (R (R Z4748 u60 60) u72 72) u124 124),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5295 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),Z6050,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z455,Z3882,(R Z7231 u88 88),Z455⟩,⟨Z1173,(R Z4857 u72 72),Z1173,Z1173⟩,⟨(R u45 Z2089 45),(R Z5435 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6248 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z563,(R Z4222 u103 103),(R (R Z7451 u16 16) u80 80),Z563⟩,⟨Z1358,(R (R (R Z5018 u60 60) u100 100) u124 124),Z1358,Z1358⟩,⟨Z2241,(R (R Z5584 u60 60) u124 124),Z2241,Z2241⟩,⟨Z3205,(R Z6404 u88 88),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z6658,(R u65 Z63 65)⟩,⟨Z922,(R Z4534 u112 112),(R Z7796 u64 64),Z922⟩,⟨(R u29 Z1506 29),(R Z5198 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2497 49),(R (R Z5850 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z259,Z3762,(R Z6905 u88 88),Z259⟩,⟨(R Z1036 u88 88),(R (R Z4774 u72 72) u100 100),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1770,Z5328,Z1770,Z1770⟩,⟨Z2644,Z6092,Z2644,Z2644⟩⟩,⟨⟨Z496,(R (R Z4011 u72 72) u100 100),(R Z7320 u88 88),Z496⟩,⟨Z1207,Z4908,Z1207,Z1207⟩,⟨Z2162,(R (R Z5461 u60 60) u124 124),Z2162,Z2162⟩,⟨(R u113 Z2928 113),Z6288,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4294 u112 112),(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z590 u16 16)⟩,⟨Z1395,Z5067,Z1395,Z1395⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5627 u103 103) u112 112),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3320,(R Z6448 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,(R Z6736 u88 88),(R u1 Z100 1)⟩,⟨Z962,(R (R Z4630 u103 103) u112 112),Z962,Z962⟩,⟨(R u29 Z1554 29),Z5222,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2517 113),Z5976,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z309,Z3811,(R Z7056 u88 88),Z309⟩,⟨Z1095,(R (R Z4803 u72 72) u100 100),Z1095,Z1095⟩,⟨Z1832,(R (R Z5360 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2734,Z6148,Z2734,Z2734⟩⟩,⟨⟨Z512,Z4075,(R (R (R Z7411 u16 16) u80 80) u88 88),Z512⟩,⟨(R u93 Z1292 93),Z4953,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R Z5501 u112 112),Z2185,Z2185⟩,⟨Z2991,(R (R Z6316 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R Z616 u80 80),(R Z4338 u103 103),(R Z7509 u88 88),(R Z616 u80 80)⟩,⟨Z1424,(R Z5094 u103 103),Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R Z5680 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,(R (R Z6489 u64 64) u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z6552,(R u1 Z18 1)⟩,⟨(R Z746 u16 16),(R (R Z4412 u60 60) u124 124),(R Z7637 u88 88),(R Z746 u16 16)⟩,⟨(R Z1465 u124 124),Z5132,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z5733 u112 112),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z163,Z3645,(R Z6805 u64 64),Z163⟩,⟨Z994,(R (R Z4723 u60 60) u124 124),Z994,Z994⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5260 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6022,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z365,Z3857,(R Z7176 u88 88),Z365⟩,⟨(R Z1145 u88 88),(R Z4836 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5405 u60 60) u124 124),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2787,Z6210,Z2787,Z2787⟩⟩,⟨⟨Z547,(R (R Z4178 u60 60) u124 124),(R (R Z7434 u16 16) u80 80),Z547⟩,⟨Z1344,Z4989,Z1344,Z1344⟩,⟨Z2223,(R Z5560 u103 103),Z2223,Z2223⟩,⟨(R (R Z3050 u124 124) u127 127),Z6352,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z6594,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4487,Z7691,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),(R Z5170 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5818 u103 103) u112 112),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u1 Z207 1),Z3722,Z6837,(R u1 Z207 1)⟩,⟨Z1010,(R Z4754 u72 72),Z1010,Z1010⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5305 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z6060,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z3886,(R (R Z7294 u16 16) u80 80),Z471⟩,⟨Z1193,(R (R Z4876 u72 72) u103 103),Z1193,Z1193⟩,⟨(R u109 Z2115 109),(R (R Z5440 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2877 120),Z6258,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z568,(R Z4236 u112 112),(R (R Z7458 u16 16) u80 80),Z568⟩,⟨Z1368,(R (R Z5039 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2247,(R (R Z5595 u60 60) u124 124),Z2247,Z2247⟩,⟨(R u63 Z3228 63),Z6414,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,Z6668,(R u65 Z67 65)⟩,⟨Z927,(R (R Z4543 u60 60) u124 124),(R Z7831 u64 64),Z927⟩,⟨(R u29 Z1510 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z5874,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3767,(R (R Z6935 u16 16) u80 80),(R Z270 u38 38)⟩,⟨(R Z1040 u88 88),(R Z4785 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1811,(R Z5335 u112 112),Z1811,Z1811⟩,⟨(R Z2652 u60 60),Z6108,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z500,(R (R Z4020 u72 72) u103 103),(R Z7397 u64 64),Z500⟩,⟨Z1215,(R Z4916 u112 112),Z1215,Z1215⟩,⟨Z2171,(R Z5481 u103 103),Z2171,Z2171⟩,⟨Z2952,(R (R Z6296 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z595,(R (R Z4304 u60 60) u124 124),(R (R Z7484 u16 16) u80 80),Z595⟩,⟨Z1408,Z5073,Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3328,(R Z6456 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R Z6767 u88 88),(R u1 Z104 1)⟩,⟨Z970,(R Z4643 u103 103),Z970,Z970⟩,⟨(R u29 Z1564 29),(R Z5227 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z5986,Z2522,Z2522⟩⟩,⟨⟨Z318,Z3818,(R (R Z7071 u16 16) u80 80),Z318⟩,⟨Z1102,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1102,Z1102⟩,⟨(R Z1840 u40 40),Z5366,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2756 u56 56),Z6162,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z521,(R Z4102 u112 112),(R (R Z7417 u16 16) u80 80),Z521⟩,⟨Z1310,Z4959,Z1310,Z1310⟩,⟨Z2189,(R (R Z5518 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2995 u124 124),(R (R Z6326 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4357 u60 60) u124 124),(R Z7521 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1437 u60 60),(R (R Z5099 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2323 109),(R Z5685 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,Z6500,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z6564,(R u65 Z22 65)⟩,⟨Z767,(R Z4431 u100 100),(R Z7646 u88 88),Z767⟩,⟨(R u29 Z1477 29),(R Z5140 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2384 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z167,Z3656,Z6815,Z167⟩,⟨Z998,(R Z4736 u72 72),Z998,Z998⟩,⟨Z1645,(R (R Z5269 u100 100) u103 103),Z1645,Z1645⟩,⟨(R u113 Z2558 113),Z6034,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3873,(R (R Z7192 u16 16) u80 80),(R (R Z378 u16 16) u40 40)⟩,⟨Z1152,(R (R Z4844 u72 72) u112 112),Z1152,Z1152⟩,⟨(R u102 Z1975 102),Z5420,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2805 63),Z6224,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z554,Z4191,(R (R Z7439 u16 16) u80 80),Z554⟩,⟨Z1349,(R (R Z4999 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2232,(R Z5567 u112 112),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6366,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z6632,(R u1 Z39 1)⟩,⟨Z894,(R (R Z4504 u60 60) u124 124),(R Z7732 u64 64),Z894⟩,⟨(R u93 Z1498 93),(R Z5178 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z5825 u60 60) u103 103) u124 124),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,Z6842,(R u65 Z227 65)⟩,⟨Z1019,(R (R Z4760 u72 72) u103 103),Z1019,Z1019⟩,⟨(R Z1733 u38 38),Z5315,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2612 113),Z6068,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z477,(R Z3989 u72 72),(R (R Z7298 u16 16) u80 80),Z477⟩,⟨(R Z1197 u88 88),(R Z4887 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2136,Z5448,Z2136,Z2136⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6270,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z575,(R (R Z4244 u60 60) u124 124),(R (R Z7469 u16 16) u80 80),Z575⟩,⟨Z1376,(R (R Z5054 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2255,Z5601,Z2255,Z2255⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6428,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R Z6688 u64 64),(R u65 Z71 65)⟩,⟨Z933,(R Z4568 u100 100),Z933,Z933⟩,⟨(R u93 Z1530 93),Z5210,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z5960,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3774,(R (R Z6940 u16 16) u80 80),Z290⟩,⟨Z1065,(R (R Z4789 u72 72) u100 100),Z1065,Z1065⟩,⟨(R Z1815 u100 100),Z5346,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2667 120),(R Z6122 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z504,(R (R (R Z4039 u60 60) u72 72) u124 124),(R (R Z7401 u16 16) u80 80),Z504⟩,⟨(R Z1226 u56 56),Z4926,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2176,(R Z5486 u103 103),Z2176,Z2176⟩,⟨(R Z2969 u60 60),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z605,Z4316,(R (R (R Z7488 u16 16) u64 64) u80 80),Z605⟩,⟨Z1412,Z5081,Z1412,Z1412⟩,⟨(R u45 Z2302 45),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R Z6470 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R (R Z6782 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z980,(R (R Z4662 u60 60) u124 124),Z980,Z980⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5232 u60 60) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2526 49),Z5994,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z325,Z3825,(R (R Z7077 u16 16) u80 80),Z325⟩,⟨Z1108,(R (R Z4816 u72 72) u100 100),Z1108,Z1108⟩,⟨(R u45 Z1886 45),(R Z5376 u100 100),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2762 120),(R (R Z6173 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z528,(R (R Z4111 u60 60) u124 124),(R (R Z7421 u16 16) u80 80),Z528⟩,⟨Z1322,Z4966,Z1322,Z1322⟩,⟨Z2199,(R Z5527 u112 112),Z2199,Z2199⟩,⟨Z2999,(R (R Z6334 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z671,Z4361,(R Z7551 u64 64),Z671⟩,⟨Z1444,(R Z5107 u103 103),Z1444,Z1444⟩,⟨(R u109 Z2328 109),(R Z5693 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3397,Z6516,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z6576,(R u65 Z26 65)⟩,⟨(R Z773 u80 80),(R Z4452 u112 112),(R Z7667 u88 88),(R Z773 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3680,(R Z6822 u88 88),(R (R Z189 u72 72) u100 100)⟩,⟨Z1002,(R Z4740 u72 72),Z1002,Z1002⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5287 u103 103) u112 112),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R (R Z7199 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1167,(R (R Z4851 u72 72) u103 103),Z1167,Z1167⟩,⟨(R Z1999 u40 40),(R Z5426 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u120 Z2820 120),(R (R Z6236 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z559,Z4202,(R (R Z7444 u16 16) u80 80),Z559⟩,⟨Z1354,(R (R Z5009 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2237,(R (R Z5574 u60 60) u124 124),Z2237,Z2237⟩,⟨(R (R Z3180 u61 61) u64 64),Z6382,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,Z6648,(R u1 Z43 1)⟩,⟨Z907,(R Z4521 u103 103),(R Z7753 u64 64),Z907⟩,⟨(R u29 Z1502 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z247,Z3758,(R Z6868 u64 64),Z247⟩,⟨Z1029,(R Z4768 u72 72),Z1029,Z1029⟩,⟨(R u102 Z1755 102),Z5321,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2616 113),Z6084,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,(R Z4001 u72 72),(R (R (R Z7306 u16 16) u64 64) u80 80),Z488⟩,⟨Z1202,(R (R (R Z4901 u60 60) u72 72) u124 124),Z1202,Z1202⟩,⟨Z2156,(R Z5456 u103 103),Z2156,Z2156⟩,⟨(R u49 Z2902 49),Z6280,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z585,Z4256,(R (R (R Z7473 u16 16) u64 64) u80 80),Z585⟩,⟨Z1390,Z5062,Z1390,Z1390⟩,⟨(R Z2266 u60 60),Z5606,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u127 127),Z6436,(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3582,Z6704,(R u1 Z90 1)⟩,⟨Z957,(R (R (R Z4580 u60 60) u100 100) u124 124),Z957,Z957⟩,⟨(R u93 Z1534 93),Z5216,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z5968,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3797,Z6956,(R Z294 u72 72)⟩,⟨(R u93 Z1082 93),(R Z4799 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,(R Z5353 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2693 49),Z6136,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z508,(R Z4044 u72 72),(R (R Z7406 u16 16) u80 80),Z508⟩,⟨Z1278,Z4946,Z1278,Z1278⟩,⟨Z2180,Z5492,Z2180,Z2180⟩,⟨Z2979,(R (R Z6310 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z612 u80 80),Z4325,Z7498,(R Z612 u80 80)⟩,⟨Z1416,Z5088,Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z5656,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R Z6478 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R (R Z6787 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z985,(R (R Z4683 u60 60) u124 124),Z985,Z985⟩,⟨(R u93 Z1582 93),Z5240,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),Z6006,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3845,(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1116,(R Z4824 u72 72),Z1116,Z1116⟩,⟨(R u109 Z1917 109),(R Z5390 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2771 120),(R Z6186 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z538,Z4132,(R (R (R Z7425 u16 16) u80 80) u88 88),Z538⟩,⟨Z1329,(R (R Z4976 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2210,Z5535,Z2210,Z2210⟩,⟨(R u63 Z3018 63),(R (R Z6340 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z695 u16 16),Z4374,(R Z7575 u88 88),(R Z695 u16 16)⟩,⟨Z1451,(R (R Z5112 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2333 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3417,Z6528,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,Z6546,(R u1 Z4 1)⟩,⟨(R Z721 u80 80),(R Z4404 u112 112),(R Z7622 u64 64),(R Z721 u80 80)⟩,⟨(R Z1462 u124 124),Z5125,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2361 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z159,Z3641,Z6795,Z159⟩,⟨Z991,(R (R (R Z4700 u60 60) u112 112) u124 124),Z991,Z991⟩,⟨(R Z1627 u16 16),(R Z5253 u112 112),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),Z6016,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3852,(R Z7115 u88 88),Z354⟩,⟨(R Z1142 u88 88),(R Z4831 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5400 u60 60) u124 124),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2777 102),Z6198,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z544,Z4164,(R (R (R Z7431 u16 16) u80 80) u88 88),Z544⟩,⟨Z1341,Z4984,Z1341,Z1341⟩,⟨Z2220,(R (R Z5543 u100 100) u103 103),Z2220,Z2220⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z6586,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4469,(R (R Z7686 u64 64) u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1491 93),(R Z5166 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z194,Z3710,Z6830,Z194⟩,⟨Z1007,(R Z4749 u72 72),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5296,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6054 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z459,Z3883,(R (R Z7237 u64 64) u88 88),Z459⟩,⟨Z1174,(R (R (R Z4860 u72 72) u100 100) u103 103),Z1174,Z1174⟩,⟨(R u45 Z2090 45),Z5436,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2871 120),Z6252,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z564,(R Z4223 u103 103),(R (R (R Z7452 u16 16) u64 64) u80 80),Z564⟩,⟨Z1359,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1359,Z1359⟩,⟨Z2242,Z5587,Z2242,Z2242⟩,⟨Z3207,Z6408,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,Z6660,(R u65 Z64 65)⟩,⟨Z923,(R Z4536 u112 112),(R Z7826 u64 64),Z923⟩,⟨(R u29 Z1507 29),(R Z5200 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2500 49),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z261,Z3763,(R (R Z6932 u16 16) u80 80),Z261⟩,⟨(R Z1037 u88 88),(R (R (R Z4781 u60 60) u72 72) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1788,Z5329,Z1788,Z1788⟩,⟨(R (R Z2649 u56 56) u60 60),Z6094,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z497,(R (R Z4012 u72 72) u100 100),(R Z7332 u88 88),Z497⟩,⟨Z1209,Z4909,Z1209,Z1209⟩,⟨Z2164,Z5462,Z2164,Z2164⟩,⟨(R u113 Z2933 113),(R Z6292 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4296 u112 112),(R (R Z7480 u16 16) u80 80),(R Z591 u16 16)⟩,⟨Z1396,(R Z5068 u112 112),Z1396,Z1396⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R (R Z5629 u60 60) u103 103) u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3323,(R Z6450 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,(R (R Z6749 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z967,(R (R (R Z4637 u60 60) u103 103) u124 124),Z967,Z967⟩,⟨(R u29 Z1555 29),Z5223,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2518 113),Z5978,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z310,Z3813,(R (R Z7068 u16 16) u80 80),Z310⟩,⟨Z1096,(R (R Z4805 u72 72) u103 103),Z1096,Z1096⟩,⟨Z1833,Z5361,Z1833,Z1833⟩,⟨Z2743,Z6150,Z2743,Z2743⟩⟩,⟨⟨Z513,Z4079,(R (R Z7412 u16 16) u80 80),Z513⟩,⟨(R u93 Z1293 93),Z4954,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,(R (R Z5506 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2992,(R (R Z6321 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z617 u80 80),Z4343,(R (R Z7511 u64 64) u88 88),(R Z617 u80 80)⟩,⟨Z1425,Z5095,Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R Z5681 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,(R (R Z6492 u64 64) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z6554,(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4415,(R (R Z7642 u64 64) u88 88),(R Z747 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5133 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2365 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z164,Z3647,(R Z6806 u88 88),Z164⟩,⟨Z995,(R (R Z4724 u60 60) u124 124),Z995,Z995⟩,⟨(R (R Z1631 u16 16) u64 64),Z5261,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6024,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3861,(R (R Z7188 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1146,(R Z4838 u72 72),Z1146,Z1146⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R (R Z5409 u60 60) u112 112) u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2801 63),Z6212,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z548,(R (R Z4179 u60 60) u124 124),(R (R Z7435 u16 16) u80 80),Z548⟩,⟨Z1345,Z4991,Z1345,Z1345⟩,⟨Z2224,(R (R Z5561 u103 103) u112 112),Z2224,Z2224⟩,⟨(R Z3051 u127 127),(R Z6354 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,Z6596,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4496 u112 112),Z7699,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),(R Z5173 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5820 u60 60) u103 103) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z218,Z3725,(R Z6838 u64 64),Z218⟩,⟨Z1011,(R Z4755 u72 72),Z1011,Z1011⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5310 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z6062,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z472,(R Z3975 u72 72),(R (R (R Z7295 u16 16) u80 80) u88 88),Z472⟩,⟨Z1194,(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z5441,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6260,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z569,(R (R Z4241 u60 60) u124 124),(R (R Z7459 u16 16) u80 80),Z569⟩,⟨Z1369,Z5040,Z1369,Z1369⟩,⟨Z2249,Z5596,Z2249,Z2249⟩,⟨(R u63 Z3229 63),Z6416,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,(R Z6672 u64 64),(R u65 Z68 65)⟩,⟨Z930,(R (R Z4544 u60 60) u124 124),(R Z7832 u64 64),Z930⟩,⟨(R u93 Z1527 93),Z5206,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z5954,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,Z3769,(R (R Z6936 u16 16) u80 80),Z281⟩,⟨(R Z1041 u88 88),(R Z4786 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5337 u60 60) u124 124),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6110 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z501,(R Z4023 u72 72),(R (R Z7398 u16 16) u80 80),Z501⟩,⟨Z1218,(R (R Z4918 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2172,(R Z5482 u103 103),Z2172,Z2172⟩,⟨Z2953,(R (R Z6298 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z599,Z4305,(R (R (R Z7485 u16 16) u64 64) u80 80),Z599⟩,⟨Z1409,Z5076,Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z5636,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3331,(R Z6458 u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R (R Z6779 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z971,Z4651,Z971,Z971⟩,⟨(R u29 Z1565 29),Z5228,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z5988,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z320,Z3820,(R (R Z7072 u16 16) u80 80),Z320⟩,⟨Z1105,(R Z4811 u72 72),Z1105,Z1105⟩,⟨(R Z1843 u40 40),(R Z5368 u112 112),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6168 u64 64),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z522,(R Z4104 u112 112),(R (R Z7418 u16 16) u80 80),Z522⟩,⟨Z1315,(R Z4961 u112 112),Z1315,Z1315⟩,⟨Z2192,(R Z5524 u103 103),Z2192,Z2192⟩,⟨(R Z2996 u124 124),(R (R Z6328 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4358 u60 60) u124 124),Z7532,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,Z5100,Z1440,Z1440⟩,⟨(R u109 Z2324 109),(R Z5688 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3390,Z6508,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R Z6566 u64 64),(R u65 Z23 65)⟩,⟨Z768,(R Z4437 u103 103),(R Z7653 u88 88),Z768⟩,⟨(R (R u29 Z1483 29) u61 61),Z5141,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z175,Z3663,(R Z6817 u64 64),Z175⟩,⟨Z999,(R Z4737 u72 72),Z999,Z999⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5274 u60 60) u100 100) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,Z6036,Z2575,Z2575⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3874,(R (R Z7193 u16 16) u80 80),(R (R Z379 u16 16) u40 40)⟩,⟨Z1154,(R (R (R Z4846 u60 60) u72 72) u124 124),Z1154,Z1154⟩,⟨Z1989,(R Z5423 u103 103),Z1989,Z1989⟩,⟨(R u63 Z2807 63),Z6228,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z555,Z4194,(R (R Z7441 u16 16) u80 80),Z555⟩,⟨Z1351,Z5000,Z1351,Z1351⟩,⟨Z2233,(R (R Z5569 u60 60) u124 124),Z2233,Z2233⟩,⟨Z3158,Z6368,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,Z6636,(R u1 Z40 1)⟩,⟨Z904,Z4507,Z7734,Z904⟩,⟨(R u93 Z1499 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),(R Z5826 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,Z6849,(R u65 Z232 65)⟩,⟨Z1023,(R Z4761 u72 72),Z1023,Z1023⟩,⟨(R Z1735 u38 38),Z5316,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2613 113),Z6078,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,(R Z3990 u72 72),(R (R Z7300 u16 16) u80 80),Z478⟩,⟨(R Z1198 u88 88),(R (R (R Z4891 u60 60) u72 72) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R Z5449 u112 112),Z2150,Z2150⟩,⟨Z2893,Z6272,Z2893,Z2893⟩⟩,⟨⟨Z579,Z4247,(R (R Z7470 u16 16) u80 80),Z579⟩,⟨Z1377,Z5057,Z1377,Z1377⟩,⟨Z2257,Z5602,Z2257,Z2257⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6430,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3566,Z6692,Z87⟩,⟨Z934,(R (R (R Z4577 u60 60) u100 100) u124 124),Z934,Z934⟩,⟨(R u93 Z1531 93),Z5211,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z5962,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3793,(R (R Z6941 u16 16) u80 80),(R u102 Z291 102)⟩,⟨(R u93 Z1070 93),(R (R Z4794 u72 72) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1817 u103 103),(R Z5347 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6130,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z505,(R (R (R Z4040 u60 60) u72 72) u124 124),(R (R Z7402 u16 16) u80 80),Z505⟩,⟨Z1254,(R Z4932 u112 112),Z1254,Z1254⟩,⟨Z2177,Z5488,Z2177,Z2177⟩,⟨(R Z2970 u60 60),(R (R Z6306 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z606,Z4318,(R Z7489 u88 88),Z606⟩,⟨Z1413,Z5082,Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R Z5645 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,(R Z6472 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R (R Z6783 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z981,(R (R Z4663 u60 60) u124 124),Z981,Z981⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5233,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2527 49),Z5996,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z340,Z3830,(R (R Z7078 u16 16) u80 80),Z340⟩,⟨Z1110,(R Z4819 u72 72),Z1110,Z1110⟩,⟨(R Z1894 u38 38),(R (R Z5377 u100 100) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2764 120),(R (R Z6176 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z531,(R (R Z4112 u60 60) u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),Z531⟩,⟨Z1323,(R Z4971 u103 103),Z1323,Z1323⟩,⟨Z2203,(R (R Z5529 u60 60) u124 124),Z2203,Z2203⟩,⟨(R u63 Z3011 63),(R (R Z6336 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z692 u16 16),Z4363,(R Z7556 u64 64),(R Z692 u16 16)⟩,⟨Z1445,Z5108,Z1445,Z1445⟩,⟨Z2329,(R (R Z5695 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3399,Z6520,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,Z6578,(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R (R Z4457 u60 60) u124 124),(R Z7670 u88 88),(R Z774 u80 80)⟩,⟨(R u93 Z1487 93),Z5146,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),(R (R Z5766 u100 100) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3684,(R Z6823 u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨Z1003,(R (R Z4741 u72 72) u100 100),Z1003,Z1003⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5289 u60 60) u103 103) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R (R Z7200 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1169,(R Z4852 u72 72),Z1169,Z1169⟩,⟨(R Z2001 u40 40),(R (R Z5428 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6242,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z560,Z4203,(R (R Z7446 u16 16) u80 80),Z560⟩,⟨Z1355,Z5010,Z1355,Z1355⟩,⟨Z2238,Z5575,Z2238,Z2238⟩,⟨(R (R Z3181 u61 61) u64 64),Z6384,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,(R Z6652 u64 64),(R u1 Z44 1)⟩,⟨Z908,(R Z4522 u103 103),Z7776,Z908⟩,⟨(R u29 Z1503 29),Z5193,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2494 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z249,Z3759,(R Z6873 u64 64),Z249⟩,⟨Z1030,(R Z4769 u72 72),Z1030,Z1030⟩,⟨(R u102 Z1756 102),(R Z5322 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2617 113),Z6086,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z489,(R Z4003 u72 72),Z7311,Z489⟩,⟨Z1203,Z4905,Z1203,Z1203⟩,⟨Z2157,Z5457,Z2157,Z2157⟩,⟨(R u49 Z2908 49),Z6282,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z586 u16 16),Z4270,(R (R Z7475 u16 16) u80 80),(R Z586 u16 16)⟩,⟨Z1392,(R Z5063 u100 100),Z1392,Z1392⟩,⟨Z2272,(R (R (R Z5614 u60 60) u100 100) u124 124),Z2272,Z2272⟩,⟨Z3317,Z6438,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R Z6708 u64 64),(R u1 Z91 1)⟩,⟨Z958,(R Z4583 u100 100),Z958,Z958⟩,⟨(R u93 Z1535 93),(R Z5217 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3799,(R Z6979 u88 88),Z300⟩,⟨(R u93 Z1083 93),(R Z4800 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,(R Z5355 u103 103),Z1826,Z1826⟩,⟨(R u113 Z2708 113),Z6142,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z509,Z4055,(R (R Z7408 u16 16) u80 80),Z509⟩,⟨(R u93 Z1281 93),(R Z4947 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R Z5494 u112 112),Z2182,Z2182⟩,⟨Z2982,(R (R Z6312 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z613 u80 80),Z4326,(R Z7500 u64 64),(R Z613 u80 80)⟩,⟨Z1418,Z5089,Z1418,Z1418⟩,⟨(R u109 Z2316 109),(R Z5658 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R Z6480 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R (R Z6790 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z986,(R (R Z4684 u60 60) u124 124),Z986,Z986⟩,⟨(R u93 Z1590 93),(R Z5242 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z6008,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3847,(R Z7083 u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1117,(R Z4826 u72 72),Z1117,Z1117⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5391 u103 103),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u120 Z2773 120),(R Z6188 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z539,Z4134,(R (R (R Z7427 u16 16) u80 80) u88 88),Z539⟩,⟨Z1330,Z4977,Z1330,Z1330⟩,⟨Z2211,Z5536,Z2211,Z2211⟩,⟨(R Z3023 u60 60),(R (R Z6341 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z714,Z4378,(R (R Z7577 u64 64) u88 88),Z714⟩,⟨Z1453,Z5113,Z1453,Z1453⟩,⟨(R u45 Z2335 45),(R (R (R Z5714 u60 60) u100 100) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3418,Z6534,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,Z6548,(R u1 Z5 1)⟩,⟨Z722,(R (R Z4409 u60 60) u124 124),(R Z7634 u88 88),Z722⟩,⟨(R Z1463 u124 124),Z5127,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2362 109),(R Z5730 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z160,Z3642,Z6800,Z160⟩,⟨Z992,(R Z4702 u112 112),Z992,Z992⟩,⟨(R Z1628 u64 64),(R (R Z5255 u60 60) u124 124),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),Z6018,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z356,Z3854,(R Z7116 u88 88),Z356⟩,⟨(R Z1143 u88 88),(R (R Z4833 u72 72) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5401,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2778,Z6200,Z2778,Z2778⟩⟩,⟨⟨Z545,(R Z4170 u112 112),(R (R (R Z7432 u16 16) u80 80) u88 88),Z545⟩,⟨Z1342,(R Z4986 u112 112),Z1342,Z1342⟩,⟨Z2221,(R (R (R Z5548 u60 60) u100 100) u124 124),Z2221,Z2221⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z6588,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4476 u100 100),(R (R Z7687 u64 64) u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1492 93),(R (R Z5167 u103 103) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z5786 u60 60) u100 100) u124 124),(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,Z6832,(R u1 Z195 1)⟩,⟨Z1008,(R Z4752 u72 72),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6056 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z460,Z3884,Z7275,Z460⟩,⟨Z1186,(R (R Z4861 u72 72) u100 100),Z1186,Z1186⟩,⟨Z2107,Z5437,Z2107,Z2107⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6254,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z565,(R Z4224 u103 103),(R (R Z7454 u16 16) u80 80),Z565⟩,⟨Z1360,(R Z5034 u103 103),Z1360,Z1360⟩,⟨Z2243,Z5592,Z2243,Z2243⟩,⟨Z3208,Z6410,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,Z6664,(R u65 Z65 65)⟩,⟨Z924,(R (R Z4541 u60 60) u124 124),Z7828,Z924⟩,⟨(R u29 Z1508 29),Z5201,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2502 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z264,Z3764,(R (R Z6933 u16 16) u80 80),Z264⟩,⟨(R Z1038 u88 88),(R Z4782 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1789,(R Z5330 u100 100),Z1789,Z1789⟩,⟨(R (R Z2650 u56 56) u60 60),Z6096,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z498,(R (R Z4017 u72 72) u103 103),(R Z7336 u88 88),Z498⟩,⟨Z1212,Z4910,Z1212,Z1212⟩,⟨Z2165,(R (R Z5465 u100 100) u103 103),Z2165,Z2165⟩,⟨Z2942,(R (R Z6293 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z593,(R (R Z4301 u60 60) u124 124),(R (R Z7481 u16 16) u80 80),Z593⟩,⟨Z1406,(R (R Z5070 u60 60) u124 124),Z1406,Z1406⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z5630 u103 103),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3325,(R Z6452 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,(R Z6752 u88 88),(R u1 Z102 1)⟩,⟨Z968,(R (R (R Z4638 u60 60) u103 103) u124 124),Z968,Z968⟩,⟨(R u29 Z1556 29),Z5224,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2519 113),Z5980,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z314,Z3816,(R (R Z7069 u16 16) u80 80),Z314⟩,⟨Z1098,(R Z4806 u72 72),Z1098,Z1098⟩,⟨Z1834,(R Z5363 u100 100),Z1834,Z1834⟩,⟨Z2752,Z6154,Z2752,Z2752⟩⟩,⟨⟨Z518,(R Z4083 u100 100),(R (R Z7413 u16 16) u80 80),Z518⟩,⟨Z1304,Z4955,Z1304,Z1304⟩,⟨Z2187,Z5509,Z2187,Z2187⟩,⟨(R Z2993 u124 124),(R (R Z6322 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4350 u112 112),Z7516,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1427,Z5096,Z1427,Z1427⟩,⟨(R u109 Z2321 109),(R (R Z5682 u103 103) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3382,Z6496,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z6556,(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4426,(R Z7643 u88 88),(R Z748 u16 16)⟩,⟨(R u29 Z1471 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,Z5736,Z2382,Z2382⟩⟩,⟨⟨Z165,Z3649,Z6807,Z165⟩,⟨Z996,(R Z4733 u72 72),Z996,Z996⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5263 u112 112),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z6028 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3866,(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1147 u88 88),(R (R Z4841 u72 72) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 Z1967 102),(R Z5410 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2802 63),Z6216,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z550,(R (R Z4180 u60 60) u124 124),(R (R Z7437 u16 16) u80 80),Z550⟩,⟨Z1347,Z4995,Z1347,Z1347⟩,⟨Z2225,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6362,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z6600 u64 64),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4502 u60 60) u124 124),Z7712,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5821 u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3726,Z6839,(R u65 Z221 65)⟩,⟨Z1017,(R Z4756 u72 72),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5313,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z6064,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z475,(R Z3982 u72 72),(R (R Z7296 u16 16) u80 80),Z475⟩,⟨(R Z1195 u88 88),(R (R Z4881 u72 72) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z5443,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z6266,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z573,(R (R Z4242 u60 60) u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),Z573⟩,⟨Z1370,(R (R Z5044 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2251,(R Z5598 u100 100),Z2251,Z2251⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6424,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,Z6676,(R u65 Z69 65)⟩,⟨Z931,Z4547,Z931,Z931⟩,⟨(R u93 Z1528 93),Z5208,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z5956,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3771,(R (R Z6937 u16 16) u80 80),(R u102 Z282 102)⟩,⟨Z1042,(R Z4787 u72 72),Z1042,Z1042⟩,⟨(R (R Z1813 u100 100) u103 103),Z5338,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6112 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z502,(R (R Z4032 u72 72) u112 112),(R (R (R Z7399 u16 16) u80 80) u88 88),Z502⟩,⟨(R Z1223 u56 56),Z4919,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2173,(R (R Z5483 u103 103) u112 112),Z2173,Z2173⟩,⟨Z2964,(R (R Z6300 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z600,Z4306,(R (R Z7486 u16 16) u80 80),Z600⟩,⟨Z1410,Z5077,Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z5638 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,(R Z6460 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R (R Z6780 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z972,(R Z4656 u112 112),Z972,Z972⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5229,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z321,Z3821,(R (R Z7075 u16 16) u80 80),Z321⟩,⟨Z1106,(R Z4814 u72 72),Z1106,Z1106⟩,⟨(R Z1844 u40 40),(R (R Z5370 u60 60) u124 124),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2758 u38 38) u56 56),Z6170,(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩⟩,⟨⟨Z524,(R (R Z4109 u60 60) u124 124),(R (R Z7419 u16 16) u80 80),Z524⟩,⟨Z1316,(R (R Z4963 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2197,Z5525,Z2197,Z2197⟩,⟨Z2997,(R (R Z6330 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4359 u60 60) u124 124),Z7537,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1441,Z5103,Z1441,Z1441⟩,⟨(R u109 Z2325 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3393,Z6510,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R Z6568 u64 64),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z4443,(R Z7654 u88 88),(R Z771 u80 80)⟩,⟨(R u93 Z1484 93),Z5142,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),(R Z5745 u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z181,Z3665,(R Z6819 u88 88),Z181⟩,⟨Z1000,(R Z4738 u72 72),Z1000,Z1000⟩,⟨(R Z1654 u88 88),(R Z5275 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),Z6038,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,(R (R Z7195 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1155,(R Z4847 u72 72),Z1155,Z1155⟩,⟨Z1993,Z5424,Z1993,Z1993⟩,⟨(R Z2810 u56 56),(R Z6232 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z556,Z4195,(R (R Z7442 u16 16) u80 80),Z556⟩,⟨Z1352,Z5005,Z1352,Z1352⟩,⟨Z2235,Z5570,Z2235,Z2235⟩,⟨Z3175,Z6376,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z6640,(R u1 Z41 1)⟩,⟨Z905,(R Z4515 u100 100),Z7735,Z905⟩,⟨Z1500,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2491 49),(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,Z6850,(R u65 Z233 65)⟩,⟨Z1024,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1024,Z1024⟩,⟨Z1736,(R Z5317 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z6080,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z483,(R Z3994 u72 72),(R (R Z7301 u16 16) u80 80),Z483⟩,⟨(R Z1199 u88 88),(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,(R (R Z5451 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u49 Z2895 49),Z6276,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z580,Z4248,(R (R Z7471 u16 16) u80 80),Z580⟩,⟨Z1380,Z5060,Z1380,Z1380⟩,⟨Z2260,(R Z5603 u112 112),Z2260,Z2260⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6432,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z6696,Z88⟩,⟨Z936,(R (R (R Z4578 u60 60) u100 100) u124 124),Z936,Z936⟩,⟨(R u93 Z1532 93),(R Z5214 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z5964,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3794,(R (R Z6943 u16 16) u80 80),(R u102 Z292 102)⟩,⟨(R u93 Z1076 93),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,(R (R Z5349 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2682 49),Z6132,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z506,(R Z4042 u72 72),(R (R Z7404 u16 16) u80 80),Z506⟩,⟨(R u29 Z1255 29),(R (R Z4934 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,(R Z5489 u112 112),Z2178,Z2178⟩,⟨(R Z2972 u60 60),(R (R Z6308 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z607,Z4319,Z7490,Z607⟩,⟨Z1414,(R Z5083 u112 112),Z1414,Z1414⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5650 u60 60) u124 124),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3351,(R Z6474 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R (R Z6784 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z983,(R (R Z4664 u60 60) u124 124),Z983,Z983⟩,⟨(R u93 Z1580 93),Z5236,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),Z6002,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z3842,(R (R Z7079 u16 16) u80 80),Z343⟩,⟨Z1111,(R (R Z4821 u72 72) u112 112),Z1111,Z1111⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R (R Z5379 u60 60) u100 100) u124 124),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u102 Z2768 102),Z6182,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z534,Z4122,(R (R (R Z7423 u16 16) u80 80) u88 88),Z534⟩,⟨Z1327,Z4972,Z1327,Z1327⟩,⟨Z2205,Z5530,Z2205,Z2205⟩,⟨(R u63 Z3012 63),(R (R Z6337 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z693 u16 16),Z4364,(R Z7567 u88 88),(R Z693 u16 16)⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨(R u45 Z2330 45),Z5696,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3412,Z6524,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,Z6580,(R u65 Z28 65)⟩,⟨Z776,(R (R Z4458 u60 60) u124 124),(R Z7675 u88 88),Z776⟩,⟨(R u93 Z1488 93),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z5768 u100 100),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩⟩,⟨⟨(R Z191 u100 100),Z3703,(R Z6826 u88 88),(R Z191 u100 100)⟩,⟨Z1004,(R (R Z4743 u72 72) u103 103),Z1004,Z1004⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5290 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6046,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1170,(R (R Z4854 u72 72) u112 112),Z1170,Z1170⟩,⟨Z2083,Z5431,Z2083,Z2083⟩,⟨(R u120 Z2867 120),Z6244,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z561,Z4207,(R (R Z7447 u16 16) u80 80),Z561⟩,⟨Z1356,(R (R Z5013 u100 100) u103 103),Z1356,Z1356⟩,⟨Z2239,(R (R (R Z5578 u60 60) u112 112) u124 124),Z2239,Z2239⟩,⟨(R (R Z3182 u61 61) u64 64),Z6386,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,Z6654,(R u1 Z45 1)⟩,⟨Z920,Z4527,Z7780,Z920⟩,⟨(R u29 Z1504 29),Z5196,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2495 49),Z5841,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z255,Z3760,(R (R Z6886 u16 16) u80 80),Z255⟩,⟨Z1031,(R Z4770 u72 72),Z1031,Z1031⟩,⟨(R Z1762 u100 100),(R (R Z5324 u60 60) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2626,Z6088,Z2626,Z2626⟩⟩,⟨⟨Z491,(R Z4007 u72 72),Z7313,Z491⟩,⟨Z1204,Z4906,Z1204,Z1204⟩,⟨Z2158,Z5458,Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z6284,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4276 u100 100),(R (R Z7476 u16 16) u80 80),(R Z587 u16 16)⟩,⟨Z1393,(R Z5065 u103 103),Z1393,Z1393⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z5625 u103 103),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3318,Z6440,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R (R Z6716 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z959,(R Z4584 u100 100),Z959,Z959⟩,⟨(R u93 Z1536 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z302,Z3800,Z6990,Z302⟩,⟨(R u93 Z1088 93),(R Z4801 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1827,Z5357,Z1827,Z1827⟩,⟨(R u113 Z2720 113),Z6144,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z510,Z4058,(R (R Z7409 u16 16) u80 80),Z510⟩,⟨(R u93 Z1286 93),(R (R Z4949 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R (R Z5496 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2989,(R (R Z6313 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z614 u80 80),(R Z4331 u100 100),(R Z7501 u88 88),(R Z614 u80 80)⟩,⟨Z1419,Z5090,Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3366,(R Z6484 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R (R Z6791 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z988,Z4687,Z988,Z988⟩,⟨(R u93 Z1591 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),Z6010,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3848,(R Z7095 u88 88),(R (R Z350 u72 72) u103 103)⟩,⟨Z1119,(R Z4827 u72 72),Z1119,Z1119⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5392 u103 103) u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u120 (R u102 Z2774 102) 120),Z6192,(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨Z541,Z4136,(R (R (R Z7428 u16 16) u80 80) u88 88),Z541⟩,⟨Z1335,Z4980,Z1335,Z1335⟩,⟨Z2212,(R Z5537 u112 112),Z2212,Z2212⟩,⟨Z3041,(R (R Z6342 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z718 u80 80),(R Z4392 u103 103),Z7582,(R Z718 u80 80)⟩,⟨Z1456,Z5115,Z1456,Z1456⟩,⟨(R u45 Z2336 45),(R Z5725 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3424,Z6536,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3434,Z6550,(R u1 Z8 1)⟩,⟨Z724,(R (R Z4410 u60 60) u124 124),(R Z7636 u88 88),Z724⟩,⟨(R Z1464 u124 124),Z5131,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5732,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨Z162,Z3644,Z6803,Z162⟩,⟨Z993,(R (R Z4722 u60 60) u124 124),Z993,Z993⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5258 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6020,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z3855,(R (R Z7173 u16 16) u80 80),Z359⟩,⟨(R Z1144 u88 88),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5403 u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2780 102),Z6208,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z546,(R (R Z4177 u60 60) u124 124),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z546⟩,⟨Z1343,(R (R Z4988 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2222,(R Z5559 u103 103),Z2222,Z2222⟩,⟨(R Z3049 u124 124),Z6350,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z6592,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4482 u103 103),Z7688,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5817 u103 103),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,Z6833,(R u1 Z200 1)⟩,⟨Z1009,(R Z4753 u72 72),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z6058,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z465,Z3885,(R Z7277 u64 64),Z465⟩,⟨Z1190,(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124),Z1190,Z1190⟩,⟨(R u109 Z2110 109),(R Z5438 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6256,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z567,Z4227,(R (R Z7455 u16 16) u80 80),Z567⟩,⟨Z1363,(R Z5037 u112 112),Z1363,Z1363⟩,⟨Z2246,(R Z5593 u112 112),Z2246,Z2246⟩,⟨Z3209,Z6412,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,Z6666,(R u65 Z66 65)⟩,⟨Z926,(R (R Z4542 u60 60) u124 124),(R Z7829 u64 64),Z926⟩,⟨(R u29 Z1509 29),(R Z5203 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2503 49),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z268,Z3765,(R (R (R Z6934 u16 16) u80 80) u88 88),Z268⟩,⟨Z1039,(R Z4784 u72 72),Z1039,Z1039⟩,⟨Z1791,Z5333,Z1791,Z1791⟩,⟨(R Z2651 u56 56),Z6106,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z499,(R (R Z4018 u72 72) u103 103),(R Z7340 u88 88),Z499⟩,⟨Z1213,Z4914,Z1213,Z1213⟩,⟨Z2170,(R (R (R Z5470 u60 60) u100 100) u124 124),Z2170,Z2170⟩,⟨Z2946,(R (R Z6294 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z594,(R (R Z4302 u60 60) u124 124),(R (R (R Z7482 u16 16) u64 64) u80 80),Z594⟩,⟨Z1407,Z5071,Z1407,Z1407⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z5633 u112 112),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3326,(R Z6454 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,(R (R Z6764 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z969,(R (R (R Z4640 u60 60) u103 103) u124 124),Z969,Z969⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5225 u100 100),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2521 113),(R Z5984 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z317,Z3817,(R (R (R Z7070 u16 16) u80 80) u88 88),Z317⟩,⟨Z1099,(R (R Z4808 u72 72) u112 112),Z1099,Z1099⟩,⟨Z1838,(R Z5365 u103 103),Z1838,Z1838⟩,⟨(R (R Z2755 u38 38) u56 56),Z6156,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩⟩,⟨⟨Z519,Z4095,(R (R Z7416 u16 16) u80 80),Z519⟩,⟨Z1307,(R Z4958 u103 103),Z1307,Z1307⟩,⟨Z2188,(R Z5516 u112 112),Z2188,Z2188⟩,⟨(R Z2994 u124 124),(R (R Z6324 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4352 u112 112),Z7520,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1430,(R Z5097 u112 112),Z1430,Z1430⟩,⟨(R u109 Z2322 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3384,Z6498,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z6560,(R u65 Z21 65)⟩,⟨Z750,Z4427,(R Z7645 u88 88),Z750⟩,⟨(R u29 Z1475 29),Z5136,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R Z5738 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z166,Z3651,Z6812,Z166⟩,⟨Z997,(R Z4734 u72 72),Z997,Z997⟩,⟨Z1639,(R (R Z5265 u60 60) u124 124),Z1639,Z1639⟩,⟨(R u113 Z2557 113),Z6030,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3868,(R (R Z7191 u16 16) u80 80),(R (R Z377 u16 16) u40 40)⟩,⟨Z1148,(R Z4842 u72 72),Z1148,Z1148⟩,⟨(R u102 Z1969 102),(R (R Z5415 u60 60) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2804 63),Z6220,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z551,Z4184,(R (R Z7438 u16 16) u80 80),Z551⟩,⟨Z1348,(R Z4997 u112 112),Z1348,Z1348⟩,⟨Z2229,(R Z5564 u103 103),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6364,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z6630,(R u1 Z38 1)⟩,⟨Z883,(R (R Z4503 u60 60) u124 124),(R Z7722 u64 64),Z883⟩,⟨(R u93 Z1497 93),Z5176,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z5823 u103 103) u112 112),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3729,Z6841,(R u65 Z226 65)⟩,⟨Z1018,(R Z4757 u72 72),Z1018,Z1018⟩,⟨Z1712,Z5314,Z1712,Z1712⟩,⟨(R u113 Z2605 113),Z6066,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z476,(R Z3983 u72 72),(R (R Z7297 u16 16) u80 80),Z476⟩,⟨(R Z1196 u88 88),(R (R (R Z4886 u60 60) u72 72) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),Z5447,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6268,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z574,(R (R Z4243 u60 60) u124 124),(R (R Z7468 u16 16) u80 80),Z574⟩,⟨Z1374,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1374,Z1374⟩,⟨Z2253,(R Z5600 u103 103),Z2253,Z2253⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6426,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,Z6680,(R u65 Z70 65)⟩,⟨Z932,(R Z4563 u100 100),Z932,Z932⟩,⟨(R u93 Z1529 93),Z5209,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z5958,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3773,(R (R Z6939 u16 16) u80 80),(R u102 Z283 102)⟩,⟨(R u29 Z1044 29),(R Z4788 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5342 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2661 120),Z6118,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z503,(R (R (R Z4038 u60 60) u72 72) u124 124),(R (R Z7400 u16 16) u80 80),Z503⟩,⟨(R Z1224 u56 56),Z4923,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2174,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2174,Z2174⟩,⟨Z2965,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z601,Z4314,(R (R (R Z7487 u16 16) u64 64) u80 80),Z601⟩,⟨Z1411,(R Z5078 u100 100),Z1411,Z1411⟩,⟨(R u45 Z2301 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,(R Z6468 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R (R (R Z6781 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨Z979,(R (R Z4661 u60 60) u124 124),Z979,Z979⟩,⟨(R u29 Z1567 29),(R Z5230 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),Z5992,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z323,Z3823,(R (R Z7076 u16 16) u80 80),Z323⟩,⟨Z1107,(R Z4815 u72 72),Z1107,Z1107⟩,⟨Z1871,(R Z5375 u100 100),Z1871,Z1871⟩,⟨(R (R Z2760 u38 38) u56 56),Z6172,(R (R Z2760 u38 38) u56 56),(R (R Z2760 u38 38) u56 56)⟩⟩,⟨⟨Z525,(R (R Z4110 u60 60) u124 124),(R (R Z7420 u16 16) u80 80),Z525⟩,⟨Z1321,Z4964,Z1321,Z1321⟩,⟨Z2198,Z5526,Z2198,Z2198⟩,⟨(R Z2998 u124 124),(R (R Z6332 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4360 u60 60) u124 124),Z7550,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,Z5104,Z1442,Z1442⟩,⟨(R u109 Z2326 109),Z5691,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,Z6512,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z6574,(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R Z4450 u112 112),(R Z7657 u88 88),(R Z772 u80 80)⟩,⟨(R u93 Z1485 93),(R Z5143 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3668,(R Z6820 u88 88),(R Z188 u72 72)⟩,⟨Z1001,(R Z4739 u72 72),Z1001,Z1001⟩,⟨(R Z1655 u80 80),(R Z5286 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2577 49),Z6040,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R (R Z7196 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1158,(R (R Z4849 u72 72) u100 100),Z1158,Z1158⟩,⟨Z1996,Z5425,Z1996,Z1996⟩,⟨(R u120 Z2817 120),(R (R Z6233 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z557,Z4198,(R (R (R Z7443 u16 16) u64 64) u80 80),Z557⟩,⟨Z1353,(R Z5007 u112 112),Z1353,Z1353⟩,⟨Z2236,(R Z5572 u112 112),Z2236,Z2236⟩,⟨Z3176,Z6378,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z6644,(R u1 Z42 1)⟩,⟨Z906,(R Z4516 u100 100),Z7748,Z906⟩,⟨(R u29 Z1501 29),(R Z5185 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),(R (R Z5830 u103 103) u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3756,Z6863,Z244⟩,⟨Z1025,(R Z4766 u72 72),Z1025,Z1025⟩,⟨(R Z1737 u38 38),Z5320,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2615 113),Z6082,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z486,(R Z3999 u72 72),(R (R Z7305 u16 16) u80 80),Z486⟩,⟨Z1200,(R (R Z4896 u72 72) u112 112),Z1200,Z1200⟩,⟨Z2152,Z5452,Z2152,Z2152⟩,⟨(R u49 Z2901 49),Z6278,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z581,Z4254,(R (R Z7472 u16 16) u80 80),Z581⟩,⟨Z1383,Z5061,Z1383,Z1383⟩,⟨(R Z2263 u60 60),(R (R Z5605 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u120 Z3305 120),Z6434,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,(R Z6700 u64 64),(R u1 Z89 1)⟩,⟨Z941,(R (R (R Z4579 u60 60) u100 100) u124 124),Z941,Z941⟩,⟨(R u93 Z1533 93),Z5215,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z5966,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3795,(R (R Z6944 u16 16) u80 80),(R u102 Z293 102)⟩,⟨(R u93 Z1077 93),(R Z4797 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5350,Z1821,Z1821⟩,⟨(R u49 Z2688 49),Z6134,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z507,(R Z4043 u72 72),(R (R Z7405 u16 16) u80 80),Z507⟩,⟨(R u29 Z1261 29),(R Z4942 u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2179,(R (R Z5491 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2978,(R (R Z6309 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z611,Z4320,Z7495,Z611⟩,⟨Z1415,(R (R Z5085 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2313 109),(R Z5655 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R Z6476 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R (R Z6786 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z984,Z4667,Z984,Z984⟩,⟨(R u93 Z1581 93),(R Z5239 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),Z6004,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3843,(R (R Z7080 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1114,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1114,Z1114⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5380 u100 100),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u102 Z2770 102),Z6184,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z536,Z4124,(R (R (R Z7424 u16 16) u80 80) u88 88),Z536⟩,⟨Z1328,(R Z4974 u112 112),Z1328,Z1328⟩,⟨Z2209,(R Z5534 u103 103),Z2209,Z2209⟩,⟨(R u63 Z3016 63),(R (R Z6338 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z694 u16 16),Z4370,(R Z7572 u88 88),(R Z694 u16 16)⟩,⟨Z1450,(R Z5110 u112 112),Z1450,Z1450⟩,⟨(R u45 Z2332 45),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3413,Z6525,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,Z6582,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4460 u60 60) u124 124),(R (R Z7677 u64 64) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1489 93),(R Z5155 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3707,(R (R Z6828 u64 64) u88 88),(R (R Z192 u72 72) u100 100)⟩,⟨Z1005,(R Z4744 u72 72),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5293 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z6048,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R Z7227 u88 88),(R u65 Z447 65)⟩,⟨Z1172,(R (R (R Z4856 u60 60) u72 72) u124 124),Z1172,Z1172⟩,⟨(R u45 Z2084 45),Z5432,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2868 120),(R Z6246 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z562,Z4211,(R (R Z7450 u16 16) u80 80),Z562⟩,⟨Z1357,(R Z5014 u100 100),Z1357,Z1357⟩,⟨Z2240,(R Z5579 u112 112),Z2240,Z2240⟩,⟨Z3195,(R Z6402 u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,Z6656,(R u65 Z62 65)⟩,⟨Z921,Z4529,(R Z7781 u64 64),Z921⟩,⟨(R u29 Z1505 29),Z5197,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z258,Z3761,(R (R Z6902 u16 16) u80 80),Z258⟩,⟨Z1035,(R Z4773 u72 72),Z1035,Z1035⟩,⟨Z1765,Z5325,Z1765,Z1765⟩,⟨Z2628,Z6090,Z2628,Z2628⟩⟩,⟨⟨Z492,(R (R Z4010 u72 72) u100 100),Z7318,Z492⟩,⟨Z1206,Z4907,Z1206,Z1206⟩,⟨Z2159,(R Z5459 u112 112),Z2159,Z2159⟩,⟨(R u113 Z2927 113),Z6286,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4293 u112 112),(R (R Z7477 u16 16) u80 80),(R Z588 u16 16)⟩,⟨Z1394,Z5066,Z1394,Z1394⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z5626 u103 103),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3319,Z6444,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R (R Z6733 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z960,(R Z4623 u103 103),Z960,Z960⟩,⟨Z1553,Z5220,Z1553,Z1553⟩,⟨(R u113 Z2516 113),Z5974,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,Z3810,(R (R Z7038 u16 16) u80 80),Z308⟩,⟨Z1091,(R Z4802 u72 72),Z1091,Z1091⟩,⟨Z1828,(R Z5358 u112 112),Z1828,Z1828⟩,⟨Z2731,Z6146,Z2731,Z2731⟩⟩,⟨⟨Z511,Z4071,(R (R (R Z7410 u16 16) u64 64) u80 80),Z511⟩,⟨(R u93 Z1287 93),Z4950,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,(R (R (R Z5500 u60 60) u112 112) u124 124),Z2184,Z2184⟩,⟨Z2990,(R (R Z6314 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z615,(R Z4332 u100 100),(R Z7506 u88 88),Z615⟩,⟨Z1421,Z5091,Z1421,Z1421⟩,⟨(R u109 Z2318 109),(R (R (R Z5669 u60 60) u100 100) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3372,(R Z6488 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R (R (R Z6792 u16 16) u64 64) u80 80),Z141⟩,⟨Z989,(R (R (R Z4698 u60 60) u112 112) u124 124),Z989,Z989⟩,⟨(R u93 Z1593 93),Z5245,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z6012,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3849,(R Z7107 u88 88),(R (R Z351 u72 72) u103 103)⟩,⟨Z1127,(R (R Z4828 u72 72) u100 100),Z1127,Z1127⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u120 Z2775 120),Z6194,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z542,(R Z4152 u100 100),(R (R (R Z7429 u16 16) u80 80) u88 88),Z542⟩,⟨Z1336,(R Z4981 u100 100),Z1336,Z1336⟩,⟨Z2217,(R (R Z5539 u60 60) u124 124),Z2217,Z2217⟩,⟨Z3045,(R (R Z6344 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z719 u80 80),Z4395,(R Z7587 u64 64),(R Z719 u80 80)⟩,⟨Z1460,(R Z5122 u112 112),Z1460,Z1460⟩,⟨(R u45 Z2339 45),(R Z5726 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3427,Z6542,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38231 ok38231)
