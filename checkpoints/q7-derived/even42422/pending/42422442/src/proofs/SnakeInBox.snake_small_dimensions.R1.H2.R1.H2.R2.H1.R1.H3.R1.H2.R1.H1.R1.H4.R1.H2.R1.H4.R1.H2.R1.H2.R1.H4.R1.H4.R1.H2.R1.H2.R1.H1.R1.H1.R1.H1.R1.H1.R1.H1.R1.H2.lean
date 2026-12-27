import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29658 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 8855211861385427648542) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144912193109417990) (lf 1130522266879852612) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 9002947938064399990804) (lf 1613893) (lf 1613893)) (node (lf 62129856946281) (lf 8560226106682844512324) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3020038157) (lf 138550545711156) (lf 3020038157) (lf 3020038157)) (node (lf 61026049777679) (lf 101164197019656) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 13153894448) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1112522164304265398) (lf 9445804950002544263272) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7748434236364146507923) (lf 1130493675819008012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 8707800026287440527368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 9445480653445977653284) (lf 1810587) (lf 1810587)) (lf 3457327)) (node (node (lf 48929945329673) (lf 16846028880) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 108861181181966) (lf 1564851) (lf 1564851)) (node (lf 16443547813) (lf 1062957271447273520) (lf 16443547813) (lf 16443547813)) (lf 7084261372214724771856))) (node (node (node (lf 10000375941) (lf 116558836432926) (lf 10000375941) (lf 10000375941)) (node (lf 3825524745) (lf 1130538759688732742) (lf 3825524745) (lf 3825524745)) (node (lf 5436399685) (lf 6789140491931134230550) (lf 5436399685) (lf 5436399685)) (node (lf 111225898279995991998988336) (lf 8781713136357328388164) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1171471) (lf 117660629778496) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 9002749773083725561864) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 130854232637496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445872513900345000124)) (node (node (lf 99516071190661) (lf 10403037198) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091735) (lf 9445804897225986129928) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389369885) (lf 9002893903664964468772) (lf 8389369885) (lf 8389369885)) (lf 3424597)) (node (node (lf 119309428007049) (lf 828752501791981604) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074909) (lf 9445480641351349747726) (lf 4094074909) (lf 4094074909)) (node (lf 15503777959) (lf 1108004263508508720) (lf 15503777959) (lf 15503777959)) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 1409068) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 6789032397843495747592) (lf 11611234443) (lf 11611234443)) (node (lf 7047159889) (lf 9076626829067826954262) (lf 7047159889) (lf 7047159889)) (node (lf 7986913395) (lf 8707908146763358076998) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 698134917183275016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583834161) (lf 1062924286098276360) (lf 7583834161) (lf 7583834161)) (node (lf 135804250415303) (lf 130855172161606) (lf 135804250415303) (lf 135804250415303)) (lf 3187075)) (node (node (lf 47832447000599) (lf 10403086356) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 130851279847436) (lf 1515577) (lf 1515577)) (node (lf 17248805073) (lf 1098969576328527910) (lf 17248805073) (lf 17248805073)) (lf 3277173)) (node (node (lf 10478164998020038606868) (lf 1130522264866586662) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 9445804900524521013262) (lf 4362592311) (lf 4362592311)) (node (lf 9224444023324234301610) (lf 9002893914660080746552) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 7084360455804573614104))) (node (node (node (lf 684626317392527492) (lf 1425454) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739125925) (lf 81372987424776) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965201) (lf 118758262374436) (lf 7583965201) (lf 7583965201)) (node (lf 139104664461493) (lf 9076843033735778336848) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114908697059469) (lf 1130517864806744072) (lf 114908697059469) (lf 114908697059469)) (node (lf 93089501971846011145191444) (lf 8560172030501967134728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106603545) (lf 129757942218856) (lf 48934106603545) (lf 48934106603545)) (lf 3473693)) (node (node (lf 118209782210711) (lf 1130531059885998102) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897460) (lf 7969876222341210996748) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990887) (lf 9003056034351061729318) (lf 1990887) (lf 1990887)) (lf 3506559)) (node (node (lf 999886538786652302) (lf 135250333057072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 134150351650836) (lf 1581121) (lf 1581121)) (node (lf 1135039063399416036) (lf 8707908139066776682552) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 98966515908636)))) (node (node (node (node (lf 1138823) (lf 7084333437505344225310) (lf 1138823) (lf 1138823)) (node (lf 100067236438150) (lf 1130534361507938372) (lf 100067236438150) (lf 100067236438150)) (node (lf 14228693124) (lf 10066722838) (lf 14228693124) (lf 14228693124)) (node (lf 70926084202601) (lf 9076734940747651481668) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 95117487743115) (lf 117659958689846) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 118756383326216) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530389) (lf 15570108464) (lf 119311307530389) (lf 119311307530389)) (lf 2056427)) (node (node (lf 46732801155093) (lf 882790748511567884) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 9445669789237164769288) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 1044925280483147812) (lf 1826971) (lf 1826971)) (lf 3391803)) (node (node (lf 10330573028832560988180) (lf 15838961772) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 129751902421006) (lf 1466539) (lf 1466539)) (node (lf 7986864231) (lf 936857579513495600) (lf 7986864231) (lf 7986864231)) (lf 7084324422609508073488))) (node (node (node (lf 13221666949) (lf 138549069316126) (lf 13221666949) (lf 13221666949)) (node (lf 3288637449) (lf 1130531063778312272) (lf 3288637449) (lf 3288637449)) (node (lf 5973352519) (lf 9076536757075279380502) (lf 5973352519) (lf 5973352519)) (node (lf 141303419363561) (lf 8560226107782356140102) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87420906365067) (lf 131955623329876) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 7231871349203642138632) (lf 3288719377) (lf 3288719377)) (node (lf 9003002017000365523092) (lf 114362363281476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1720445434319323198)) (node (node (lf 117108525670533) (lf 137998239137806) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 7969633027961332547596) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353237) (lf 8707836070477622345764) (lf 16980353237) (lf 16980353237)) (lf 3514795)) (node (node (lf 7969822186296669536392) (lf 1062939682415673380) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107741) (lf 1044913185855242254) (lf 8389107741) (lf 8389107741)) (node (lf 131957033582820) (lf 1099005860212703280) (lf 131957033582820) (lf 131957033582820)) (lf 7822284257551779889168))) (node (node (node (lf 11208417415) (lf 138550008840236) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981860438154) (lf 7969624018563054534664) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772246155) (lf 9076689879462610255894) (lf 15772246155) (lf 15772246155)) (node (lf 16577880275) (lf 9445777909713082318918) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898509) (lf 10402988040) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405043) (lf 1152996279987863560) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 127557308317776) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 118207768879251) (lf 1044920335634071572) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 7305649320498383061004) (lf 4362543159) (lf 4362543159)) (node (lf 17248755921) (lf 7305739406784581795878) (lf 17248755921) (lf 17248755921)) (lf 3375485)) (node (node (lf 846763051944411276) (lf 1107976778201088038) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 6789077440436839301140) (lf 4228309023) (lf 4228309023)) (node (lf 8389533805) (lf 8560181064089500958776) (lf 8389533805) (lf 8389533805)) (lf 105563317338136))) (node (node (node (lf 83572548509828) (lf 117659421818926) (lf 83572548509828) (lf 83572548509828)) (node (lf 130303739076749) (lf 7674512142180183867400) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 134151425392676) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980596) (lf 9076870055333542608976) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 936828446616682632) (lf 1130533257969762312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025331) (lf 9076680864566774104072) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564384981) (lf 140753058660456) (lf 14564384981) (lf 14564384981)) (lf 3408159)) (node (node (lf 7896026205551489900690) (lf 11007123492) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105565532881048) (lf 8707754992490189996044) (lf 105565532881048) (lf 105565532881048)) (node (lf 7852630117) (lf 9076897053841562697766) (lf 7852630117) (lf 7852630117)) (lf 7822104113566684741648)) (node (node (lf 1351717) (lf 1130512370469748792) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705601592) (lf 1153002877057630228) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1135037413930598572) (lf 8781713129760258621496) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 7822284264148849655836)))) (node (node (node (node (lf 1089541) (lf 98966650126366) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 1130517868967493702) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 114359276273686) (lf 1630279) (lf 1630279)) (node (lf 62129856716849) (lf 9002983993249698086980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293082253) (lf 8855401025763917086774) (lf 95118293082253) (lf 95118293082253)) (node (lf 131404458745999) (lf 134149546344456) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007239381) (lf 16509747248) (lf 134705007239381) (lf 134705007239381)) (lf 14020102025498287898684)) (node (node (lf 99516071190675) (lf 936833944040112140) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 9445705818034183798792) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 1153011673150652452) (lf 2056395) (lf 2056395)) (lf 3408193)) (node (node (lf 101715094462613) (lf 16375832692) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 140747018862606) (lf 2056363) (lf 2056363)) (node (lf 16577798375) (lf 1071965570347876400) (lf 16577798375) (lf 16577798375)) (lf 94567664025616))) (node (node (node (lf 4764803079) (lf 95669054717996) (lf 4764803079) (lf 4764803079)) (node (lf 7046733833) (lf 1130533263338471512) (lf 7046733833) (lf 7046733833)) (node (lf 5973270537) (lf 882787994900496406) (lf 5973270537) (lf 5973270537)) (node (lf 132507057856721) (lf 9076734941847163109446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96217938927759) (lf 1966192) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695688721) (lf 9002758780282980319240) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 130855037943876) (lf 48934106488855) (lf 48934106488855)) (lf 8658067569)) (node (node (lf 7822122132367603810436) (lf 972862741193359374) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322647) (lf 91268860657676) (lf 135802505322647) (lf 135802505322647)) (node (lf 778327) (lf 9445777891021384646692) (lf 778327) (lf 778327)) (lf 3342691)) (node (node (lf 253979) (lf 1107975678689460260) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 7969876223440722624526) (lf 16980123837) (lf 16980123837)) (node (lf 16108036326) (lf 1099008059235991600) (lf 16108036326) (lf 16108036326)) (lf 1179664))) (node (node (node (lf 1122313) (lf 100067235512366) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 78074452492296) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436383245) (lf 9076843001849941131286) (lf 5436383245) (lf 5436383245)) (node (lf 2007157) (lf 8560262142076933308496) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 1130494775062216712) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308953267) (lf 7969822176946659196936) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 135253889826896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408145)) (node (node (lf 100615582834823) (lf 738675561106538518) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 936825693676109836) (lf 35737953542169) (lf 35737953542169)) (node (lf 140752388325584) (lf 9002839861568947552294) (lf 140752388325584) (lf 140752388325584)) (lf 3473789)) (node (node (lf 8117414155484147122316) (lf 108862053597232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516127) (lf 9932505108) (lf 516127) (lf 516127)) (node (lf 8389500973) (lf 8707800052675719594040) (lf 8389500973) (lf 8389500973)) (lf 131951596797976))) (node (node (node (lf 13624254603) (lf 100067638165556) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 82472499068936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 101166210285606) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 9003056061838852423768) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1107970729612066824) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 8560181037701221892104) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311374647448) (lf 134156391448686) (lf 119311374647448) (lf 119311374647448)) (lf 3178789)) (node (node (lf 1253401) (lf 1269808) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 8707836057283482812428) (lf 516139) (lf 516139)) (node (lf 15906709733) (lf 1044936275599491120) (lf 15906709733) (lf 15906709733)) (lf 6641530507245635469328)) (node (node (lf 125906229502117) (lf 1130531062167699512) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 7305793440084505690132) (lf 141300197744825) (lf 141300197744825)) (node (lf 13503521126143666995246) (lf 7969885260326791331908) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 1277980)))) (node (node (node (node (lf 9463472261) (lf 116558836432926) (lf 9463472261) (lf 9463472261)) (node (lf 7046750245) (lf 1130531063107223622) (lf 7046750245) (lf 7046750245)) (node (lf 14362927238) (lf 130851950936086) (lf 14362927238) (lf 14362927238)) (node (lf 70926084186161) (lf 8781695121958818873412) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 774698310208405636) (lf 131954281152576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260750) (lf 738665108900970504) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 114361557975096) (lf 134704738771093) (lf 134704738771093)) (lf 141304224653533)) (node (node (lf 117110136283283) (lf 1062934733606715404) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 9076842994153359736840) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 8707691955289546227748) (lf 8389369941) (lf 8389369941)) (lf 3293511)) (node (node (lf 119309428007063) (lf 17181925504) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575917) (lf 7305649321597894688782) (lf 4362575917) (lf 4362575917)) (node (lf 16040911047) (lf 1071971067906097200) (lf 16040911047) (lf 16040911047)) (lf 7822203192758487072784))) (node (node (node (lf 4765048839) (lf 9297969755648862617644) (lf 4765048839) (lf 4765048839)) (node (lf 7046897673) (lf 5239505895649074839560) (lf 7046897673) (lf 7046897673)) (node (lf 5436383241) (lf 7231952421693516349462) (lf 5436383241) (lf 5436383241)) (node (lf 1085498367919587536) (lf 8781623065464292442182) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 711647915559436422) (lf 138552693194836) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416605713) (lf 891787497708060680) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804250415315) (lf 114362497499206) (lf 135804250415315) (lf 135804250415315)) (lf 141304224686273)) (node (node (lf 7822230220957885309060) (lf 1130534357884059662) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 114358605185036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826975) (lf 882796790993518630) (lf 1826975) (lf 1826975)) (lf 3342703)) (node (node (lf 1269899) (lf 1130511269750145062) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 8781541969884674048014) (lf 12684992669) (lf 12684992669)) (node (lf 15906726091) (lf 1153056753127964720) (lf 15906726091) (lf 15906726091)) (lf 131951059927056))) (node (node (node (lf 204809) (lf 105564793733166) (lf 204809) (lf 204809)) (node (lf 90673421238059478307651596) (lf 7231763262812585050120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 101166076067876) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 9445705857616602398800) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389073414974177288) (lf 882790748243132424) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 9445561702846107680776) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 130856380121176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424537)) (node (node (lf 118208171532435) (lf 891797948437413910) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 1098955282677366796) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892581) (lf 8560226090190170095654) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 10551960982613777399830) (lf 127553751547952) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 118757188632596) (lf 12819292335) (lf 12819292335)) (node (lf 139104396091621) (lf 9445669815625443835960) (lf 139104396091621) (lf 139104396091621)) (lf 94568469331996))) (node (node (node (lf 7453250302387237781643) (lf 116560312827956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 9445408580458776805384) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972254741) (lf 127554489745446) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805189939383) (lf 9076897081329353392216) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14161191059) (lf 698139315498287116) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 9076689871766028861448) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 6789149506826970382372) (lf 1827037) (lf 1827037)) (lf 3326247)) (node (node (lf 31337759301641) (lf 13154607172) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 91268994875406) (lf 1548467) (lf 1548467)) (node (lf 16443613413) (lf 891820483057057840) (lf 16443613413) (lf 16443613413)) (lf 85771570872336)) (node (node (lf 125355869642884) (lf 1130512371275055172) (lf 125355869642884) (lf 125355869642884)) (node (lf 1153027620231151800) (lf 7674737328758622568468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957436268718) (lf 9002902928456405270596) (lf 131957436268718) (lf 131957436268718)) (lf 131951865233436))))) (node (node (node (node (node (lf 1106053) (lf 94568603549726) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 1044942876092203076) (lf 100617059360903) (lf 100617059360903)) (node (lf 696389) (lf 8560262109091584475156) (lf 696389) (lf 696389)) (node (lf 70926084202605) (lf 8707800059272789360708) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1946263557) (lf 105565330604086) (lf 1946263557) (lf 1946263557)) (node (lf 91277957943850287122169894) (lf 107761266884616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632852) (lf 13288128560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805122822326) (lf 9445831971600308535400) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1220629) (lf 747682759690207244) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 8781587002582412951560) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 828752495148138532) (lf 1827027) (lf 1827027)) (lf 3424565)) (node (node (lf 48932092846101) (lf 14496784472) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 114358739402766) (lf 1564843) (lf 1564843)) (node (lf 15369543845) (lf 1071964470836232240) (lf 15369543845) (lf 15369543845)) (lf 86871082516496))) (node (node (node (lf 11074117765) (lf 117658348077086) (lf 11074117765) (lf 11074117765)) (node (lf 7046897703) (lf 1153059506604736582) (lf 7046897703) (lf 7046897703)) (node (lf 5973270597) (lf 7231862349700968775702) (lf 5973270597) (lf 5973270597)) (node (lf 132507192107241) (lf 9003074065242245660740) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25840603766799) (lf 131954281152576) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 9445471630853560107016) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117540287063797563540) (lf 134152767569976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445872513899808129212)) (node (node (lf 117108257235077) (lf 16845488142) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505339063) (lf 78074720927756) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810645) (lf 8560181053094384680996) (lf 1810645) (lf 1810645)) (lf 3211609)) (node (node (lf 828746454143238280) (lf 1130504672546062372) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107765) (lf 882783596853985294) (lf 8389107765) (lf 8389107765)) (node (lf 9076870068535266164902) (lf 1153040260453302320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 7822230214356251344912))) (node (node (node (lf 10134610055) (lf 116559775957036) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 7231754255613330292744) (lf 15772000427) (lf 15772000427)) (node (lf 5973352457) (lf 9445561710542689075222) (lf 5973352457) (lf 5973352457)) (node (lf 16577896691) (lf 8781695123058330501190) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 1130480481410842632) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 1071931485487235080) (lf 7583703057) (lf 7583703057)) (node (lf 119311441649815) (lf 135253218738246) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 47832447049751) (lf 1130493676355878932) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 134149814779916) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832836817) (lf 1107976775717486630) (lf 14832836817) (lf 14832836817)) (lf 3252619)) (node (node (lf 10478164998020038606860) (lf 1044926383417786406) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 9076897040647423164430) (lf 4362592303) (lf 4362592303)) (node (lf 1941613) (lf 9445615772429915291704) (lf 1941613) (lf 1941613)) (lf 98966247473176))) (node (node (node (lf 79174032212100) (lf 138550143057966) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125901) (lf 6789068426640514777096) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174948497) (lf 127554355527716) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 9445777915210640457808) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059465) (lf 1130522262853320712) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 8707745983091911983112) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401625) (lf 130857453863016) (lf 5973401625) (lf 5973401625)) (lf 3490077)) (node (node (lf 118209782145159) (lf 1071941933532561430) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 8560172032700990390284) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990891) (lf 9445777892120896274470) (lf 1990891) (lf 1990891)) (lf 3539327)) (node (node (lf 999903581552459926) (lf 140747891277872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862534705) (lf 140747421515796) (lf 70922862534705) (lf 70922862534705)) (node (lf 9298240007368016167084) (lf 8781695115361749106744) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 95668115193886) (lf 1204359) (lf 1204359)) (node (lf 126456052433063) (lf 1130538759554515012) (lf 126456052433063) (lf 126456052433063)) (node (lf 15302434948) (lf 101165136543766) (lf 15302434948) (lf 15302434948)) (node (lf 62129856913489) (lf 9445669822222513602628) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293049483) (lf 1490998) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015105872015) (lf 127552476479496) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470319301) (lf 15838576688) (lf 134704470319301) (lf 134704470319301)) (lf 2072701)) (node (node (lf 46732801187861) (lf 1130511268005314572) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 8560262102494514708488) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 1062939679261065252) (lf 1728715) (lf 1728715)) (lf 3522875)) (node (node (lf 10330573028832560988168) (lf 16846258284) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 130851414065166) (lf 1466523) (lf 1466523)) (node (lf 7986798631) (lf 972886377069330480) (lf 7986798631) (lf 7986798631)) (lf 94567664025616))) (node (node (node (lf 13221798021) (lf 7084333445201925619756) (lf 13221798021) (lf 13221798021)) (node (lf 7046832165) (lf 1071971070926241872) (lf 7046832165) (lf 7046832165)) (node (lf 7047094343) (lf 747680004737122326) (lf 7047094343) (lf 7047094343)) (node (lf 132507192074449) (lf 8707800060372300988486) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96216999387275) (lf 1736788) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703087) (lf 7674593206973476683784) (lf 7583703087) (lf 7583703087)) (node (lf 9003002018649834291348) (lf 118760409858116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1720445433782452286)) (node (node (lf 117110136348821) (lf 882790748645785614) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418983) (lf 8559928838321111941132) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832803997) (lf 8707908128071660404772) (lf 14832803997) (lf 14832803997)) (lf 3162467)) (node (node (lf 972878684850667656) (lf 1130533259848810532) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559221) (lf 1071934784022118414) (lf 12953559221) (lf 12953559221)) (node (lf 131957033582820) (lf 1108013059601662000) (lf 131957033582820) (lf 131957033582820)) (lf 8855301925681393827856))) (node (node (node (lf 13355901063) (lf 98967723868206) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 8559919828922833928200) (lf 59926403964941) (lf 59926403964941)) (node (lf 15705137290) (lf 7969930271034297679894) (lf 15705137290) (lf 15705137290)) (node (lf 16577880243) (lf 8781713137456840015942) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854089) (lf 16845438984) (lf 26939175854089) (lf 26939175854089)) (node (lf 12148170899) (lf 7231952413996934955016) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164759) (lf 129756331606096) (lf 135804116164759) (lf 135804116164759)) (lf 3244303)) (node (node (lf 87421443301511) (lf 1130537656821645332) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 7969732107153134878732) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153043565163249872) (lf 7674674288259443916838) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3391869)) (node (node (lf 990878240020267148) (lf 1153012774474874918) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516151) (lf 7969669061156398088212) (lf 516151) (lf 516151)) (node (lf 68727060930605) (lf 9076689898154307928120) (lf 68727060930605) (lf 68727060930605)) (lf 1245208))) (node (node (node (lf 1006739467) (lf 131953073193006) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 7969660047360073564168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 135250937036836) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513849524) (lf 9076897076931306881104) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 114358941237388) (lf 1071941932593037320) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322573477) (lf 9445615746041636225032) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441764505) (lf 130857722298476) (lf 119311441764505) (lf 119311441764505)) (lf 3440927)) (node (node (lf 7896026202252887867526) (lf 16845668388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516157) (lf 8707800028486463782924) (lf 516157) (lf 516157)) (node (lf 7315693605) (lf 882806686598234160) (lf 7315693605) (lf 7315693605)) (lf 83572547584016)) (node (node (lf 3557138469) (lf 1130517868027969592) (lf 3557138469) (lf 3557138469)) (node (lf 11806492703664705601584) (lf 7674674278363839266836) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1135039063399366828) (lf 9076897063737167347768) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 8855301932278463594524)))) (node (node (node (node (lf 872488965) (lf 8855256897381701435422) (lf 872488965) (lf 872488965)) (node (lf 3288653861) (lf 972886381565771846) (lf 3288653861) (lf 3288653861)) (node (lf 1468229559387742214) (lf 118757322850326) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 70926084186217) (lf 9076770969544670511172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780147877691534) (lf 135249057988616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510599237781) (lf 17180917808) (lf 121510599237781) (lf 121510599237781)) (lf 14020088509751603462204)) (node (node (lf 117108257235091) (lf 1130517865075179532) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 8707908112678497615880) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 7305739405685070168100) (lf 1663131) (lf 1663131)) (lf 3522881)) (node (node (lf 119307280507029) (lf 16846323828) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056347) (lf 6125057700878335901710) (lf 2056347) (lf 2056347)) (node (lf 15638257863) (lf 1153030364848504880) (lf 15638257863) (lf 15638257863)) (lf 9297933711458680799248))) (node (node (node (lf 1543626759) (lf 7822230229749414133804) (lf 1543626759) (lf 1543626759)) (node (lf 3825606665) (lf 1130533264412213352) (lf 3825606665) (lf 3825606665)) (node (lf 7047012361) (lf 972859988790083606) (lf 7047012361) (lf 7047012361)) (node (lf 141303419347153) (lf 9445669823322025230406) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 96217938911371) (lf 138554572243056) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477613) (lf 9445480638052814864392) (lf 4362477613) (lf 4362477613)) (node (lf 65426915254295) (lf 134153572876356) (lf 65426915254295) (lf 65426915254295)) (lf 8658067521)) (node (node (lf 7822230220957885309074) (lf 1044920335231418382) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 9395634188) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054815) (lf 8781713118765142343716) (lf 6376054815) (lf 6376054815)) (lf 3211631)) (node (node (lf 1286299) (lf 1153011674963247140) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 8560172033800502018062) (lf 12685058221) (lf 12685058221)) (node (lf 16108036324) (lf 1153051255569743920) (lf 16108036324) (lf 16108036324)) (lf 138548129792016))) (node (node (node (lf 1677860873) (lf 105564793733166) (lf 1677860873) (lf 1677860873)) (node (lf 59926403915789) (lf 6051171642093026263048) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315529741) (lf 9076897045045469675542) (lf 7315529741) (lf 7315529741)) (node (lf 68727329415253) (lf 8781623070961850581072) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44531361882121) (lf 85221278351368) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308920467) (lf 8560117987306438590472) (lf 16308920467) (lf 16308920467)) (node (lf 8191327264458147414166) (lf 140751448047696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457297)) (node (node (lf 118207768879239) (lf 747682760361295894) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 972854491231944716) (lf 3825639449) (lf 3825639449)) (node (lf 140752388292816) (lf 7674728331454972461094) (lf 140752388292816) (lf 140752388292816)) (lf 3506557)) (node (node (lf 1302559) (lf 138001997414448) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 101165002326036) (lf 12953575607) (lf 12953575607)) (node (lf 139104396091627) (lf 8781587028970692018232) (lf 139104396091627) (lf 139104396091627)) (lf 138548666662936))) (node (node (node (lf 11476787339) (lf 7822284277342989189172) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 6789077433839769534472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 107763280150566) (lf 16309182611) (lf 16309182611)) (node (lf 7986798679) (lf 9076843038133824847960) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1130538755527983112) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 8707754990291166740488) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 135255903092846) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 13745439023113) (lf 2056240) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 82472901722126) (lf 417835) (lf 417835)) (node (lf 16443580645) (lf 1062950674377408560) (lf 16443580645) (lf 16443580645)) (lf 6715317483540607893520)) (node (node (lf 125906229436549) (lf 1130537659237564472) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728441) (lf 7674728321559367811092) (lf 141300197728441) (lf 141300197728441)) (node (lf 132507192090799) (lf 8560181070686570725444) (lf 132507192090799) (lf 132507192090799)) (lf 8855392004271011168284)))) (node (node (node (node (lf 10000343173) (lf 131951999451166) (lf 10000343173) (lf 10000343173)) (node (lf 3825606695) (lf 1071965573368102982) (lf 3825606695) (lf 3825606695)) (node (lf 15436669062) (lf 134150485868566) (lf 15436669062) (lf 15436669062)) (node (lf 62129722499121) (lf 9003056050843736145988) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 774704907479523466) (lf 1572928) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664227982) (lf 6789140484234552836104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206597) (lf 118759604551736) (lf 134705007206597) (lf 134705007206597)) (lf 139104664527037)) (node (node (lf 86321931657349) (lf 1130533258238197772) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 9445777875628221857800) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 9002839860469435924516) (lf 6241820701) (lf 6241820701)) (lf 3391821)) (node (node (lf 101715094446217) (lf 747687708499165220) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575901) (lf 8560027918612425900046) (lf 4362575901) (lf 4362575901)) (node (lf 16040911015) (lf 1107999865461932080) (lf 16040911015) (lf 16040911015)) (lf 8855220860888101011472))) (node (node (node (lf 9597689991) (lf 8855301941074556616748) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 5460866824533992112136) (lf 1400875) (lf 1400875)) (node (lf 7047159877) (lf 7305739397988488773654) (lf 7047159877) (lf 7047159877)) (node (lf 1153054011731837136) (lf 9002983994349209714758) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 783705509597364358) (lf 131955757547606) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62126769446957) (lf 936823494652854280) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748119) (lf 118760544075846) (lf 119311441748119) (lf 119311441748119)) (lf 17249050817)) (node (node (lf 1237015) (lf 1107970730014720014) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 118756651761676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967038111) (lf 936839987327270950) (lf 14967038111) (lf 14967038111)) (lf 3375473)) (node (node (lf 1286173) (lf 1130512369261789222) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 7969930266636251168782) (lf 16980091053) (lf 16980091053)) (node (lf 15906726059) (lf 7305793459875714990136) (lf 15906726059) (lf 15906726059)) (lf 9298239956233342550032))) (node (node (node (lf 84122371432583) (lf 116559910174766) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238057828838834188) (lf 7969633025762309292040) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 925777) (lf 107763145932836) (lf 925777) (lf 925777)) (node (lf 139104664576181) (lf 8707908152260916215888) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035389090457605750796) (lf 1130511267736879112) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864357) (lf 7305793433487435923464) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 134154915053656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375389)) (node (node (lf 118209782145171) (lf 1130512368188047382) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 1107962482066325516) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925349) (lf 8707800042780114944038) (lf 1925349) (lf 1925349)) (lf 3408255)) (node (node (lf 10551960982613777399822) (lf 138004279394352) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 127553281785876) (lf 12819292319) (lf 12819292319)) (node (lf 132507057823917) (lf 8560262128882793775160) (lf 132507057823917) (lf 132507057823917)) (lf 95667980976156))) (node (node (node (lf 1155085) (lf 117659824472116) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 90169080578056) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610133) (lf 130853024677926) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805928259798) (lf 8781713156148537688168) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12013723795) (lf 10403020812) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9445624753240890982408) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 8560036937906308562980) (lf 1810643) (lf 1810643)) (lf 3391789)) (node (node (lf 48929945346057) (lf 16845930564) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 9529851918) (lf 1548459) (lf 1548459)) (node (lf 15906676933) (lf 936856480001851440) (lf 15906676933) (lf 15906676933)) (lf 6346391609265000529936)) (node (node (lf 125356406513796) (lf 936856485035114564) (lf 125356406513796) (lf 125356406513796)) (node (lf 140750441922748) (lf 7969885233938512265236) (lf 140750441922748) (lf 140750441922748)) (node (lf 131957436235950) (lf 9076689904751377694788) (lf 131957436235950) (lf 131957436235950)) (lf 138548935098396))))) (node (node (node (node (node (lf 1138821) (lf 9297933719155262193694) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1130531062973005892) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182341) (lf 9445705824631253565460) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856946257) (lf 8781587035567761784900) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3020136461) (lf 7822284278442500816950) (lf 3020136461) (lf 3020136461)) (node (lf 96218744414351) (lf 108860778528776) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530437) (lf 13959299120) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072827) (lf 9445804952201567518828) (lf 2072827) (lf 2072827))) (node (node (lf 29139004497941) (lf 137998104920076) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 9002947931467330224136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 891802890870849572) (lf 1827019) (lf 1827019)) (lf 3424567)) (node (node (lf 48932092846089) (lf 15570526312) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 118756785979406) (lf 1564827) (lf 1564827)) (node (lf 9003074085041038983332) (lf 1098986069003108400) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 6420241635954756255760))) (node (node (node (lf 13221601413) (lf 131951999451166) (lf 13221601413) (lf 13221601413)) (node (lf 7046750217) (lf 1130522267685158992) (lf 7046750217) (lf 7046750217)) (node (lf 7047012421) (lf 7305649325995941199894) (lf 7047012421) (lf 7047012421)) (node (lf 141303419363565) (lf 9445804930211334963268) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961448974183116652550) (lf 9298239982621621616704) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 747672308155727880) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406036) (lf 135252279214136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9335178535360133824700)) (node (node (lf 117110136316053) (lf 747682759824424974) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 639588116121894924) (lf 101717107859607) (lf 101717107859607)) (node (lf 2072797) (lf 8707755005684329529380) (lf 2072797) (lf 2072797)) (lf 3391835)) (node (node (lf 972861642219094152) (lf 882795697320525860) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 891790796242944014) (lf 4094009373) (lf 4094009373)) (node (lf 1908841) (lf 1062977062656868400) (lf 1908841) (lf 1908841)) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 117659287601196) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 7305541231908302716936) (lf 11745452171) (lf 11745452171)) (node (lf 7047094281) (lf 9076680872263355498518) (lf 7047094281) (lf 7047094281)) (node (lf 16443662547) (lf 9003056051943247773766) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 1130481580922486792) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446929) (lf 1098953083654111240) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804250415255) (lf 140750776959046) (lf 135804250415255) (lf 135804250415255)) (lf 3260675)) (node (node (lf 87421443301523) (lf 1130504671472320532) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655861) (lf 135249326424076) (lf 3825655861) (lf 3825655861)) (node (lf 17248788697) (lf 1153012772662280230) (lf 17248788697) (lf 17248788697)) (lf 3449251)) (node (node (lf 85837127663780156267462668) (lf 1130531060959739942) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 82473304375316) (lf 4362592287) (lf 4362592287)) (node (lf 8389501035) (lf 7674737348549831868472) (lf 8389501035) (lf 8389501035)) (lf 100065759117336))) (node (node (node (lf 83572078723204) (lf 8855392014166615818286) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915460010125) (lf 7231790284410349322248) (lf 103915460010125) (lf 103915460010125)) (node (lf 16107839632) (lf 129753378816036) (lf 16107839632) (lf 16107839632)) (node (lf 134705544077493) (lf 8781713142954398154832) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114908697043081) (lf 1044920334828765192) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973740197) (lf 8781532959386884407304) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385241) (lf 134155988795496) (lf 5973385241) (lf 5973385241)) (lf 3522845)) (node (node (lf 6715326495144419672198) (lf 1098963531296833558) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717040857240) (lf 7969885229540465754124) (lf 101717040857240) (lf 101717040857240)) (node (lf 133056612319460) (lf 9076870032243798425638) (lf 133056612319460) (lf 133056612319460)) (lf 5756068777307456864272)) (node (node (lf 999903581552459918) (lf 882806692436803640) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568176) (lf 9002758786880050085908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1080994218402152620) (lf 9003056044246666379320) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 95668115193886) (lf 1204363) (lf 1204363)) (node (lf 126455515504774) (lf 1153059506470518852) (lf 126455515504774) (lf 126455515504774)) (node (lf 125358554259588) (lf 107762206408726) (lf 125358554259588) (lf 125358554259588)) (node (lf 62129856913457) (lf 8560262135479863541828) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321394720901) (lf 138550679928886) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458746023) (lf 129751499767816) (lf 131404458746023) (lf 131404458746023)) (node (lf 117112149942421) (lf 15972810800) (lf 117112149942421) (lf 117112149942421)) (lf 70926889558125)) (node (node (lf 83418980840614172431630340) (lf 891797947766325260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 8707836055084459556872) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 1071946878650023972) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 10330573028832560971784) (lf 15973179502) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 134149948997646) (lf 2056371) (lf 2056371)) (node (lf 6912794663) (lf 1044943972181000240) (lf 6912794663) (lf 6912794663)) (lf 7822194185559232315408))) (node (node (node (lf 7231862348606289805445) (lf 95669054717996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825508361) (lf 1044953871208480856) (lf 3825508361) (lf 3825508361)) (node (lf 5436399625) (lf 6789149499130388987926) (lf 5436399625) (lf 5436399625)) (node (lf 141303419363537) (lf 8781587036667273412678) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 87420906365063) (lf 131955757547606) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622097) (lf 8560036922513145774088) (lf 35737416622097) (lf 35737416622097)) (node (lf 1761367) (lf 127556503011396) (lf 1761367) (lf 1761367)) (lf 1720439936224313406)) (node (node (lf 117110136283269) (lf 891797947900542990) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 82472767504396) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353181) (lf 8781695104366632828964) (lf 16980353181) (lf 16980353181)) (lf 3195235)) (node (node (lf 972878684850651272) (lf 1071946881670430756) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559213) (lf 1152999578522746894) (lf 12953559213) (lf 12953559213)) (node (lf 131957033582820) (lf 1153049056546455600) (lf 131957033582820) (lf 131957033582820)) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 100067235512366) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 8781280757807751200776) (lf 26941055082509) (lf 26941055082509)) (node (lf 5033730061) (lf 9076734915458884042774) (lf 5033730061) (lf 5033730061)) (node (lf 16309182643) (lf 9445804931310846591046) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 738675560167014408) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 7305739390291907379208) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 130855843250256) (lf 135804653068487) (lf 135804653068487)) (lf 3326223)) (node (node (lf 100615985504407) (lf 10403102742) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 828739301008605196) (lf 3825655833) (lf 3825655833)) (node (lf 122060556402896) (lf 7969822193439333613606) (lf 122060556402896) (lf 122060556402896)) (lf 3416479)) (node (node (lf 990895282651873428) (lf 101165472088112) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 90169885884436) (lf 4228243487) (lf 4228243487)) (node (lf 7584194605) (lf 9445624779629170049080) (lf 7584194605) (lf 7584194605)) (lf 116558433779736))) (node (node (node (lf 9597722763) (lf 138550143057966) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 8559955857719852957704) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 140748495257636) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 8707908156658962727000) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114358941237384) (lf 1130534357481406472) (lf 114358941237384) (lf 114358941237384)) (node (lf 103916265447589) (lf 7674737322161552801800) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 135255768875116) (lf 14564384921) (lf 14564384921)) (lf 3473695)) (node (node (lf 7896026205551489900678) (lf 11141341222) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 9002947933666353479692) (lf 499755) (lf 499755)) (node (lf 7852564517) (lf 891813885987192880) (lf 7852564517) (lf 7852564517)) (lf 5829873768000938803216)) (node (node (lf 10773348927599370608644) (lf 1130522266074546232) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11806492703664705568816) (lf 7969822183543728963604) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1957999) (lf 9445831945212029468728) (lf 1957999) (lf 1957999)) (lf 105563585773596)))) (node (node (node (node (lf 1409392645) (lf 100066161770526) (lf 1409392645) (lf 1409392645)) (node (lf 3825524773) (lf 1130522267014070342) (lf 3825524773) (lf 3825524773)) (node (lf 127008023044231) (lf 127553416003606) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722695761) (lf 9445705851019532632132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6346382602072256233604) (lf 131953610063926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 140746616209416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 107764488110136) (lf 134704738771141) (lf 134704738771141)) (lf 141304224719085)) (node (node (lf 99516339626131) (lf 1044920335097200652) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 8781695088973470040072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956932425629850) (lf 7969822192339821985828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 101715094462601) (lf 16510050422) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 738668407435853838) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638257831) (lf 1044949469739221040) (lf 15638257831) (lf 15638257831)) (lf 7084333429808762830864))) (node (node (node (lf 2617368583) (lf 8855247897879028072492) (lf 2617368583) (lf 2617368583)) (node (lf 7046897713) (lf 1071984265065775208) (lf 7046897713) (lf 7046897713)) (node (lf 5973352517) (lf 1107967979624464406) (lf 5973352517) (lf 5973352517)) (node (lf 141303419314385) (lf 8560262136579375169606) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 96217938911367) (lf 2064508) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288702993) (lf 828737101985349640) (lf 3288702993) (lf 3288702993)) (node (lf 65426780905495) (lf 135253084520516) (lf 65426780905495) (lf 65426780905495)) (lf 8657969217)) (node (node (lf 7822230218758660702340) (lf 1130531059349127182) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 101164465455116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778271) (lf 9076897052742051069988) (lf 778271) (lf 778271)) (lf 3244399)) (node (node (lf 1302683) (lf 91269867372582) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 7674737325460087685134) (lf 12685058205) (lf 12685058205)) (node (lf 7449976939) (lf 1108016358136594480) (lf 7449976939) (lf 7449976939)) (lf 116557896908816))) (node (node (node (lf 1677860873) (lf 7822284274044454305838) (lf 1677860873) (lf 1677860873)) (node (lf 90673421238059478307651620) (lf 6124958618387998687240) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7315431437) (lf 91270471270436) (lf 7315431437) (lf 7315431437)) (node (lf 68727329300565) (lf 9002983999846767853648) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 44533509398541) (lf 137997836484616) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089971177462849682) (lf 9002839845076273135624) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9076798002144061571222) (lf 127557845188696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277077)) (node (node (lf 118209782161559) (lf 85222217875478) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543129) (lf 1044912086343614476) (lf 4362543129) (lf 4362543129)) (node (lf 140752254075088) (lf 8560172046994641551398) (lf 140752254075088) (lf 140752254075088)) (lf 3539325)) (node (node (lf 10551816850382935736334) (lf 138002668585008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 107762072190996) (lf 12953575599) (lf 12953575599)) (node (lf 132507057873069) (lf 9002947957855609290808) (lf 132507057873069) (lf 132507057873069)) (lf 6346391615862070296604))) (node (node (node (lf 13624270987) (lf 105565196386356) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 7969669054559328321544) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1089988771796639890) (lf 108862791794726) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986667575) (lf 9445777919608686968920) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1153006725885853704) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 8781541966586139164680) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 140753863966836) (lf 778315) (lf 778315)) (lf 3227943)) (node (node (lf 31337759301653) (lf 12349300792) (lf 31337759301653) (lf 31337759301653)) (node (lf 11584834534455200006170) (lf 8781325797102559870990) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15638241477) (lf 1071957873766367280) (lf 15638241477) (lf 15638241477)) (lf 85771570872336)) (node (node (lf 98967590576260) (lf 1107986673805738040) (lf 98967590576260) (lf 98967590576260)) (node (lf 106115624304824) (lf 7969876226739257507860) (lf 106115624304824) (lf 106115624304824)) (node (lf 132507192058031) (lf 8707755023276515573828) (lf 132507192058031) (lf 132507192058031)) (lf 116558702215196)))) (node (node (node (node (lf 11074084997) (lf 1294366) (lf 11074084997) (lf 11074084997)) (node (lf 3288653833) (lf 1130534361642156102) (lf 3288653833) (lf 3288653833)) (node (lf 126458200121478) (lf 135249997512726) (lf 126458200121478) (lf 126458200121478)) (node (lf 70926084153393) (lf 9076843027138708570180) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 774704907278172292) (lf 8855392024062220468288) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 8560027915313891016712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 127555697705016) (lf 121510330671253) (lf 121510330671253)) (lf 9445872513900345131228)) (node (node (lf 99516339658901) (lf 1098963530625744908) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669491) (lf 8781713103371979554824) (lf 135802102669491) (lf 135802102669491)) (node (lf 1024093) (lf 9445561718239270469668) (lf 1024093) (lf 1024093)) (lf 3375445)) (node (node (lf 119307280490633) (lf 90170355744804) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389140541) (lf 747675606690611214) (lf 8389140541) (lf 8389140541)) (node (lf 16577781959) (lf 1044953867785797680) (lf 16577781959) (lf 16577781959)) (lf 95667175669776))) (node (node (node (lf 10134560903) (lf 105564659515436) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 76974940848136) (lf 3154485291) (lf 3154485291)) (node (lf 5973254153) (lf 7969822184643240591382) (lf 5973254153) (lf 5973254153)) (node (lf 1153054011731804368) (lf 9076770970644182138950) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 783713206245908618) (lf 138552827412566) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 62125695672337) (lf 972852292208689160) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 127556637229126) (lf 122610110881991) (lf 122610110881991)) (lf 17248952513)) (node (node (lf 30238650343447) (lf 1130538755930636302) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 127552744914956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967054545) (lf 1044926379994775590) (lf 14967054545) (lf 14967054545)) (lf 3408241)) (node (node (lf 10478020865789331144716) (lf 936839992360697894) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091037) (lf 9076734911060837531662) (lf 16980091037) (lf 16980091037)) (node (lf 16040943819) (lf 7674728341350577111096) (lf 16040943819) (lf 16040943819)) (lf 138548129792016))) (node (node (node (lf 84122371432581) (lf 117659421818926) (lf 84122371432581) (lf 84122371432581)) (node (lf 90673421238059478307602444) (lf 8559928836122088685576) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 663569) (lf 108862657576996) (lf 663569) (lf 663569)) (node (lf 134706483601589) (lf 8781695128555888640080) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10035389090457605734408) (lf 1130512367248523272) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864341) (lf 7674728314962298044424) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 135254426697816) (lf 1777753) (lf 1777753)) (lf 3391773)) (node (node (lf 100615985488007) (lf 972862741730230294) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 7674674273965792755724) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990885) (lf 9445669805729839185958) (lf 1990885) (lf 1990885)) (lf 3441023)) (node (node (lf 105014031999119) (lf 138004547862576) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 129752305074196) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091565) (lf 9076770962947600744504) (lf 139104396091565) (lf 139104396091565)) (lf 95667980976156))) (node (node (node (lf 24740957921293) (lf 131953475846196) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060967) (lf 91268592222216) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 135251071254566) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259766) (lf 9445795942803289505896) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161207443) (lf 16845471756) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 7969930263337716285448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 8707610890496253411364) (lf 1810635) (lf 1810635)) (lf 3440941)) (node (node (lf 48932092846103) (lf 16845946950) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 101164599672846) (lf 1548443) (lf 1548443)) (node (lf 15906676901) (lf 972885277557686320) (lf 15906676901) (lf 15906676901)) (lf 6420178585559972954128)) (node (node (lf 1026919682631049348) (lf 1130517868833275972) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 140750441922744) (lf 8560181044298291658772) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407344877742) (lf 9445624786226239815748) (lf 131407344877742) (lf 131407344877742)) (lf 6420241643651337650206))))) (node (node (node (node (node (lf 1204357) (lf 6715398556030482104350) (lf 1204357) (lf 1204357)) (node (lf 127005338427527) (lf 1130533261996294212) (lf 127005338427527) (lf 127005338427527)) (node (lf 15302557893) (lf 9003056024455457079316) (lf 15302557893) (lf 15302557893)) (node (lf 62129856946225) (lf 9002947964452679057476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86321394720907) (lf 105565330604086) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 114358336749576) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771155) (lf 14496235568) (lf 134704738771155) (lf 134704738771155)) (lf 2056435)) (node (node (lf 46731190542357) (lf 828747552983023628) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 9076734907762302648328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 972867685371478052) (lf 2056415) (lf 2056415)) (lf 3359035)) (node (node (lf 10330428896601853558792) (lf 16846225512) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056383) (lf 127552879132686) (lf 2056383) (lf 2056383)) (node (lf 7047274535) (lf 1153029265336860720) (lf 7047274535) (lf 7047274535)) (lf 6641602564839673528336))) (node (node (node (lf 11074183301) (lf 9298239963929923944478) (lf 11074183301) (lf 11074183301)) (node (lf 3825606693) (lf 1044949473161969744) (lf 3825606693) (lf 3825606693)) (node (lf 4765294601) (lf 9002749780780306956310) (lf 4765294601) (lf 4765294601)) (node (lf 132507192107217) (lf 7969930297422576746566) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9961448981879765196806) (lf 138551351017536) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362477615) (lf 6789149491433807593480) (lf 4362477615) (lf 4362477615)) (node (lf 9002984002601856041108) (lf 108864805060676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8658018415)) (node (node (lf 99516339626117) (lf 85221681004558) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 7231763265011608305676) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810589) (lf 8560262117887677497380) (lf 1810589) (lf 1810589)) (lf 3318163)) (node (node (lf 972878684850667668) (lf 1044925283906158628) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389107757) (lf 972855590743572494) (lf 8389107757) (lf 8389107757)) (node (lf 925801) (lf 1071984262045827120) (lf 925801) (lf 925801)) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 131952938975276) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 7674476113383164837896) (lf 15772016811) (lf 15772016811)) (node (lf 7047159817) (lf 7674737329858134196246) (lf 7047159817) (lf 7047159817)) (node (lf 16443662515) (lf 9076843028238220197958) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854093) (lf 1130485978969063432) (lf 26939175854093) (lf 26939175854093)) (node (lf 3691421747) (lf 1107960283043069960) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 118761215164496) (lf 135804116164807) (lf 135804116164807)) (lf 3514795)) (node (node (lf 100615582834835) (lf 1130512368053829652) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 140746884644876) (lf 31339772813337) (lf 31339772813337)) (node (lf 17248788689) (lf 7231952430489609371686) (lf 17248788689) (lf 17248788689)) (lf 3219847)) (node (node (lf 103914386137229) (lf 1071947981182058534) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 6051207677487115059220) (lf 532543) (lf 532543)) (node (lf 68726792478765) (lf 7969885253729721565240) (lf 68726792478765) (lf 68726792478765)) (lf 7822284261949826400280))) (node (node (node (lf 83572548509830) (lf 116559910174766) (lf 83572548509830) (lf 83572548509830)) (node (lf 130304812884133) (lf 7305577260705321746440) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 130852890460196) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980628) (lf 9003074071839315427408) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 79724123619464) (lf 1130531058946473992) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740181) (lf 9002893888271801679880) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549287205854937112) (lf 135255500439656) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3359007)) (node (node (lf 7895918115861830975622) (lf 1107970730551590934) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105565532897432) (lf 8560181039900245147660) (lf 105565532897432) (lf 105565532897432)) (node (lf 7047258181) (lf 9445804913718660546598) (lf 7047258181) (lf 7047258181)) (lf 6641512492847125954576)) (node (node (lf 8191210140077751713934) (lf 1130511270958104632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96718788228421268288241712) (lf 1098959680723877908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135039063399415980) (lf 9445777902016500924472) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 100066027552796)))) (node (node (node (node (lf 80273610948740) (lf 98966650126366) (lf 80273610948740) (lf 80273610948740)) (node (lf 126456052375686) (lf 936857584546742342) (lf 126456052375686) (lf 126456052375686)) (node (lf 125358554259588) (lf 108861718052886) (lf 125358554259588) (lf 125358554259588)) (node (lf 70926084202545) (lf 8707836088069808390212) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 95117487743109) (lf 116560447045686) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 130851011411976) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 16375513136) (lf 134704470319253) (lf 134704470319253)) (lf 14020102025498824769596)) (node (node (lf 86321931657363) (lf 1130512367516958732) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 9076770936559321677832) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 1098968476816900132) (lf 1728667) (lf 1728667)) (lf 3375425)) (node (node (lf 84122774184073) (lf 16846274670) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 135249460641806) (lf 1400987) (lf 1400987)) (node (lf 16040927463) (lf 1062958370958917680) (lf 16040927463) (lf 16040927463)) (lf 8855211853688846254096))) (node (node (node (lf 1105927) (lf 8855220876281263800364) (lf 1105927) (lf 1105927)) (node (lf 7046897701) (lf 1130531064315183192) (lf 7046897701) (lf 7046897701)) (node (lf 7047159879) (lf 828744798566744086) (lf 7047159879) (lf 7047159879)) (node (lf 141303419347177) (lf 9002947965552190685254) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96216999387271) (lf 1753174) (lf 96216999387271) (lf 96216999387271)) (node (lf 62126769446959) (lf 8707610875103090622472) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426915254343) (lf 129755526299716) (lf 65426915254343) (lf 65426915254343)) (lf 2105473)) (node (node (lf 6641530511650192507012) (lf 1130512367651176462) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322663) (lf 90169349013516) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 9003056033251550101540) (lf 1826911) (lf 1826911)) (lf 3260771)) (node (node (lf 237595) (lf 1130537657895387172) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 7305793436785970806798) (lf 12953559197) (lf 12953559197)) (node (lf 15638249700) (lf 1071986461069115440) (lf 15638249700) (lf 15638249700)) (lf 131951059927056))) (node (node (node (lf 7305658333200028598407) (lf 7896026214343152943150) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416805) (lf 9076428662987640897544) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315529797) (lf 9445705825730765193238) (lf 7315529797) (lf 7315529797)) (node (lf 9224480056519836713138) (lf 9076897071433748742214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398543) (lf 747682759421771784) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282388627) (lf 7674674271766769500168) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 134154378182736) (lf 135804116066455) (lf 135804116066455)) (lf 3375377)) (node (node (lf 118208171548823) (lf 16845553686) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543157) (lf 891789696731316236) (lf 4362543157) (lf 4362543157)) (node (lf 140752388325592) (lf 8560118003799113007142) (lf 140752388325592) (lf 140752388325592)) (lf 3441021)) (node (node (lf 990895282651873420) (lf 138001863180336) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516143) (lf 91269397528596) (lf 516143) (lf 516143)) (node (lf 8389501029) (lf 8560226100085774745656) (lf 8389501029) (lf 8389501029)) (lf 117657945423896))) (node (node (node (lf 11476770955) (lf 100067638165556) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 9445399573259522048008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 11140464678) (lf 16309215443) (lf 16309215443)) (node (lf 1135041811574325428) (lf 8781695132953935151192) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 114358941221000) (lf 1130537656016338952) (lf 114358941221000) (lf 114358941221000)) (node (lf 103916265447573) (lf 7969885227341442498568) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564368537) (lf 140753327095916) (lf 14564368537) (lf 14564368537)) (lf 3490079)) (node (node (lf 7896026205551422750854) (lf 16845684774) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 8560262104693537964044) (lf 516147) (lf 516147)) (node (lf 6778560549) (lf 936849882931986480) (lf 6778560549) (lf 6778560549)) (lf 6420169578360718196752)) (node (node (lf 99517413499013) (lf 1044936279022436408) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664571351088) (lf 9445561709443177447444) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7584210991) (lf 7674737355146901635140) (lf 7584210991) (lf 7584210991)) (lf 131951865233436)))) (node (node (node (node (lf 2483200005) (lf 105563719991326) (lf 2483200005) (lf 2483200005)) (node (lf 2617548809) (lf 1044943975603830854) (lf 2617548809) (lf 2617548809)) (node (lf 15436792007) (lf 129752439291926) (lf 15436792007) (lf 15436792007)) (node (lf 62129722695729) (lf 8707908145663846449220) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 702640716170477700) (lf 138550679928886) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071952929991475342) (lf 6125057697579801018376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307415701) (lf 108863999754296) (lf 119311307415701) (lf 119311307415701)) (lf 141304224719037)) (node (node (lf 117108525670547) (lf 1130531059214909452) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 9003056017858387312648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761941) (lf 8560118002699601379364) (lf 761941) (lf 761941)) (lf 3227975)) (node (node (lf 119307280507017) (lf 17181139072) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575925) (lf 7231862345302922264590) (lf 4362575925) (lf 4362575925)) (node (lf 16577847527) (lf 1062963868517138480) (lf 16577847527) (lf 16577847527)) (lf 95667175669776))) (node (node (node (lf 2617434119) (lf 98967589650476) (lf 2617434119) (lf 2617434119)) (node (lf 7046832137) (lf 1108013062084804712) (lf 7046832137) (lf 7046832137)) (node (lf 7047094341) (lf 1153003976569258006) (lf 7047094341) (lf 7047094341)) (node (lf 1153054011731837160) (lf 8707836089169320017990) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6420178585566483398790) (lf 131955623329876) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703085) (lf 882780298319101960) (lf 7583703085) (lf 7583703085)) (node (lf 119311441748167) (lf 140750642741316) (lf 119311441748167) (lf 119311441748167)) (lf 17249050865)) (node (node (lf 7822230220957683957892) (lf 1071941932995690510) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 107761535320076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 828753594659766310) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 1269907) (lf 882796796832153638) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 7969885230639977381902) (lf 16980091061) (lf 16980091061)) (node (lf 16040960235) (lf 1153052355081388080) (lf 16040960235) (lf 16040960235)) (lf 117657408552976))) (node (node (node (lf 139273) (lf 8855301942174068244526) (lf 139273) (lf 139273)) (node (lf 90673421184014633310388236) (lf 639585917098639368) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124504285802479628) (lf 11006246948) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 68727329169461) (lf 9076770976141740277840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398537) (lf 828747552714588168) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 9076626821371245559816) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 129756868477016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408153)) (node (node (lf 100615985488019) (lf 882790749182656534) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 1062926485121531916) (lf 106115288719541) (lf 106115288719541)) (node (lf 1594336947366314084) (lf 7674737338654227218470) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3359103)) (node (node (lf 10551960965571011592206) (lf 138003205521456) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 114359142055956) (lf 12953575583) (lf 12953575583)) (node (lf 139104127639725) (lf 9076734934150581715000) (lf 139104127639725) (lf 139104127639725)) (lf 86871887822876))) (node (node (node (lf 13624500363) (lf 1474612) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 9076473698983914684424) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 114360350015526) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805995245751) (lf 9445804941206451241048) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12013707411) (lf 1153059502443986952) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460773) (lf 9002902895471056437256) (lf 134702859460773) (lf 134702859460773)) (node (lf 12765570287955020955674) (lf 747687701318516772) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3309863)) (node (node (lf 48929945346069) (lf 16845832248) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 9076473702282449567758) (lf 1564861) (lf 1564861)) (node (lf 15638241445) (lf 1107986671322202160) (lf 15638241445) (lf 15638241445)) (lf 7822122127965194256400)) (node (node (lf 125356406571173) (lf 891820488761327684) (lf 125356406571173) (lf 125356406571173)) (node (lf 1153027620231151800) (lf 8560172037099036901396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957436268774) (lf 8781541999571487998020) (lf 131957436268774) (lf 131957436268774)) (lf 117658213859356)))) (node (node (node (node (lf 13221568645) (lf 138549069316126) (lf 13221568645) (lf 13221568645)) (node (lf 7046832167) (lf 1107994370387132486) (lf 7046832167) (lf 7046832167)) (node (lf 126458200121478) (lf 140747555733526) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129454063665) (lf 9445777908613570691140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774704907479523460) (lf 116561118134336) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719405) (lf 8707601867903835865096) (lf 3288719405) (lf 3288719405)) (node (lf 134704470204565) (lf 129754720993336) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345131196)) (node (node (lf 117108525703317) (lf 698140415144149006) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091751) (lf 9076870015751124008968) (lf 105015777091751) (lf 105015777091751)) (node (lf 761885) (lf 8560172045895129923620) (lf 761885) (lf 761885)) (lf 3391829)) (node (node (lf 119309428007061) (lf 137999715532836) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 8560036925811680657422) (lf 4094074925) (lf 4094074925)) (node (lf 16577781927) (lf 1062968266563715120) (lf 16577781927) (lf 16577781927)) (lf 9297942718657935556624))) (node (node (node (lf 11208302727) (lf 131952938975276) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 630578717843881992) (lf 11745468587) (lf 11745468587)) (node (lf 7046995977) (lf 8560117995003019984918) (lf 7046995977) (lf 7046995977)) (node (lf 1153054011597586640) (lf 9445705852119044259910) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 783713206245908614) (lf 138554572243056) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362477585) (lf 1044909887320358920) (lf 4362477585) (lf 4362477585)) (node (lf 122610110881943) (lf 129755660517446) (lf 122610110881943) (lf 122610110881943)) (lf 141304157569216)) (node (node (lf 47830836387863) (lf 698140415546802196) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 129751768203276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248805081) (lf 1071947978161651750) (lf 17248805081) (lf 17248805081)) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 1130517866820010022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 8560262105793049591822) (lf 1564735) (lf 1564735)) (node (lf 15772246187) (lf 8560172056890246201400) (lf 15772246187) (lf 15772246187)) (lf 7084252369413516525592))) (node (node (node (lf 684626317392527492) (lf 131953073193006) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 5534689829625983565832) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965201) (lf 114360215797796) (lf 7583965201) (lf 7583965201)) (node (lf 139104664461525) (lf 9003056057440805912656) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724190736521) (lf 936833943771676680) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 7969876220142187741192) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 140751984918616) (lf 5973401685) (lf 5973401685)) (lf 3440925)) (node (node (lf 118208171532423) (lf 1044920335768289302) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 7305793435686459179020) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925351) (lf 8707908129171172032550) (lf 1925351) (lf 1925351)) (lf 3473791)) (node (node (lf 855771350710796430) (lf 130852286480432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864796144030826654) (lf 130851816718356) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 139104127590573) (lf 9445705844422462865464) (lf 139104127590573) (lf 139104127590573)) (lf 7084360458003596869660))) (node (node (node (lf 1946296333) (lf 9298239976024551850036) (lf 1946296333) (lf 1946296333)) (node (lf 61026184060943) (lf 9127198728) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632900) (lf 12348489776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805928128694) (lf 9076870068527682142312) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14161436819) (lf 738675560435449868) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 8560226073697495678984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 9002758795676143108132) (lf 2056413) (lf 2056413)) (lf 3457325)) (node (node (lf 31337759285257) (lf 13959913552) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 107761669537806) (lf 2056381) (lf 2056381)) (node (lf 16443547845) (lf 1044942872669356080) (lf 16443547845) (lf 16443547845)) (lf 6715326490739862650896)) (node (node (lf 3691372583) (lf 972885282054144068) (lf 3691372583) (lf 3691372583)) (node (lf 140750441906360) (lf 8560226080294565445652) (lf 140750441906360) (lf 140750441906360)) (node (lf 1974385) (lf 7969930296323065118788) (lf 1974385) (lf 1974385)) (lf 7084324430306089467934))))))
set_option maxRecDepth 524288 in
private def p29658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1452399c19b1f6d1cb62668fc88e33012c38c4717891214522f8c5f10aae1ccc3a3872c8deb164c366c0410835029e13d858d1fbe1cd439c87430e1a1c5c37a86cd082608040a180a69fbf16d430385f09fbb00340604fdb833a3ede00d80648eb315d424b8fb68e0f1d6438383749fb3190c33d4fd78ae216dc31185e49fab067400d80608957063c03244a7894e13ec2554fd38a56072a7e8c38905253f3e2d58fcd8aca091c2f982989f970f4c19a837907e93e9e2ca8fc285df009420542e785de0b9c1ca47198b263e9a37bc6f70e313f2626385149f8f05540d546478c8e0e52195c32b065e0e527e2c5931f8715d42d74fc18b6e17927dfc327041d3ef63118f0a89b313642f04fbb8c861a543334fb98dba1ba27dbc02908193ed62ca8f368e4f126417a81348def1c9c37b44bf897e12ec28a44d98ac6199a26bc4d70a061362784c04d1e113ece23484d49f6315fc24a8f529f5f065c7d6c03d00c90cf62ce804108390cee19d838106793eae00c80df0d053ea62b985ae8d971d0c3654fa7898610727d2c007000605927d1c00302cd0c1e023841a86070c1c1bc83029f43148c29b854c9dd701347754f9f829e14ec26a4f9d823e14ac2524f9b8982105a7ccc39d072e0e6441c416d82da2f4c0c08c9a82db05fc0c28bd882d305b400581689f2f0d3c7c74f959f2a3e5c631822d19393e5e118823918b13e565458a81045e29ea5f1ccf518da0b7c5f14f9394c22a4416f8a7a9f23008c0fa4f8f8f860d5443a4f8d9f1a2f6464d817518253e367c68bd302fa2f127c6c18302ee302a337c0f5025d19ae32b87f48bd719bc2ae866a8bcf17ac2ad85e69f171adc2a84f898a3a020435185d104b23e1e3a886ff8e7e1bfa7c2c6bf0aa53e0e2c181fc9f03123428a4f7f80da02527bec6430cd13dee321857f0cd107961be83770a72079218ec323063a0e527bcc3d906693dde07a81669ba3373c6e986011ba13dd607a81348d0701b404c467f8cfe15843414d999b2e36643008d949d7f06d475f85149edf045c7b7455587aa3bf22a9c55509f2154a385c76306ea1c543854f73862e3dc63ae87058e8a1c127b7c52b07d93db619484d2839f06cc0e74f6b8a7215327b4c06d012d3d9e235864e9ecb01b405c4f6385ce04ba7b0c241001d1d061ea83f48e6f1cdc3a04f5f85920e527aec0fd097611d27adc0eb00cd3d662cd8f57807e08327aac00b001a02e24f9c23f0525252e4f982d912951c863a287209ea7007c2064f518aca1a1c32485149e9f0f0c1f34f4d9e9a3d3c63c821318c53d3e115821f18a93d3662b8c89043231ba7a5c03d00c13d262c785a89e8f166c2b24f458d0e191428a4f439e8603540638b829e872c8c0678b38813f198c350409b8136001404f4ea587b63a92797c1b1079204f40ec4e9d87863cba351c3a70ba21a420f1c1b503c50ffe28e85c91d3904e634286a10d46190c2bc8564826704cc003813887fb00742c082f303f501a61ff837707f9019e034800300cd3d0601484089e7f16f42254f3d80e2026279dc04b1e751b663a286d89e77133c77d4f398aea101a79bc325041d126e245849b0a293cd616883949e67164c20e4f31805204d2797c39d07d53cb600681669e570fbc794c0810fb13c9e015800e9e4b15ec2034f238af6103a790c23f04d524de49c89370a291c8e2c1802b08151bce39187470de53c7e26184189e3b164c20d4f1b81ee0e5278cc02705f604d203cc1b900f13c5e03a80b89e2b1664789c5a105293c46006816e9e1f17b414c4f0d801a0592785c5b70bed3c262d0841a9e0f167c1074f0581ea0592371c5270dc53c0e1dc81cc9e0304a408b800e9dff044c091800e9dfb08fc14c41cd8a56073277dc59d083d3be62d0841e9def16841084ef5875e0fea779c3b107f53ba60d98ee88dab1cdc36a4ef18c86199a777c525076e3bb634286a29dd7168410746fb8e9a1bea770c1b31dc13ba61d781ce9dcf0eb47644ee5829e06aa770c52d1dc13b8e0da81b901713b861de81ce8e771cec3104edf8e061d143a74edd8b2e17da76dcce10c0e338a76cc23f05293b5e2c885a88b67156433e45b18b6215642d94ed58ac2158c2fb47538ab2156c2fb46c78d8e1d4a3abc5970cf91cee3ab87590e753b4e0298a7e9d730e9475c4ed19d2e1d22767c3ad07e93b361ae8e909d970cfc1c4829c9d9308fc1384ec78076018c00280b89d8b010c05c4ec39d620fa2760c7110dbb1d3436e4ebf81fa078a75ec2c507d53aee081865109493ae629085cb0d213ade1648eb5847e0ecc1ca4eb3835e14840e04eb18e961c42757c3b5023a0fb2756c3b304e13aae0e781cb076a04d2754c5210d1d3a9e09281ac9d4b06d40a681e28e5715cc2d445fb8afe10322fcce8906d502fe2fc855f0bf502f605e8009017d1c4e3b183e70d931b2438946c18d821cac2ab47018e7e1c02751c0f5001d3a860da81e49d3f11a42524e9d8c421a4439e874b8e9a1d2a74dc03b01713a6638786e78eb21b9a394c7610ddf1ca43774e978eb21d5a74ac07b04e13a4e1bc83369d230eac1fa4e8f847e3a361d9826c9d170fac744c7570eb21c3a371c3b9039d1b1e36386e281b7036c368c6dd0e9a1b421f7c08500fe1e420e6c1b3023e07321f6c1b303990dae1f7836b07d90f061a583c107d93a1e2e0838f0a29) (ReplayFast.packedGroup 6 0x17bc38450df88ca154a1ffc45f07fd09e613c83149f0f00ec0604ea58bba3bb239dc0eb01de09ac01d90ae8e131cec35544578e12115a380c5391d49095635885cb1d723e1c12a42838e020a0a86ec3b1218d42ee1ee90baa1b70f4435490d98e52076a86bc59d082d22ce35d88b2a1ab3d1433650d38cea22ea868c10503813b7e2af85a885c73b7c171407784e201dc2df844aa19f0c141c4826ca19b0e0c13650cb82560fb284dd09b108d432620184df1c25431e1ea83faa18b0f5414c50c3890e145280cc5272031430633a86a8a17f140c25050b58a6e42d285ec39f0a2e021408581c4a17702c43a650b989de42de291854ea16b13a42a750b381620a62858c595041542be00e8064a15b167436650ab8b0207da854c44b0a29429e04881ce8daf1b7436b50a584d6428e12185e0a1431294250909f80524012841c027210542762bc86690ac61782748c3d306ae3a4284dc5d1117d426601381f4a12f04ec3388338a12b15dc0fb50938a4e3ba2848c83f010a1fba847c527039d4236025841887f30f4c1ad83f8a1171b4c37650898aee421e00e81f89d47010c751508581ee0b52815c04520553c6624c8f189fbb010c7ee816ea10703e40975081808e3fb22d6c62b0b591b5602286d4a0ff00847fe8136a0fb158c336507b875e0fd283cc02303f141a60139068a0ef000c0fd5075841a0a341074f3780923cda837c0250811160e2c1906ea0e70f4c76650718ac6156c336506f8056103225ec4bd096e1452836c4971e8141ae2ba82ee893f00a424f50698aee419e17881faa0cb012c78e506385920ce2830c593060d417e2ca905d8aee16ba82dc5930b5d4166024903ca0af1684106426585da099282ac03f00c93d2e0cb8f4aa0a700747d750518b0207ea827c2c907b20ce2826c4f909a9412e2ac841aa0930ecc764504782920402822c01d007e40f2821c57703f14106281854c84cb09940fa503f803a09ba81ec5950aee40ee107820d03f60a340fc50398b0607ea81bc3ad07ea40d61c18270a067007c03150318b0607e2817c01d03e940b60208062a0570a3c2cd8210a05303d413a8f768dab0a3c36a471788e6192c080449389261c5a813c35b07e930862588c2080df098c2dd806ea04b0f4c1fb4d0d8c3e182c686502385920bf2810c59f0419407e1688f66a03b091c2b2500b8202003a124c55f0bc101be0378248a0130f5c1fd50038a06128a7dec58f1f793d6e292869c98470dec0e74b9b8b32107a5cbc523094521be08c81008d971b2c4378c5f1736404c8078b9697372e6c8058041003e0192365c86f0d9600fc03280191eb51b0e1bb833e814b1b0c05246cb90de400c80a900918be40743658c5500ce03ac62f80c31846315c7e18eb70b1e31940538c668d97403c365501da02a317280dc5910b5d40661d783ec98c30f5c0ef4c2780e2025a612c2cb020121be62f886f18492f1e42e8143109921be62f901510de0674630486fa012309c0d08fb10606400c7d38bc7179a316462a8c69061a0b74437833b202316447e14bc786062f1c43b4d03859e0402613d01520211cfe39f8d1719f2087c6814c25a02a308e62e842118b51b2e612842118451b0e36586c2978f2f1c61082dd184d405e29c81e0893f127c2fd501580821062809c0411e6540466308c5ea01f007c803c5750815400e62f90070082400a765c3d91d952e6640a834510212e5e5cc8421172d4026804801f0032317c62d8451165d40360388f3ea00f401c62f4b9b973610ac5cc500b973610dc5cb4d2d8c3e184469650099f5e317c01e841918c1401e20c9002a00b15ec205500398c610ac62e4c6198c210a462e50019ec616c27ffc6290b613ff6043800e9f2f1d4c7a44f899daa3f927b1c6bd00d13aae3ad874b1d713a1e1ed874d8a723a823a2c52703951cfe39f8d09043633ea39fc223046a33da36ac59b0419000636a8000814f00d4053473183663aaa397c3a71f111c9e3448e868e4b067c393471b87c23e5a38ac0f71ec5027e342809e838306bc0e041d5836207520edc1b103b5070e0d781c2838b06bc0e241bd835e06f20dfc1af037d07660d881d883af06c40eb46e58e2a1b92369c73f0da51c0e3a2870289ef1d3427b43758e9a0dd2384c74d0e35155e39885568d8b1cbc2ab44f78e4a13da1bac70906e9000636280008d871b0c0004ffb8ac6178a7e9c1b31fa53fe62cc84169f4313a47d04ff78342019a7b3c6871ecd3b3e1ea8ece9e3f012c78f46e383661b8a080c1b70201193e343864e839306cc0e441cb8366072a0e8c1b303a1170634485c08d431a14350469f8d0a1a7a34ec6850d3907860da81e083cf06d40f341df836a077a352c6850d493aa61d48ea89e0f01247834fb580923ed277bc04d1ded3fd623484d0828b051400742758152003a137c26f06f609d27f9c59d08353fc600680949fdf01047f6c59908353fa6260833c9eb316dc2f04eb78af60bba146c3d91d6d0a1e01f8f590b360a1c1468fe88e1b00fc39c46f98e1a1be27f5c4fb09a13fa61078fe786320e527f2c5970cf53f8e00f8fae9fc301d405d4f0786663c1a7efc3271f93167c1054f9b8b3a3e6a38fc74d0e3d3efe76083e49f773d1428a80fd08e93be60268ef89f0303e428a449d893a3e023a3c5791f751d0e023841e8e73167c7df47358b72)) (q (ReplayFast.packedGroup 6 0xe140dc81b5233a20fc46f8911118228ac46c8295137a030413e80e90f2d23664b8919d232a468c2ca88c1071e0e141068ee3053123063938971232a46747de91a2907f20fc8d088c1085a2432460c83f23421144460842d13ed230641f8971233a46548d18727071e06dc1be81b303723c9c1358fd7118242443088229135923067eb862f037206dc7938841049a26b44d986a722fa268439c89b0907f25c48ca919d23461c9c1c781b706fa0e140dc81b51182035422888d91e4e09ac4668fd7049a23ac308883f0f1618bc07488f501820a5435388f1044e1ce446b51a3922a239451381b7037211445018f27135146868ca8f1d1309467e0aa81a8a30f46544b8918711c946768ca919b130927be11989eea33724243935183852a460a3d5c37d070a0fd23cdc79b23321e2415287aaa3330a84157878e8f371e143cd82bb0f292686114823313413b7e2b88edf0bc9465e2ca85aa9e270e3c1c281b9036a03047898306a32b25c411b88c8a32716642fb5191892a101a8c7c5630bd1244606b80d112213b8e0778ee2a31b18942cb8f0aa31716dc7a35189843226728bfc1b7036a130c0b34fcf83de09aa48ec6310b51246614089b4921318c42d849078abe17a247cc6b3110120ce0db8385071606d40b3816f03320cda393c97113120df41c7827122f21c9c48388c91066007c22a89789067230400f801d0036246447f822b122a20cc8bf858f0c561caa419c8f911fe24241be85010716143c48e8305095220ca483c8fb22f2241c7e75187843a270a7e7c23708aa280c01589a98452269a483c229120e01448be81b703723c9c10e8455136d241e11987270b1e0df41c78271070a1b5410689a90aee241c2b18fce935326a44f2c62b0b6126a62298c5e920f06dc0dc8f270aee3d1c4f2838b0a1e1ce48c6472786fa0e3c13885130a120e14280850f0e4e26a414a9189045208dc11991870716143c47f8915120e15dc2ca8739231d461e280851322f214242878727071e0e144d48295231208a411b823323160df4138918708aa280a8c3d18713cb11544f251878b2a0e2c2878739230e15dc8c7c565231b45d4327518b8716143c01589a7231e26828c4c38f070a26a414a85010a12144c287872722f20e2c8c5918d08024624115822711ca235c8c7c5950aea1ce42b28fa90c9d46368c588c108aa23628c5c38f22f20e144d48299003e462c071917ea31706e40da838f070a26a405c8298906711f416f8832a3134624015801f1199462646c801d134946161928fa4935326a44b49185135245f4114822b041a1654472518591f645e44d4801f230a461e22a89a4a30b007c115821308aa280c4db91778b2a08324d4c1b9036e3c9c8bc801d1352230410e8903041a165411b89149353115446c821d136e08342ca8237140524664d49177123126a61268251135124de49b827f04f6271a49bc5130a121404287892504fa24da8c1c1b9036a03028c0c3c507d145fe8bf8453089e24228bfc91108aa27ea8bed17d042608a4467517d93360874466517ba2f608ac10f899aa2f7269c10989c2a2f306dc0dc800ea2ef093c47f409f8a520edc04f517585e607da8b9c085038545c62bd8579094145be34485bd0a2945b6295807500da14541bf81cea2d73b840108cfca2d305640af800ea2cf091414c45d38bb2174c2b251658cb619842b25163856a014c06e516187b614ec0b081e2a2bf15842ac866c829b0f6c0a681dea2bb14ec0a781e086db14ec0a781e284bb142c28284d484af09741b68256a2a313ac8a8515b9c022bfc2138e289f83189c7e05159884210e456651578b72112a8a5c3bd0d41120e23384e10905448e296912299fb14b48a54a9f953e34ac1128cfc8537011c26d429785360e0c14b5155823e3f4a8a9cf4508e9454608f84a2a29f118c35f514d8a4e3aba8a5c3bd07d93a2674486a8a29314dc276854ca25f1494897514787aa0a528a2c29f073d450e11e82a30e5d45061d78620a27f006c031513d87621aec1fc513b87623bb289cc3b10d760fea89bc04504110966152823d0b9a021412c51358bde44ce1e885350d5544c62be81f8862b040c18a50bd87aa3b32349c3a5217a195c37287550d2541f62bc907d0bc944be35d8eeca25b1474348512b84060d92842c64908e93c3e32590848dfb0284787439f873e0b1c1a281eb05c21bf412e51298afa07da85ac5232169449e0fb91258b0215f435246938ba214743495123877a3bb2351c51d0d4544862ec8f3d21a9447e1de81cc8dfb1c0c37e511d8cae0b8a88dc5370aa144661018f78a04f176c2eac5d50ac91cf602e80ee8e130f1c354462187a6409a27ac3a30cae1a3a22bc7090c4213d422b873c9d4b0eec7525113811e444a88bc34f05820f9a88ac5ef0d55444e044800ea2230b24180510f9d621a42886c5250d41442e29386e307da0084045810f001d0b8e1d182e30d1d442638286ea9d4b149475251078afe102a882c59b0415440e29383eca203011414c50a78772429a87fc46d020143f610b8d3ca1f7080c05782929d4b1adc75250f98d6e43de2318552a14f149c85350f584d643ce2be81faa1e30ea429085c30d2143be1d690c6a1db11a426943158ca20c020ffc1ff062943ae2a990e988c622c2873c53709da153a872c1030605438e022800ea1c3) (ReplayFast.packedGroup 6 0x942074a13801a05aa324c6490ac9283e01f820893f707bc13749f584da27be172839493c70ab474e472f8d920fa21b8c39d0d461cbc3aa83710d920faa4f0c2430b8126761da899c93bf172489649d986aa0daa4e6c38904e5047608e83b503a127261da83ec93870ecc0f8823f04d926de04091628be717cc2fa856484ab0ea412a49b5836645b24d9c57f080d26c61e7911492230ab48cc47658eca24424d6c46922a126a629a90da934f0e848684957874a255a354c5350d5124ee1e5893a924b0ea449249a5809645fa4d0c58122e913d628c84f4933b14ac865499b8aee07ea132c02304c925d61eb874c92d30ebc0e649158afa24524b3c02b206125961d8912e92c714b48a5495f80563e0a4acc3d10dce3a5c4ac495d87ae0db24acc5350d520764338813b09a9255e28f917292ab147c7df917292a714e4277854e92a31c8c75b826a9293073c8b58098927f04a40e846a987a21aa218ac3a90a421b743a581c1062a3aa249dc5312181246628f8918898f1674263841c926f0ee4885493387060ddc136400180d6005400049318a6604fc0ec492d8d723bca495c5390d7a1542493c295053201b487149258a42070a48cc07f03852456011826903f923fe2be826703f123d647a88ff046e08945ce48ff975208745cf48f594aa295c10f8a5c91e329541098a5291d72e545ce821714ad235e09f81411029234e0db81b9006113662bc84d8919b009404e485b808603023b3c03b10b51d9647f8a0f084a27ea39dc047001d1756189884c821b04343b381070ee1043608581090ec900c6011800e802726242ea8031021a1cec41f80e9009a1754018873b107e03a4466810d008a01241c78509070a143c4698237142e257c499801312620a6451a84db146e09fc8c448d391a600c239dc73b13b208c44ce473b846e26a2018c73b1191004e2db85d50716143c086859b119a3cdc46982370452285c499895f134e00c4065857d107e03a448a8003002601ac7a381fb05e20bcc4a4864f01e63f7c13b80a491a7175449548cd919a08e411b89cc919b27bc4ec45d58baa15c480d45d591ae233441f80e90006410c2b881fb0e7623241c5850f11a62784119821d13ea272417985950c9e175246bc73b119a20fc46480e90092010c7de89a511ae249c10e892491af03a4021838500920e3c14988fb11ae24dc48c48d781ce1e5a2eac5710ba9234e466883f01d21cec1c78385036a234c2c985950b1e013c14a890912d1234e466883f01d2000c821857103f61cec46483850716234c19c88d70b563ef431789a50d4e26da46bc38f070a01141058fbd0531234e2b8838b0a1e0bcc32785d58baa16aa41fc023107d233639d88e50b2a24b446988cd044e235c46c88f51f7a23ac49886a711e124b639d88e5125a26744d0859511b226cc7de8931135a1a9c4d848d98ae22362496c5950ae208b411489cd1f7a24c446c892c92630e3c1c28fdf22021ce2496cfbd13c6277c35389e091cb45f44da899d042e234a467c92d119e2392496c92d1386085c4d3492d844a08c44cd48cf919e086446649119222289a46fc155034d22260c7805e907f15f413481f88e7722244b6803f0e7625c441f88de91131cec4ba821b12e1216e06f80e88e77216c39d888900ba45e2444d17b00c5216e39d8195034200ec01f8041123a142428784d3071e0e141c585711f7a406c14e833f10b625b4444892d143e286c5098281062612cc4274889931a06d448f8931127612c41898888923f0a045e3880a90b714241c78385053a143c269895d123e254c4ac896312ce12bc140885c8e770e3c1c285010a1e1cec8c8803b007e00f4149895312aa247c10f821304f6257c4a8906907fa403c49f89650952255c23e885aa32303a400c91789223244450b473b8e76000c8bdc01901d11cee39d813b06fa0e141c59179007e45ec2b8901b0b620cfc31783fb06cd462625a885ca2f745ec4ec918913691cee8c8857d03f209a41c7837d0e76019a8c8c06701ca03a401f89091239460e0428786a12315fc8c85057871e0df40d981b9012e026c011826c9faf0394793c01900c53b8e010809c945b0e3c1be81b303720064136809c945706cc04d4a0380920c9410449ff85e212924fbc4ed082d274629a81da9397000c06049c7808a03024dec52107521a424dbc9e3043a272a4d2c9df043a271a4c2ce9907d125a607780bc9257276421989d09243013482b43ef87de1de248ec971130a087c4b6410d821a26d411b89c2821b087411289d88003000408648fb81d225c447d80c701a2248401d88c8921b15c448e48c1921a2304212843b142524364fb8a03085e27fa460c90d142d1c9e2bd801f081503a60749179003a1c9c4608970921b108c5164727930a466c39348ff885610dc4fb48c1845625a2393c97f01d206dc0dc88c112e203a4393892b11fe280c11589a491ff114447f822b1229236631785aa8e4f23642ca8727120715c42d748df92d2089c4ba48d991b225c446f8903042623fa46fc385071e237c149837d11b209ac4bf80e912e224ac228890c925706dc0dc801f001d24364d2892b136e093413d882c91bf23644b888df121a45ea488c42114052436393837d071e23641358fd691bf0e3c1c2918291b306e40db80e911830074007483f803a45e2074c971071e))) (q (q (ReplayFast.packedGroup 6 0x14b409c52a18b0219a24d6c52b13594a7e29581cea53b010c0b34f718126046c0e4432d865a3dc294dc03b240602e294ccb3314fe03145bd5205800a481294bc005000602e2324c6490a294a5610a8c5ea41742ac894869c9ee303ec1e5c64b05a90c5e1e4831683ff0f2c33a920b1ee207fa507c209141e01240d147138e2624ea7a7c39d068613d47588f4ea5270d6c034529182863dca947c153007606aa868c53b21a124fe29583b9012624fa48cc07f0da2246251bc3cf146d1bf61ec86fc830f0f2c29a813d030e0762946c1eb18ad2cd659a8f9118b14a2e1408d44a4f71ad493d5289804a1a0a943cabd157e10bc55c5285a45646ea941c47102020e3428a52818b3a3d4293fc005001a04d293ec3bb072949ee1628c92a4f31824644527784d616dc2be85e0a4eb322c64686011911474e1d491d2a4e7193423882d4a43f0f4490f527187b23b62909c3c72425193e239864ea4df0db433f526d801a001c04b526b801a025a171c6570a320424171520b8a62482a86dc39b21b549a61d189dea47f48fc36384f4a4cf0d4487e89a6a4cb006404b5263859e0ce2930c3d724bf0eb41fd525da4861c3a92cc6e71d2e274489980a124b1496e1bd922ca4b317b414e525781362cca321c6430cf949562c98564a4a70de419c416187b605827bfc0211efd3dce1e586751ee624ea928c26b249f15f4920524d84060a4a925c2cf0729492611f8ec9248f09b4922c0231335490e37389d0a48300740fd46fd8dce3a5c84b83890df948fe1d0851b0216070291ec5210216447237ec3d10df9474e8e986c713bd44262ac8668a0733da41354707805640e218bc1430a660c5c88481d8847708ec38343f787aa0fda91dc27104da48e60119050a46f008c01082fca46b12fc6435233819a29fa8fad1f50e1d48c61ea892ca35b48ac8d68098a45f000c09851fb876e47ec352522d85320a540228f64a45700240018098a45314d41e881d8a44f0edc33185290d4927461e889d0a44b483c00e82fca4471ba4910c74b0d45487e1f48e99234148761d58740a1cb1944872521b8aee15cc1815219a1120c0a90bc5790bd13a6e14a8297048a3a6a90ac049052d484e39786aaa42344cc86cc3d10a6a4362907c2fd23fa07e2906c03b1ec9482e33a86ac9ef30a147bc415da3ca0a5a0abc15d02ae003a904c59b00920a4a529c68714a5166e14c82930b36083a903ca8b14fa086453d5205800602ea901c00500bd47768ee8962a40311c428a51ff87320faa0c4c6eb0db2062283cd1fd20f20bf284bc53507a21b9c74b9096a3fb0bf42c08300a3f70bfc2be9042830f1bac36c8186a3f3006c09851f7878e0faa8face970d5147ce1e386b307d547c60218164a3df00ec02f51ed804a3dfa8f5ceb107d547a67588ea882c314ec0b081e6a3cf167433e51e58b3e19f28f1c3d71d9934f61178d3c952f2a9c54b822f155947868e59021067146d68da8a8118e2089464e51dd85ea33f287ecec107d1115e22f82b1079e17bc22b46d18da2037236bc6d7031933de28d91dc95332a6468490fd157d2a6654c8225046233da8efc51b0736477608381c0a39300ec01f8292a233054488c42eb87120bac1364aa59592351410b8d1085cb0ecc17291c895332a6410c8aa4a3b7103c2c1802504d547661d981ef235d057e29d815f03cd475e0048208a3ab01fc0df51d3875224628e8c233046e08746a74aa984362aa20c5c18b0dd53ace1d48eb2a2e70f4429a91732265473e58d822b154547362128aec8e530f4439451cb85920cd20c5c6d903152fa65f48173186d47261308394a38f078c0218ea0a38b017c8dd801b0391470e3a48e97127547066378b7b050232328dfc03d02c946f61c4826aa3770064030519ba3362aca8dcc4750a29469629983d11276050c8b943cd879a46928dbd1b7045a088462a51b794fa085453d51b5a36a088c1108a8aa36b31e411c8a7ca367335c66c860119a9313e6ef8c4f02f22c428d8c03d02d546be00c826a8e5308fc1498ed9014217b439489d0a35b001c0b551ab807e40828d4c2990526166c8d3c03f041d2e9e5a98abd018a2e9a8d2c5ef146e1ca639491329387176c4e151a380ce29fa8d0c5351e5d467600182089f933f2477b82090092135a8cdcaa304322c6a7dfc39d0d1d06f67df81bca333049418149cd8766273417e519586b2237a86dd0db123146467dc891881b701fc06d5189873624628bfc025094545ee01d804303491d8e0cc81e28e5f1cbc3b151759e12135a8b9c72903b1425e354909703b11bf689986fd13a145b63638924a2c71a241218394946f14d451b4145829605128a8c03b00c5452e0d681a7225f00f4031512d89d611a47ce50c18e961a4275ac1b705963ad205ac0b5218144560f78f6894373a840368a1aa2170ab45bd51018cce0c02871c115024e003a86dcec107d543468b481e2a1970e241bd82fea18302cc00750698222003a821c2ff060240c601381f89f070b2c0074f43852a2f1c14c4ef387da2e7c0e74e9da03a0e525e3c045041d2e7e0108098973b073c1f680210d050dc615c8370972b3d0c5998c8501922dea52ac0d31665294e1668394946f028c0ed46818aba15643404a35939a0c12513c395048615924fac3b313e9287e0f8826e9437078c750804301750f9674c83e4942f) (ReplayFast.packedGroup 6 0x283c393800113ae27b410d89c08003231c4dd890f125e27e44a3803508f20002463c4231372273c10d89e6918b00bc39186f98df2231450a84211449231621a842314211be64fc89fd085228022c3c39106fe07d40fd857d04e1159e7d78fdb020100be017931285033ec42b3402f8d120e4428886870726141c1c384ff071a4ca421f802f174e4a042b285990b0e012c0238041118e0cfc14e88c511a223cc4768313050221322c3d329087e00bc5d3843b086e161c468821f11a9161e5d383910a220e34286801d1a2e07e42c38faf1fb60404007911300f2038c4ea821f137d161e4eb821f1381159e7ed81a1060100be994843b087e16042be85590ace0c1c825802f0096013402088c711a2238c47488ef118a161c99188ed0b6a0a042ab932511e5155e32083130aae1be41005329930e15dc92a4ba78d121a1c5d353278d0e167c33d53258d0e4c928f3c68723cd4c962ce84c10cf54c8e3448391070e166484082930bf94956344868724a93a2624a8666941b1acc744484f862612d442748f7941a109c47b4a0b91e628842138a0aa6434c844718a15084e2802990d32111b610c44fc5321884610f446e531f89a619fa98ec9ed085e27a2427c27d109d4c6e44a834b11454c6698c842b086e27e298cca11084a27f298bd317084a10bc5005317942a10ec4fc531592fa1094989c72312f54c462ac867aa2e30ec48b84b318c562cc4231931096634c4c231809b147a4c54231809b1666118c04d821f16614c56231809b166633ec1158b2e9697093c5a54cfb807e33ea989c46301362ccc11b84630c564c4604d8b3ca61f150c25e530d8afe3a7a3ddc5cd0ba21eea91cc3af039131569038231044a31522b6c53907ae078a00bc0170ada07b2602c2f3247112ae01e801b0955133626690d694df3014588818314dd30160c2817f1809375662f8dd517d70b7c5f5506398b231c410b8a809d130f1c2988e8920c54c2e10a8aaaa6132adc2118ab8a60f0ebc94f53058a6e43b2981c0951e4d48be005922ea1a30f5c86851718d761a8274fc52309d23a7a39ad1710bc21a2439a4fb99d663ee40ec5301934e3ee4498525da4ba0daa8ffc2bb23fd4bfe1d68620a5fb164c20b470b847a1c2c4d852fb808a45da975d2eb23ab10fc2198d78a0ef082c104855920ed3c4e28f91d492a74204789464f8a46254a169c2d30c9d4be61c780130b860df41385029808640a2976c39b25d94bde2618cf895bf2b7c21b8b0aa5eb0bfc24f82fca5e7003409852f186ee0ce2977c00900060272976d0fd0385411e0889046a5cf2aec10b8d3a95532aa46a3821d15952aa61198aa884432adc69c82211ad54a6636386a29d2b0f144984315862a24941c48e9499f3012c20e40958012000c04a4ba78b421592591d29919f229440688b2296532e9c9738a5b01a22ca295ecf0709a12a7654e92bd14a2035c5c152eb9afe109c6c6402b805610228f9cf6715be47cc58552e9957e2adc2128ab8a5874b0c25452e7818e032c52452e58a1613f425252e3876e1a92970c38106ee0bfa96fc45516714b7607c8130a5b7084c1148aaaa22b0ecc136911504e14b6629686a490df11b443752d794fe32241128c6e8cbb0b3432e52d5887e37fa871d0e307d94b4e1368023012d4b461cd81c29ecf3d9c70684271c6947ce2128aee9ecf10cc21f8df08fff1ffc15f8f66a0c70e748f9504788e2411a810d1372042418a5b5c24f049a2daa967c723080e3d042bf8302a59b14b4770806d1291410e82185610ccd4b2e2b9857705fd4b262ba840ca56b19d44504a3587360e643ec402b805628d28e8ca41156a035456742eb87660baa556c2cb02dd25561d282b312a9295695a8a54954f4744556821f046a2a9a556d1d1155a086c56951b9859646e28c7c55d231d46e61c682cd23714b1e25184a50cca102a962c23118bd4b0e39183028fab01fc3ea486f859621ba960c57d210d411e1659046920f156448352bf878a0faa8fec2f123f94af654e80cb019e2a1a7b3c77b05661ffa32ec65d1ecd430e4b384a305f6128205bc005000602da248c49121854aee1d98300944f0ecc51352b99c4e39442198afca19f0ecc8674a178af6285a95bc38106ee0c12834c01b20d20192919c01b060933e606580c71479033682b80e8819333e40648b39018a2a1a064c0c9019a28f268bc04119f700740314cf997062c8c0698a50953b2dec9198c8493df00748a842ed85da27ba54bc1a505e206aa11cca9d047233e410c8231152d08e654e823904462a5a67cca9b044a33e254eca9d19f608541168a9699f7353c10b8ad2953b345c67d8221153928d61d98025005228d295ad2b51672034454352b581aa035c51e52b387120dec1824a55990a295453f52b1883a4abe2b08474a55b0b2c0888100a55715dc80d4785808601148e5429f8f0a0a7a8fec72305e6129a8f5cf83072931ee02080ec8f2b09fc13d8c7a853f0a7c41582b50f291e1615f87849f7f15842ac866690130e748f58fbe8f031e0415f88088f031df4153878090130aa44044d0796a6094c68347ff8ffe0ad43c05101a3fa44023c2c2a705661e12509c00914250a7e154829f0f114aa60058003026d43ce138802721e54a9e09f81891261277e4d88ed113bd1a467688690a54b3e4484c81c886330e5418c8292a547)) (q (ReplayFast.packedGroup 6 0x2402314c99912de165446c85b10c6a1a1c34485650aea159c4b78595133216c41c88629070e0a648bb803f0c6a00041bf88d904da03b435e829e915b18d42d8456793aa159c4ee485d90ba17bc456496f800225ac4b7821312e54bae07291ba8503006c14052e786a233da51bc46909d212820dfc107037d278e4f18e99146d49361ec823f05920a3475a81b925f248dc007878524994b7e1c4837b05f9095e0f582569ffb02347fe4bd398162a040b98bd2a31715f48c552db91a603a27d1c0071f454b5e96b92db1516087463c52db846e087c53e529986b2413a1b5c2bf06d54a2e25a8cbaa22f0e5c88b414d81620532940c39706a20fa2859c3dd216549be21c8421150925861cd8960a4a713fc2838550a39b0ea40e2479581421e52870c4b519050f3e15883cf21c12eb65d6928b1b6d47061ea8ed88f2b1e548e051b7812209aa8b8c3d520f540ee1e889309a9f466c10b82311ac51cfe39f8d3d9a7a089c11582131a9d34f681d82151a791c2e1e7870aa2db0adc54c513b87a6494c3104d9784a609346cb49f3872227ca866c42b088a2b6a834c35b1ec5419e62f92db25cd418e1c383faa07734dc10c8d70850f0eb4143502586b63b3a1f2c3e51d2940866ca8d7b084a3622514c3ab14513f9e1d690cd24bd3af65758ebd15f51a4634891329ecf11442278b3e9d870f148ff4ebd884a2c6a6d0c963093233f26c7cca925be332a4f9c00104d90a1e4f982871d9d343e000839106fe09b2682c3c507363af25e5c17f179533de74a8e99230130ce164920e909f10cc56e46d799ee041c36b46f9909e1be25d3c0012075252629683bd1292448a34fc3bb0bba1a7a4a4c5dd1291063602c818c96e311dc5ec4aa985562a62517c6b90bba44ea12ac23d054a09520e8c3bd03a128a61ab9024944b325c54084331939288e2138a8a9443343c67f821d1541287629484a294333b040e04a1585920d5c1e9833485ff0c140cf82fe942346dc8314a0b851a0da2504c53709a128164718c12927b24f46c54a018a6e134a4ffcd8f1a0a094c5a749f387aa27ca4fecc9507c632024fcc5270a9d27c66c6843b1af127b61ee836c93d7362c6ce84251af927a666a89e7884a32aa4ebc24d16e1274e6be84271b1527167b38431088e10f46f946f7884610bc57044138dee104a4e0c43b15e126fe6558cbb084e2a224ddc43f23991b1e3638eb293734a644ab498f87ba078a4bec3ab07f525861e383e892b7114c65746c78d8e26f24a3d16d137908865548220927b368425a8c32863f0c7c7f349398b6e16ec14c49358ab2157c2f2492f807e1cca494c3af218d248e29c854e923f4bac97448f78e0249ba479c01f0bf523be46288ed99aa331c474c42b1975238e4718c0f0966330a471c4b1095e307223bc8e317aa11dc5f048e388f611e465948d58946441c25248d199aa321c11a8c9a909f08ac42748c78b4e2092462c8c5199210bc65c48c5888210a465e48898a461532427c6f9045e35ba37ccdcf044e36522eac52522e116b61d48ec31379161e0d080648acf113c4e74281807a22220f8c0df237503c607189ee806b009c833402f8d121a1c2b24001805e000401a85770e464c8480d8a0b03e20a04078854911ee159c35388ec8acf000439181f1006a00bc99082810a9223dc2bb80f12036282c21386a714110a06140842d084e27f2140c8e10842236a0f8c0010e4600bc01a85772642406c50588dd13f210e450880f10a9228743538a2281e3163c2d64035930e00bc98a4001805e0e441bf801d000203c44cd81f50e0e07ec2be803514324c6498b81f100ce039413841f1807e26ec0d0822313d100d60788707003a266c000803f005e00d42c380e500ce25ec212842313b628bc0d081f0806b4c6401a40f1805e03c43919319070e0e44000803b007e0a4c01e896f12460a044a740f1805e0e441bf80f100ce03944be8567084a25ec4b3872704e1159e0178001007600fc01e80f100ce03941c8837f0ace2584844890904e1159e4b7897d070e0e4414986890d0e141c1c6850d0ace24d449485770aca16442c7833f09b624f442789388acf0e1c1c8829305030e1c28381e70d121a1c1c6850d130e15dc2b285910b1e0cfc26d891f131d03c61c38001007600f401f802f0d120e44343838d01e224bc4dd895b050228642bb85650526274c2c8827b067e17545104281800200bc01f89bb044627a40d0828081e3000401f80f1085e109437c834104460dfc1c689c1137206742b346f986fe0e3414081a1033a279c2b3cfb106010a0601784ff0a1a4c5c98e858307fa27fa078c001070e00ec283803d007e00bc1c8838d0a1a0a4c07889870b22163c19f84db070e141c0f3896f1246263c48f894e83e3271410d89f081e30e1c1c88001007600fc149805b0d121a1c2b2857703e2276c766829e806b28142108a28800300740318065072214441bf838d000200d407888c505021c1a078c511072200740318001006a0034032802f06fe0e3437c8fdb034203c4889907903e903c600e8065005e14441c88063000200d437c81a11f5e0e1c03c80ab0b0e4084078897b084225f2078c9d513d6086c4df40359fae038c03c4001803a01940b88063005e0e441bf8387071a143400780f10ace23147eb80e30b0e0b5c8348101032a051c912859b04e2) (ReplayFast.packedGroup 6 0x31ae29286a498473ff4611807896d72dac6cb495b92b631aa6b1c10f1ff934ee10a82271a75357e010926b0261055e29c815703c5353e3188ed699e70ef49664c3b896612bc61d4ce7848a01e266ec00f025e04d4045929e99a30ee40e74cc3858e44725c9cc3b188212bc61e46478c8e1a82559c22915652a8e10e8aa291e323c410e8229172532d624984f0994b149c8a44c918a72193c277863511112abe29c852508c63e2a54fca9f155e357c10b8b12955f08c410c8aae98fb0f7c8f54c6d876e19b21e0cf2f1d320f02635cf67166d30761a7895492b7363c7b3895a9723358c6364b8f9a9e466c68082251a612d161638374952711a427484d4932b0f748db496797224cd45a3490d92ce009c25340a59dd64af2035c1ef1f0500ce019806b01491146648845119ce4d0465a843f1526109466180410876243466e44d98d2a1362486c22b267a007463549098ac61792228c90d15264d0465a845119ba108c37a8cc288a3114463e8909194a086c648490988a231f499d890d15263fdc06181a108a231f49a08cb50aee0074829905b0b5e019460e8cc30b1e00ec648842119e62e3c66880a71211243699f8451992224342288909921233b2228c45115264d0465a8995045211542138c6b168a330c011804d20792436668845115264d0421c8cb488a34d145a29341196a16542288cd1121a11546764451a682114465a5345807e3f5c01f8cd1268a3c746615345a682108465a533ba67631aa9a0d34119214cf611a933ca6834d046738723045631aa9a1c58f0b5d4d067d38c9118fa084c3918c6aa67f31f410e8c90a67b161c652533b84263242816c01f20594cde2ac840aa663000c20c52d9877a4b6298ac5730ae21a72973c35b0cfd49f60f081df09f24c52925c01d20a92fb60db911325f11c5e276819d0e2e19ea37cc6f918bd278e1ec823f0526080c34283bb13c6444c0db924a93c70eec34283d9047e4be479a89e295a32fb40b98ad09b2f365c5a842678002099a910c39725cd06fe28d81be93ab00044ea46f788621bda4ddc437137541660009058a07b000481e454b8a46152a903c4e9244147a61d683f6946f148c51b51b98ae63df200bc2df002d075e29a81d692a7011c4a95045800241128d6c57724810c661ec8318a1c7284c8d6402b9e4a00aa6b3c3b521c50e2e1c591b885cb000417242ed80020bb25e0c6fd0e1d09fe23684a284f709fc5e0827b1acd46de342927ca3130ee48db4795858e4a4213ec79504f9358e6b18d45043236b26b1c2130456358a89ac61d19c517e615785f9226943f605182b10bde2eaa13ecb79171609f45bd50bf88ea42a206dc0db23113ac62428f5c9a830f6419f4d378c4e0a5a632c195034213520e0c39b0a3e0702562c651158930d629c81e29857222429190be86df319459f9331266e2cba171ceb106de0b8a5f3d1e907d12e861cd90fd23bd152e29b84e90a952b160818e9e83a314b40e8430f958a2e841878c2e97430c4c6158d36958b35dc6158c3484ff17b45d6827f04fa2e8249ec8e31279288651092071a82085c5624be597ca2f9c10f8c06a40f08a41098ab098f302e459149bf935e26fa62acc55240e31e410b8c629ee704ec7b95339895e331218bc675062d499e1e386b31d6313d475892809d7714cc09f8eba97f3499c99c8bf908722fc299cc427085a2fca933ca6714ca108453443a18742499a99bc24f16654cd60628a94a66749643874c65a66231941268c8aa663094c1288c56a65f0ddc19a532d8116024c00747bb8b261d0a3c7c7bb0f1e17243c94adb8dee2b6a04bc0090006025a995c3d7227126164c281d89de300240018ef0a6530b241ac8300a64b147c03f92eca6470f743a6532187ba02c40ef531f8ba21baa8c5c3dd2639443e0308a809de314e40a280ad03c128662b98ef093e70ebc293908f07da15b498c89748dd70e7488783ea8907120c375893093c708fc77e82931d92462c135496b873628644b0494b8d66278a489c00112e627cc4b5894b12254c7629c874d1d46078a75dc3c5031306240ec4d438dba1d2c7598ebb0d1d1c861db86a08dd71c84375426784c2099c1ca4c2b86220c346a1430f986a0c3c615531980da008475153179d424c561bb81ce8b6f149429c83bd07da423c8b5874d03c601b475141398b2e3bb42db8138a627011c20c52218a6e3fd250bc025142e103c90fc57f0d49479e2dc917780e2112a7d5c41b1ef7157c2254e898006401a4eec0e322a12756013903c935f26bc5428423150526be21e8431194d26ae35b8da121f1268e24b8f30933f007c20449999da21aa24c5d0ad09a5261e283850d23ce4c7a43fc5eb1ef6128a41cd1510d9520d641c85d10b9220d241cc8390b9a21fa4a5c6890d0a15c42f049458696487a4a1c01b007a03d40b58fa1026924160008905134626bc16e8942920b252c16d82df1289178e2b885e292030004480899f120a094c4ee497b8b2a469a2f1c62f0bc525be34386850afe3a222b3c56712e5246e9108710922708ac4c349018002244c48089aa9227093c126891a91c300041c8837f04d63adc4f945678ace261c115800112d518a600c80648acf2664000868907221a1c1bf896f0b2a15942d888d90aea18d413686290ace25ec4c5800112d608a4227845511c23eac489490184a2)))) (q (q (q (ReplayFast.packedGroup 6 0x162c2ab49f59a1e27d2926c3b3249945a61de92a29f73023c0774f01820a3ee2612c0f3006526e612082430895079e1d981e6922326e43f84873820e21ca3d7c01b01cd14ee88980ea839314ec61281c9011a021c13a916903c1072629d8c2503923c048b48275122107261da812703911e5e3d785ef0f2d20ae9c08857057a20aa9c0c2b1054620ea750c5ef11312446750838327024c5a417c2c512220ae441752df9c5a39742128e0483fb07f4013802303a1475e6408c890876321a018c23f00610bb6176921ca1e3004c9e892f883cf1d2c0f34161a26e05827efc01d00364b7c8ec4d1192423f7c19284d6862b08c468841e7a1e20c520b0c16123ae079a9a8c27d0f2d2546391895104d934c69a885a8975b08dc1148d3084f709ec5d653dd814621829e1d3c309ad4e9e9d38860a7b73d8413553d98af20c129ebc55b0b5d4f561e98f34969f2ae40628b4e97d70b6c5f54031840600c496d83948d331a642eb90a8a7a7004c47d93d18b86415a018c2d1040a00c29e7c2ed04d54f3616182a910d528762348a1ca7970e240808f60a52b31dc94a8c98a7930f5c4ae9161278f0d941fa45b38aba16ca8cec60d1999079e0b0919d03cd4f167b7932ca78711bc33e53c188d24ee49db8060a77f090403c53bda00a127c35253bb8d2a4e729dcc01f0036128a9dbc03d008243b29dac27127561782985cf09215a0cea647cb8d191e032c548527390fe1292923c0a310c5458e923827087970e5493983cb09a9377e62f8ddf159e085c6a54ddf845a4c2a5f7c50f22c529be5378ad917de377a9d9d06509a14ec60bc8a60a35f08fc1d690f51dcd05b60b68a611502060c54442498ab20922732c50f24e52dc611f91c900c600748d7447d96e2336c23e8caa93d327a465d4d999b324ebc72d860d1cc94ebe30386171cb93c6e0db8f1aa14b429413753ad812e46ea5f7c18117dd087e55d8aab043e2bfa9d5c2710afa09aa668c46919a149ce286927307294ea6007932d00f1458e237927322c615929d3c0a310394e86425886702161f729b5c44708762b72442d3a119d10c4618884031109445611f83b3209209b488a8637012e07bc9b546438b22190a015c4070afe00aa9d2c0750a294e8e23484d100963eca9d0c42519894e7e085896aa67f160c1375201877613ec23786a126f23bb27cfc14f0a764cfc7cf4995847e2652511d201273e1094511539f997a10fc5425201994e32b42198a82944b06dc90047a3803e00a40d24769944a007c1a5410d821a1ddc3b481050f454e76138826f004e3d829cdc3b907d94e662eb907125b14e5e2de939580ea112a9c8d391068f0d1c4435393858a0ab44355391868e1f141a88870a71f21d44538657113d432e865826aa7174e2c4d6504d89f641329c6c7b50f7a195c3d2538ba20e44b28adc2c9067d213e8ad89bb109e37ba9c4cf6100f14e1e6ef8c4302f62b629c2c70720a212829c1c4c91d7b3eac28a47c38f863af29c0c4fd00f14dfe78490811db14df6006847121514dee2b1844b1e8905260a98148a487490c3a453798bbe19b29bbc2cf236d4dd620188b899a30ee427d847119a20fb40498134a6e7112c2b1855f0cf9428e8138d0e829305240074d0184d609bc2b890a295672acc68049098aba24228eec06907a647741b25371863e3cd42f98294a6df002c00181349a8308146a0536d8326405a0dec351020a06f22dbc3dd0b6d4dae81e8296a6d3177c2eb8564a6cf3e2414a5365a1a622427fdc55d1ff54d8e01e816ea6c3007c0d65133847e0eb4773826b0afa00d438384a69f17025c7b24f71a13a48ea444c4ef1111286e1bb8a1a9da3119488e473787723dc2362ced109e90c5636e83148b9f019c11c45c58a6a0f147c5851d073a1bac40483eb0b9e17143878e970e1244cc2c486410be1196632c87370d893cd63438f34a317149c8c54ff187724d5a6c7cff102cd256e4ad8d8ea6bf05ec60f508b93a2422c06c535d80ce2b729add06f1e821d129acc549195531861da9356934f14844d34209a26e08240248c60a6af149c84783ed004242ae1ed815700da1d32018d027006128be2968a2e9d170f1c1578e8b1361294e3a58f66921b07d4855890c8e5308fc1ec828d0e52294c6878205204d4d5635e8928925b0e0c49641e78a7645a40f34bc1978247fa9a9cffd1dc14d462b9857125b130962388159022a309293ec14702a23ff2780d27d04eb02b413a4eb39e023f4a207c3bd0a5a285c0e88029093e103c2bd92d89d53149435d854e958b1d2c36e8eb3158a3aa29a7c6b7013d2a4e29b8a92a69b12cc354534b8ace14529a4c41708321564001840aa68f102c51b53458096106a9a0cf4120de072299fc4d3267b1674183518b87721b8c04583ed0126462a99dc5252675412e20484070006412a99dc6b70a9d466e2ad844a86130c248cd53358cfe1142998c4071e4a15fc34e52cd800a102a95ed33108114a7e29286bea4d7149c1dc86e326320fb28cdc67f0cea11428c0c6bd24bd447629c85270aa1416e1ce91809f170b1428e85c90dd53d9e2e489bc90bf217c051881a9e5f0a4c14f4be997d22b22018c23f06f20b3c13680311d911f0e3e18e1f1b2f109c72447c3887e10cc6fe452b8a563c04254434b992a32742128c96868f1f0c1a3834b10e91f0e3e183430f91) (ReplayFast.packedGroup 6 0x4ec91453d1a7a2208aa27c403113d22962e888a4a88b21dc27a88aaa4b70ddc92d5125828e44929a6c6e71d2e4d349144f8186865112795c137036e3e0259ccb3907df3cac1f7544d83c63dce16383431ee5395e6268e57096238c2275c4eb289907fe1a281fea89b11a4389544b8cae33d2a23c397288d512615094478686020a788cb1725de3c4404e501da03a1702a22c1431285510e0129106a8830b2488c93e1281d48560219214a5974b2c2d753e183724f826dcc2b5057e20f261bcc371b4612cc6dc543f88a2304425a8cb88d031a0480d424b849626f2a1ec3d90406456a761c20522b53a6674c8ec2a53b469c14b51f3a35203b256dcf552539271616182b5108d270609681f325651bde8f98adb138a1bdc4e051cf9e2a1d0a5d6c42d1c692b26119823719390c5618a8bad239d0c566d68315159148ce00e92328b1f0a5c149858f20394ec60ba93b0905720ac2cd53ab848e0a62625cc4b096a389a96cc5f52755017e01f805e9f9f3be47e78296969f14b47dd92d881972d3c06380cb14894f0e9e184d29f9f0a4c76a87530b3240725e5c23f07663f3a53acbcb14e9504602e9410a8774c640d5481b8bde206a3d9c0a30f6550e6077943781d600ec03250a38bfa163c31f4f8781d63e1c07743a78b960e9c851543586b2055433c833b0b42135a884c561221150ce32682d4a8630e9c41b542fa40a47baa16c6750fcd50ae33a87a6a85321a4a13c30910a15056a0a8121282a053c02e81a4a4c70a843c647af80421eba1f2c3c507c942561d792a4a01701740cd900a95eb44a484a86369537016454d4ab1828e498a550cab1154234bc1128cfe95cb2bd458a842515c92b7e9b58ade8d870de43614b17800e000c0b74ab1962e08641188ab0962f358410b8b16a6d7509c9b58e00a84f10d4220844315c13cb666b8a8d03022f7242dc0431e5a216a5eccbd9178a05ec5304aff95fe4ae42178aec95bf2b7c57e54258052102aa11c04b02cd50866658ce1086e32ba4e5c005139527ee04789faa83f000c09742739e4a09ca03bc5150d3201daa0ec9b90a29506e0d582f5034950660a881472225505e2ac87531e854fc602481aa925b14a49f845dd8d7201a449685dca82b45748238274a82716f47a3517fa5de45fa997d3eb083545fe04e8eff22fd4bb60559166a3eb0de49975125859e044c87f4961a3ea25827cfcf91205e039a12cc3a504b13b761238edc92d73f4419f41fd877a14b489281fc8e273e7c8ae45d98bb219b2058c23f016105361608c9281e70224889814900b606aa041c3c70e2500ce35a85350736147c1e3896125da250c4b5870f010603cc373803303b502c60a680b0a823016c007540f822204840074ff589d63fd24e6c3030d2a2732a06d0ef0bcd1f1633a87c49cef389473b843b1d01502e0f7800ea813444c81f80eea7ab1acc3e950f1a3861a8a1e7c45f079d428e2f786909f171af4877469fa1e208fc1ea83ad0d3e4f547c5922d063217d485154078d7a498286dc2bf21b5501629184a4a807444c137472987661ca26a1c3a91a8550061a487c4a7ff0dec1228ef2a7fb196c2e953f3a7e6105a93ccf251e7218fa18bc2c7062d44d62ca82968e5f0ed44e481151ffa073a1e1c51d07851c263978708a1bb0b24182475789e6183c93c44f3a26a323222bc6bb21b90f3e1e784f308ad057626984d708de1d5c0ae53fb9df24b5a9f8c3bb27e14fe63088ce284e7160c13942eb85d648ea9fbc3bb0bbe15cc3524e019c02394421e8afe98f7106c1838c7aa7eb0da47af83668f9f1f3c18487c4a7e74c4c9f553f1a44e48ec3525377847e0f649bb53ef97a211e46434adba3e6271456d47c7957e35fc21e8d9c8f83317c58182311cb91efe3df87c702161f029f6c43d1c314fae2cc8f09052d3b0638d87c883833b040e04287850e15525a2c3a316894f66852838927b14c7e1a0905a87870a841e1931ea7d34cb437153e782762a4a415c245001d1e6e415879aa7cb0af441e477f828204fc3bf53e38abe3d0a9f0c2451ebd02c61ee80b0a7bf0e241bd8300a7a70d541b553219e3604d2226c44d09014ad695a8886816302c490493208ce745ac7ba8cfc8cb319cc32c53d1927620529e7c93b11154f1615b928c914b17344525371a72e4dc42254827856e07ac6854801900217444134f5f87b23d7a3bdc20506c91db63b680850ef54eae1038296a3ff0f1c8ff5371848e0a52983c0ab015e003a018c001006148e644086a3106d3e3e1a98f8ea1e708fc91c90f29edf0ebc9838f6f1ff948e60488be6a31303ac076801901391a7e11f8f2125f24eac00093708bbb1ae41d8869f0bba09c4602cc0504d943ce1d78091231243cc91c47d586ca01a2040c0810fa9287e2ed8a1ea77b1a8c40153a9933a0d92941d283089535666ca8d590436373a402c5c90b9a20128eed1dd1de93ca603f8f28a50716fc1ca47ef916e041c3f752018bde21824efc6b113bd3f2601493bc9d173d849d448f188d24802475c1b7250517e635a8e8a8aaf1ad42fc42e386a20b8a01bc0370aad20be47888ea905720ac061882e9a2334447e453af8c364eba9c0c3b92789055e1ed81569a9f15c46a74309895a0c220f8c03b03e14a8e06193d297cf3b3c11f83d525f20eb49e7498587362f9a4a1c3c51309162e0c789428aaf)) (q (ReplayFast.packedGroup 6 0x9961b081aa83fb0f641018fd12231050e0a181fd0d5e24a40fe826506d50c5e35988b484cb09940a185b71136207418b888a84cb07f4357814304ca0dae45a86b311350d161a286b30d62228a1a2c8bf0d6a229a186c8bf16962122132c3d90a4e06cc1de911f12c6448c2bc866d1e6a095e11f93fe83fb050c0fe89f312d240640818265061a0d1412b8b99102a330c410425783fa25a40a1830d13e609941a29019020617ac087811b212601ec9aa852706d64bc44208257116e223c3da82bd0b960e7a12bc1eb074612b433f86570a3213d469a814b0ea250ac44a86ff056a172c12b436b8746050c1ea823f1d9e0d0449387950bda22543d382c307fd0d164149469112d0c368a081fc84cb25a49aa86bb12ca1754877907c83fb050c0fe826511360dac186834507ce14e41ee81e31ee6222a1f3c4ad27a220543ad94470e960ae427a88031e0620821a2c7a707ce1e0a186c30d068a20a444b83e78a720f74a2643458b6e3a9440a83f910050c363de85b70f0509960a181fd0e020f64132889b116a0c343c18531068a13d44108f0327790d161e383970e921d5474b86c90d5617b4018880305720d3c1f3430d82860f6413288b50f6209dc15f85c4806306cc1dc86e3011600c2132c52703660ef488f8ea50d6e4ffc32389630bb2448a0fec1fd061a1a2c35f889b1da21df41d18264861b07f41a2879f112e1ef418688be8f3f050c2db836b0efb20543c1830d10490dae1cb82658a6609921a2c1fd0286229c44385b7058e205c1a2929084cb3e0444541ff858a0ae442341fd828607fc0fe868b0d7e17aca2588aa83ff0f643808527223e047c27781cd22aa1afc1bd854f0a06128c7ce857f0cd23b5491641fd8e02207444d814303fe22fc3dc8265108e07f415c928c84cb0f6411f8937040649641a7870f06d507fe44d877d113607fc77086bf24f61ef20ffc89b0a4e050c0ff83c5072e050c3d882c507d61c3c37e934d033e321a0ffccfd07da1afc2f5884903fe09945f1477d872e050c1ec823f126e080c3d883c5058a4ccc1f546b98cae14640a543f98572511a18bc343062d0c36162944683ff1ad41e38bc08287050c8a688768297470c34741438296050c380942682971ae40ff814b02860fe438086b3061a047c3be82ad24c51ae60ff814307f21c0435c478ba02e078c39bc37717390c3629385390e8a286c1f6414b82860fe429389f30e0214e434582d7077224dc781873707da00240a59463008a011c18686b90f6a1acc156877da88e223a35cc6b9055a1ec235cc6b31e9e222a186c4ad0cfe17ac9c794331ad2314c72784b11cf2067c441830d1bd50fe63be886d028627cc380877d07f20b5c35c8859072e4e4c428886b06861ad4041477d87f207fc45a814319fa043c16b86b91dc2447c1de86850a4e14e425681b30efa33cc779901700e214545a7890908e91df667e810f1dc2447c34282ad0a4e1c0429c82d7095a06cc9cc808b0896145423a864512c61abca23888a8d73149c29c81b3223e3b848b586b71d4a258c890912283ff050c38084ad0cfe27cc0ff43f98f3a050c29c852707f21ef41de8cfd1d4a4cec5ce936c87f3050c1fc86af1da10fe61fc81430e021e9ca23852d855e1ee21fcc14313e61eb20a1c81d07f2050c3d8894b10c10fe644d89691156050c44d89690f620b5c34585eb017a195c9d38b8c83ff50cc228414390c2050c05e87b1274e442a0a1c89b03fe050c05e881f0f3e0ebc35e83f9203212b433f8f63032220344464143875e0b5c2568ee119fa45ac35c8a2f00f6040c087912307f207d491585c302de14b40a1877d100e1e2c3fe4143895a19fc416884d028619d40f58c288f170ad41cf452d99fa0ebc35c83f91dc228bc915810f095a05bc40e83af0d720fe4256867f0a5a28bc5ce878b0146222c406c1430cea2dda3c5c3af0d720fe467e8ee12246170c081807b145e341c3c541ff913622d480c909312d20b5c35d89650baa44f448a80bd22be01a410581ff033651ac40693dd105d51ae40e80a3105d07fe3dc879d03fe1e9aa34c3450f29214e7508852a8cf0ddc0f1540b8d0a4ddc8114031847e0f6479a8ed9040a00c4813826ca48f0e5c3f145f18b1217c2811c3b306b24f84a2082c920464464a05479fa48e1e7aa16c0f90269218e43180a3103d2ef69d387b09777165419d47b3a85a1fda3cfc7b30f3d2ed65de8bbb095e2ed2a32c03d02cd4bc67c89099039521ce1bc92f08f7f1efca30887283bf1064846804703bd518e0a281e0a8c3041408487e8a8bf405420c945d808e039a4dec03d01d907163a586dd075226f40e285c300f640daa2dd23f116d51661b081ac8a5314a42528fc9094149361ac924ca8af46a407341ff8bde0b1c0ff5455855e511a1d3c6b1074d51061ac944084e741bc1394c1d878a3072175c38905d5330e28c8cc2a86712b495a4c238012308a861d0c312194dae26e936a938319944e04bcb811e2f2a9bbc1b726ed26560da899481ff03fca1946998d0a1a622e2c6b30b894df60db937c9847003461146478d0e191a489c37f12252dae5b58c5ea8a7038c8d451459e123d32694c5cd104d206e1bd90c49017206c4054d078f3a45143d34b4b83d6169c63149d793ae341c1288b4a93af34a44eb8d9ea8a3426481781aca87750ec0d652298dce) (ReplayFast.packedGroup 6 0x6361a9818c9213037ca1d418b8a6a0f440c581d891cb211c441c6b11091204e8d393f1041d1e3e22f8918818b2a3459f80c5171105fe5e98a7102fe2f120c1c78f14ea06140c18a5e8f1f29cc61e818117911d964b2878e828304fc0a0881286af1d940db837d036a0f544419307015e1d9c07483f500421f2c46091f106ae0c9443848c1928223240b9894c910706e40da80b9008a00ec4648971043a25b2438c8e510e2000c96d476591060d6c1be89030b621d94815891c8ecb0e3c1ea829511060df448185b106b606dc0dc83d5008a3bac00780e907f6009446085490ec9240e35e90c6911b03a496d838f06fa004c2e1826d1455220e1ea837d07e921c6472899b230d21461c6800105f9212e64f8a8d02fe2f72417c2f306d1207e2ba857b0c7d076e1d9839523d601ac04787a6802b3d9c36389470e92005437381d9184a076a40acdbf1aaa086c6bf480d9f7e3ea2403d3af1b32184430f8e7a8ffb444c007826f1e4a00b23d3c37923791bce0ca900a89cf016c1064017991a139c6718595002e1ff4547401789ce338c00b87a719d632344c6803f208a3e9c6338cb1044e32842278455034233349758b4089cf005c6468237045608d45478c6719420684925401799b2005c6718f09085e330200bccd9191a26342ca87a719d6201c547904518ce093c1138ca11f6a1c347d4892f183211446788bdf096605dc23d80170de6139a403c595191a1ff6114905d18cd1e9e2ca89028f3f25e411a821b044e08cc6568c7318b64114541477d99aa12c465e40b794fe030c63792d7042e315c922899b016e2c8a3afc3d90cf23b0a3aec9f306e919662da86410ad2196239bd155023e4494277808724fa50440d2470587a214d4562875b0dd21aa40ec867127cd1bee092866309491b2636486fb0e0a086461f84b11b91088e117822319fd1c2e6b08d2f042a3792382cd49096230b237dcddb04323532364cd151842344a362d0190d7d1ae654a935f19bd17e603680df24c9120611f92771d9111fe04b8fd686eb149c75783ea868700140018bcb01810c2e29c874d136a4c7215dc5711eb10a8624090e508fd0a0e1bb903484f3326c5408c0b035605ec3e542598a4e272211ec0e524a102c698380e6810722bc05885f90e0242ec13c8aaf068606bc55790bb0e02020c355853121760e6411e9449288e0aec435423da1761c0444a825910a1020e29883c70732212c43e8871054208f435a85ef13621c2c041875f06160a0a1a1c3990fc61f9c3ee87f90d6a512213cc0b10bf21c0485d86b906ea0e643628343068a1b24a24827910d90d0e85d83428d93225c349888e8d8b1c0447c888121e221c235cc3990fc61fec3f387dd0d6651222fcc5f9103909664d8875b0df609622fcc0b10bf21fc2355c6b5116117e660e88768b8b1acc91f43758a72193c8a78888869f011c5cd414d91c64a2c22840b18b8a02c42ff86bf0d6a0532058c8770b8a210445880b108c60dd427785231112154c28186af0fe222d4290881d1a861c441a7905a86eb118c1ba86af0d66154c93c87fb11724dd40858bd5033e27f21bac7f106ea1aac45c4375a47e22aa058c0b1115e0d0e231853911120c5c380839706861fd43f386b90ff50d0e38088b5111609e60d78397078e0d0c1638675288e24ec91e875b0eba219c1ba870504f1172e163923d115517162e2884110ee172c2fc88ae8d570d3c35545f9916214c41cb86c50bf22182362c81d069e09dc06180330fe11aae28d939e8b971c0405888af11621ad4458888b28aa21822e2cea510810ffe0a183ff115d0fae1f38143115e149c1f583ffa2ba1cdc1b643eb8a4e050c45784ed0b8a0fac23483fe87d7050c45784ed0a6e149c2a791490bb218cc31a85cb0d5e0f9c2f5935b0d8a207444d8f9907d60ae441b88431092195c35546c58bd61ef49c687910f6a100c2e88e228d5732cc672843b19b517160a188af09da14dc293854f22920f9c35585c50bb218d43168b9d017a0ddc1bd82951e124d6c37b46ab8b96050c45784ed0a6e149c2a791490d5618d435f46ab828622bc27685370a4e153c8a483e70b8a4d6c2ec862d0f62226c37b91d71e120ab415c829710610fae1e283eb0e221d2ca2288b48bb3149c0a188af08ca45220ffc1ff27ca228a2e5c527028622bc29b914909da4cec23245c5a25a4554a2189ac87ff4ee49c543f995be4dac1fc8e01087238321fcc44525a9034e55a8d6f01a62d321f3c031028622bc27685370a4e45242a786bd08c90f2e7228e1b084639c21cfc62f22c50c7636286a884bf27842b240318772050c45781b309da14dc49b81cd02a6097c11f8031008e00ec94784d709a6143418e93c30ab216448ed86f68063097c0a188af0a6e149c276854f126e054c8a4839f0d7e18b496c8031052e01349e1425f8772149c0a188af0a6e13b42a781cd126e45241f386352682097c023803b0ded097e0a188af126e0ee40e6852707da14dc276854f0d5e0e7c1f391490c6a4d041fc85670c6617ac0a9800b0dc606cc8ae83df0796097c4dc85850a2a11bc5f7841509ae4794027819b0e7d0fe60a984ed0e0202f43d883f9033634449d388f487f302f40d5803f274e2e1c5bc822316f90f9e1cf8527028622bc29b84ed0d7e153a1cfc143115e149c8a48ea508c9050e8a6814310ed))) (q (q (ReplayFast.packedGroup 6 0x21e408386d717a208a45e6474f8cae04144218bcc8dff1a2c85d8e9121de030c2f386ff10fa20d46778c8b056e239237fc6570dfe22da399c1d706b61f2a381c1b906ae4622363c1d70d5e3a441b980c321761b1487486ff247e1b1c40846ff90421b1e1e889cc8d8b1af435781bb06b63a4409983e10d8a1bfc43c87cd020a1b1a37fc1bb02661f2c08386c797ae2f4430d86c68d8b21f448e88b686e724a435e86af21761a2c0eb83411d221fc48799093212a1b142f3807b0206096c39982e19022200c402882684b730b443e88470ba21a8c5fd874f0ea21c0c37f82e106e6096a616c3a328611cce74889290d5e21dc39980a1248649a2399ce9103ae24a435e8c2d0fe21a2c36280ed0e663dbc01e88008e670d6c9b78732985b24a434587f10d5e159c35e81d70b6215042a3854907e60d6c74881b321261b14043808d01c2039418c82470896145407c8941026a4fcc614c49d0ded24a649487f0984b07d47c8801d01dd30867d18064980744247d4480183ae0d6c748912b015e25aa0ebc3d920f61fc40348c0303ae1af445941d7980620043a0837b218a02841ec8379067204ec85980690d5e3b3c35e8847104a488c0eb4c0390021d041bd90c501420f641bc8339027642cc1d880690d5e3b3c45a881d03ae1ba43a58eb910812006400806897f721f40f5884690033a441ec874106f20cdc14783ad1f3e0ec45fd86bd10023e5c60148018bda1abc3a0837907620eb41ec86bd21760ce409d8c2122e62002610c5c90b9a2122601cc031842342c11a8d2a984308bc1138da4980735cc6f0822b1a312ff61ec90fa97f718942f3496b87b225aa421c84303d621e25a7c685169d1f7e5fa93468f7f1efca3087de8213041408487f497eb28dc0148e9e8fe721f408287f297e32fd45f88bfd08762fea042c0850f192fd65fa8c0308462fda5fac42f17e930762038f25243d30668dd903e9827149c9358ef297eb10945fa4bef97de304c73084211c39304e21584251c112fbe7188dfb086e391a5efc543097d2f667f5854e979336f46e28427159d2f161aa87ac97831a84776864726f12eb62749207065a43b2559cab31a89246e1cc86b312360fa25c3cf410812007c0d441ef876627ec0f793d904d5277e85387ec939b1ac41d489df170d155e04f8663139900ce2ab8032973322f42a588b8939b27345c4cadf06cd2e1e29a801496fb0d544514b799ba22de46f486151bc52de66e88b790c1637825bcc6051ba12c2e578842b16152bc657f8b77088210a45784b77888a110c5d64b4f868a159a5a6c1070d8d2bfe57f92b9088e10c47144b4b91c63aea5a0ccd9151e05ec60c4b3f894a3c8c6354ae589f64102570c3691f1e2f4a56fc3b321b929d618282c906cd28367d0840c937730ec6e542199aa20864385484f941a213c4dd90cc94e7305c5398a8c934b26944604a7382e62f724efc53513bd29965328a69086e29b2443c5b114450d361aa834d110d297e25e92b085fb0d9c17e4a2fa7720192515cbd9145605cc0c08c1294572a240bb8a70943715fc6354a0d909e283421c842115e12836570842d1be5274e13a901693930d648cf49b5871e50724d8c083271d26b6826914892e3051c63e44498482022403c84492769120607280e31d9212044b8498d80b6017407280e3271250424c2c5592085059623481651f4a3c149be84a30ab6102a0dec39b037925c614b8249234d25b68a687ca929b13841aa8eba8fe721f408487f28e130f1c384494188d211c409a49378a6e13b475447218a4a1c8248ec6af247e22cc45143a18a420e8248cce250ace3a0473b843f097a4054590465995ca196421984271c311966721843f1bed17be72586171c8513662ff84d90cb20abc2d385ef217602fc2d88da6920324049848abc9203274c21e84311af11f5694387d51b16111c6c647d5886210cc6ce44d982b2136438081590cb242ec2ff8ea1017e169c33f92b50b6239fa26cc4ed04c9132e2a9929f0a9909968b0915d029e505438980a908e2504413242e59de214e42938d63023609d498b42559b6a186c734421192fa1f520b0c4cb26e614520acc5ff123a25d405490d10ada05648b080ad2656196485d816124c20eb488986af0ace246412a824909b208441728d010f4e4f249198aa885cb0f5c1d683f5036a0b949e44255875a27ec9e441e99e4a4cfa0b0c91d217625d405490d122c20f5c32c825502c207a42c18f39003e2aa20f4c1e907564cac2ff85e72176247405f8975015202b42b68539036a240407190090d5e151c2a485b10ace4e0c37b49018bfe16c4441c45b1b3107a62ff85b1123a095485d8975015243448b080ad03d2101c2c1801f0ab208448b6884084ab4cac2ff85e7123a25d47d089191082038448041e9a65617fc2f3891d12ba1f2c85d80bf12ea02a486889f30cb204cc22d88831b3203840718549005a46cc0f484e504a9220e85d85ff017e25d4054891d21a24cac4f9856d0cb2366407080e3005a07a412a84e52366130c48f87c3054a220a12ac7f511720954421491da65627cc32c88af116a1fc429883a913bd24662918975015202b429c81b522c211a428a844b1f56158c2af867d240d196685d8860802b172400a45ad8d660e741e3853106aa0afc5d085ad2426261432c8a0c922b147c1a9c3d12601) (ReplayFast.packedGroup 6 0x40c41b7884084230f5400a8021031a3dbc04e80ab0b3506361ea80af25de0a4c4ce83af20f607348954017802a0f5477a90ef07f60dec1088017031a044c09193070b364bbca2b418da1de0f5489c806907f6084400b819f21ee179c2d8897d03360dec77a8f41255208dc0c6401780d20f541fd821106f643bc89c8015002e48240cc8195015e43dc11b85b10bce063487b90bb062a42d458b94170815005e1ea83fb04220dec8779139002a005c23194530b62179c0d284ed09de4fcc0c68315a82e101a00bc06907aa08442a984ef034203bc83780ed09da25f489c90ef184a3bd400a92e706322f1c815859508a20c54353801686334fcc1ea897d17f217ac51088ab10ee195c08587fa846f3c5420d421187aa0054108418d8f86247c0c690e9109d063630e86190317390470b8427162504263588828802b0f547488015227206340c586af25263bd4877806907f60c9c194837b06fa0dfc14a8597021214dc7f2830d1f12118c35785af231e18fa084c293052a1abc3e59397038608dc81780e30aa2148c0848bd1179e084c5e64237852a08dc89485e70c463d3211bc6af052a0a4c9cb81c30f9628ac2cb823708c618fc2a88fc30a4604245398bd7089e2f5211bc29505264e5c9b38f970ea642d426084b9080e14542a1884e838704cc24990b683170f5489c90bb002a19c418c818b105222f435487610dde40ec3e992930c421af40e188b28317062c11b430d8aba4c420c5c319031617fc1ea801503860fd4193867103d602844d441c38bfe3a4400a83d52272096c0c6837b06fa0dfc1d69367040a0c9c33d80690aba3fec0e185ab03ee3e244038b791b32075c16d8da90c2a36c20ebcd0d1a11070e33d85630aba151c2a08f890c924bb4225418b831a075c748801507aa44e418c825b038642ec33890e903160c341ad86c5026643bc18e418ba176005433883530e923a5c0c586a910490d4e0eb85210632063485d818b117620941e893010fa24094351884683af070c0c683d5227242ec00a86710ff61f5c354875b0e9613d43fa81d70ff2062e0c58f6283af070c0c683d522721fec00a86712176075c3eb4319838606341ea9139002a19c418c823706a6075c3fd435386a60f5489c88b486a708dc18c80150ce2294c3ad86a88633070c0c683d5227242ec00a86711d2243a47d085eb061a0d6c099831923021af418ecc2517c50c6645f945b0ff10c360348f631166209418e88b685c304cc0b6425ba2123f620f5c2931dba0a5a0e1d09300f6406408183d520f60d04879935522723a440e1825b117d070e87983d522724d542f383af1d224a940c690bb002a19c40e182e103af2664934418d87aa44e485d80150ce23a440c681d70fc6204487989992471075e0c683d51d221abc77a87e2831b42ec748818d102106ee0178e9c83170d6c00a83271d220f5423191810d7a062c6128fa10b2e2e4433d855d2035063600a867103ae3a441ea9139031a0c9c0dd86a90eb61d2c4d480a105260dec481887d1d7222020ebc015031a0c9c1ea86710d5e0fec1bd8295052617b4050853507a2436435641bb9d2206ec35790ef106d06ee74881bb047e20da0ddc015031a0c9c1ea8293014219c44d4418d87aa44e485d80151d223b3c0348f630d5e203c41b887d0ce21aa47558880802b0f5489c8015031a06ec45f93550ff506ee74881d706820d6c85d83d5227200540c690e9037620a445f88810fa6460435e81050a6a0f44612884921d607ac26e8bcd031204cc09f8fa1117909de489831e838722042ff83af21e64a942f38d29109106362ff801507aa44e40eb835b1d2216c444085a7031a0ebc87992a5061906363e980590ff604145ed8a8b003624bc2558715067d062e1ea84630dbd005685d881d002a01ec1ea818d0bda4bb474881d706b60dcc34587cb0a420ea40dd81c30db61b94373875503160a6414b85551f3e0dec123877b12061b644a3868f0b86194480f85b10aca23342c2418b8142274200ace9103ae0d6c1b9868b0f96005426e84e92176062a11bd0bb1039005674881d706e61a2c1a983d5227242ec13b80c308c643a42fb8ee7121a0b841e885350d6200520c6ce9103ae1a2c1ea9139046e0c640c6835308c617de2f3909d22650d4e29181d706b61ccc5728a2f01dd063611b818d07aa44e4231854928190c6611b83d522721bfc23180e10bce092449c85f70aa908de74881d706b60dcc34587cb07aa44e485d86ff08c643a418c82370d5e42d41a9423788c616c43a789a10e464264817890d03ee07d451b85490ea63e8c5f48b21046e3a023a7c52107520b842e486908633343c77383ad047e09b40708bfd11a60c6237fce9103ae0d6c1b9868b0f961ccc7d093f30a4642ec37f818d03161af457285b1145e2bc2399c0af137a20020c6c68b1f423a440eb835b06e61f2c85d818c8dff42ec748818d0aa51b7e48186bd0c760dec31e8571052a1dec2d746d98d5e42d485d83530bfe43ac0c6c4dd03170d040c6881110f604fc02c818a831b04144d386df0db206321a9c5210d6221f4412835311751b1e5598aa504262a8a345c7331d221a2c0eb85eb06e606ec1ad81330d8e1bfc0828be08dff1a2c2f58be1020e21e2363c6c721de1ccc1b981bb03ae0d6c748813307520d0437f85ff08c643ac61284dd0e9e)) (q (ReplayFast.packedGroup 6 0x5b47c7902904f10c8e04783228c3f50ec0774119823203ba191cf2113950466292861f0776285c04787bf0baa03b45728b3f06464c1c9bb811302320d8a191c0ed0c3e0eec3df808f0a4a2b9459f93190d4a177c5068263142e02247b585c30026175485380c1008e0c8c092808311350c8e75280bf02060d0485387cb0e2a46dc1ef83231682214c42e8b4b10151efe29283bb0d4a170c00986a10a7e03bc0448a17090a1a6230fc57f01de023c20544ab8fe61efc15793a0825b04b42554033916e227c41080330fe9182e30f860b1add187e30f860d1ba52206160889e90f71ad44ef417582ea05f40bc8a6a90f321f41a888a290df187c8ce48439086211630a86171909210e656844f199120de64493f9199120a69378804904f130c42746db8db63ccc5fc460b8c1635d2240d0051436102a224c50b08e24efc00742879e1200740209015050e3fb441383b300c60194075904708c6003c22486bb04fa21ac2408858904f1b342ac924090231c8c2d884f6901f221465b48079df21d0c149415f87ba3c5411b93f3060e057a3dfc1710f7d2016541842d194d200ea1587b684a327fc1288b49049e2da2128c24d04a23492400c7bd0d661eb206bc0d701a22d721a6c34d28021f223f1cbc90fa74564565842d1b751f3e40f840c8f9b012c5cd473b80ea1cea3e2c067153514ae77483ea895312a42958ee28ef7325c64c842b19391db6642860b19191da62d9901a8eab2dec6098c088ea34f8493f474f8e9e18643098c888e9f324c30b8ce88e674d5c1af8a808e3f48148a84703878e4a043878e9706a214d491086a9128604ec3388a93115d1bfe79487708de701fc8c146e5882e15842af86d88dbf35f422a8d9e810302043b646db94ca1b6c5f9844517ed1b6e21f843917fd1b6620c8009001642fa362ca2b0f951ab65e993b102fd1a3e099868b9f1a1f2a32ec5050a9d13de27b89f113d519262c192f48063429c8a680308c0b0f1c48d45bd889616f49d545fb88164c3420444f7882227ac211842f1afd13860b68ea70f9507361d692491f7a15c40e6444d8a3e1c7c08384e108ce113427b45f7915621dc32b88b48bc7020c27690f68aab21f445f8657116d12062d384808957198c9594481858217fc2d88c88878314d41e0432d9e3a134a18ec4ed0349076e5f681da86330d2c3b485fa85c30e247bc4289848a459c03c82930ea63b54a094287a7d61b320b7c2e10f9503fe11f80170d5e00541ea8567050e42f407f8289235103fe00b86af0ace0a1c85e83d5002a08fc35e94171d9e0eb405890bb06320d5c057937f072a03fc18e8481034a03ec1968a0902dd120678d803520fe09aa18ec0ab047e14fc2a28515272e4f8c2254319a14e08fc2cd920901da4aa42a481a4850f0f5400a823f002e1af4a0b8ecf214e02c489c83651d6a2f2c5f38131260e249c8d492090f963d6446089f48163005c357801507aa02c411f8ecf0ace0a1c277854906ca3ad45e5930723e50a1e0588ecf047e0eb429180170d7a0f5489c828708d2254425184a105ea3dc2143c017016208fc35e83d502ca0a1c00b86af0ace02c4767823f075a1af400a83d506ca16c475a8be72226472418c4287816208fc1d680170d7a0f5489c80150b620a1c240831992a21bda143c0170d7a02c42d890bd0d5e159c444818d0a120a1c144c05d01be46ba0e6d197238105968e78fce816302c40e683d502ca0dec1fa8015275102c60588fa10632405400b86bd07aa05941bd83f5063a14fc0588015039a0914144918886e7235c3e242898b620a241428fa10cfe09141238391071e168c1b9930706ca19744e0856486e7148c23690a886330c740588fa1002a42ec0e6816902ca091c1c4801701da03bc14493f30632213c24b802521fe4c1a18ccfa127e605a435e83d52272178c3e7867f08a20d4c18c84a506e63214641842d14fd12966668cc1085a2a3a1b9c6110c0e332a1a9ca71182210b4607431d81623e8400b86bd063a4fcc2d8818c863b02c457285231f42005485d81cd002e0f540b2837b07ea091435e93b902d20d94861886f001e00fc2d88f4c839b02c41ea816506f60fd412283890a4613bc57281cd0423016c37941cd86f60734122917f01dd063657f8af116ee2c2c57740b182ca09141238391071e0dec2918017217600542a48541089614542368469031a0734a0880b1162e048c0d240b1813a02c20c6c52302ca0e3c00b85410722091c122844b0a2a11a49f980150cfe0f5489c86bd0bce15241bd83f521761f2c0b485b106ca47f40c680e504224acc245836f13d2238c42242118b6224bc7a6418d87220e3c6148a2a82cb148c00b86af07aa42ec00a8211031a15242a08567063a1f2ca298a2b02d248240578164863b005c35785670a82152485d801507aa42f4a2981a5035a48241f98357015e0e5411b80fb175a05ba0c6c2110a46005c35e83d5227200540c690bd09de2b9425284a3221215fc3348ed51e8506367d0821107aa42ec00a8169031a21bc87f8379278d0c660a0936485db434c44a418d8422406438180170d7a00541ea9417031a0bb40fb418d87aa44e400b86bd031a21042f3836e831b3e8400a83d5002e1af40c6859b239e037c9838025062b16c4427425584aa181c3028d9a842308441ea9139002e1af42f38015282e) (ReplayFast.packedGroup 6 0x26fa179c5a9082e1bda174c5250486076c34289b505d214542a783bb0d2a09c4136808905e641c422542e98a4a1a144da83bb25f2004c2e18c0484871a14281850b0a1e090c24d89b28487090c0ed89be8487090c29283bb063e076c1a986850cb241c4174465988d2123c2ead08d05d7069436242e99e121914287850306c20da4175923b07060ba436c908d091e0692174c50f0a161cb4264833e848714941dd831f0c8a143c28181db1d4a1a14331802b05d20bd4179866104da0e0c1208243144e16c437b86d9082a4df43fe4489899226fa18fc50303b6149417ec6950a9d076e0568ea50a4a0eec34285490a7a424477685c30bae177c009826309223d140ed866d26d208fc179826b01c24fac4434263a3ce112c03a80e683b714941dd80ad0a923bb42e180130a7a0d4c34281db07120e0c12089b9136a01bc2488f451eba039c0f189c704c611d427684b9067e0d9a0edc525077602b42a48eed0b86004c2ef85d7212214f41a98ea50d0a076c276937d0912023c07091e704d2444c392851517be4c3c02788f1063e0ba417e44898a4a0eec05685491dda170c00985d70a7a1a1413580e705e623c49ca851483b7076c1efd45f110d076e2e1801301c2479c0ed81e10a2a12447a28f5c83b7170c009808923ce14542488f4509e211d4336800b06b20f7c0ed4353815a429c7528525077643a407f86bb12ca17542709139017e177c1c1838512a204441a9808f23ce09a4244893725ce0d7430f853d09de435230fc5b10dee3be4846861f10ba196430786c68cb31f1c3048c368c3f16c437b80bf123216ac30e8c8c8b5702fc58a93ed19a9122689c83d3070a175435d932b0f9612242a7853702d228ac17a812f094b002c20c89be8913175435d86850a7a1244278930f0b62247c32c860f0f850d4e1dd80ad0baa138489c8383022203fc995826b01ce0bcc4e59050822303941fe826a815b02b41a981110d7613840d085528223044405683531d4a16c42929149202a12941dd8c1d0b56122416080bf10a6116c96f448988b64082088c0ad06a63a942d885252292405425283bb183a016c02e85ab214e03fc38a800d26ee19fc5f792b5010604447c184890342065c18092ad0c3e140c34a85508c3f210ca1044898b6223ba1a9c3bb0db6197c11f892d0ef61a541a98ae50a510d4e36d865f047e24b43bd86950c3e1a141dd85c300264fd47d087cb015a3a941a990150b6225442448f8f06951dee30f865f047e1a141dd86db125a170c00993f51f421f2c0568ea5013e3e3c80a85b10ef5197e75280bf0b5616c432f461f8db61aec2709139013e187a36dc5250db61aec2a9911b09e11bee91780648db702b475283bb0db61bec05f90bb047e1e14047801d064603aa3c2c06500822ff41b3834d0ef51db6003800b00c91c56889930701d51bee32f85aa8c23378c6e786111ae1197e41b886f0ed9187e1e983648b573a944584557a2264f6a252c0ad0a4a0eec44484ef00ba016c2818553090214a437d84a30cbe1a540fd81132805122629283bb0d4a1aec0568489286e00742ab448984d22e2418143538a7e170c00986850912124c34c91e7062b01d407542918d3209c213cc7f91146209445d8b7d073633da03bd2f90a4a0eec342800d08da01da0eec87b0d6a228440b891510e9060e45b87ef114620944a688ba82af4fbc6404107820e227a08cd201116102be0c18ad102ee05ec53140ad815a149408c83f927ee3a9413c85930b5500ce2728032815b03b408c8ea50a4a3ee4056914903b902b61a980ad015e02ac07f90bb0232003c9bb815706c64e443df816909861f8a0abc0ad015e02ac007937706a60c545f683bb01fe08fc85d85250d0a47ac7c1829102ae4df40b4836705fa0c043e582f30e29055e056937702ae02ac11f90bb02323a941dd855b0abe175c635826d13c2187c0b485ab104d0d4e18a8157015a02bc5f680ab047e42ec853852507761a141a9813306863e0c0078ea325ba145422585b918d6187c1364353862a055c05680af015604648538ea50a4a1a148a4940f01de4c4c047884f1e564fdc7bd85a8862b0464752853703bb4c4c18a4157815a046475284e927e60c52056c1191d4a1494342815709de13a4989884f27ee16a42af80ad0086216c29c80a903ba03bc2258ebf222502b62928119109e4fdc0ab8ea50b52157c34280ad17da0d4c29c80a903c603bc22583812226124c87f435389de1f2c2748352815b055c75284ef0f9613a40568353817e12941a9880b027e21720abc157011203ba0abc1570182011c13c46db9d4a16c213cc1191d4a0c52131c00d001603020abc119214e3a9429283bb0d0a06d49958539015202b407785512226023c0ab826304f20e040ee87850d4a175c134869926fa03e418287bf06c6020c26c86db0fd621f4085889c8f7f068c3e5939117a51e1629283bb0d0a1a5413685810c3e14547a280f90cda0bcc0d187cb0e2b0d345e9461f8a16112c08082fb20e109e60da91b701f630d2131c38313723afa08cc1190f7e125413c41198232138413180ec89c31aec034426384c609e607785250776285a131c5251ed61c541a18715244e046430f866307761a1407785c30026022441f826309c24b8498c91eb0f0a0d3413c47158232187c2928f6b07761c1c19187cb1f42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d4135924b013e1f2c03b83531d4a21e40ee80bf04f62182047cea5015a00cc2a485b1214e023c07e87cb017e33a45ed87570fdd03f62d388b0811f02b429283bb00661524752806f0d4216c40718353047e278c088834d063101de1dd80ad006614f403780e501c61d340f0838320a609aa019c07700de00cc00d80ad0776052407180e506a6429c752808f01fa1f2c0ba800b007e04bc2d8817f04d647f40b789e3069a0d2a0bfc5b1047e05be05f816e82eb0eec056806f0066023c07e8fb682df27a413e84e310d103f600d80e500b60494089939d1ec208f2047c0ad00de01dc1dd814901c63a942d884f7011e03f44f1817481fb19fc160817e811f02b475285b100de0eec0a480e306a6227c04789e3017e0992047c67f256a4324450407780de00cc00d80ad01c60394853853700ee1bec00d805b031e11242694077815a01bc29285370a9e0eec0a480e5276e28dc03b93ba806701bc1dd814906a63a9404780fd0f9600cc0ed815d89ca227a019c0ad00de023c1dd80e301ca3a940c1803321761d341c1826b116e219c15788108067060c056806f0a4a00cc29b854f011e0eec0a48ea502ba22b40b784f682bb03f4056806f0a4a00cc29b80e301ca0eec34289e31d9205748df85d726f9076e2d889e8830702b403780fd0f96139429280330a6e153c1dd8149115a27a207ec0ad00de149401985370a9e023c1dd814901c603941a98ea50d0a017402d85b1089213dc4da84d109a609c48c68f07032a0a5c07e8175854e0b04435416f854e0b0443240fd913203f4155885481fb226420185a7102900ce019806f015a149407e854f0a0a26341dd86a10a0605bc0a3814906a63a942d8867f09ee076c22882c1256905be02d805d034e4f2c088403382de1f2c29280fd0a9e14e40478353214e3a940618f8d068216c4019818282df01bc29280fd0a9e14e413440fd815a01bc07292f901c63a942a0816f02ea1d3414183db03b613640798a1301fa1a620bac06f007a02b42a080e525f2038c29283bb0d0a099c0798fa3001a03f40ba829084cf01bc01e80ad0a82039429283bb0d0a01740ba82710d2a099a134c03d1841099e01e805d032a05d411e9329155a0c020bac9b501fa3d820b7c08f015a01bc1dd814901ca0d4c8538ea502de1f2c2d884f702ea09bc1358695047e4acc05f808304cb214c44c85a719c505d62d88bf1034e14941fe86a5249e4ca40ba81db8cfe05fe176845082eb169c1e58cd508f622020b7c06f02e21db475290a7015a01bc047835301c6405c0c181710a820eec061816f0d2a05d41c085b102fe0d04019c5a7006633520bfc3010d1d05d604780ad0a8205bc0b8806f01ca4be429283bb0d0a05d44da869904d600248574175811e02b42a0816f0d2a177c75290a700de0d4c1dd814901ca4be407184750ac23b5432685a91dfa099c27b8bf1060a12aa0b7c0ad00de039497c852507761a1463582711372454c4da408f815a01bc1dd814901c60394292808f094e128c13f8a1d0d2a142c4c6826f0f9603cc1fe8f8c8293007c24040f3807a46c47438166811f3bb42a78727200501be047806f01e63c2497e91b481e714941dd806f01e603e47e489be81f306b40b687ca815f02bc0ba817e81e7023c03780ad0a4a0eec34285490a7a3bb435085c30bae004c131851509223d147ae847501f2068c35687ca811f01bc05690a70a4a0eec342853701e6152427684e91dda1a843e585c30bae004c9be826317be1ab478c8131011e13341358383186903ce29b852507761a1407984690a5226d433182fd247503ce29283bb183a14dc752868501e60034005937d144a156c2af8fab0b521bda079c5370a4a153c037835307761a140b78265035a06ac0ed84cd02a605240798bed274a039a0b7c06f214e0eec3e5816f02da04c4047802713f61a5486541db8a4a0eec60e806f1d4a06ac264849a80df0d4c05690a71d4a14941dd868503b61a9435085c30bae177c2a085490026098c28a806f183a04b4121846f26d209a41328279034a132445686f684f3133409b82f10b621bdc20a855684d3152409682430a82429c3e58279026209a404784cd04d60e0c24481e284f312245154243a55e0bca096c0f901fa0baa037c0ad077614940ed86a10a821a942e180130d0a175c13185150a921abc2ef8353214e3a943ef846d00de2544253812d04d209ac9fa824284d30bc4841424392a2429c0478243211a26fa121c7cb13a616c412185a704f1090e66a85ab09c62172096c951214e0494041849b25fa4fcc42988990b4e16aa037c5250776076c35280ad0d42177c3ef8353214e3a9411f806f04c2039ca2f8243200a04b419182690f96136404188a284d305c41b442438a9226fa0edc353015a3a9429283bb03b6090c17a82e90cc60c7c29b85390a823bb4134823f00de0984073945f064612044df42698a7214dc4a884a3099a129413444cd804e0c8c3d742698a6e25442a085090a0a429c097808309361334a2f93f304d2187c44c449b8b621bda18fc24305ea0ba433181db214e14941dd8685136a2544251831f0b86175c34a8013217214542258005001a04ba18fc2430a4a0bd41748685136a24b217ac0ad0a4a0eec34285df0b023bb4136854113690ba629283bb183a076c75282e90a6e0bcc8af82f50baa) (ReplayFast.packedGroup 6 0x40641ad819503420d0443e87f9112a22fc1638473215a43b450088b709f648f435790e688e740643fc835d10fa24dc29b835b1f66135c2f58555116e3bac0858be4882736542148d8c87fb169c45d42118202055c0ca835b03424b9c108433d8b4e1ee2108c8af0b62114417685a70a39055e080819b032a0d6c0d086bd0b5608442a7850309fa40540ab4211820206840ca86bd0b5640540cd835b09f613f40abc157115d07e61f78b3082af14cc340814c8203066c080852b0202007c0ab8063008206540d088af0b0205320abc101067a06840cd84630c450406080833d03f206540d0819b08e6055c87c846309164054299880d07f9055e0cd81a1067a11cc08081f90422104c0ab44738a462e5c2818ae508d2153c80a86350a65104e75293030ffe0204599415782020cf40fc8211032a06840cd841306b211e423b90e702ae452423f86350c6641242394479833606840fc810108260d640ca858d08ef22bc80a867f0299104e2f583fd88ee2062080c1950342066c080433d832a06840cd833d0203405c080841322a10cf62d881f9032a06840cd88c717b6335423c81dd10460ff428e833d08a111e6463882108f611e467288f3195911f682690e688ef11dc23e41578f02055c40c448790a63232239c081013618420fcc4730b6207e40d0819b090e188e57284fc890f11cc23281f9003e06840cd805b01ca267c205872309561564285846d2822121c1068f4c83f307e423985b083f307e40d090150a6507e60cd852b034206542c6848b08e616c429b819b0a6642b478486cd04ba1564475862300ba26340fc8f4c8c47068423985b10a663c2468b8f4c8a6714cc65e8cd5084632b230fc61f086e10ec663461f99561104654461196762cf421d8b368c1710d466445df99be32dc21d8ce88baf18bc4ad4581861a102a239c473113514ae00f85fa88e7074c10881950342066c1a0852b01423b1c071805d21ee2b9424584730d5e020c983835928520a9c92e45338a6610bc21d8ca68a67279c65d452b8342160480a85d721ee0684457853304220d043bc83c50a5625543de8ea50f21175e299821106821abc2eb86710cfe0d6417889610ef1175e0ca81a1029a22ba2c0c533042206540d085370916118c23f858d21ce1abc31686350c66160426b8fb30082345c997899f23ae1756137829e8b030d04338870d04fa0a5c4b0876e8a6708440ca81a1068214cc2c085aba1ce163627d904d215a28022c0c3c50d5e4c943f84557970a2e042118b7e8a6722bc1e28211068214cc18b87f11d4a25544204533868206842998195202a0534338867f12c21c241ac92468a5714cc1ce86b312861c2425a84b3202a32ea06ec2bf01b914a61cd82c50f1d147666a84b3182913f600f84ab0811133626684fd1c0e108c72a44fd8852108470844cd9c7637e421a8e2e8957148c46a44a78856109470344a59a4e348c2118d1e84a32dac4eb842904a1122e29b8ae513160c8a244c4fd0cb9121e9838ce688e74ab4681836083bb14dc0ee90ec889335f42178d7884230dd40cd852707da0de43a281a101ca021c57282108827066c0d08195020214e40f183dd240a405a080c53903c60e0480b805d01c609d4572810087fb1df460a43e9861a406a1f1cc031e990f2e8568c6486a7182c308434b9e2a201a0ebcd2d03ad0d0e1c889b4864713b44d6430b8b861d92094c12906150c7e9ee87b0863314948fd40398b1a00e2188c343252d047608e852a85fb14dc5d641e9a0de07a217ac1711f1d0b9608782e485e71ad48ff42f187c2020a174c0c30eb90aee31182ba855f030c1ba42ab86fe214214dc5751ea50a4629292e284ff005434f427980ea4dc2100c1970e2d00be0178a26807300e4209820084e31f2c44d863b0b860c5c14b827b06aa0f1c436839d07d21c4428e90c084cf1acc4364265a02a4bf41fc42418aea509211ec00b283d07762918a9308d23a7c2ce84a30836000c88341db92023ce43ea41839f6611a49d9417f9dda31b434e417580860a6a0a6c14d140905be3e5814989de3ce209cc23f075a0f541ca4111a506145207ec53717b1035e39192cf2332122c332840b27723a9a069c5a1009a14dc20f40ad81a6035c8e8408f8de61bfa037c2bf00dd01de7c7836900ce1f8a037c2c30552215a019c3bb0d0a1494056835300de03940718033202a010436685370abe4df403b854f050e09bc3d3826b0d2a09044da8f612822132400d923306d21a2a03bc0ad00de00cc36685590ac2405402080e525f214941dd86850a9212f427684e90d4226e433691d900c900ce1dd80ad00de3a9429286850066152429e8eed0d42177c03b84ef022203f4047411180b6017411e866d136a11cc7b0408f815a01bc1dd80330a9214943508077034213bc75285b1063200cc1dd8525015a1524752806f00ee16c40cb84ef03423bb42ef85d702920d4c350865b19d232246568c1507c622c43ab81391e8e0cec188845080ef0eec29280ad00661524350806f214e01dc24c922f1f6d01de1dd80ad0a4a00cc2a486a100de14f4342808f090e26d4088809f1d4a16c40a480e306a601dc4f19391069501de1dd80ad0a4a00cc2a486a100de14f4342808f090e26d40888ea50b6205241a5806f015a038c019808f09d214941dd85490d42039429e8685090e)) (q (ReplayFast.packedGroup 6 0x44e40688f6307ea0dec1be837f0226148c311853708d2145409c85b31efa1f7a09cc4690a6e481c26a8eeb04f2482208dc7530819044e1ea91391d9a17ac0688ecf1ec6031ca2885811946089c63440d182360f5476680c7021603441d6823f2302073431185371cca044c09c81a5014a4b5a09cc3ad047e0f547328191255213542cd8f0f130e0d5c09c411381a20eb411f83d51d9a46043118e650216046c06380c3056206443168112856308fc0d28b9724121c1c088826a81a3042c1ea91391d9a031c15881a501a224341dd91091e6e44e476683e28777148c74f94050c46140c35e854e81a30ac408583d522723b342f583bb018e077c0618a91191e03448bd8f6516850ac6085811b07aa44e476680c3032218b408985eb1522323c0688f7f1685044e0c8810b07aa44e476680c70226048c2e986230a6e2a4c2d989871efa26441588c8e8c5b042c1ea80c70ca20eec2e986230a6e2a4c51b90ed0b66167417783071645188e33f862308a1174e1ea86bd120642d41bd88af0cfe0d2c0a643bba2723b342fb411b87aa44e476680c312d240648499355023641ec1f385eb02160eec2c0c2c30aa90eee0618683191d031e06383bb00d215247b184ed2002174c22885810c470b0c17645818186050c31083d306f20eb419b83391df2065c2c045d3818e0eec7b184ed0cfe18841d689c48b03030c52a8a9d23da213a1ddc4ed018e13bc0d0835d06b6196c1ea8057227217ac32c4143828622ba17bd25f075a0e0c8b142d195d2108457c42b59c1238c42138b068437332421f8ca8841b2bdc2108b0484174ff439041fd8186026c0fcc0bd164504460128f68818f031c276811100ae07e454083590c4507e611a821b044e2a2c53e905f14f504462778111018e07e402b8a9083f3160415f82c3056a20f475288a28223030c27682af09de031c0ef81fd03fe0a7c31183d902220d640fc8fbf1f5219340c9820b05ee3e52105c2c9018641e46199297164507e616483592232030c34283b727c2510483c8c788223030c8af85eb1f521adc20b81110d3618dc0fc863e82231adc292868501863bb495193310136174c4278b230c8a191c168853d00e604420fec4ed09de07f42f585251d4a0eec037823f2476188c951869507b22f020fec2af09da13bc06381df03fa01bc7528fbf1f52082c1ac8fd907660b243248fa90186105c05e884f16464a8c2a1853d012e49b491b820d001e0cec19b8071070e3eea105cfbf04164b5a0fec4ed09de18b47df81fd0332064c155924d0c4518b6a05862283fb13b4311924d25321a1c33d40c7818606740cb81a109de13b415780c7055607f43168fbf0c9a3f7c03191510012025c47d8b950a8614f4327806f143e4dec333464f851a188a326c0c3053e188c7ec92988c5b030c18193df13de33ec316837707663cba316d1110c45031e15784ef03be030c0fe85eb0b02031c7638b8c818f030c06780c7199e11fc5a14581857e4e3a1b6c019003a1e9a0fec0c303fa01bc752829e83fb149434282af09da13bc0d0819703be030c1b6930311f63b1c31181fd172a0f64031853d000a001c2de8515210a11d4326833886db030c1dd8b7107b2188a154cfe90b01077e10481df01860aa438f897485d30ba421784231c390ba673984251c250aa631681df12ba0afc15488588413082432f87010a72077c276876307ae0ab2104c65f0cba1c0417481df0186082435e829f06c20ab41d9836d029e45741c18a97240a40e2104c5390cba4cec38081df0186193c49184fb0e260ab48f1940712ea08242f5920503ea17dc510465f8cba3d8c31684ed1dc90ab633f942908a20ab495a42bd9512034459d42b18a4611a4876873b0a290a8e15e82a30562211a15ec86b057a20c232ec1df2799196e154942883bf0f741b6870103be188a32bc53300524d820efc3dd06da14e432b81df0b62271411f8ecf075a1d8c4a885328caf0f7432b8f630d7a3b34918810b0c9e17ac02b86598bee2a4232bc3dd06da18b638086238cfe114415f92b48c230094427460b88c616c22d4c5a914fe3c2462b8fc5087a085c69c45a98c16320c2188423156e15d48358a3f0c2218c479290051dbe353c2d4893f158e09242578033240e1fdc03f87b68c23320c2188423156e41ac62b8ac104de10c42118ab720d628fc12988408c17182c55d84311b11182e2148443157117467da80f88b97007c20585590d99160677c833a8a573e846638cd509ea23a228eccad0c16335227ad015262603b20eeccd3196e10dc21081dd19d111ee5c9847b1b8e12d46ee447b896226ea0f3c6e90dce079c387931e812b3e8c04a8d8e88f3019c22e8a4687e3149c1f8447781360fbc51e43f18286439c45743cb82e2019c02a8a3c87471e442e887bc8477139402c86d683bb4bf466241b1942242c47ca419b85063bf20abc4ed05e1042e08081570b62084423985a706ba21dc0d08195126e0d740cd84770bd640642b6835b02160e8c35881dd0fae1fd43f3866b03620f4427a82c71d060f2c3a483f107e608ec732410b82161fea23bc5231d3e11a443f8a92821722e40858bda83bb24dc1ae835b032a06840cd81dd0bd611dc447810b0cae301a23bc19b0342065435881dd0682172a1e5c1a1032a14dc1e584d288e7040410889370a6e055c2d8835d0336) (ReplayFast.packedGroup 6 0x3fbc6578ce1084a32fa143c6cd0ab240540728041003a421c0fd8065050e411c27684891319193632687af1c82108472d47af886e1094715464d9c2e37d42158e028b031ebc3268581085e37d23d7ce0f1cda109471b477d8efa21223d4c4b5185d1e3e703845516d91e163ae8ca88b5316a458146a58d4a2aaa3b6c76d1af51e066c38d930846368a3bec5c9108d1dee52b8ba3084e2e923b7c76f086210f46fe476f95f6108c575475f8ebe37fc56e84311bdd1d7e3af843d084e389a3afcaed08462bf236fc75f1c051a966a984271aad16a63528e048a5b16a436f8b5280df01bc3d6852d0f391db655d84271b111d961fd8b4e8ec71abc2a3934a8ebf38ac2138b008ebb2a1c2138cb88e7710e4546472f995e108465f472588ba1ee2390c721084210b457147219bea10e4579471f8c8e1524299434f8c7a0d3c427471786f60ddc8d482991fca2ac238ac36916691c4ea12849d0e1b15648cd800908351bfe66b8a8d088e10f42188ce1195e3f1465f46fb94ea0da2362c6c515b2376421684451b9a3f146f3421b84e2086c54186f3886e2a2a10dc44504351b6e536842b14cd1b665eb8bdb088a298236bc6d90dae10e421b8ad28db336f4567843f1b9d1b1e54086c719311b5e56584451b7d1b1e21c8c948d8b2b646e184391bb11a9621384391c59086e656843904351a7e293872e8d373a54373870f13b10f961cb83e48d2b1bdc80286648b9b228c2e6883c8d1f260c4bc843d02c508361068e2f160a109c703407986b20b2403c8ce707060dec912818f23c11a2e21c8b12845b37a4699822d163919b634a90a08ccb1994336842f08662c32336caf3088e38da335c5371dd602945004665962639b42188e408cc72a346578427197d198654a8cb7084e33122fdc5fb161a2b8c21d8b128bf717ec70784471c2d17ee21f843d1cd9166e2e488b4821f043c3a2458da4360c0c7df85ae8b03193470b456f933e3bfc27e456b8ad615bc701420d841a37e42168ae6841b10e4106450186aa08ea265cdd715ae10b46e544c188662a1a188c8a70b92229441d42bba0da17ec20e427184362a1a0baca89085e2a120aece75088a3962083c1071c2a396421c8b10820f041c705844315d5041e21a843d161100be30f87cb020e05742918525005e15142a18067057609c40ba42bb87c22004158c45d0b3500be293861f0f96041c2918525005e3c940158f4120de267c79683a307de0f2a017c61f0f96041c0ae83e10a4a00bc2ef880100aa019c0b1ca8b05622a22017c1630a8e187c3e5810702ba0f842918525005e0aec400805515061acc9ba42bb857632da0b1c5530d5e177c01785250a46041c0ae83e10aa6149c30f87cb0d5e177c0b18a2b1abe175c35f41638a46041c0ae83e10aa6149c30f86af0bbe13e40b183111e3a1962188c5530f9605b46af85d709950576083861f0f96148c1888e910982151c2a285011e4a3d04837899f1e5a05746638453167514066548cab09ca11743d444c19d220c44083861f0f96148c29284c11e720574655854302ea32a422e8800898313047488311020e148c292817510020d1493c863d1952191c6409081019e2dfa260ce910622041c30f87cb0a4614942a1815d1956337c643906f133e0af440043119d22148ca2742bb99be10f454a427199a610e454a4175996e334c79c899f19d2111454a410782ea148c0ad85430cbe1514748861f0f96149c292833104e2329c654842d150613045ea8317020e1fb2138c15b0a8a150c291865f02ea0cc4748861f0f96149c29284ad04e232e42138a8709822f5c15d84030d662e6215dc1070b0109c60ba843908422a14138844f197d09c60ad81750a86148c32f86470a4a15147488331068a458430f84f909f60aec2b8901b0b5e136c2ca89071f5e0c4413844c18c3e148c293922f1fb50cc665b8cd3084233120bac15b0986150c8b0861f02ea0104032800500320cc4075417582b6130c260854322c213e427d80ef01da05d4036833198f61d7c060432d996e33a421b8cd282b7148c0ad840720de267c967855901ce0c1c32c415b9d2214940ad85df0d5e154c231834482b7187c3e585230a4e13e427d802f066205b40ad80f5245e0cb2198c6590b62164c2318c7a82b700bc30f87cb0a46149c0b681310042182c077402f8c3e148c29385250592140427c84fb0b1a1bd40ad84d10cb247e419886790cee286490d802f2431197e837899f01dd187e276815506b216340d545df8bbe14762a3861f0a39196627c84fb0cb1191e323865f195a108465e465f886e10ac653465d884e2b6232ccf6d09a1193e2d38c888c9b10ec2118e408c8f32e46548425199118b611f83d9051a4c82311c067110d112622484250876362a12fd02704bd12ce9ea87c8895f395c62584b3095e311a109cc5f0426352a2e9c6f50e7d0b6616c8c008b370154543458188061fa2206c81f05dd0f8e7948b30877741843158296857f0afc44d43579dd64b5a158c43b150507f652c843b14b907365888b1b085e2bea09cc139087a10c42238baf1e3a2eca09ccbb1087e109c5df8f1d176d044e0898b6f16ce108c5b1411382262d842128b64822710bc21d8b5e81a303449e680d103be030c7b186bd06ba042c1f880bd03fa3a9408990b50cb5044e2f585f7191d034606383d51d9a))) (q (q (ReplayFast.packedGroup 6 0x6ac32c9148863f0554245412182aa0484085930a82430554090832285f33d04205919b0939048633c841b02aa32948a48fa1034a187c954410189da14dc09086af0ace055408082f90a4611a4549831f21da19dc33c8f7d237242b4784841b2542156c004844b119e145217cc4ed02421abc2b381550bd6506c8ca849f05f1040608084ed0a6e048429286b708ca153218cc41b0ded04062768537024205540808a9321da222439b81870cf24cf4856841b08c6039c17dc6bf03a700cc9774101824226cc0e985eb0d7613b429b89b303a617ac29281210d2e00cc893915f0d6e1cac83886af0ace4df408091450ded040602d805d02024d4c09b88de83a713b409086af0ace0554a0d82f92329048685a812106b2074c2f5412180f213b47e3407989da05542d5402f805e439c0aa904709da14dc1ac930b09a6142c286802f2292237c090807909ae19dca1a82fb05923d5c50a86bf05224da418c407986b20b2488c9023001e3f5c4ee807885f700bc1ac8155261613b48a48635170e1c7a17cc15509da14dc1ac930b09a6143c28584d7005e45242d58121286a453482382f905f61d1ca20832b20d2118c31a847f0baa13da195c35926161cac05f83c9065e0cac01f84e71ec20fd41a343c9a39628541c186bf0b8245921a3c79b09ed0c7e276853706b2055409290ed2616272213fc3c51d3207620fec02501dd0756137879083a71494873418789d214dc0aa835b260a3ecc85681aa81b313b42d540a388c604e40338463030e028c04d81fd01b2028459140a382721f2c0fe818701b207547c580a303a61f6c42691a100fe1ba436e8957124a20b4752886283ab07f406c80a310c21af40fe80d90142061c09c87cb00aa074c23181d50136019c4b38f2908c6026c35e8b31149a431414b86a706f6080c527873907ed075613f91e881b304e43e581fd00aa116484580d9063e0f4c0c381fd23023ca209ecea507dd03660fe81390f9601540c383c9027a075422c86ed0da6036403f87f0863f061c09c87cb03fa015422c908b00fe1f920c3c1390f9607f402a86bd03a6118c1d7901926aa3d8c1fd8103017a0d041e9818700ce29420c3c0a3030e2132172c4e309ca1edc29b90b513f21dda114c46300cd02a633f80a883fb118c3d841398272118c35e83f107de04e403d8f6302160d6c1ae84630d7a074c8c083ad21de0f9c1c180bd04d641dc47a86bd21de118c18f413988c61af411490ef063e1af47b1835d04520f9c0e9846321de02f48c08383075a254475282e502160d6c1f8834707be025c09c81fd14b50f9e31882f687bf13b4277867f10064e342f58bc2868f0a0c5938a390c6210fc59542298d7a3d8c23183f10136042c51e8f6308c61af41f8809b06ba2cc457a8b3304522cba172cf6306b6118c35e83f101a20b9492b86bd21de0c7a172cf6306b6034408584630d7a0fc40e982e523020eb4877838312a202f45d1877b14ae2c9421f80971e3a2ea2172cf6306b6034423186bd07e2495a13acdb9234507360e68b111e721dba126cf0925ad08de071929c846708d465e422b80b229ec545822b14fd08662058a2283e3364c2128d868393373432e8dc2837f45341f341b18a6206bc81d86e90dba11340df41798ebe201421c8a88828b184407741278432346a08ac30b0bce33b2059c523092e121424a92c28153200c22840918b021524326408d9c3e365c58d408793e6024401885390a4e0ffc172874507da0234043814528cd024604889f304b2318408a812701521a7c0e4827513a603cc02480ed08c602cc1b385b1154d02ce04880a904b2049c08a82750392274c079869f0096267427881da8153024412c811518c20ed484787cb13e61f8c05480b323164cb404581b1202e028489b81f118fe29fc0bc875483631f8c4f98049036207c615f8bc518e2087454041b193e60d3463f40b381521f8c0488259024e31841da908f0a4e1f2c4f981b303621e2c04c90e318fe25cc53f8071030a48d2054c09118c21f7a048c0910f9627cc1b487ef18fd024605480b3012106c614f8683264502ce03d89f3045208cc05980930e2902ce119822921560d7c564899b18b1024605480b301223e4404690bb13e6149c85581f106be06c2059c7cb13e61f8c05983b91fe21ccc1aa834681671f8c29380a913e63e44915829f0f1629ec99183dd04ae4a24541823714462a142108a870f7e0a547da8227150102a63e589f31dc202a437185390a4e1f8c3c592f1262e010c1ef858b053e02cc7598721147a29ec12687930f121e3493387868e4301643e5458b8dc602a43c587e314fe1d14847837701ea1fa4640843d084e321c78f8c8287bf02a43f187cb13e60afc76940a98f9614e4293908f0e8a4c5c1bb80a9263a006c1ef805914fd0f7e77090a70e8a149c29c93170152423c1bb931d003603bc23192f10f9627cc1ef916106be162a1efc7450a4e14e498b80a9211e0ddc98e801b01de118c01483de8b170bd439041f183e203940f290170b160fb2390c3450d7e34741148ad88dbf1c8436f47ef93e60bd23c5c5270a721e2a3f5c36909660bd402c8ab48fd33cc424681288fc71f8c01e828123761d123f1c539202e078c01d837723891f7e4f983668faf025c93681668f9310c4217842314fe32248078c808f7f18ac23247af93ca) (ReplayFast.packedGroup 6 0x6ec026856707220e1c342846307f62004063811704e6273c21f89da822f1a142b388010136045a0bec7cb0a920e1c02a83fb022b159c3428b4f08c62002084c8030229024e2a48001070e1a141c685670126073c133846302fa0bfc3e583fb0211099e2a483870ec9073e04981bb8b62159c026854900020e441c3868508c618c413683fb0136200402b8f29118505f64b78567009a152400083910d0e0e1c34284630376497c1358801012e343c8138fbf09de13a43e5841900aa05f20ddc56704ce118c0268549070e1a141fd863707c62002049c54900020e441c3838d03763f6c18282ab0342073c97583fb04d62d3c133896f01263fbc31b42678d121a1490b41cf8b62118c7fb41bb870e159c026854900020e4434283fb169e118c04b8801025309ac08bcf2911f9024e2b3804d0a9200041c883870d0a3f6c15581a125d60fec1358b4f08c62004794890f122e1094485404d8ace1524049804d229a1f2c026914d0d0a03dc400805500ce232a07bc54920c5013627f83ed0a920e1c28680f707e20a4c094811709d21f2c026946507f60fc42b387cb0d0a04260dd8800809b159c07b83870a921a1402683fb10010136149856701ee13a4457838709fe0fb428681290a920fc40e7802105fa06ec906928500c2013401f83870d0a042492f8d0f0c4e205c13e826685fb04fc4a7429389fe0fb42a480f707e24dbc7ea87cb0d0a17ac4c9938d03770154465417d91ba239c21288da81ef1524049c38708c63bd45a7408b8a2a124ca1640778ace1abc929404985ea3b0201ac52707720fb4024808b006a429c0df918b06d2024c03b8eeb090101de1dc823f00ee0f6478d804d27d1024e024804d214e06fc1dc8527039e4e042784077a14e06fc01a8369231601240268f7701160e341c3932706724e444bb404da14e06fc22680350116080c9c8835f007e0134005804923161f2c23d89a300ee0bf418c40498772149c1f6808b214e06fc0498003009a01249b7894109d22802049d3e9011600d485381bf077206cc003800b08e203dc08b80f5012614dc2cf85a109b5024e11f820f07b23cd431681bb169e176c687408ba14e06fc3e5808b07fe0a4c01a90a7037e200415f87ea8117429c0df808b006a0d8c04983ff23160e7c537817d1e0a05a485a936e873f429c0df808b006a0d8c1ff83b9047e122c1cf91b4891700d414986be82fb313c9c3818502fa29e2049c48b214e06fc3e583ff0526022c01a918b27220d8c049831986320154540431982d222bc1b193910a921dfc4008c428127429c0df808b006a0d8c9c883b90a4e122c0e780930f960fb42a4829309d217ac9b78319271a20046f6448ba14e06fc045803506c64e441ff83b9047e25443634481a72211ea226c3b922050a4e14983ffa14e06fc0334293806a0ffc226829305fb429c0df87cb05fa13c403b85491b410a4e22683ff214e06fc045803506c64e443e58ea5077214dc2749399081e01dc2d8854905263344339916909b511361ff90a7037e022c01a83632722462c226847b915e05a433f847a889b3a942d885370d0a429c0df852703661bdc2079207260a05840048f0c87ff429c0df808b006a0d8c9c88ea505fa113469883fe889b0bf485381bf06c64e44752859307ff119436b42fd8772103c49f84808527149c149854907da3f2436b4293a21a36848af408b8772149c1f6808b01261b8a13bc23f21ea3b22045d0a7037e00d41b483b90a4e073c04581b3047e0f6479a90a7037e0a541498ea306760cd41c682cf0c5a337402382fd1fc900d61dc823f20320f549aa8ecf22720ffc13b92710ea63d6401a826c84ef4d541dc823f07fe3b3c0d9827687ff3b3c85381bf06c90fde2cc82dd88360b1e020945c84970f4c7498620835f14840d786dd0e962d1412591cc82970b1c29083a902960b7494843eba14618ea1a7c4630c7e03b40778eb7069d0f9e2c98c7a87bf3a2479943c9a59207f600f81fc82f326bc0bc4347a02a325a18cc0c300aa443a15bcf1b025e009c01087a68213042441242238d76030c1f891dc83ff15ec7a941278da22492090c35b0d7d040622d872481c7317c22084351a3d01e609382230e1500c60ff8791056e1ee2017c0790d5e159c090810102aa14dc27685470062038c085930b11be43b4500801b005e142c79583eb023a41a483781878b6214ca071c03100f204842a384ed0d5e159c0aa81ab034a0d641ad88ad065e0fac07192a9030e106c0e9c559006a31520c3c4ed034a14dc50086f70a161e8c79540e389da055403c81ab06b20cbc0d2853702022a4c9828bf5146e19e420d80090d5e159c43882f8806301e409084ed020205542318031225a2a4c98281870cf24cf485686bf0836074c073403189da055407181a51e8200c2071c0790242151c27685370d5e159c0808155021600bc071805d2616237c500850b08e23cac0adcc23282100c60aa812108c616c427680790a8e04040d581a50dee0d641ad832f02b64aa401892f11e99056e231841b0cf21afc3618c6b006624d203cc12102aa01e423185b10a6e13b485a89f921ce11f42d5831d1e82056c33c92a9063101e685a815500f213b41f890e708fa0c740d586590c3e19e4954841a865f0c9c8ba412189da0482195c5af20362eea18fc759034504860aa8121063e)) (q (ReplayFast.packedGroup 6 0x3d3206bc083011206940d58eeb03a6105a055c6652366185c3038e4308622c52044c0830dee02ac044803301c64cac22b913d12ca24dc06b909f0349038e04186f70e46063423180e30d2a19943d18029052606b479b8c5481c7020c37b8089006602ac0c685c301c606b407f922713660a4207fc18d08c60d8401782f10b99038e29286851e82127c7e48029091a3d6c1be854105f2145403a807101cd022604186f70e463e5405580830dee1c8c0c6846301c607a4291810f0a8203fc04480130d2a19943d18123080a009439a8f5904923cdc2f080e7214a07bc23485bb06ee0bc414a89cb09b2228a044c1e90a46238439185c304de0bbc044857f2336047c0d2848d093a0d0c1be8950823f170c13781912832433c1b040ff8106063408785410dee038c0f4852311c21c8c1ad90e901fe0fcc26c8951071e26e41a1849d08d2069458b8a030d2a1724554886c821f038c04186f70e46047c2e18fe7021d047e04186f703d242e42818523031a118c34a86650246009485081ef2139043e04186f701c607a485c8503216a02ac391818d08c6170c13780250956049417888a70b922262071c083031a118c2f386650dee1c8c071835d21d220d49e285c91091038e041818d08c6179c332831121360b0432740d79fba3c4407340ab81061bdc8a6935b023e25a439b94588107016c0c385030a6e10640878083028e02c49ad811f09f9020e087805b030e14dc20c810b010602ac2f6814701ae046431c8eb7107e0c1427b82350251035e0dd810f0216020c484805b030e14dc20c8147015617b42a980d703ae038c31c8eb70e3d038e2f680e31131075e40d874081af02ac2f6810b0106242414b80d700ba07ec81785591dfa0f6440940d780b6061c29b8419021e051c27c80b10216035a0ddc10b030e14dc1788147021e154c02d841909f2035c38f4147a01e043c02d81870a6e1064060c339018104a60948429046504a66de84231b8903066558cbb0842331a055c1870a6e043c2a980ab1ffe016c20c81ba8157061c29b80ab00b61064087899f01631c7c2a94083821e061c02e80b1010643e40608503200e12ac61581251805030605880ab821e016c0c3853708320bfa041c10f01d6020c055805b030e14dc20c80bf0b62046406081291ca610bc7164129888210ac71c40c19cde390c2148e5c8163043c0c380b10cbe154c02d8537083216c438f40b1821e197c2a9805b030e14dc20c871f021e154c32f85d68107043c075855300b6061c29b84190a72140c085805d0182020c35e90f9025218bc2b780b1101a13344d8940f2092163490d90868253043c0c3805b0a6e106428185530ade1c7a071c3530b4e1be40eb822708263672058ceff0955020e02d81870a0615bc0418539021e03ac060810b00ba02c490e8f83281e3e1401983b7241d02c608781870a6e042c17880b1050e038c019902f0b621be2071c10f1f0902c6087805b030e14dc20c810b2002138407f83050bce40bc07181291105020e0c3805b0a72043c07580c10a6e106408580832002138405890bd002a19fc17685550bd6197c1748e4e810750440c385370a06042c02e805b0ade2264041940f255a12ac0a3823711220d2418c42379152056e201815a821f061c28284f9021e08da0adc4df1955043e072805d13ba043c0ad42378c1608dc08581870a8201a4231805b0a6e106427c88990106035c299423788c616c408581870a8201a4072805d13ba118c02d85370a72142428385050a060d7c1498f0b06c608dc7ab873f210e493c47f8261131a4efc4b892ac846f118c149823707b224e477e85e486c7118c1498f0b0216039402e89dd0afa0c341b18ce7046e50441ec8ab086c73d5c39f435f8216061c2a0806901ca01744ee846300b614dc20c850509f2140c1af84f7133e102c06b856f22aa1d4c1788ce7090d0d7e08581870a8201a4072805d13ba118c02d85370832141427c850306be267c20580d70ade45543a982f119ce46cc4298ce3085e17ba1afc5810c32185c7248e750846387a139c43b04e50d1e1498c7a860b0c146ff8df108563832182c3051c4e10947284305884210dc71a4235844e08d4252428788b62262119c4351b75061e085805d050e061c64b83051935061e143810b046632ec0c38889198e197c2108caa830f118c0c3900f11a108ce143834708c60d7c0c38c83201e08ca1afc4630f9210bc0c3900f0e46089c63143479112197c19cc3391972108c6544339885210d465342878dea0174143855311121534357865f0bbd0a1e4ee8f09050e3d3218ccc9b068e0c162178423192a401c64e41a5834e042c0d242ff918a14aa17ec5a523aa4ba2155c2ab1afa10fc55e42ab888e10ec55b4293926a00cc12442638b72098a139cfef0b9636043008d8284d7185c66442679916211464441cf8e863be414b41bb999a33642148cc082fb164c7848307052d04a636a8d3c822f148c9c24115822a045c58384371631045e21f84391cc1045670e8ae9088a382207bc42b08662c1a049c675112d013628684ff0a0e0e4c28880010ec6153a000c549070e0fec07b804d169e118c08a809300020e449d6812881ef045c4654093822e024c07b817d0342232a0bec8cb0d0a13bc2f58567033a241447c938f1325045e2a483870eca05f4277854900a2) (ReplayFast.packedGroup 6 0x77651483d310ee3bd478087f08313152c2a984ef04c6041415d84f51892152c2a984ef04c6041415d8c4d085a1084215854b0aa613bc13181050576005c0348c51188a29dc0c485b0820b152c082889a831307f42a985871f8600242af8f871d6e0faa082c1050aa613bc13184f50aa613bc66981dd198a10b454a88af0f96207409f8fe3183d04162a984ef04c6148c2a8852f09de137418b881d013e36841e287cb115e21dc3f8813f020a0d440c442bb802e216c13480ec84c714e42a985510a4613c2126c4370d15092699b82ba842b3384665842b197d06664d287ca832311b42784129800e502202ec12900ba08542a4819105f20a4c16c92f70c8d064602e82151e3e08542a4805d025204040c8806719722a1c21985b11991064627781971e4a09c465487190eb904a602e82150a8a15242e186af0ace18bc009812900d613a425f8f25109e098c7a58173800a455a035c62f025208542a48647042a01ac27885c3002614fc2a286af0ace0644802412980ba3c7c10a406b8c5e017410a8549025213bc0cb81991e4a213c77c91b480bb08542a481730c5e0bec12687cb00ba01ac09481a10c8e3be468b873e80d705cc10a824d0f960bec0354201812e1062035c549025218bc9fd884e80bb085412687cb0a9204a427a8215049a1f2c27781730a9204a417d86250d6e18bc35e884f0342067402e8319049208049c7830311fe4ca4180867f059a01aa100c05b033a06842a481290b86004c35b853f0a8a0b4c33f830d06c619ec1008563231e504429d80751ea10d8e483859f214e47d499482f085a7016c0ce81a109de152409486250d6e18bc29f854505a601ac0ab924f214e1d141f6873f120e037c7fe871709cd01ae02e805b06064b0447f902722024ca42d1838100d64bb450742d380b604a48c782d3214e504429d82f100ea0e2c95d431989de170c00986b70a7e15142a485790cce098c7a2424d849a05cc35782150a92151431782fb06c60c62124c249070e10dc2108e44870f37e42158e1a86c7191c2e180130ace098c25e434789ea213a18cc21502e6152431782fb049a0ba627a8646849b0bec0b986250d6e18bc10a853f0a8a15243578647049a0ba477c827d052e405454e879c85d3159c2e180130c8e13a425e81710b86159c784831904fa0a5c174424d8d5e159c10a85490a8a14fc0b9862f0b86004c17d824d0c8e011c1a38f1709790d1e0b9862f05f608542a493130c8d09361268646863316e48ab91e7062b4df4002873085f7170c0b980130d6e18bc10a853f0a8a1524357856720da1c8c792857b1d6e1c9c17c874509de13a424a848514aa1f2c28a85b90bd21b640548adf0ef204143d242499cbe129c717417385f6040412482150a9230440b98727060b16c4323417399721d745438ca9086641b46648bd702e605ba0c8c485000a064217dc249042a152417c82d90c8d0a1e0ce8cb484c7479c18a9156849308542a48347042a152408082492692405497e827084930854080854909d23c9412480410b6209c2124c21509d23c9427684b7020214fc2a48f1d0836092449a897f04e2480c34c424d836a405c0f1804726260f747f084bc842b098c2d88287042a0bec126806707f10936131824c850f098c10a82fb08ca02c4094826484c7085417d86330c5e0c14058841100ce061c132421585f61abc131862f08c602c410a84f484c70bec14982d904c61b3438f426385b2098c14342fb8e4615ec75b872705f60c141b1826306310d8e35d83f3214a179a1afcb0f1ce610cc71e43198e4e0c1479285231f0a2b9433643058c6618bc14342fba13e1c9c07c42c7860a058a131c549049b15042e185b1063209340b884650526022400982630836105c3b1804b058e11a408781ab12da0d7417d42ab85561f1a1a9c055067909363e583190b6215241268a8b19aa0604182909f17b50ce67d182ea849b152418c81750b62093218cc5b10a921c9c23282930d9a14ca143c18d07f20a1c792431182c60c14223843f26b10c1666a843d195905d60ba8447086632ea17fcce319b2111c54742f983fa4012174c7dd10da2d3443342d98c5e16c2152c5370a464f02148d0130f7603b2143cfa126920992130c5ef0c1a181c720423788761834710423590be1ee2117c2a50f39085629b85df0a9907d62b285f32039061e27681f5030e154c357822f0a6e153401782150dea177a119cbeb05b10856572853709a21da429941f5845e13b401e8041005e07d42994187845e042c27681870036069c10a8233192a10ec64d42338466133c64b4233993a1bd445680fc842b042c0c3802f003a085477585d2842b007462e802f046625ec10a8c748467042c2768656830f14dc276818700c508be29b84ed030e08bc9db9032845f160c29b84ed030e40b462e822f0a6e13b40c3902d0216325a117c29b0a6e13b40c3902d03ff08bc65e41fb916214a43f841f589ae164429b93c283df001475e41d7916a22c48e987f083a728d48fb41bb87364afa0d2c469172d06468ab8514828f0f1486d412989da154c8a48525025245247d0814709da07fc28e8552828f051c7d08f24828f13b42a991490a4a0fe4094c62f0492236208fc36f0f21043e2768153034a4aa4853810f000607d2087c4ed228a022207fc59b21d1038e0418191152e)))) (q (q (q (ReplayFast.packedGroup 6 0x5de5ee8a7302e205dc27482490026019a124ca73199609846708215086e09246574261a026403c3974177982e05dc66b42498082007c124425d8db629a207bc0f715f21114718417382e64012121c53f031108de11b8af9085e2c6211bc431088e391a0f8c2b505a210e42168dfa83b7004c81041218b62004c0c4865f109d02ae724844515f502260448121202a02ac00988c50112048480a80ab002623b20bac39b1285058e1b4915b06cd02ae044900f0155048604480ab133e004c7d0410f91421acc45e40e981d2043c57d84291611043e22184311c6503a672c8b11085a38fa044c0ab002607f407780e90112401c0c640e98a4641ba055c0ab002602c42a9851d0111039e00985528157004c1f380c08113004c2a6853709e900ce37a80c0802700cc2918013011202ac208945f215a061c29b84e908d23ecc9dc8fac8157022487484630156403c00f87270816039c3a9808c81cf0224055900f21d21c9c2a480e7236649d4130842f1db5039e0558089003e058c20540ab8156182c38f40ab88c616c487481db0156022423181750f5d02ae874874f048643a423185b105550226305801301ce03a404480ab0ded03a601980130242517c4a9855f272a0392055c089021e00ca044c0ab21d202242ac85750af604840f8854901190226055801301ce00cc8748463284a102c002800301124e547d591570abe03a42a485b1011b0234155825c81d34b9439581f08113004c205800301d2001ca12803308c603949a4818b0b620bac05580330a4643a404481670a72153c02e81f185fe098c332418b8a4614f424282ba8157004c07384630b621b5405587231e99058e23187528157118c0b188868067118c2d880328123320c3e48c86811b09cc1558da4806700cc04880ab080e004c0468da516aa11546bf408d811a00cc04890e902c63b6a046c0ab080e14cc01980910156101c874854903e209cc11b808d031509ce1558e7d0c1e39ea11bc5490156101c01990e90e9e1eba0f8c091191100ce055803321d21d5c048805d19d10246055840721d2118c04885c300ba0a4c01982d3024207c430682c68067118c7ac80331f8102468748091046e1ebc2fd854902c60bf430e87c2846f43a43098617046e058c0f842378a92058c2244091a1d2024415586010c2e15246c1843b23650246874825d0a9202442fd91b3046e09ca12ec25d1d0a18346d9425d8c3a18246d740aba1d2118c3a980ab0c160aac2ac82cd04ba0b4e30e86091b5e3c946c1843f084a2b0c3668d9084bb0b3487484630ea6182c12e8ce30c1e1a9c6d542cd8156182c67490e908c61d4c055860b05561564166860d1b663c9409081f0859b43a423187530156182c15585591d0a3c9409082c79c4a109472642ab85560b1c30086171b6d0b1e1558e810c0e36b2155c6030c32184c6d340ab88c61d4c2ac90e90a92017409080ab0b620b1c8d9425d88c61d4c2ad85590aba43a400985b10556152402e91b302420974163c09109ee181c30b826108463862155c2c708c61d4c2ad855d21d2004c12e84630b62118c3a982aa84bb3c9420480ab000e097407042c78ab20482155d0e903b71d5c40740ab9e72267c05581da84bb12e423a424388c63e5a0bac2931e15058e00983f6825b101c204855d0ab6001c23a80e08243004c16e410f802613a4a2f8a2281ff027c1a240e58a6e148c23482ba81c314f42a180050006112c07482ba8027004c29e817501ca14dc07080e3a5fa26fa070c0130a7a05d407280d6802705d407284630026150c2d880d782c60b1c21f84471955004e2318013201a035c2a485b102ea03940708ce9152a10fc65b40e18eae43a206bc0e502ea118c24d848922ee157c2ad80e500e205d42318fab082e012c12e8ed70621004e30580ff0026143c286817501ca038423180d70f96038c2a48a231e3e12f4784841708323fe49f98561001609f423a849314e61d3c435408d8c32185c04640e382ea0394188854e81af03fc009817501ca118c155854f025a1bdc7848243021e038c23a908d21ae0bac06b81ab091e1b0c635812081c705d407286f71e12132401782eb0356038c1b0410f82ea039437b8f09025a0b3423484c905d606ac071810f20fd0b360ba80e50dee04b423a8419211a25a406b92ff25dd090e2ae846b08de090a155c17501ca118c2a482ab0ac219144fb869d0f860d1476a801721d2046427942ab89da13bc0ba80e508ea002c20c8a2281ff182c231829302ea039407f8417144503fe02e854f0026143c286817501ca4c3c51140138576004c2e182bb059a06cc0ba80e508c603fc01992ef0b624b6c15586f71e1245f207fc0ff00250b3615d837d070a118c2a483fb1dda0d144cb42bb8ec61454000854e82eb0bbc8378723004a3adc2ad852322ee05d429e848504da1454000c37f000109b60d9837d071e09b48bc4175857603940ba80e520d60aec5458cd5086232f215dc2ef0ab645dc2ac8eb70e4641bc20d93490a6e42d4234876303660df41c7826d84da4bba131c5ed236602ac3008d8d08622afa044c4ef011107766088c0f084230320c4c55309de152c08281dd22720f4c33f82630f9622bc46b818883bb152c457854b0aa613bc131881d0a96154c27781050f96148c2a8852f027e22d41e881dd0cfe062644586750311) (ReplayFast.packedGroup 6 0x29ec51e82531e521e42056c01109de019c3e580b30092016454040ab80221192053c0a7015602b42168b1a814f398c7198433161100ee01d84e90022125c24a84ef0f961c8c053836906ce1bec04f8adf076a026c02c80c31e5211e2061c7cb00b2019c4008b8f16362c2477c80ad885602aa053c4ef0f9600ec00880670166012405381011b9e0d4c56740a789de004403380b300921c8c3e5803b09d2125c24a80a71eb602b4277801100ce012406186c4814f019c02486c50e461f2c75b80a7018602b677c8059159e2b342158ad2814f1f2c0338ea503a2173c02c87c51df2097456a8a4105be023a01dc4e9002222bc24b849509de019c29185750b5e406c2ca8723200e009405380b300921b1401d80c30d420de41bb80ad066e50aa061c80108ba377a053c52306ce1bec3618fa30a72154204ec0bf1f1225aa008c01309d213d40084037802603b407580410c51004600885b100260514323402387fa04fc4634011828a004c0c4805d12b6004c0a286470252004c0c486bd028a00dc02e807709de1f2c0ed84e91ffe0fa40a482d7013a000c00880190042008c003876d0b5207c462f824f0b1216d42b581ed0de21b04320820d1f5212442ca88331181027627787cb0026062402e8037028a1af40a481291ffe02742bb85af0b2a058c06f8fad02ee333463b8c850026030c65c81dd014e2e0a0b1c0130eda1a9410e8a86813b26740098189006e01740b180ed00da027474792fb20cd058e4ce80130312017403b81db09de13a40328a2d25de124414390ce8293004c0b141298026062435e8145006e13bc3e581490252058e121924506d20bd40bf801920aa084a094c523002605240c480710a16051402e81db02c6000c09484a91ef63ea20b1c99d00260624038850b00ba148c04e816306863a320b1c0710aee3dec2d741498026062402e900d0c710516009818900ba13bc0fe82210e4601dc29181db090a051201bc0130312017403b81db0a46093401b84850e4607f40a2c40b0ab609b48bb8514806f004c27484f5006e004c0c486bd060900de277814504ce089c01b899d0292226a01bc4e909de09340a2826700261f2c0c4805d1f5a05dc11383e901be3ffc032803f052e002404e845104fa50a419d8163126620bc2278036844f0194020822684cf004c27484f510510516126801309d200640a282911051051600984e909ea0512126c4ef0442004c0fe818900ba256a121c36905ea2f22110c0132871076e00982428293004c0a483e100720da438d81db0dea32542108c9683b7004c3e9829109d2076a01dc5751f8a406c2654037807232cc01b803a82af0c0418183b3211100ee00980ed20c2201201bccaf0ad232c42da801302ae00f401f803b18e609f401b804103b9055e00980650032256a01cc01309da13bc126826702ae08841e4829104e63d8c13d819712f61a0422892b5052635ac61c8dbb1a8e0a9c18984b500710a4e1a488930f3e35e425a8c3084f7004c276827b044109ce2d8822189de004c32f84ed00260ba20abc1570441089e009864682af099c1398f63049a13bc276801307920a4c0ce8197065615cc90d85770552089c0ab910307d221ca113d38f1a4237041138d848553149435b93148527004c276827b852213bc1e4824d100909ce2d8822189de004c32f8220842b13bc10a422184ce093427680130442065c1548646844313b4009884f1df20882133c26709de004c32f81a109da16c41a3426789de004c32f81a1049a13b4133801301da213c1a7908100ba18e2135c4ef0026197c07684ed0b62213c023841d0526167408d82ed0229099e1488804849b100c27788aa83b7004c076906100260f240ed84211009076e00983c9100a10e4542411b83b6004c126888301da420408d884e842b004c32f411b8026093444185ff03fa046a0edc21503b6004c126864d1fde220a10ac0130536220c0ed8fef0429076e009884504ce004c0ed829b1991099e00981db0536186c13341db8026093444181db0c3618546bf84211fde36320edc013049a09ac00988831fde076a126c5ff0b61062e0248a8082ff004c1b480491add001e0bf8007151a10b4665417f82fe32fa0a4c1fd200d001e0bf8a8d000e32fc2198ce0825b13b4277906f0259001e0bf8663151a05fc0038cbf0862335a003c1490eb215d400989890816001c001816f1e7229cc425818b09d205ac7da8fa306421d3413c9204842f150c29e851503163ac42ae840682ff09340bf8a8d087e33820bfc24d02fe1cec665417f915a05fc06192fd0a6e164c1838f1d1312031410b854f096e1544131c21700120aec9eb844a842f149c04b417f849a262410b86ff00264bf485a90650b260c1c80b8f1d001214dc7848543096e16c415d862b08960eec2b1855b08061e640bf882104f6028c40042179e12164c1268a8d0872356c10b85af0aee317a126c24d04c62624657826184c24d22131ca33140e15d492a424d849a2b8c2d287231e122a7a126ccaf04c64d2412684c320da29ca131ccaf088e09349a485371462262479687131e8109369a48447049a28c44c482618a6e412c29184690a2a1c34205800500063eaa126c7cb049313bc27692bc82ef05dc24b84e90492193480a8ccb049a32ba124c177092e13a412492fd0dbd092627482611995)) (q (ReplayFast.packedGroup 6 0x43e02d808900563be47e2902d0472160c3838125211a06a206fc02b00b602242a98ae50d6e037c087811d034e2e5c8a5801d18be04a467c8fbf0606060a094c05b01810476044913f00820302087c17907f206ac0258f3281bf00ac02d88af01be00a4803810f035642340c6410f811240b414084af202223ba06fc089035a007c8a5405b803200ac27780df007203bc108819d1ec61d1402d85831f62317c181814505e221d202dc05b0c8e006406f80ef033a00ac10881970e7a00e4277811d065625ec08785250d6e3a940dc920b2529043e00c80df09de00e401580ef0422067408e901b032e3d8c02d880d025218bc669943f021d04a67b180ef033a077418193df1d5a422208ec7451ec600ac2b982a90ae2486c4d8878f1ccd037e01580df0152037c01581430ef213bc3da851b0f6e119c02d84dd20d21c043d68783023a1abc35b87bd0b8a1e941ac82c902521c7c110819d101a055a094c2c90802160c32482a106ee425c38e411d81be41a43d684ef0f6a016c93c822103420cc420189fc81bf00ac457805b0032031c2778a55032e037c6418c85061a10847a98c8081bf0524228405b80564bf40bb4019823a13bc015812902fe00e40be81a1032e067400c805b1ec6037c29286b7262a33f40dc85e306564ad40f840df81be20340f691ad0d96060e0a2887682ff00ac0a180971e4e05f608e812902e205bc110812900564bf2094c129023a05de015824902fd04a6323811d09de41ba08ec11d11de04a408e900f018104a608e812882a717cc89a81f4825305e4835818c823b00ac044814301120802019c53709a63fcc26a402b806613b4044802b0366149c0c5811d037e4d6c0948f3d01c9053e4eb8790805700cc01784ed0112053c3bc802b02a61abc35b87bd09d61c143c1402b8e46267c79c89b30812101c7928007000615640bb8f5b074600ac9c6820f154105de792899f000e1adc0f483a2829f00cc0a98177080e15642048003000a41bc4cf802f09da022429b841b2786053c7628b2282ef1abc2b38033005e13b429b852325460984982920702c316cc966816082a742d401984070ab21024001841b005e00cc20385b309da03f2058c35d1ec500ce058803309da035a058c03309da061c2088532806700cc0a9802f09da18d405886f50b5603f40c781950b2219f47b1853726761bd407e8a190c96055c1b5820c816313b44df84ed011200cc31a83f10c5618c40a98f1d20ca05f404b847d063a06ac95592a906ba09bc14f852c806713b4058803302f241940178769064500ce05884ed006502c627683f902ee02c20a9c4ed0a4611a4250802f0a6e054c321818282a713b429b81a52676054a0d2c1a501124c1414086f682a713b40d281250a4611a42509109005e14dc366841b0d1e00240a993a3130e3df48cd872c844f029411c41778822061a059c0b302ed08864148784842715241b58b47196e1154677420d8bee33d2105c67f0b2e19ec325833483fb020459841b980263a9477781b92262317c37c80131932165469d41f187d211420f6c30302ae4224165911283bb1d142778013007213b42f589b1199d01ae276824900d50746276824925fa086a0dcc20b1ddd06de22e87b08333149c35e911a831732940a140ad81de13d405640b3816610b42228cbc82ff405410d4177997213046644099a73602643a24163837206cc0db8199245e003a0a4d0e1181105161198dd48253009401487448243303c60a842b182104561b9809318361a3460f4045808a02e207fc80100aa12ca07bd297081103ae00884f0818703dc7308b19085a391a047c08f1fc6004483780ee815b00943e78120811f3c7c323406ba5fa435c08a40238d6222d2008c01109de023c03584ef0022019c274802308a20fa47cd8a22804713bc008806700d62a0c06180230a921af454385b10de5008e06180ad09de13a43e5801100ce01ac2d8862315163c7c2b6802314e102b6274801109de019c06180ad1ec60d941e983fb23020ebc23b40ad875628a405480ad1206196c53f40ad8b6202b417640c389d213bc008806700d6030c5418129133a03ac2d88a8b086e09c42a480ff152904a61b4818a81872a0c29e80c281d713bc008806700d613a454180eb14462a2c21b82710a922a547fc812881d713bc008806701d62a1c2a48a950c5604a63538a8e81d701ac277801100ce13a4291845910521544799862f012e256a061ca87105210dc97e8a8a811f016402b876a80d713bc3e5805909de004403388c90022121424b803b0a7e1abc2b38129018600ec00884ef00ce023c274806b000e03ac2298a3c8253148c0d98fd3273614540128f3c8187009406140eb89de0044033803b0a922a1a047c03b0a9213bc008808e818712142918c270a2900ee01d801109de019c047840d14aa1ec2059ca8b08562a12047c7cb00ce0ac404740ab88c222c2047c33d0b621f2c0338059151500ee27784e900761f2c24b801100ce02cc04783d307ae0d940b486ac811f02cc391853d092e00ec80c84ef0f96121424a801100ce148c055918107f6026c1be82bb02e60dbc3c8805507963e4c04740b38e4600ec24b8495256e25f2056c5a7151500ee24b8485092a13bc00880670a4600ec29e87cb0e4602b41b483670df6267456f837d0136016415d8173000e) (ReplayFast.packedGroup 6 0x3d9401080190a7a022c2788a25038e3d7c01d800710560e0474589852596288a022c631144500ce001801909e2031c009854304ae06cc29e8001005a00ec8478ee106ee0ed493f85eb017200cc15d808b08de009c02286270531011614c862b0b0a17ca019c013000600b400c908f076a49fc05c83770b7a031a003c1b30a8614f4000801908364c3c2af8fab22ee0c52001c5430a92000401680cb018e00640058003000e3c240238d37006613c49b781310e62058c98784b7082a40340224033a16a4fca003c549005a00ec06580c70032004c0038033245e08f404b8661013e2c8c400403380120064019850b1e7e112c8ab855f008a00449b740458366000c00585430a7a152400c801302561cc41318636806706cc001800b0012150c29e80010032004c15d8493011613c439884bf08de2e7c02789c3040e17cc12f4007800600242a1853d0a920004016803b0196031c00c8013000e00cc02281b31292022c1da8f5f06ce0d3463f81c9057e2002022c53d0a920004016803b01960064009922f047a1984249809f25462002019c38f04ae124c91740078012004c022853d0a9200b406580c722ae001c01983d904f100ce225855f0ac6455c2858ec5003219f426d88af09e212647ad811508a100b601d80cb018e00643e580330a7a150c07c807311820aec01680091e7e112c2ad855f015e16bc51140af9e12011c14b402d806614f407c8543019600643e5807311820aec35680c700263c5c0168f091f363fb47658366805b004c019853d01f2150c06580190f9601cc46082bb1e2e02bc016803b018e288c3df8631052e40f4087407381f2004c03980330a8614f4016803b0196031c78f8a230f7e18c490a80cd05763c5c14b9059184e043e591819b023d03e600c8033002213c42378f5d018e00cc00c80cb002213c425c80ff005a1f2c356836706d250f407c800e81ff11c40c840f98a1e00cc000803b0196031c006824501f2143c28585430a92000400c801300224fd41b48a5f076e198407f8275100103e600c8a0b06cd02be009807300661524016803b0196031c7b4932f14461efc318810e80e700cc2a1853d000200b406580190f96004c0d9809903960964004800d00e2145457084bb02cd00ce06380cb007600cc05780190026485409680b91eaa47c403983d9052a0c9407c412d8066031c065803b015e485414b932f0ba21bda057c62b0bea4d1437b403381960baa016c0cb005a0bac00c802d00264a5c001803b0196031c3e5816d230a4cbc14b862b0ded00b600992970006001406380190a7a150c057802d1f4a12ec1ec85bd111a0aea016c0af0a7a00040198013252e00ec06580c700321f2c356812d07b200643e588c100064cbc4b584db06d2081483a846f04b2026c7e681f3005904b600c8366815f0064075403380264a5c00280cb018e006401980eb0a8614f400c87cb0972131435688c10576112c79f85630abe16fc33e83d9064e0a72019c013252e00ec06580c700321f2c0968033015e3e941998f3b0dee1efc14b403380264a5c001803b0196031c00c803306523e92019c0130066142c263846f0dee1efc3188153052e0cbc2d9412d8196006419c403b80321c8c06587cb0456006431a8f390482401c01d90b50671049e2a48a94818f031c01f40e3933e13a415240c7818e032e00c8228818f00643e58055002602f45de8a50816313c404440918026446a03cc0130311016e04d80908057034c20f804b067d006600c80130f62016c0638079003200042a1853d09de00ac09692a30dca32046448425190501e600c805b0056004c0a180791d4a04f404d8b33018e1ec203cc01900261ec400c80130056016c97e817102de13bc0a18459018e01e403d8c811906109c9ba81270fe102461f78b3280f301e400c805b0c6205c40b7821280f3006402d86310a9213bc0158013028602c417b896501c6203404d83ef0bee2d6202dc02b115e016c00c80790122401c00280131e72324400180b90e4618c4835826f201e00ac97e81431652032c15f906901a1032e09c80cb174904e62188f29147d04a61b58780823b09bc0a740918032047404880e3802641a406887b081230474048801900f218ac318802b0026050c071847f0252038c01580190026050c23f809100f218ac31881391d8e0a5c0cd8cfb023d04e600c801301c600ac0a1847f012201e431586310e02324499183dd12f603c476c836f02b61e32094c1df1b723b1c0cd40918056006403c92fd002604a438080a903be0242094c0bd177a155a08ec02b00f24bf404840e38056038c03c410fa0ae026c11f911524b6458a03cc02b00f2037e9a4901501ad01e601588af0a660064015801300f2007c205830d225e053206ec99f0a6501e600c8013005601e438088af0faa082401ec67f285600f203cc05b003200ac009814308b220743f881390a3e01fc44d92d10dc21b4c02b80dc80b7006401fc0130f6100f611b835e803300f402d80190bfe154c03c847302f206343178a550e4600fa03cc02b202a00ac77c805b011200649898419082e3fe496c80c926a100fe044825103a900f602d802b007a0994094803d81be00ac02d8089115e043c391811d031a007c4cf840b00c620e42bf803d007e466403c86c905b611743d0411d8e46403c7e185951421))) (q (q (ReplayFast.packedGroup 6 0xb443b803311164bfc00a8841074e2182019c3d10a4224ec0a587950eb606bc1a081c5108100b601288b102b2207400984ad20e60d7490e867f111602fc08c867504aa1a42012c025000200643e5802d113600cc3f890190332447403483af0aa60fec08188af103a0d0426e83bf254d00ce0128001007606243d8804323220004012803b0a9622bc019881d0032011681d87ca8077010c01d88aa808700b444d83a9074a22d42ee8840807700b444d8f630682006411d87ca806700b444d802500020f5c995892b280e25f445a8523115621043498876805b00643e5802500020f1c01688b500662abc40e803b1156152c04f89ab115e21dc3f8851f260100ee01688b500663a944208399078e00643e5803b0a021fc201dcaaf103a149400c87cb004a00044b18cfd0ca2446c0818517090622ba019c02d116a3a94420802500021ec415c8033103a44743f8807d036e026c5a84033805a22d475288410f620ae429283c700321f2c012800100661fc403e911b037a22bc43b81b1269e22aa019c02d116a1ec41e380190f96009400081b700761b9c49888af0a96103c01988aa807700b445a8ea5108200643e586cf136d00ce3d880190f96000402a840326b900b600c87cb004a00041ce86b3005a1fc488e881d006621dc9338703115500ce1ce80190f961acc0128001005a1fc488e881d128a222c01987b11296218429381b307c21ca46dc869b223622ba019c6b3004a00b43f890a719260acc420402d8d660f8400c87cb004a000401987b1005a0414455403380321f2c1e386b307420d549e985ad17421c444578ac51155009600c87cb0d7a226c1e386af0d6e22d401287f1074221dc000802d115600ec4208043103a079c01940438a4600447b5403b8d5e1adc45a8025122100ce4988705115d00b644d83c706aa2e82012c6af0d6e22d400c87cb0d7a226c1ce8087103a25144458025214e2104351860507861d241a086fd10c1009635b88b50d7a226c1ce80190f961abc043881d0f6200b401288aa805b1af444d8087103a1adc45a894b10c20e7400c87cb0d5e2514445853503660f1c2ff851905c621dc39488411b720d5440486eb0e12484c32a86530b8e17c2012c99d0e0621da005c089000f000423240058d761af408440038002004c232400180321f2c02c8001010e0014003800301be00643e58013000622bc2718007000a000429c802d0a46153c31980250016007c299400b8a7247bc03081e1001603ca012c0010a72006400986f70faa1c8c019811124da025c01290ab02d60782019c2bd023900b63e584e301ba2a22001c003000206d40048261000e001400c801300ce035a004c37f0099000e0008007000a06d400c80130a66038c001800122c214e40da852301ca481c876851102c1000e0f4906f07de000a003c005000218d4003916100121da407e4009800241948309016800f00643e58013000e22bc27192fd000a000429c86350a9e148c79c8631267604a4004802d285e17e4078898f023a47bc0218c191e522cea016c36b039900263a6932307b619fc22882ad100500160008539036a00642a180050576002401681e100223d72016c543000214e40da80050576001c00c800901fe000429c87cb0026019c00884f11eba45844c78367240a04c4356400988de11ac27840058a9200ec016800100261d340f28383000a18c40658b23013601c49694005800214e40f08f1f0a92004c004863702e6455c51180051e950026000853903c23c7c991850b0a8606d400c801322de403479f85fd01c200242ac8061043100b628585430a92001c0008539036a0064009803b03c24c8c0f28f1f005a00cc313916f201a3cfc77685fd01c20024400855900c2102c3e14033802600042a4803b005a14e40f08f1f003218dc0b99157000a00240308a22805b004c0038019000207942a185490c623bb44008067024d001e00080130d7a25d41eb83fb06fe001c019802d007701d49ca939722ae156c2af85af0c6d00ce1eb86bd07f60dfc4be9407013614e40da80190f96153c2448523038604340338a6b1476139404282e4800f00041eb86bd07f60dfc1bd8539238e004c4ba856d00d2006400387bf20ca3ed48a380bb285e481403a9007137e00b6000856d036a00642a184bf01d5001e00083d70d7a0fec1bf837b12fa004ca0389750ada00640038f1f005a019c511402d80020f5c35e83fb06fe25d42b681b5042e05cc9cb8636800f026c29c81b50a9e122427d81c3000e3ca40014007a85e13f40af85328007292c52488c3085e10ec522826114850006063800107aa028c9aa86bd00321f2c00990ef218e026c04081fd0f620dec02a8299253628f2000c001000600ec06589be8007000401d80cb018e035c78483ba8003004401980130032001c00185430a7a0004016803b0196031c2788d5f144a04c494b8027008a288c3df8631021d01167848f1d18a900ce0098019000e000c016803b0196031c2898f170022357c0198a231f560014979403380261efc318829713aa043a003c0110006150c01680c7002600cc01080071e7a01c46b38034800f000c00c84f1000e152401d80cb008e01148914047818e00640168033004206cc00085430a7a022c0e3801304ae3d7c1b380c7019600b400080030366004c2a182570066) (ReplayFast.packedGroup 6 0x4c00a854b133d0056016804e801f003c033800a801f0054005c00300161694053800f00ca2c2421b8aeb0b4a029c03185831e122e3a032c445087e382c03185832589018e2a58416801f002c2d280a70b42003c22282251ab9003e2d280a70b422c2421b8aeb0e462e3a005c00b00ba2c6a005c00b001e1c8202ec0250b61002e00580e9020e017403180651cc6110c58d4065888e1104584406381d2041c02e815d1621018600287ca80bb3ce42a583de80b300843a8862d173d015e0258f7680a300f404490de809f01e4058404d9ada1ea46bb4043807a0224033401d8082007401c403d801e03aa01cc065005a018a017c35107c900b6007808880533c7c059400f803216c40148013001d00a60168197005d009e01380050032169c2d88a8b00ae1eb41608c88804f00a40028375005e042c0d38103004e00543578051003200f445187ad0fda0b0c01c403d807a1ee401fc825028e1fe201ec2c103f61e0c3bc81c1037500e622f807f0da23c4a017c015003213b42a49015060a13b480a8029002a15240d084ef004e0a6c7a98121202a0a6c457858301ee1b2c017830d08a100ce2aa8235171900be25a81ff192d00a600c80830b6208542768013002a13d438f4027802a00640138013010613b42d884f5042a1c7a013c53903c60ddc80b8015004e17e4014805d050500a629c898f000a00643cd810108ca3212013c527037e2e7200dccdf198a12c460f401580360054007401b81b200642a984ef133e4054182401581b2006400980830b6208541744005802a01a400284ef004e00642a4802f257a006c0cb85b10165006e013800509de152401792bd005222bc0198f53061a006a019c027000a13bc00a8549005e4af418f80b2805f00142a48027003200bc80a800500321524182401b803650fa017c5b1043500b60e880b2802b005400c802908c9005600c85b102160d6c1ae8029002a009c019802d005e200c1769077220a118408c87c08067009c973402f803216c4085835b0052009c016880305da015c230821e805b001400c85b1021601ac0614029800a0064014835b021609aa014c029000a00e40098027003216c4047802d1f9619fc22882ed0b4e3562016c1a3002a283c8d5913a8053004c00a8005003206740c980ef01da15b403685b1138e46d200ac005002a40640cf9170802b0f5489c801480370064055801a802b00142778027003200a40098039002a005c85e805d0bd619fc08d82ed0aaa39aa014c005004e00640808029204a43bc05480d10a923212014c0190202026c0078b388037009c3db8143005a1dd2002c0050106006400d87b9005e00cc3808621075a1e443cb80bf045e00a2019c005004e020c00d80a8805f0014041801b02163b3c3c8921d0032020c3dc902f278a1e92014c0bd008d007e08c8c8c8037009c0028083021601a40a18019003e006c29c8541172a02f476781011671007e01380050106042c03488af0d761abc0a1801924da026c2fc83ad1d9e25d4310867f01a24d8c49e8ef7061e225c44a91d30fcd006e00f8027000a020c085806902860064019801d003616c402e826f034e0fbc0138005021601a4457802f0052044a019c027000a020c0858069115e006402e9037006600bc310837916660a8c88c80628067009c002808302860fba017c6bb0032179c013867f01a22d6c5ab82ed0b92024a00fc005003e00bc4448408805f0014041800f80321192002c03d000a00cc007802e807b0d74021400f801e00f2017c70718a9003e019802706b606ac034800f0a820634014cf3b1df2092a007c00506b606b48a08e91005206ac07a8137091a148c0a8800f0c420eb44af837f0f56022489e870107a6006424e873501363c5c14480bf03f20c2c017403d8066009c0448ef9115e1f54068803c800b00cc37b80271df200141ad8fcb1e76092a002c0330dee009c77c803f07f2004c00c867f009a0f541a5823f1d9a091c8c98005039e03442ac81f715310136013867f00661bdc77c83f90026006405f804d009e03443cb8b1f043a3592027c67f017e04646da404d803202fc176880302320b0c6d38ac3044a34fa01fc02700660fe400986f7003201a41ae835b1dd64b9c01f83d507ae11441768803058602da01fc02700d200641ad92e7028644e41fd837b075a059404d85e7017e02343dc82ed01a23ca45ad402f805e08b2013c027006700642d8402f818a1e5a013c02f126e009c019899f09da00fc06891d68067061c20884ed0a6e148c01984691fea4c140c79272807f13b404187b0804f013c01f804f004e0d74026870706b624dc276853711122b942f5866b00b24e34550405989da0222027c02706ba0134383835b01a2315c53f823119110136013835b09da0d5c37b4027809a013c27681ab02aa06b404480190bb203d429b81370052009c37b84c9044d013e27681ab02aa06b4091804e80ab04645c5404f88d214dc0528117142101361ae84ed008748740214047977a2eaa021c089008e010c00c80bf12ea2ef45c5404780320462021d1e3017900ee228933919bd00ce00c84ef0112119400c852309de022486f805d244e04947c28ae506ba4b1c5cb801f1d4d00b63d884ad004a004c01680790aa601a40d084f50b6202b4427402d804a1abc35d88b1116a056429083a9103a)) (q (ReplayFast.packedGroup 6 0x4c16283bd19fa1a1400281b30a4e0f341e088611116095c02c8f5f002221da007c89b005a088c003400d802a001c00d801d0032003c2db9323001a007a007c025002d0036000802500161a140da85b7131e0f7411f899501f602d41b68a7f001e321c2a4800c801f05c40c2818118fe2f44173800e803b0afc016401b8002001c29280030aa100660038015003216dc012800b005a4c8c05083dd02021f2c38081df13da23dc22892b501b61eca00cc025001600540378016802b4cac003c02d004a001c3e5800503ad00260168025007d001e0168025116a006400d800713e6462c44d86bf0bce0dc43be8cee800f002c0128019003605c4080800700121afc0018cd280130094000800b0a4e095c0d9901921260ebc1ea83f5245a008478d839505ce3b543a9900d026a00d433482d5011612749158a37238a002418d8014803722d401680130b9221848a188410dc601ec1e74019804a075c0164011872e1c0a007c379056d00269a186f6800f00244c04005800a0aba000c537115e009401683091116002c00880070a7a15040008061000a14e41e98a29001e3d5494b91ef14563bd4097400f8022003c0038019003600040028537008600042a083d30a7a018435c8b410d4e114419381ea80330044003853d0a6e3e240a680d3013900460058011001e001c29e85410002001429b85390a063e8c0b48adb064a28a4134811700360a5c3a98f4918a9004600780070a82000400285370a7200447d18169064228a47ba82692032006200dc539017e4e9c02a40198016000400285370a722b6c59183fb075a0252008c0070a7a150429b800100c200140088a2b006e00141e98a2907f60ebc09940118016003c003853d0a82000400285370a7216c4008801b029a19fc7c4832707a628a43ab8e9b22724a6c12d8032802314dc80a400f800e15040348000800f00040038061027e003a003c00b0002001429b853900222b6c54e8001000a001a008c011182229c4604800b0a7203540678b2d241a2dca008c00100a60182000c00f00161ec400580010032004405f8539017a007487e800b003a004400080190a722ef408c88590d6a4842008c00b0a6e00040a18019115e141c1e880110f5a1ee435a91a500521c3c179802b0fb21dcc92691170ee100ae00580110f5a000400c87b90d6a00a438782c1037500a60058011000200643dc83d10a5e00aa008c00b07a200042978011003a226c014802f1a0900a6005801d11360b140088537115e46941e88001028614bc3f28029005f1c3c015c6e703b204ec0134029801614dc0a18507257e074c1cb924d0fc100760008019116100460008019005d00060128001001e14dc457802f234a222a000c00f0a6e22bc000802f0d521d8437780448003002c00880010a6e14e4338801d01a60cec3e69423059e0cdc1ec8028803b007409d800f005645cc017c6ab113500ae005801d027600ac29b88af001e14bc28485070d4e1ec444d87cb116209fc162802f10820a3443b402b8016004429c80bf005301bc08c8046803b002c29b88af0ce200440008539003a00ac05f8119177a00a425a8bb88057413c0244029801614e405f8119177a2dd200ec00f000214dc4578c0b027e1f2a008c00b000214dc4578539017a3d5494b8adb002200a41458ef9051e0a144938025003a21cc8278277009200c402640298016004400085370a722b6c19d8025003b002c00885370a722b6c050800f000222bc00e80290fa20504176931b188100a635a889a803b27443778761279d00460058537000219fc29c8adb017a00741ec82e100220a5200ec00b000214dc33f8539017a009418692970a120814101805f232e2e9c7ca4011801614e405e85370cfe0f64147820a801f14e440e400d82023212003c5390a6e09a2000c0010a6e001c278800d01823ce4477400d8a6e4af41324007803a00440038001004a002c3e58101198e30440bd8a86800314dc000854100a1001e00585370a723e8c0b48adb06420c6c1928329001a00a401580070a8226fc2ba8025001600a429b88af02022ed401c800f052d00e600585391779001e00580070a6e14e47d1800d02d20c8418d83290052154c015c53d200e0882014c5370b2600aa006c00d0a7a00a2006c00b0a7214dc56d8fa302760d0429784f900721abc2a0818d0096508c7bb800d01321f5c06487ad0ef205d43c14039807a14e429b8fa30072441c29b85391f46140ca028f77009606340008345013e258c3374039807a14e429b8169065222bc2818039280a3ddc025803a807b14dc29c84f90a06128c02b86f6807314dc29c8fa3220d00de00580610ada02a499a837300a629c2016c00b0f61007e005805a803b002c0334017817e007a00ac3d9083e3bec1a583891a81004e01288b0801f02fc76a83d90b1d002e02e8089002e002c2a2801300ee00f400a800f005a1c7c01b8041096e1d9c0f78038802f004c10d80158112004c008865e801f0224016853703b602c2005c013031200b4005899f0c7a191c84080368017039c00980110b62002c00b899f0c8e00744908f4c8017002c1a28525005a0244027400b8026154c005800f005a130c027400f802606244cf83308017003c00580630026005403285b1065901960208fed00261bd431e406380260cc400ac00b001e) (q (ReplayFast.packedGroup 2 0xc0008550800b003440e802d000e004c002889b0d760ec41e690c710c10016002800d001200b400080050016003c3f88d050e1e1c4437386dd1d2a477c45788ab08d213a44ac400f801a2072005c00d103a00b400580050fe21f2c682802724521c3a002c02d000a1f2c006881d005a002c00780071dc2) (ReplayFast.packedGroup 0 0x400980230009000629280050d5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29658 : (runProg 6 (evenMask 217) (s29658,get4 s29658 0) p29658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h80 h84 h88 h100 h102 h103 h112 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u20 := (R (R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103) u124 124)
  have u36 := (R (R (R (R (R Z5765 u39 39) u60 60) u100 100) u103 103) u124 124)
  have u38 := (R (R (R (R (R Z5793 u39 39) u60 60) u102 102) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s29658 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5218,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z962 u17 17),Z6544,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1712,Z7269,Z1712,Z1712⟩,⟨Z2841,Z7742,Z2841,Z2841⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z5650 u60 60) u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1167,(R (R Z6782 u16 16) u80 80),Z1167,Z1167⟩,⟨Z2158,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2158,Z2158⟩,⟨(R Z3049 u124 124),Z7839,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z455,Z6048,Z455,Z455⟩,⟨Z1356,Z6858,Z1356,Z1356⟩,⟨(R u109 Z2317 109),Z7500,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩,⟨⟨Z580,(R (R Z6320 u16 16) u80 80),Z580,Z580⟩,⟨(R u93 Z1489 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2557 113),(R Z7647 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5295 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z997 20),Z6596,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u36 Z1819 36),Z7309,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2864,Z7759,Z2864,Z2864⟩⟩,⟨⟨Z300,(R (R Z5740 u60 60) u124 124),Z300,Z300⟩,⟨Z1203,Z6803,Z1203,Z1203⟩,⟨Z2183,(R (R Z7440 u16 16) u80 80),Z2183,Z2183⟩,Z3207⟩,⟨⟨Z499,(R (R Z6110 u16 16) u80 80),Z499,Z499⟩,⟨Z1392,Z6880,Z1392,Z1392⟩,⟨(R u45 Z2339 45),Z7528,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3710⟩,⟨⟨Z611,Z6358,Z611,Z611⟩,⟨(R u29 Z1506 29),Z7106,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2617 113),(R Z7671 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4830 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z6720,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u36 Z1835 36),Z7351,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2895 49),Z7782,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z352 u103 103),Z5954,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1219 20),(R Z6824 u88 88),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2223,(R (R Z7457 u16 16) u80 80),Z2223,Z2223⟩,Z3318⟩,⟨⟨Z522,(R (R Z6174 u16 16) u80 80),Z522,Z522⟩,⟨Z1413,(R (R Z6942 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u112 Z2469 112),(R Z7575 u88 88),(R u112 Z2469 112),(R u112 Z2469 112)⟩,Z3847⟩,⟨⟨(R Z694 u16 16),Z6424,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z7169,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2731,Z7694,Z2731,Z2731⟩,Z4980⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1128,(R (R Z6749 u16 16) u80 80),Z1128,Z1128⟩,⟨(R u36 Z2049 36),(R (R Z7404 u16 16) u80 80),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2990,Z7806,Z2990,Z2990⟩⟩,⟨⟨Z383,Z6000,Z383,Z383⟩,⟨Z1328,Z6842,Z1328,Z1328⟩,⟨Z2246,(R (R Z7474 u16 16) u80 80),Z2246,Z2246⟩,Z3455⟩,⟨⟨Z557,Z6272,Z557,Z557⟩,⟨(R (R Z1461 u84 84) u124 124),Z6994,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2512 113),Z7620,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3885⟩,⟨⟨(R Z772 u80 80),(R Z6486 u88 88),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,(R (R Z7199 u16 16) u80 80),Z1606,Z1606⟩,⟨(R Z2781 u102 102),Z7718,(R Z2781 u102 102),(R Z2781 u102 102)⟩,(R (R Z5119 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5224,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z6556,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2845,Z7746,Z2845,Z2845⟩⟩,⟨⟨Z276,(R (R Z5681 u39 39) u103 103),Z276,Z276⟩,⟨Z1190,(R (R Z6786 u16 16) u80 80),Z1190,Z1190⟩,⟨Z2166,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2166,Z2166⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z475,Z6062,Z475,Z475⟩,⟨Z1360,Z6862,Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z7506 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3591⟩,⟨⟨(R Z588 u16 16),(R (R Z6330 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2586 49),(R Z7652 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4802⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5310 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1001 20),Z6608,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u36 Z1823 36),Z7318,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2871,Z7770,Z2871,Z2871⟩⟩,⟨⟨Z328,(R (R Z5819 u39 39) u103 103),Z328,Z328⟩,⟨(R u20 Z1207 20),Z6808,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2187,(R (R Z7445 u16 16) u80 80),Z2187,Z2187⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z503,(R Z6124 u88 88),Z503,Z503⟩,⟨Z1396,Z6894,Z1396,Z1396⟩,⟨(R u109 Z2361 109),Z7547,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3763⟩,⟨⟨Z615,Z6382,Z615,Z615⟩,⟨(R u29 Z1510 29),(R Z7112 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7675 u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z4852⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5506 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u81 81),Z6724,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1917 109),Z7368,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2933 113),Z7786,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z357,(R (R Z5970 u16 16) u80 80),Z357,Z357⟩,⟨(R u93 Z1281 93),(R Z6828 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,(R (R Z7462 u16 16) u80 80),Z2230,Z2230⟩,Z3339⟩,⟨⟨Z542,Z6210,Z542,Z542⟩,⟨(R u20 Z1418 20),Z6950,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u112 Z2478 112),Z7579,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3873⟩,⟨⟨(R Z718 u80 80),Z6442,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),Z7177,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u38 Z2748 38),Z7699,(R u38 Z2748 38),(R u38 Z2748 38)⟩,(R (R Z5009 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5574 u60 60) u124 124),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1140,Z6756,Z1140,Z1140⟩,⟨(R u109 Z2110 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2994 u124 124),Z7813,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z402 u88 88),Z6012,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1337,Z6846,Z1337,Z1337⟩,⟨(R u112 Z2269 112),(R (R Z7478 u16 16) u80 80),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3462⟩,⟨⟨Z561,(R (R Z6294 u16 16) u80 80),Z561,Z561⟩,⟨(R (R Z1465 u84 84) u124 124),Z7004,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u49 Z2527 49),Z7630,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z4744⟩,⟨⟨Z883,Z6500,Z883,Z883⟩,⟨(R Z1629 u16 16),(R Z7237 u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2785 u102 102),Z7723,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z5141⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5244 u60 60) u124 124),Z35,Z35⟩,⟨(R Z988 u81 81),Z6572,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1765,(R (R Z7299 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2850,Z7751,Z2850,Z2850⟩⟩,⟨⟨Z287,Z5694,Z287,Z287⟩,⟨Z1194,(R (R Z6790 u16 16) u80 80),Z1194,Z1194⟩,⟨Z2174,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2174,Z2174⟩,(R Z3182 u61 61)⟩,⟨⟨Z488,Z6070,Z488,Z488⟩,⟨Z1370,Z6868,Z1370,Z1370⟩,⟨(R u109 Z2325 109),(R Z7511 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3615⟩,⟨⟨Z594,(R (R Z6338 u16 16) u80 80),Z594,Z594⟩,⟨(R u93 Z1497 93),(R (R Z7081 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2603 113),(R Z7656 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4810 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5428 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1005 20),Z6636,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u36 Z1827 36),(R Z7333 u88 88),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2878,Z7774,Z2878,Z2878⟩⟩,⟨⟨Z334,(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),Z334,Z334⟩,⟨Z1211,Z6815,Z1211,Z1211⟩,⟨Z2198,(R (R Z7449 u16 16) u80 80),Z2198,Z2198⟩,(R u63 Z3266 63)⟩,⟨⟨Z507,Z6142,Z507,Z507⟩,⟨Z1405,(R (R Z6933 u16 16) u80 80),Z1405,Z1405⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7556,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3774⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6394,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),Z7130,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R Z7679 u88 88),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,(R (R (R (R Z4880 u39 39) u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5529 u60 60) u124 124),Z141,Z141⟩,⟨Z1111,(R (R Z6733 u16 16) u80 80),Z1111,Z1111⟩,⟨(R u38 Z1937 38),Z7386,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2946,Z7797,Z2946,Z2946⟩⟩,⟨⟨Z365,Z5980,Z365,Z365⟩,⟨(R u93 Z1293 93),Z6832,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,(R (R Z7466 u16 16) u80 80),Z2236,Z2236⟩,Z3393⟩,⟨⟨Z546,Z6238,Z546,Z546⟩,⟨Z1425,(R Z6974 u88 88),Z1425,Z1425⟩,⟨(R u112 (R Z2485 u80 80) 112),Z7585,(R u112 (R Z2485 u80 80) 112),(R u112 (R Z2485 u80 80) 112)⟩,Z3877⟩,⟨⟨Z722,(R Z6458 u88 88),Z722,Z722⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u38 Z2754 38),Z7707,(R u38 Z2754 38),(R u38 Z2754 38)⟩,(R (R Z5051 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5595 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),(R (R Z6764 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,Z7820,Z2999,Z2999⟩⟩,⟨⟨Z406,Z6022,Z406,Z406⟩,⟨Z1347,Z6850,Z1347,Z1347⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z7483 u16 16) u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3488⟩,⟨⟨Z565,(R (R (R Z6302 u16 16) u80 80) u88 88),Z565,Z565⟩,⟨(R u29 Z1474 29),Z7017,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2549 113),(R Z7637 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4755⟩,⟨⟨Z927,Z6512,Z927,Z927⟩,⟨Z1639,Z7248,Z1639,Z1639⟩,⟨(R Z2810 u39 39),Z7734,(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5285 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z993 20),Z6580,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z7303 u16 16) u80 80),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2855,Z7755,Z2855,Z2855⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5728 u39 39) u103 103),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1198 u88 88),(R Z6794 u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,(R (R Z7436 u16 16) u80 80),Z2178,Z2178⟩,Z3198⟩,⟨⟨Z495,Z6082,Z495,Z495⟩,⟨Z1388,Z6872,Z1388,Z1388⟩,⟨(R u45 Z2335 45),Z7517,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3649⟩,⟨⟨Z601,(R (R Z6348 u16 16) u80 80),Z601,Z601⟩,⟨(R u29 Z1502 29),Z7086,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2613 113),(R Z7663 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4819⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5441,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1009 20),Z6713,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u36 Z1831 36),Z7343,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2889 u88 88),Z7778,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5850 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1215,(R Z6820 u88 88),Z1215,Z1215⟩,⟨Z2218,(R (R Z7453 u16 16) u80 80),Z2218,Z2218⟩,Z3305⟩,⟨⟨Z511,Z6156,Z511,Z511⟩,⟨Z1409,(R (R Z6938 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u112 (R u109 Z2412 109) 112),(R Z7568 u88 88),(R u112 (R u109 Z2412 109) 112),(R u112 (R u109 Z2412 109) 112)⟩,Z3825⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6412,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),Z7141,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2713 113),(R Z7687 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4898 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R (R Z5539 u60 60) u124 124),(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨Z1119,Z6738,Z1119,Z1119⟩,⟨Z2030,(R (R Z7400 u16 16) u80 80),Z2030,Z2030⟩,⟨(R Z2970 u60 60),Z7802,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z5990,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1321,Z6838,Z1321,Z1321⟩,⟨Z2240,(R (R Z7470 u16 16) u80 80),Z2240,Z2240⟩,Z3434⟩,⟨⟨Z551,Z6258,Z551,Z551⟩,⟨Z1442,(R Z6979 u88 88),Z1442,Z1442⟩,⟨(R u113 Z2506 113),Z7606,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3881⟩,⟨⟨(R Z747 u16 16),(R Z6470 u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z7195 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2771,Z7711,Z2771,Z2771⟩,(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨Z244,(R (R Z5635 u60 60) u124 124),Z244,Z244⟩,⟨Z1149,Z6778,Z1149,Z1149⟩,⟨Z2151,(R (R Z7417 u16 16) u80 80),Z2151,Z2151⟩,⟨Z3045,Z7830,Z3045,Z3045⟩⟩,⟨⟨(R u65 Z441 65),Z6034,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,Z6854,Z1352,Z1352⟩,⟨(R u109 Z2313 109),Z7490,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3506⟩,⟨⟨Z573,(R (R Z6310 u16 16) u80 80),Z573,Z573⟩,⟨(R u93 Z1485 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2553 113),(R Z7643 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R (R Z4765 u60 60) u124 124)⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6536,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1655 u80 80),Z7257,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7738,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R (R Z5187 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5219 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z6546,Z979,Z979⟩,⟨(R u38 (R u36 Z1723 36) 38),Z7272,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨Z2842,Z7743,Z2842,Z2842⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z5655 u39 39) u103 103),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1170,(R (R Z6783 u16 16) u80 80),Z1170,Z1170⟩,⟨Z2159,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2159,Z2159⟩,⟨(R (R Z3050 u124 124) u127 127),Z7841,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z459,Z6050,Z459,Z459⟩,⟨Z1357,Z6859,Z1357,Z1357⟩,⟨(R u109 Z2318 109),(R Z7501 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3566⟩,⟨⟨Z581,(R (R Z6322 u16 16) u80 80),Z581,Z581⟩,⟨(R u93 Z1490 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2558 113),(R Z7648 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5300 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z998 20),Z6600,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u36 Z1820 36),Z7310,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2867,Z7760,Z2867,Z2867⟩⟩,⟨⟨Z308,(R (R Z5747 u60 60) u124 124),Z308,Z308⟩,⟨Z1204,Z6805,Z1204,Z1204⟩,⟨Z2184,(R (R Z7441 u16 16) u80 80),Z2184,Z2184⟩,Z3208⟩,⟨⟨Z500,(R (R Z6112 u16 16) u80 80),Z500,Z500⟩,⟨Z1393,(R (R Z6886 u16 16) u80 80),Z1393,Z1393⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7533,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3726⟩,⟨⟨(R Z612 u80 80),Z6360,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1507 29),(R Z7108 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2626,(R Z7672 u88 88),Z2626,Z2626⟩,Z4831⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5491 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z6721,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u36 Z1836 36),Z7352,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2921 113),Z7783,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z5956,Z353,Z353⟩,⟨(R u20 Z1220 20),(R Z6825 u88 88),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2224,(R (R Z7459 u16 16) u80 80),Z2224,Z2224⟩,Z3321⟩,⟨⟨Z531,Z6180,Z531,Z531⟩,⟨Z1414,(R (R Z6943 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u112 Z2472 112),(R Z7576 u88 88),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3854⟩,⟨⟨(R Z695 u16 16),Z6426,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z7170,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2734,Z7696,Z2734,Z2734⟩,(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5564 u39 39) u103 103),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1131,Z6753,Z1131,Z1131⟩,⟨(R u112 Z2076 112),(R (R Z7405 u16 16) u80 80),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,Z7807,Z2991,Z2991⟩⟩,⟨⟨Z386,Z6004,Z386,Z386⟩,⟨Z1330,Z6843,Z1330,Z1330⟩,⟨(R u36 Z2251 36),(R (R Z7475 u16 16) u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3456⟩,⟨⟨Z558,Z6278,Z558,Z558⟩,⟨(R Z1462 u124 124),Z6995,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2515 113),Z7622,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3886⟩,⟨⟨(R Z773 u80 80),(R Z6490 u88 88),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1624,(R (R Z7201 u16 16) u80 80),Z1624,Z1624⟩,⟨Z2782,Z7719,Z2782,Z2782⟩,(R (R Z5124 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5227 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z6564,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z7296 u16 16) u80 80),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2846,Z7747,Z2846,Z2846⟩⟩,⟨⟨Z281,(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),Z281,Z281⟩,⟨Z1191,(R (R Z6787 u16 16) u80 80),Z1191,Z1191⟩,⟨Z2170,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2170,Z2170⟩,Z3158⟩,⟨⟨Z478,Z6064,Z478,Z478⟩,⟨Z1362,Z6863,Z1362,Z1362⟩,⟨(R u109 Z2322 109),(R Z7507 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3596⟩,⟨⟨(R Z590 u16 16),(R (R Z6332 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2590 49),(R Z7653 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5420,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1002 20),Z6614,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u36 Z1824 36),(R Z7320 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2872,Z7771,Z2872,Z2872⟩⟩,⟨⟨Z329,(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),Z329,Z329⟩,⟨(R u20 Z1208 20),Z6810,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2188,(R (R Z7446 u16 16) u80 80),Z2188,Z2188⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z504,Z6130,Z504,Z504⟩,⟨Z1401,Z6895,Z1401,Z1401⟩,⟨(R u109 Z2362 109),Z7552,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3765⟩,⟨⟨(R Z616 u80 80),Z6384,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1527 93),(R Z7114 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7676 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z4855⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5518 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1105,Z6725,Z1105,Z1105⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z7370,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨(R u113 Z2934 113),Z7787,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z359,(R (R Z5972 u16 16) u80 80),Z359,Z359⟩,⟨(R u93 Z1286 93),Z6829,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2231,(R (R Z7463 u16 16) u80 80),Z2231,Z2231⟩,Z3385⟩,⟨⟨Z543,Z6224,Z543,Z543⟩,⟨Z1419,Z6952,Z1419,Z1419⟩,⟨(R u112 Z2482 112),Z7580,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3874⟩,⟨⟨(R Z719 u80 80),Z6446,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7181,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2749,Z7703,Z2749,Z2749⟩,(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5581 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z6757,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2995 u124 124),Z7815,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6014,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1342,Z6847,Z1342,Z1342⟩,⟨Z2272,(R (R Z7479 u16 16) u80 80),Z2272,Z2272⟩,Z3463⟩,⟨⟨Z562,(R (R Z6296 u16 16) u80 80),Z562,Z562⟩,⟨(R u29 Z1468 29),Z7011,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2529 49),(R Z7633 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z4748 u60 60) u124 124)⟩,⟨⟨(R u20 Z894 20),Z6504,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1630 u16 16),Z7240,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2786 u102 102),Z7730,(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z990 20),Z6574,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7300 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2851,Z7752,Z2851,Z2851⟩⟩,⟨⟨Z290,(R (R Z5695 u60 60) u124 124),Z290,Z290⟩,⟨(R Z1195 u88 88),(R (R Z6791 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2175,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2175,Z2175⟩,(R Z3183 u61 61)⟩,⟨⟨Z489,Z6072,Z489,Z489⟩,⟨Z1380,Z6869,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z7513,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3619⟩,⟨⟨Z595,(R (R Z6340 u16 16) u80 80),Z595,Z595⟩,⟨(R u93 Z1498 93),Z7082,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2604 113),(R Z7659 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4811⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5436,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1006 20),Z6656,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u36 Z1828 36),(R Z7336 u88 88),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2880,Z7775,Z2880,Z2880⟩⟩,⟨⟨Z340,(R (R Z5833 u39 39) u103 103),Z340,Z340⟩,⟨(R u20 Z1212 20),Z6817,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2199,(R (R Z7450 u16 16) u80 80),Z2199,Z2199⟩,(R u63 Z3268 63)⟩,⟨⟨Z508,Z6146,Z508,Z508⟩,⟨Z1406,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1406,Z1406⟩,⟨(R u45 Z2395 45),Z7557,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3820⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6398,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z7131,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R Z7681 u88 88),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,(R (R Z4881 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5534 u39 39) u103 103),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1114,Z6734,Z1114,Z1114⟩,⟨(R u38 Z1940 38),Z7395,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2952,Z7799,Z2952,Z2952⟩⟩,⟨⟨Z366,(R Z5982 u88 88),Z366,Z366⟩,⟨(R u93 Z1299 93),Z6833,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2237,(R (R Z7467 u16 16) u80 80),Z2237,Z2237⟩,Z3395⟩,⟨⟨Z547,Z6242,Z547,Z547⟩,⟨(R u20 Z1427 20),(R Z6975 u88 88),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u112 (R Z2486 u80 80) 112),Z7589,(R u112 (R Z2486 u80 80) 112),(R u112 (R Z2486 u80 80) 112)⟩,Z3878⟩,⟨⟨Z724,(R Z6460 u88 88),Z724,Z724⟩,⟨(R u93 Z1580 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2762,Z7708,Z2762,Z2762⟩,(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5601,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z6768,Z1146,Z1146⟩,⟨(R u109 Z2128 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3016 63),Z7821,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u1 Z408 1),Z6024,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z6851,Z1348,Z1348⟩,⟨(R u45 Z2297 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩,⟨⟨Z567,(R (R (R Z6304 u16 16) u80 80) u88 88),Z567,Z567⟩,⟨(R u29 Z1477 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2550 113),(R Z7638 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4756⟩,⟨⟨Z929,Z6524,Z929,Z929⟩,⟨Z1645,Z7249,Z1645,Z1645⟩,⟨Z2817,Z7735,Z2817,Z2817⟩,Z5174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5288 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z994 20),Z6586,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z7304 u16 16) u80 80),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2856,Z7756,Z2856,Z2856⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1199 u88 88),Z6795,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2179,(R (R Z7437 u16 16) u80 80),Z2179,Z2179⟩,Z3202⟩,⟨⟨Z496,Z6084,Z496,Z496⟩,⟨Z1389,Z6873,Z1389,Z1389⟩,⟨(R u45 Z2336 45),Z7519,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3672⟩,⟨⟨Z605,Z6350,Z605,Z605⟩,⟨(R u29 Z1503 29),Z7089,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2614 113),(R Z7665 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4822⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5460,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z6714,Z1042,Z1042⟩,⟨(R u36 Z1832 36),Z7344,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2890 u88 88),Z7779,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z5857 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1216,(R Z6821 u88 88),Z1216,Z1216⟩,⟨Z2219,(R (R Z7454 u16 16) u80 80),Z2219,Z2219⟩,(R u112 Z3306 112)⟩,⟨⟨Z512,Z6162,Z512,Z512⟩,⟨Z1410,(R (R Z6939 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2421 109),(R Z7570 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3826⟩,⟨⟨Z671,Z6416,Z671,Z671⟩,⟨(R u93 Z1535 93),Z7145,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2714 113),Z7688,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4899⟩⟩,⟨⟨⟨Z172,(R (R Z5559 u39 39) u103 103),Z172,Z172⟩,⟨Z1120,Z6741,Z1120,Z1120⟩,⟨(R u38 (R u36 Z2042 36) 38),(R (R Z7401 u16 16) u80 80),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨Z2979,Z7803,Z2979,Z2979⟩⟩,⟨⟨(R Z377 u16 16),Z5992,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1322,Z6839,Z1322,Z1322⟩,⟨Z2241,(R (R Z7471 u16 16) u80 80),Z2241,Z2241⟩,Z3451⟩,⟨⟨Z554,Z6260,Z554,Z554⟩,⟨Z1445,(R Z6980 u88 88),Z1445,Z1445⟩,⟨(R u113 Z2507 113),Z7607,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3882⟩,⟨⟨(R Z748 u16 16),(R Z6472 u88 88),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2773,Z7712,Z2773,Z2773⟩,(R (R Z5107 u39 39) u103 103)⟩⟩,⟨⟨⟨Z247,(R (R Z5640 u60 60) u124 124),Z247,Z247⟩,⟨Z1154,(R (R Z6779 u16 16) u80 80),Z1154,Z1154⟩,⟨Z2152,(R (R Z7419 u16 16) u80 80),Z2152,Z2152⟩,⟨(R (R Z3046 u124 124) u127 127),Z7833,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z6042 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z6855,Z1353,Z1353⟩,⟨(R u109 Z2314 109),Z7495,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3528⟩,⟨⟨Z574,(R (R Z6312 u16 16) u80 80),Z574,Z574⟩,⟨(R u93 Z1486 93),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2554 113),(R Z7644 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4769⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6538,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7258,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7739,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R (R Z5190 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z6548,Z980,Z980⟩,⟨Z1758,Z7277,Z1758,Z1758⟩,⟨Z2843,Z7744,Z2843,Z2843⟩⟩,⟨⟨(R u38 Z267 38),Z5656,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1186,(R (R Z6784 u16 16) u80 80),Z1186,Z1186⟩,⟨Z2164,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2164,Z2164⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7845,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z471,(R Z6056 u88 88),Z471,Z471⟩,⟨Z1358,Z6860,Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R Z7503 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3575⟩,⟨⟨Z585,(R (R Z6326 u16 16) u80 80),Z585,Z585⟩,⟨(R u93 Z1491 93),(R (R Z7075 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2574,(R Z7649 u88 88),Z2574,Z2574⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5307 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z999 20),Z6604,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u36 Z1821 36),Z7311,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2868,Z7765,Z2868,Z2868⟩⟩,⟨⟨(R Z323 u39 39),Z5748,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1205,(R Z6806 u88 88),Z1205,Z1205⟩,⟨Z2185,(R (R Z7442 u16 16) u80 80),Z2185,Z2185⟩,Z3209⟩,⟨⟨Z501,Z6118,Z501,Z501⟩,⟨Z1394,(R Z6889 u88 88),Z1394,Z1394⟩,⟨(R u112 (R u109 Z2358 109) 112),Z7534,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3735⟩,⟨⟨(R Z613 u80 80),Z6362,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1508 29),(R Z7109 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2628,(R Z7673 u88 88),Z2628,Z2628⟩,(R (R Z4835 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5496 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z6722,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u36 Z1837 36),Z7360,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2927 113),Z7784,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,Z5960,Z354,Z354⟩,⟨Z1221,(R Z6826 u88 88),Z1221,Z1221⟩,⟨Z2225,(R (R Z7460 u16 16) u80 80),Z2225,Z2225⟩,Z3323⟩,⟨⟨Z539,Z6192,Z539,Z539⟩,⟨(R u20 Z1415 20),(R (R Z6944 u16 16) u80 80),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u112 Z2473 112),(R Z7577 u88 88),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3861⟩,⟨⟨Z696,Z6428,Z696,Z696⟩,⟨(R u29 Z1556 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u38 Z2742 38),Z7697,(R u38 Z2742 38),(R u38 Z2742 38)⟩,(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z5568,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1138,Z6754,Z1138,Z1138⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R Z7406 u16 16) u80 80),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2992,Z7808,Z2992,Z2992⟩⟩,⟨⟨Z392,Z6006,Z392,Z392⟩,⟨Z1335,Z6844,Z1335,Z1335⟩,⟨(R u36 Z2257 36),(R (R Z7476 u16 16) u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3458⟩,⟨⟨Z559,Z6282,Z559,Z559⟩,⟨(R (R Z1463 u84 84) u124 124),Z7002,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7628,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z4733⟩,⟨⟨(R Z774 u80 80),Z6494,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1627 u16 16),Z7224,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2783 u102 102),Z7720,(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R (R Z5130 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5232 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z6568,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z7297 u16 16) u80 80),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2847,Z7748,Z2847,Z2847⟩⟩,⟨⟨Z284,(R (R Z5685 u39 39) u103 103),Z284,Z284⟩,⟨Z1192,(R (R Z6788 u16 16) u80 80),Z1192,Z1192⟩,⟨Z2171,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2171,Z2171⟩,Z3169⟩,⟨⟨Z483,Z6066,Z483,Z483⟩,⟨Z1368,Z6864,Z1368,Z1368⟩,⟨(R u109 Z2323 109),(R Z7508 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3613⟩,⟨⟨(R Z591 u16 16),(R (R Z6334 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z7079 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2591 49),(R Z7654 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4806⟩⟩,⟨⟨⟨Z87,(R (R Z5423 u39 39) u103 103),Z87,Z87⟩,⟨(R u20 Z1003 20),Z6630,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u36 Z1825 36),Z7321,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2874,Z7772,Z2874,Z2874⟩⟩,⟨⟨Z331,(R (R Z5824 u39 39) u103 103),Z331,Z331⟩,⟨Z1209,Z6812,Z1209,Z1209⟩,⟨Z2189,(R (R Z7447 u16 16) u80 80),Z2189,Z2189⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z505,Z6134,Z505,Z505⟩,⟨Z1402,(R (R Z6917 u16 16) u80 80),Z1402,Z1402⟩,⟨(R u109 Z2365 109),Z7553,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3767⟩,⟨⟨(R Z617 u80 80),Z6386,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1528 93),(R Z7117 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7677 u88 88),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,(R (R Z4856 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5524 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,Z6727,Z1107,Z1107⟩,⟨(R u38 Z1931 38),Z7375,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2939 113),Z7793,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,Z5974,Z360,Z360⟩,⟨(R u93 Z1287 93),Z6830,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R (R Z7464 u16 16) u80 80),Z2232,Z2232⟩,Z3390⟩,⟨⟨Z544,(R (R Z6234 u16 16) u80 80),Z544,Z544⟩,⟨(R u20 Z1421 20),(R Z6971 u88 88),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u112 (R Z2483 u80 80) 112),Z7581,(R u112 (R Z2483 u80 80) 112),(R u112 (R Z2483 u80 80) 112)⟩,Z3875⟩,⟨⟨(R Z720 u80 80),(R Z6450 u88 88),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u38 Z2750 38),Z7704,(R u38 Z2750 38),(R u38 Z2750 38)⟩,(R (R Z5039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5584 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z6758,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7410 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),Z7818,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6016,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1344,Z6848,Z1344,Z1344⟩,⟨(R u112 Z2275 112),(R (R Z7481 u16 16) u80 80),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3464⟩,⟨⟨Z563,(R (R Z6298 u16 16) u80 80),Z563,Z563⟩,⟨(R u29 Z1470 29),Z7013,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2531 49),(R Z7634 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4751⟩,⟨⟨(R Z908 u17 17),Z6508,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1631 u16 16),Z7241,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2787,Z7731,Z2787,Z2787⟩,(R (R Z5145 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5255 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z991 20),Z6576,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1811,(R (R Z7301 u16 16) u80 80),Z1811,Z1811⟩,⟨Z2852,Z7753,Z2852,Z2852⟩⟩,⟨⟨Z294,(R (R Z5702 u60 60) u124 124),Z294,Z294⟩,⟨(R Z1196 u88 88),(R (R Z6792 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2176,(R (R Z7434 u16 16) u80 80),Z2176,Z2176⟩,Z3195⟩,⟨⟨Z491,Z6078,Z491,Z491⟩,⟨Z1382,Z6870,Z1382,Z1382⟩,⟨(R u109 Z2328 109),Z7515,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3620⟩,⟨⟨Z599,(R (R Z6342 u16 16) u80 80),Z599,Z599⟩,⟨(R u93 Z1499 93),(R Z7083 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2605 113),(R Z7661 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4815⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5439,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1007 20),Z6658,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u36 Z1829 36),(R Z7341 u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2883,Z7776,Z2883,Z2883⟩⟩,⟨⟨Z343,(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),Z343,Z343⟩,⟨(R u20 Z1213 20),(R Z6818 u88 88),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2209,(R (R Z7451 u16 16) u80 80),Z2209,Z2209⟩,(R u63 Z3273 63)⟩,⟨⟨Z509,Z6148,Z509,Z509⟩,⟨Z1407,(R (R Z6935 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7564,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3821⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6402 u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z7137,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2682 49),(R Z7683 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4886 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5535,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1117,Z6735,Z1117,Z1117⟩,⟨(R u38 Z1943 38),(R (R Z7398 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2963,Z7800,Z2963,Z2963⟩⟩,⟨⟨Z369,(R Z5984 u88 88),Z369,Z369⟩,⟨(R Z1304 u81 81),Z6836,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2238,(R (R Z7468 u16 16) u80 80),Z2238,Z2238⟩,Z3417⟩,⟨⟨Z548,(R Z6246 u88 88),Z548,Z548⟩,⟨(R u20 Z1430 20),(R Z6976 u88 88),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u112 (R Z2487 u80 80) 112),Z7591,(R u112 (R Z2487 u80 80) 112),(R u112 (R Z2487 u80 80) 112)⟩,Z3879⟩,⟨⟨(R Z745 u16 16),(R Z6464 u88 88),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2764,Z7709,Z2764,Z2764⟩,Z5058⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5605 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z6772,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2133 u97 97),(R (R Z7414 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u63 Z3018 63),Z7822,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u65 Z434 65),Z6026,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z6852,Z1349,Z1349⟩,⟨(R u45 Z2303 45),(R (R Z7487 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3501⟩,⟨⟨Z568,(R (R Z6306 u16 16) u80 80),Z568,Z568⟩,⟨(R (R u29 Z1483 29) u61 61),Z7064,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2551 113),(R Z7639 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z4760 u39 39) u103 103)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6526,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7250,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2820,Z7736,Z2820,Z2820⟩,(R (R Z5175 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z995 20),Z6588,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7305 u16 16) u80 80),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2858,Z7757,Z2858,Z2858⟩⟩,⟨⟨(R Z298 u102 102),Z5734,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1200,Z6800,Z1200,Z1200⟩,⟨Z2180,(R (R Z7438 u16 16) u80 80),Z2180,Z2180⟩,Z3205⟩,⟨⟨Z497,Z6090,Z497,Z497⟩,⟨Z1390,Z6874,Z1390,Z1390⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7521,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3707⟩,⟨⟨Z606,(R Z6354 u88 88),Z606,Z606⟩,⟨(R u29 Z1504 29),(R Z7095 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2615 113),(R Z7667 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4823 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5461 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u36 Z1833 36),Z7346,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2891 u88 88),Z7780,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5860 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1217,(R Z6822 u88 88),Z1217,Z1217⟩,⟨Z2220,(R (R Z7455 u16 16) u80 80),Z2220,Z2220⟩,(R u112 Z3310 112)⟩,⟨⟨Z518,Z6164,Z518,Z518⟩,⟨Z1411,(R (R Z6940 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u112 Z2466 112),(R Z7572 u88 88),(R u112 Z2466 112),(R u112 Z2466 112)⟩,Z3827⟩,⟨⟨(R Z692 u16 16),Z6418,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1536 93),Z7150,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2719 113),Z7689,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4901 u60 60) u124 124)⟩⟩,⟨⟨⟨Z178,(R (R Z5560 u39 39) u103 103),Z178,Z178⟩,⟨Z1121,Z6742,Z1121,Z1121⟩,⟨(R u38 (R u36 Z2043 36) 38),(R (R Z7402 u16 16) u80 80),(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨Z2982,Z7804,Z2982,Z2982⟩⟩,⟨⟨(R Z379 u16 16),Z5996,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1323,Z6840,Z1323,Z1323⟩,⟨Z2242,(R (R Z7472 u16 16) u80 80),Z2242,Z2242⟩,Z3452⟩,⟨⟨Z555,Z6266,Z555,Z555⟩,⟨Z1451,Z6984,Z1451,Z1451⟩,⟨(R u113 Z2508 113),Z7611,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3883⟩,⟨⟨Z767,(R Z6476 u88 88),Z767,Z767⟩,⟨(R u93 Z1593 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2775,Z7716,Z2775,Z2775⟩,(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨Z261,(R (R Z5647 u60 60) u124 124),Z261,Z261⟩,⟨Z1155,(R (R Z6780 u16 16) u80 80),Z1155,Z1155⟩,⟨Z2156,(R (R Z7421 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R Z3047 u124 124) u127 127),Z7836,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z6044 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z6856,Z1354,Z1354⟩,⟨(R u109 Z2315 109),Z7496,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3530⟩,⟨⟨Z575,(R (R Z6316 u16 16) u80 80),Z575,Z575⟩,⟨(R u93 Z1487 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2555 113),(R Z7645 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4770⟩,⟨⟨(R Z934 u81 81),Z6540,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1657 u80 80) u88 88),Z7259,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7740,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z5208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5223,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,Z6552,Z981,Z981⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z7280,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2844,Z7745,Z2844,Z2844⟩⟩,⟨⟨Z275,(R (R Z5660 u60 60) u124 124),Z275,Z275⟩,⟨Z1187,(R (R Z6785 u16 16) u80 80),Z1187,Z1187⟩,⟨Z2165,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2165,Z2165⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z472,Z6058,Z472,Z472⟩,⟨Z1359,Z6861,Z1359,Z1359⟩,⟨(R u109 Z2320 109),(R Z7505 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3589⟩,⟨⟨(R Z586 u16 16),(R (R Z6328 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2579 49),(R Z7651 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1000 20),Z6606,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u36 Z1822 36),Z7317,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2869,Z7769,Z2869,Z2869⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z5750 u60 60) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u20 Z1206 20),Z6807,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2186,(R (R Z7444 u16 16) u80 80),Z2186,Z2186⟩,(R u63 Z3216 63)⟩,⟨⟨Z502,(R Z6122 u88 88),Z502,Z502⟩,⟨Z1395,Z6891,Z1395,Z1395⟩,⟨(R u112 (R u109 Z2359 109) 112),Z7546,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,Z3756⟩,⟨⟨(R Z614 u80 80),Z6378,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1509 29),(R Z7111 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u36 (R u20 Z2647 20) 36),(R Z7674 u88 88),(R u36 (R u20 Z2647 20) 36),(R u36 (R u20 Z2647 20) 36)⟩,(R (R Z4846 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5503 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z6723,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u36 Z1838 36),Z7362,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2928 113),Z7785,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z356,Z5968,Z356,Z356⟩,⟨(R u29 Z1255 29),(R Z6827 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,(R (R Z7461 u16 16) u80 80),Z2229,Z2229⟩,Z3337⟩,⟨⟨Z541,Z6200,Z541,Z541⟩,⟨Z1416,(R (R Z6945 u16 16) u80 80),Z1416,Z1416⟩,⟨(R u112 Z2475 112),Z7578,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3868⟩,⟨⟨Z714,Z6434,Z714,Z714⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7174,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2743,Z7698,Z2743,Z2743⟩,Z5005⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5569 u60 60) u124 124),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1139,Z6755,Z1139,Z1139⟩,⟨(R u45 Z2084 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2993 u124 124),Z7809,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6008,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1336,Z6845,Z1336,Z1336⟩,⟨(R (R Z2265 u48 48) u60 60),(R (R Z7477 u16 16) u80 80),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3460⟩,⟨⟨Z560,Z6286,Z560,Z560⟩,⟨(R (R Z1464 u84 84) u124 124),Z7003,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u49 Z2525 49),Z7629,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4738⟩,⟨⟨Z776,Z6496,Z776,Z776⟩,⟨Z1628,(R Z7235 u88 88),Z1628,Z1628⟩,⟨(R Z2784 u102 102),Z7722,(R Z2784 u102 102),(R Z2784 u102 102)⟩,(R (R Z5135 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5239 u39 39) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z986 u81 81) u84 84),Z6570,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7298 u16 16) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2849,Z7749,Z2849,Z2849⟩⟩,⟨⟨Z285,(R (R Z5690 u60 60) u124 124),Z285,Z285⟩,⟨Z1193,(R (R Z6789 u16 16) u80 80),Z1193,Z1193⟩,⟨Z2172,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2172,Z2172⟩,(R Z3181 u61 61)⟩,⟨⟨Z486,Z6068,Z486,Z486⟩,⟨Z1369,Z6867,Z1369,Z1369⟩,⟨(R u109 Z2324 109),(R Z7509 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3614⟩,⟨⟨Z593,(R (R Z6336 u16 16) u80 80),Z593,Z593⟩,⟨(R u93 Z1496 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2602 113),(R Z7655 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4809⟩⟩,⟨⟨⟨Z88,Z5427,Z88,Z88⟩,⟨(R u20 Z1004 20),Z6632,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u36 Z1826 36),(R Z7332 u88 88),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2877,Z7773,Z2877,Z2877⟩⟩,⟨⟨Z332,(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),Z332,Z332⟩,⟨Z1210,Z6813,Z1210,Z1210⟩,⟨Z2197,(R (R Z7448 u16 16) u80 80),Z2197,Z2197⟩,Z3264⟩,⟨⟨Z506,Z6136,Z506,Z506⟩,⟨Z1404,(R (R Z6932 u16 16) u80 80),Z1404,Z1404⟩,⟨Z2382,Z7554,Z2382,Z2382⟩,Z3771⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6392,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z7128,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z7678 u88 88),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,(R (R Z4879 u39 39) u103 103)⟩⟩,⟨⟨⟨Z139,Z5526,Z139,Z139⟩,⟨Z1108,Z6729,Z1108,Z1108⟩,⟨(R u38 Z1936 38),Z7382,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2942,Z7794,Z2942,Z2942⟩⟩,⟨⟨Z363,Z5978,Z363,Z363⟩,⟨(R u93 Z1292 93),Z6831,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R (R Z7465 u16 16) u80 80),Z2235,Z2235⟩,Z3392⟩,⟨⟨Z545,(R (R Z6236 u16 16) u80 80),Z545,Z545⟩,⟨(R u20 Z1424 20),(R Z6973 u88 88),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u112 (R Z2484 u80 80) 112),Z7582,(R u112 (R Z2484 u80 80) 112),(R u112 (R Z2484 u80 80) 112)⟩,Z3876⟩,⟨⟨(R Z721 u80 80),(R Z6456 u88 88),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7189 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u38 Z2751 38),Z7706,(R u38 Z2751 38),(R u38 Z2751 38)⟩,(R (R Z5044 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5590 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),Z6763,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2998 u124 124),Z7819,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z6020,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1345,Z6849,Z1345,Z1345⟩,⟨(R u112 Z2281 112),(R (R Z7482 u16 16) u80 80),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3465⟩,⟨⟨Z564,(R (R Z6300 u16 16) u80 80),Z564,Z564⟩,⟨(R u29 Z1473 29),Z7016,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2532 49),(R Z7635 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4754⟩,⟨⟨Z926,Z6510,Z926,Z926⟩,⟨(R Z1632 u16 16),Z7247,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u63 Z2796 63),Z7733,(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R (R Z5168 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5265 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z992 20),Z6578,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z7302 u16 16) u80 80),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2853,Z7754,Z2853,Z2853⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5705 u60 60) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1197 u88 88),Z6793,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2177,(R (R Z7435 u16 16) u80 80),Z2177,Z2177⟩,Z3197⟩,⟨⟨Z492,Z6080,Z492,Z492⟩,⟨Z1383,Z6871,Z1383,Z1383⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7516,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3645⟩,⟨⟨Z600,(R (R Z6346 u16 16) u80 80),Z600,Z600⟩,⟨(R u29 Z1501 29),Z7085,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2612 113),(R Z7662 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5440 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1008 20),Z6666,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u36 Z1830 36),(R Z7342 u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2888 u88 88),Z7777,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z347,(R (R Z5847 u60 60) u124 124),Z347,Z347⟩,⟨(R u20 Z1214 20),(R Z6819 u88 88),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2217,(R (R Z7452 u16 16) u80 80),Z2217,Z2217⟩,(R u112 Z3304 112)⟩,⟨⟨Z510,Z6154,Z510,Z510⟩,⟨Z1408,(R (R Z6936 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u112 (R u109 Z2409 109) 112),(R Z7567 u88 88),(R u112 (R u109 Z2409 109) 112),(R u112 (R u109 Z2409 109) 112)⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6410,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z7138,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2708 113),(R Z7684 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4891 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z5538,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨Z1118,(R Z6736 u88 88),Z1118,Z1118⟩,⟨(R u38 Z1948 38),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2965,Z7801,Z2965,Z2965⟩⟩,⟨⟨Z372,Z5986,Z372,Z372⟩,⟨Z1307,Z6837,Z1307,Z1307⟩,⟨Z2239,(R (R Z7469 u16 16) u80 80),Z2239,Z2239⟩,Z3433⟩,⟨⟨Z550,Z6254,Z550,Z550⟩,⟨Z1440,(R Z6977 u88 88),Z1440,Z1440⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7597,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3880⟩,⟨⟨(R Z746 u16 16),(R Z6468 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2769,Z7710,Z2769,Z2769⟩,(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z6777,Z1148,Z1148⟩,⟨Z2150,(R (R Z7415 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3041,Z7829,Z3041,Z3041⟩⟩,⟨⟨(R u65 Z440 65),Z6028,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1351,Z6853,Z1351,Z1351⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7489 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3505⟩,⟨⟨Z569,(R (R Z6308 u16 16) u80 80),Z569,Z569⟩,⟨(R u93 Z1484 93),Z7066,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2552 113),(R Z7641 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4761⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6534,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1654 u88 88),Z7251,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7737,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R Z5180 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z5290 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z996 20),Z6594,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7306 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2859,Z7758,Z2859,Z2859⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z5735 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u20 Z1202 20),Z6801,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2182,(R (R Z7439 u16 16) u80 80),Z2182,Z2182⟩,Z3206⟩,⟨⟨Z498,Z6106,Z498,Z498⟩,⟨Z1391,Z6879,Z1391,Z1391⟩,⟨(R u45 (R u38 Z2338 38) 45),Z7525,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3708⟩,⟨⟨Z607,(R Z6356 u88 88),Z607,Z607⟩,⟨(R u29 Z1505 29),Z7101,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2616 113),(R Z7668 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4824⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5484 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R Z6719 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u36 Z1834 36),Z7347,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2892 u88 88),Z7781,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z5869 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u20 Z1218 20),(R Z6823 u88 88),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2222,(R (R Z7456 u16 16) u80 80),Z2222,Z2222⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z519,Z6170,Z519,Z519⟩,⟨Z1412,(R (R Z6941 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u112 Z2467 112),(R Z7574 u88 88),(R u112 Z2467 112),(R u112 Z2467 112)⟩,Z3830⟩,⟨⟨(R Z693 u16 16),Z6420,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,Z7152,Z1553,Z1553⟩,⟨(R u113 Z2726 113),Z7691,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4910⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5562 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,Z6748,Z1127,Z1127⟩,⟨(R u38 Z2046 38),(R (R Z7403 u16 16) u80 80),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2989,Z7805,Z2989,Z2989⟩⟩,⟨⟨Z380,Z5998,Z380,Z380⟩,⟨Z1327,Z6841,Z1327,Z1327⟩,⟨(R u36 Z2244 36),(R (R Z7473 u16 16) u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3454⟩,⟨⟨Z556,Z6270,Z556,Z556⟩,⟨(R Z1460 u84 84),Z6992,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2511 113),Z7618,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3884⟩,⟨⟨(R Z771 u80 80),(R Z6478 u88 88),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1604 u127 127),(R (R Z7198 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2778,Z7717,Z2778,Z2778⟩,Z5116⟩⟩,⟨⟨⟨(R u38 Z262 38),Z5648,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1158,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1158,Z1158⟩,⟨Z2157,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2157,Z2157⟩,⟨(R (R Z3048 u124 124) u127 127),Z7838,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z6046,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,Z6857,Z1355,Z1355⟩,⟨(R u109 Z2316 109),Z7498,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3531⟩,⟨⟨Z579,(R (R Z6318 u16 16) u80 80),Z579,Z579⟩,⟨(R u93 Z1488 93),(R (R Z7072 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2556 113),(R Z7646 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4772⟩,⟨⟨(R u20 Z941 20),Z6542,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7266,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2840,Z7741,Z2840,Z2840⟩,Z5211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29658 ok29658)
