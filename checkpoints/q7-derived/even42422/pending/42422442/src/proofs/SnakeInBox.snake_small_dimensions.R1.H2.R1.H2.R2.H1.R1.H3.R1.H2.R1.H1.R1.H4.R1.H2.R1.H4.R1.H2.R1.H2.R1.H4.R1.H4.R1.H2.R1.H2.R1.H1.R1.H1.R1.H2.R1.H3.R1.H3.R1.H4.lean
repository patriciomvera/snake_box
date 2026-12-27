import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s32422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 9445804903823055896596) (lf 57349)) (node (lf 2080612377) (lf 98966247473176) (lf 2080612377) (lf 2080612377)) (node (lf 12953559213) (lf 11543511084) (lf 12953559213) (lf 12953559213)) (node (lf 15906676933) (lf 747682760361295894) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740061028098481635332) (lf 3539327) (lf 8560118003799113007142) (lf 9740061028098481635332)) (node (lf 2751782921) (lf 6420241642551826022428) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 12080513076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076637231) (lf 1130531062973005892) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1220629) (lf 878307491728326696) (lf 9445831951809099235396) (lf 1220629)) (node (lf 1071961176664260774) (lf 6420223629252828135454) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 139646433361992) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372058511608756486326) (lf 6051198663690790535176) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7896026205551489900678) (lf 10939662432) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 100066832859176) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1153006725885853704) (lf 8389369941) (lf 8389369941)) (node (lf 3391755) (lf 7231952416195958210572) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1204363) (lf 3211609) (lf 8707754997987748134934) (lf 1204363)) (node (lf 1368227) (lf 10201137176) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 100067235512366) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 1153059503383511062) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 89620398997528) (lf 8781623047872106397734) (lf 9597722763)) (node (lf 92919941079177) (lf 95667980976156) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925323) (lf 116560447045686) (lf 1925323) (lf 1925323)) (node (lf 8657969263) (lf 1098987171132375110) (lf 8657969263) (lf 8657969263))) (node (node (lf 99516339626131) (lf 11544059948) (lf 9445840960107865620550) (lf 99516339626131)) (node (lf 1369155862459154472) (lf 783713204097630238) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 8191327264458147414166) (lf 14227865684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 8560027915313891016712) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 6715317487938654404632) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617616424) (lf 9371909852132142661672) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8523604047) (lf 972862741059141644) (lf 8523604047) (lf 8523604047)) (node (lf 3326231) (lf 6124994650483552600078) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 8560118002699601379364) (lf 9463472261)) (node (lf 125906229436549) (lf 1134990677303361560) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231151800) (lf 963865983540903982) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282128667113555558440) (lf 1130511269750145062) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11610988677) (lf 878307490923020316) (lf 8560172056890246201400) (lf 11610988677)) (node (lf 3154485291) (lf 864776897878818844) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879339945998) (lf 963875879145553984) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329169461) (lf 1071984265065775208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230218758660702340) (lf 864791194952532022) (lf 9445840978799563292776) (lf 7822230218758660702340)) (node (lf 93091568025196665124454420) (lf 954849989938020382) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441764505) (lf 16912449648) (lf 119311441764505) (lf 119311441764505)) (node (lf 2105473) (lf 7305793433487435923464) (lf 2105473) (lf 2105473))) (node (node (lf 119309428007049) (lf 711652309242986520) (lf 119309428007049) (lf 119309428007049)) (node (lf 833265998702641304) (lf 783720900679024684) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 942115) (lf 882790748645785614) (lf 942115) (lf 942115)) (node (lf 3260711) (lf 7969876223440722624526) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3309943) (lf 8560262117887677497380) (lf 2617368583)) (node (lf 100616656707719) (lf 7895918118056491204636) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 11677859886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 891813891691561016) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 878297595452440606) (lf 8560181070686570725444) (lf 10671480967)) (node (lf 130303739076749) (lf 9371900838335818137628) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 105560633245760) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975260727) (lf 1130537662861443182) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 87421443301511) (lf 117660831105096) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 774711499716657192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 1130504670667014152) (lf 2056413) (lf 2056413)) (node (lf 17249042624) (lf 8781623031379431981064) (lf 17249042624) (lf 17249042624))) (node (node (lf 85837127663780156267462668) (lf 774702704026288152) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 864785693971841068) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 1130494775867523092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 8560027921910960783380) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 7231871356900223533078) (lf 155655)) (node (lf 6509813785) (lf 100065759117336) (lf 6509813785) (lf 6509813785)) (node (lf 12685058205) (lf 1135001672419770412) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 882790749182656534) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205152083657170950) (lf 734173610880778264) (lf 8560172046994641551398) (lf 9740205152083657170950)) (node (lf 57727112241161) (lf 7822194192156302082076) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 7896071254737473241142) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 1130534361507938372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004497941) (lf 92369916395560) (lf 9002983994349209714758) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 756691605259616286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 117655261069390) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 8707529810309797806088) (lf 2072827) (lf 2072827))) (node (node (lf 13745439023113) (lf 1597552) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 9298023796645367906344) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 1130484879725854732) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 8707745985290935238668) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 9076770944255903072278) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 10201186328) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 7822284274044454305838) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 882795697320525860) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 10939990040) (lf 8707908129171172032550) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 7896017197248293535772) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663117) (lf 117659958689846) (lf 1663117) (lf 1663117)) (node (lf 8657969257) (lf 1044953871208480856) (lf 8657969257) (lf 8657969257))) (node (node (lf 99516339658901) (lf 954870335063883822) (lf 9076843038133824847960) (lf 99516339658901)) (node (lf 12282405043) (lf 98966650126366) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 14362083414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634747998) (lf 9445471630853560107016) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 5972893705) (lf 7895909108658213191704) (lf 5972893705) (lf 5972893705)) (node (lf 106115288719541) (lf 1144006672785342504) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 1062934733606715404) (lf 14967038111) (lf 14967038111)) (node (lf 3211553) (lf 8781325797102559870990) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 7969876235535350530084) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 1143997876692451352) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441906360) (lf 954858784957300782) (lf 140750441906360) (lf 140750441906360)) (node (lf 128108541542568) (lf 1130522264866586662) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1417357) (lf 107212853477404) (lf 7969885253729721565240) (lf 1417357)) (node (lf 15772000427) (lf 963856087936204828) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 1135012667535769664) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 1108013062084804712) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30238650343447) (lf 100066497790006) (lf 9445840980998586548332) (lf 30238650343447)) (node (lf 103916265447589) (lf 117658348077086) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374647448) (lf 698134917183275016) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023743073) (lf 8781532959386884407304) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 972878684850667656) (lf 86871619387416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516123) (lf 7822230229749414133804) (lf 516123) (lf 516123)) (node (lf 1990885) (lf 972862741193359374) (lf 1990885) (lf 1990885)) (node (lf 3211569) (lf 9445615749340171108366) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 9445705833427346587684) (lf 4765048839)) (node (lf 127005875298439) (lf 9297870667660967264284) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 100067638165556) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314358828) (lf 1130531062167699512) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9597722761) (lf 963877533244899358) (lf 8560262135479863541828) (lf 9597722761)) (node (lf 1062952877763674252) (lf 9298122869240100470812) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470204565) (lf 12885819456) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 1153059509289091182) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118207768879239) (lf 1335368) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 6715398561528040243240) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056415) (lf 1130512367248523272) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 8707908112678497615880) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873428) (lf 94568200896536) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056347) (lf 11543314476) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 891797948303196180) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 7969876226739257507860) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 7969822184643240591382) (lf 1106053)) (node (lf 6510092317) (lf 7822284261949826400280) (lf 6510092317) (lf 6510092317)) (node (lf 16980091037) (lf 810743596881182766) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 1130522263792844822) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778629) (lf 878296495538143256) (lf 7969885243834116915238) (lf 10268778629)) (node (lf 31338833158153) (lf 94568469331996) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 9298023804341949300790) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407344877742) (lf 972886381565771846) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83417800140907063963435012) (lf 783720904101576748) (lf 8781695123058330501190) (lf 83417800140907063963435012)) (node (lf 4362461225) (lf 7822194193255813709854) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415303) (lf 786510) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 7231799291609604079624) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 16913031292) (lf 3825410071) (lf 3825410071)) (node (lf 35737953558581) (lf 11274879016) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 747682759690207244) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8707836057283482812428) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 116558433779736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 105564793733166) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 1044925283906158628) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206988890263601156) (lf 878288799225069596) (lf 9003074048749571244070) (lf 1206988890263601156)) (node (lf 128105521160329) (lf 7822239228152575868956) (lf 128105521160329) (lf 128105521160329)) (node (lf 1941725) (lf 12214730806) (lf 1941725) (lf 1941725)) (node (lf 16577896691) (lf 1130534362850115672) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 95668451278894) (lf 9076861052532334362712) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 864777997390446622) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348809) (lf 138552827412566) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358953199) (lf 7969741112153366380552) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101715094462613) (lf 9297861658262689251352) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 139649252048936) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321753) (lf 1130537656284774412) (lf 6510321753) (lf 6510321753)) (node (lf 3195173) (lf 8781388847497343172622) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 9002893903664964468772) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 6198817663272125448220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 963865985285799982) (lf 1614019) (lf 1614019)) (node (lf 15638233256) (lf 1130533259983028262) (lf 15638233256) (lf 15638233256))) (node (node (lf 11611119757) (lf 13087506460) (lf 8560262128882793775160) (lf 11611119757)) (node (lf 1417261) (lf 85769423798300) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 954868681635692608) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 1130534364192292972) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47832446984211) (lf 105564055797824) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025301) (lf 10604118046) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 698139315229851656) (lf 761939) (lf 761939)) (node (lf 70926889525313) (lf 7969885227341442498568) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1286299) (lf 6420223625954293252120) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 7084369473998944649260) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1062934733740933134) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 8707836058382994440206) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 9445777891021384646692) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 7084306414808068325404) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768226848834) (lf 864790090944610356) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676909) (lf 1130537659237564472) (lf 15906676909) (lf 15906676909))) (node (node (lf 9530605704) (lf 107212987826206) (lf 9445705851019532632132) (lf 9530605704)) (node (lf 3154436111) (lf 1144000075715575836) (lf 3154436111) (lf 3154436111)) (node (lf 9002984002601856041108) (lf 139650862661696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310323383) (lf 1153059509825962102) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615985488007) (lf 10939662414) (lf 100615985488007) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 95668786282536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 1130531058946473992) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 8781713103371979554824) (lf 3482023) (lf 3482023))) (node (node (lf 2080563215) (lf 7084333434206809341976) (lf 2080563215) (lf 2080563215)) (node (lf 8389140541) (lf 954857685445673004) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 1044920335634071572) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 8707754996888236507156) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 8707745990788493377558) (lf 1597573)) (node (lf 1297089473536049176) (lf 105563317338136) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8523341879) (lf 819750794927980590) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 1130533258909286422) (lf 7986798663) (lf 7986798663))) (node (node (lf 756688309476966532) (lf 864780748853870616) (lf 9002902911963730853926) (lf 756688309476966532)) (node (lf 7046897705) (lf 7084333436405832597532) (lf 7046897705) (lf 7046897705)) (node (lf 12101532535098123534404) (lf 12214403126) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129856946281) (lf 1062958374113345606) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371656237060) (lf 963864889196724268) (lf 9076861042636729712710) (lf 83418980840616371656237060)) (node (lf 7583670313) (lf 783713201815928862) (lf 7583670313) (lf 7583670313)) (node (lf 135804653068487) (lf 17046683726) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852565098911132447113276) (lf 6789140484234552836104) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 48932092846103) (lf 6198808653873847435288) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953542185) (lf 11274928168) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 882790748511567884) (lf 6510338079) (lf 6510338079)) (node (lf 3277077) (lf 9076861010750892507148) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 8781397866791225835556) (lf 4630618117)) (node (lf 99517145063557) (lf 117657945423896) (lf 99517145063557) (lf 99517145063557)) (node (lf 1056833) (lf 963865983540854830) (lf 1056833) (lf 1056833)) (node (lf 62129453998121) (lf 1153059504323035172) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11610988683) (lf 878296495806578716) (lf 9445804913718660546598) (lf 11610988683)) (node (lf 8560118005452542083208) (lf 9371765730346996776988) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1062970471896088716) (lf 954868679756546112) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9224480056519836713138) (lf 1153040260453589080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283269) (lf 1144009973803499566) (lf 9445840970003470270552) (lf 117110136283269)) (node (lf 64325255864341) (lf 10603790366) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287332377) (lf 139646433362016) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106302) (lf 9445480638052814864392) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119309428007063) (lf 6420178589958019465240) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973658265) (lf 783720897994670124) (lf 101716973658265) (lf 101716973658265)) (node (lf 876645) (lf 747682759824424974) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 8781397854696597929998) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3342709) (lf 8707755005684329529380) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 6715326497336932417564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 95665028595758) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1130538757541249062) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105863866925062) (lf 756694358199435294) (lf 9445795916415010439224) (lf 9961593105863866925062)) (node (lf 7315234829) (lf 954848889352650780) (lf 7315234829) (lf 7315234829)) (node (lf 119311307530437) (lf 963875880890449984) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298262528114529304756) (lf 1108015261108060268) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84023517546404981246148614) (lf 13087801408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 139648580960286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608356753915930) (lf 738675560167014408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249059068) (lf 9002902895471056437256) (lf 17249059068) (lf 17249059068))) (node (node (lf 1286173) (lf 6641602569237720039448) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 864785691690139692) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 1153059502846640142) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 9076861011850404134926) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 9445804912619148918820) (lf 11208417415)) (node (lf 31338833174565) (lf 756690506821730332) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023044231) (lf 12080185396) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826572574799) (lf 1130512371275055172) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 878296496611885096) (lf 9076861041537218084932) (lf 12013723795)) (node (lf 131403384971431) (lf 138548935098396) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 14362001480) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365750) (lf 7231763262812585050120) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 6715326495144419672198) (lf 14228676692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 98967321215016) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 1130534357481406472) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 9003083039456151584776) (lf 3227913) (lf 3227913))) (node (node (lf 999886538786652302) (lf 783709904489005080) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094009373) (lf 963864885774172204) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 1130537656821645332) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 9076770943156391444500) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 7231862349700968775702) (lf 90117)) (node (lf 4362330141) (lf 9371756720948718764056) (lf 4362330141) (lf 4362330141)) (node (lf 12953559197) (lf 1135001672419639340) (lf 12953559197) (lf 12953559197)) (node (lf 15906676901) (lf 1130494776001740822) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143286557491204) (lf 107212852977692) (lf 9445561719338782097446) (lf 9740205143286557491204)) (node (lf 7046766631) (lf 6641602571436743295004) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575395639430) (lf 138550545711156) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438094895) (lf 1062957274601717828) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 15944596496403) (lf 92369916067880) (lf 8560262136579375169606) (lf 15944596496403)) (node (lf 1071952929991475342) (lf 7084306415907579953182) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 16912449608) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 6124985639985762959368) (lf 2056315) (lf 2056315))) (node (node (lf 7896026205551422750854) (lf 1335392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 864783492264230952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 1153059502443986952) (lf 8389369885) (lf 8389369885)) (node (lf 3178765) (lf 7305793435686459179020) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3277145) (lf 8560262110191096102934) (lf 1597579)) (node (lf 1400995) (lf 963853888912998424) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 9371765740242601426990) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 747687708499165220) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 107212585041944) (lf 9002983976757023670310) (lf 13624254603)) (node (lf 128104447402149) (lf 9297942725255005323292) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663115) (lf 9298113876334496874550) (lf 1663115) (lf 1663115)) (node (lf 70926084186217) (lf 1130537660177088582) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117108525670547) (lf 13087637548) (lf 8707908156658962727000) (lf 117108525670547)) (node (lf 1369155863667130408) (lf 95668115193886) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 9076798002144061571222) (lf 14227996756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9335178535360133824700) (lf 8707601867903835865096) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48929945329673) (lf 7084252369413516525592) (lf 48929945329673) (lf 48929945329673)) (node (lf 11511025036863824265240) (lf 92366493712424) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6375989279) (lf 1130522263121756172) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 7231799294908138962958) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 8707691955289546227748) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 1143997876692320280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 95663954706478) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960348811304) (lf 891803996086911014) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1155205) (lf 107212853329948) (lf 8707746009480191049784) (lf 1155205)) (node (lf 3154468875) (lf 105563585773596) (lf 3154468875) (lf 3154468875)) (node (lf 12322920488879339913230) (lf 105559559356480) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724904574675183108148) (lf 1130534363923857512) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230220957683957892) (lf 100066497462326) (lf 9076870070726705397868) (lf 7822230220957683957892)) (node (lf 93091568025198314593222676) (lf 116558836432926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564376788) (lf 17046683760) (lf 14564376788) (lf 14564376788)) (node (lf 70927023841393) (lf 7969876220142187741192) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 828746454143238280) (lf 7895918115857467949080) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 95669054717996) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 106994141370981130044981282) (lf 1130511268139532302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 8560172033800502018062) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3342711) (lf 8707836070477622345764) (lf 4764852231)) (node (lf 127005875314855) (lf 711654509474201628) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565910645915652) (lf 138550143057966) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 1130512370469748792) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222791) (lf 864780749256523806) (lf 8707755023276515573828) (lf 11745222791)) (node (lf 846771849111306380) (lf 963856088607408156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704738771141) (lf 12885688384) (lf 134704738771141) (lf 134704738771141)) (node (lf 65428660084791) (lf 1108016358136594459) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100615985504407) (lf 7516782627) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 774711501327269928) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 882790748243132424) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 9002983960264349253640) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 7822194189957278826520) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056371) (lf 105564659515436) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1130504671472320532) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 8707601874500905631764) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 7305658333195195957270) (lf 548871)) (node (lf 6510092319) (lf 9371765728147973521432) (lf 6510092319) (lf 6510092319)) (node (lf 16980091061) (lf 138550008840236) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 1130511268676403222) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152083657170948) (lf 878288798956634136) (lf 8707745999584586399782) (lf 9740205152083657170948)) (node (lf 3825541157) (lf 7895981168451274506268) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745223) (lf 864791190456238134) (lf 57730333745223) (lf 57730333745223)) (node (lf 140203773452463) (lf 1130537660042870852) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190542357) (lf 107213658914856) (lf 9076770970644182138950) (lf 46731190542357)) (node (lf 3154485289) (lf 92369580261406) (lf 3154485289) (lf 3154485289)) (node (lf 119311441748119) (lf 14362001486) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 8781316786604770230280) (lf 2089211) (lf 2089211))) (node (node (lf 31337759301653) (lf 138551552344176) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 954855485617012776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072797) (lf 698140415009931276) (lf 2072797) (lf 2072797)) (node (lf 3293453) (lf 7969885229540465754124) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3375457) (lf 9003074039953478221846) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 7896161310237346398232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 7896071250339426730030) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 13087473688) (lf 8781695105466144456742) (lf 1155085)) (node (lf 101716168319113) (lf 810733702350274588) (lf 101716168319113) (lf 101716168319113)) (node (lf 1810629) (lf 9298122883533751631926) (lf 1810629) (lf 1810629)) (node (lf 13577380161132323242088) (lf 1130531064315183192) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 117108525703317) (lf 95668451147822) (lf 9445777919608686968920) (lf 117108525703317)) (node (lf 12148170899) (lf 819742000042917918) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 14362214486) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 6789149491433807593480) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 5973155865) (lf 702645111196188696) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974313) (lf 11275206696) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114587295) (lf 1071941932861472780) (lf 17114587295) (lf 17114587295)) (node (lf 3244321) (lf 6125057700878335901710) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 8560172045895129923620) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 138548666662936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 954858786031042606) (lf 1597507) (lf 1597507)) (node (lf 128108541542568) (lf 1044926383417786406) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95118293049477) (lf 89620667564060) (lf 8560181064089500958776) (lf 95118293049477)) (node (lf 11745452171) (lf 10469572636) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 1144019866924728384) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 1130538761970434152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47830836387863) (lf 12215148598) (lf 9445831974898843418734) (lf 47830836387863)) (node (lf 103916265447573) (lf 10603986974) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564376728) (lf 1130480481410842632) (lf 14564376728) (lf 14564376728)) (node (lf 70927023743041) (lf 9002893888271801679880) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 972878684850651272) (lf 9297870665461944008728) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558540946620442) (lf 7896017206044386557996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 1130522263255973902) (lf 1876163) (lf 1876163)) (node (lf 3244337) (lf 7969885230639977381902) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 8707908128071660404772) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 9371657643955939688476) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 9371765743541136310324) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484331) (lf 1062950677531951160) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171597) (lf 89620801650718) (lf 8707836088069808390212) (lf 1171597)) (node (lf 8707709974640019669132) (lf 9371909845535072895004) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 1135012667536048192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310421719) (lf 1130538762775740532) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782161559) (lf 1597512) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 783718698971414568) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826971) (lf 972862740790706184) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 8781695088973470040072) (lf 3260675) (lf 3260675))) (node (node (lf 990895282651873420) (lf 9297933715856727310360) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150015983770) (lf 94564443078700) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 1130512368053829652) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 8560172037099036901396) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 7305793441184017317910) (lf 1138821)) (node (lf 6510092313) (lf 7896071238244798824472) (lf 6510092313) (lf 6510092313)) (node (lf 4362592311) (lf 810743597954924590) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 1044920335768289302) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520453) (lf 783709901133471768) (lf 8560181054193896308774) (lf 11342520453)) (node (lf 57728185999397) (lf 9297933718055750565916) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 9371810780636921724982) (lf 48933166948361) (lf 48933166948361)) (node (lf 139654017663150) (lf 1130522267014070342) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 83418980732527781374738436) (lf 878297596391964716) (lf 9445777909713082318918) (lf 83418980732527781374738436)) (node (lf 7583686697) (lf 774706003769131038) (lf 7583686697) (lf 7583686697)) (node (lf 119311441649815) (lf 139646433230926) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558125) (lf 7305586267904576503816) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5972893719) (lf 17046986878) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813353) (lf 1134999473396187176) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 1130494775330652172) (lf 6510338135) (lf 6510338135)) (node (lf 3260687) (lf 9076770938758344933388) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 7969741127546529169444) (lf 4630585349)) (node (lf 99517413531813) (lf 9371900836136794882072) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 1130531060825522212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1206988891270258698) (lf 756694358065217564) (lf 9076861025044543668262) (lf 1206988891270258698)) (node (lf 828755251310133384) (lf 7896026204447548293148) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1810573) (lf 1135007169977909302) (lf 1810573) (lf 1810573)) (node (lf 16577880275) (lf 1130537661385048152) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 95665028358190) (lf 9076870059731589120088) (lf 99516339626117)) (node (lf 1482805) (lf 105563719991326) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 139652339056726) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304358887647) (lf 8560036922513145774088) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 119307280507029) (lf 9371648634557661675544) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107875993) (lf 6641611587432091074604) (lf 101717107875993) (lf 101717107875993)) (node (lf 8657838169) (lf 1130538755796418572) (lf 8657838169) (lf 8657838169)) (node (lf 3227941) (lf 7231871352502177021966) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3178869) (lf 9445615761434799013924) (lf 7231862348606289805445)) (node (lf 88859811120685952419553314) (lf 6346391615862070296604) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 117659421818926) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1071947981182058534) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 8707908139066776682552) (lf 1171471)) (node (lf 3020251173) (lf 10469621788) (lf 3020251173) (lf 3020251173)) (node (lf 64327403610133) (lf 116561118134336) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 1099008061853302892) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47832447049751) (lf 107215269396544) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859460773) (lf 1134993975838375966) (lf 134702859460773) (lf 134702859460773)) (node (lf 761931) (lf 1130484879457419272) (lf 761931) (lf 761931)) (node (lf 70926889394241) (lf 8560181037701221892104) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1302683) (lf 756688305114120216) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 819749695416352812) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 1071941932995690510) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 9076770939857856561166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 9076861023945032040484) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 756690504137375772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 864790092018352180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484269) (lf 1130538758749208632) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 10940039198) (lf 8781695121958818873412) (lf 1204243)) (node (lf 7449468967) (lf 10469900316) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 9372081002112122585152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310192311) (lf 5460875831733246869512) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118208171532423) (lf 13087146062) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 810740296735686696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 1062934733338279944) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 9003074032256896827400) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572064459407374) (lf 783709903281045528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 954857686519414828) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 1130531059751780372) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 8560262109091584475156) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 9076680872263355498518) (lf 1204359)) (node (lf 303139) (lf 9298023787849274884120) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 7896026214343152943150) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 1130534358420930582) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 878307490654584856) (lf 9445624769733565399078) (lf 1138699)) (node (lf 7046766601) (lf 783712102304301084) (lf 7046766601) (lf 7046766601)) (node (lf 12101532535098123534344) (lf 963870381587415094) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7584211053) (lf 1130533262130511942) (lf 7584211053) (lf 7584211053))) (node (node (lf 86321931657363) (lf 94568939520044) (lf 9445795924111591833670) (lf 86321931657363)) (node (lf 7583834157) (lf 7822203200455068467230) (lf 7583834157) (lf 7583834157)) (node (lf 122609976533143) (lf 963886876006727764) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224719085) (lf 7231862342004387381256) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1677893641) (lf 6346382606463792283672) (lf 1677893641) (lf 1677893641)) (node (lf 35737953542169) (lf 954855487496159272) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054863) (lf 1130511268005314572) (lf 6376054863) (lf 6376054863)) (node (lf 3162391) (lf 9445795892225754628108) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3228009) (lf 9445480653445977653284) (lf 2483200005)) (node (lf 125906229469349) (lf 9298122867041077215256) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744825) (lf 95665028399150) (lf 141300197744825) (lf 141300197744825)) (node (lf 13282160193960349040712) (lf 828753601303609382) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1155211) (lf 783715955829489692) (lf 9445831935316424818726) (lf 1155211)) (node (lf 1044936279962468488) (lf 864776895597117468) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 12885491776) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 1153059507812696152) (lf 2007157) (lf 2007157))) (node (node (lf 6641530511650192507012) (lf 1144021519413788718) (lf 9076861061328427384936) (lf 6641530511650192507012)) (node (lf 64324987297813) (lf 963857187447881758) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972287513) (lf 16912449632) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099733975230) (lf 8560117987306438590472) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101715094446217) (lf 6641539518842936737816) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 783720898397323308) (lf 106115288604825) (lf 106115288604825)) (node (lf 942181) (lf 1130494775464869902) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 7231952417295469838350) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3162487) (lf 8781541981979301953572) (lf 2617319431)) (node (lf 100617059377319) (lf 7084261378811794538524) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565910847266882) (lf 11677728814) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040943819) (lf 1153059504457252902) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593105864873598982) (lf 878294296917508126) (lf 9445804923614265196600) (lf 9961593105864873598982)) (node (lf 59926403915789) (lf 954848890426392604) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771155) (lf 117660629778496) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041811574325428) (lf 1108015258960576620) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 87421443301523) (lf 1135012670153392192) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759956) (lf 9372080983420424912926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 747682759421771784) (lf 1827037) (lf 1827037)) (node (lf 141304291885248) (lf 9445624753240890982408) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 1946329101) (lf 6715389545532692463640) (lf 1946329101) (lf 1946329101)) (node (lf 1564827) (lf 7822284272944942678060) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 1130485979774369812) (lf 1925283) (lf 1925283)) (node (lf 3473719) (lf 9076870019049658892302) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 9445831934216913190948) (lf 13355901063)) (node (lf 22542605918217) (lf 92369446043676) (lf 22542605918217) (lf 22542605918217)) (node (lf 126458200121538) (lf 116560312827956) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826572574767) (lf 972885282054144068) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 9445795923012080205892) (lf 14161207443)) (node (lf 131403384971407) (lf 139648446742556) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106488855) (lf 786504) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280234678) (lf 7969633025762309292040) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7895918115861830975622) (lf 117660831187030) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 7084369471799921393704) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1130537656016338952) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 9445804897225986129928) (lf 3260681) (lf 3260681))) (node (node (lf 999903581552459926) (lf 95667712540696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107757) (lf 117659287601196) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 1130538756333289492) (lf 15638241477) (lf 15638241477)) (node (lf 3260741) (lf 9445705824631253565460) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8560027923010472411158) (lf 155653)) (node (lf 6509813789) (lf 7084369463003828371480) (lf 6509813789) (lf 6509813789)) (node (lf 16980123837) (lf 1144008871808598060) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 828747553654112278) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152082650513412) (lf 734172511369134104) (lf 7305793449980110340134) (lf 9740205152082650513412)) (node (lf 31338833174537) (lf 7084324429206577840156) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 139650057355316) (lf 48933166964805) (lf 48933166964805)) (node (lf 110621361578709332567834670) (lf 1130533261996294212) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 29138736029715) (lf 107213658587176) (lf 8707836089169320017990) (lf 29138736029715)) (node (lf 1071961176664260750) (lf 756691603649003550) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 17046683720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024123) (lf 7231790284410349322248) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 1597536) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 864783493874843688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810645) (lf 698136016963354636) (lf 1810645) (lf 1810645)) (node (lf 3195149) (lf 7969876222341210996748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3359067) (lf 8707836062781040951318) (lf 1335443)) (node (lf 1466531) (lf 83569326800920) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 864786790799114286) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 1130494776941264932) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 89620399128600) (lf 9076770953051996094502) (lf 11476787339)) (node (lf 101716168335497) (lf 9371729701549977747484) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663173) (lf 963870382258569270) (lf 1663173) (lf 1663173)) (node (lf 7584194665) (lf 1130538759688732742) (lf 7584194665) (lf 7584194665))) (node (node (lf 117110136283283) (lf 864786796906020910) (lf 8781695132953935151192) (lf 117110136283283)) (node (lf 1369155863667114024) (lf 9371729702649489375262) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 9076770979996205891734) (lf 1144030862041284692) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 8781388844198808289288) (lf 2089087) (lf 2089087))) (node (node (lf 48932092846101) (lf 702645109988229144) (lf 48932092846101) (lf 48932092846101)) (node (lf 11511056563710617518104) (lf 11275075624) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8523603999) (lf 1044920335097200652) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 7969669057857863204878) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 9445561718239270469668) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 10201464856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922748) (lf 11677581358) (lf 140750441922748) (lf 140750441922748)) (node (lf 13282160193960214593576) (lf 1130512369261789222) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11611119757) (lf 954870333855924252) (lf 9002893914660080746552) (lf 11611119757)) (node (lf 11745468587) (lf 9298023790048298139676) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 105560633098304) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 1099005862830047336) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230220957885309060) (lf 107214598111286) (lf 9445804952201567518828) (lf 7822230220957885309060)) (node (lf 101716973740197) (lf 9298113863140357341214) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311374647448) (lf 1144052852273938544) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023841377) (lf 8560172030501967134728) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 972861642219094152) (lf 711652310450946072) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 7084360466799689891884) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 891797947900542990) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 8707745986390446866446) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 9002983975657512042532) (lf 2617434119)) (node (lf 127004935774343) (lf 711654510547943452) (lf 127004935774343) (lf 127004935774343)) (node (lf 14295801989) (lf 139649654702126) (lf 14295801989) (lf 14295801989)) (node (lf 13429734148749317144620) (lf 1130522266074546232) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745353871) (lf 878307491057238046) (lf 8781541999571487998020) (lf 11745353871)) (node (lf 1062952877763674276) (lf 963856089681149980) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311307415701) (lf 1135012667535917120) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975162423) (lf 1130538762373087342) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118208171548823) (lf 13087146056) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 774711502401011752) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 1130511267736879112) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 9076770936559321677832) (lf 3187075) (lf 3187075))) (node (node (lf 846763051944411276) (lf 7895981166252251250712) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1400987) (lf 9298023798844391161900) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 882790749048438804) (lf 7315726437) (lf 7315726437)) (node (lf 3277113) (lf 8707610881700160389140) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3408201) (lf 8560036930209727168534) (lf 155659)) (node (lf 4362313753) (lf 864774696171208728) (lf 4362313753) (lf 4362313753)) (node (lf 12684992669) (lf 139649520484396) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 891797948437413910) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778631) (lf 878294296514854936) (lf 8781532975879558823974) (lf 10268778631)) (node (lf 2751766537) (lf 774704904257503260) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964745) (lf 864791191529979958) (lf 48933166964745) (lf 48933166964745)) (node (lf 139654017663206) (lf 1130538759554515012) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801155093) (lf 11275624488) (lf 9445705852119044259910) (lf 46732801155093)) (node (lf 4362461229) (lf 6420241643651337650206) (lf 4362461229) (lf 4362461229)) (node (lf 122610110881991) (lf 1144031961552699470) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056435) (lf 6051207670890045292552) (lf 2056435) (lf 2056435))) (node (node (lf 48929945346069) (lf 139648916504688) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 963862685005971496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 1130485979237498892) (lf 1810589) (lf 1810589)) (node (lf 3162383) (lf 8560181039900245147660) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3408225) (lf 9076861016248450646038) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 954846690329395224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 864786792409727022) (lf 12819226783) (lf 12819226783)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997285959254020) (lf 1144021517937393688) (lf 9076843010646034153510) (lf 9887652997285959254020)) (node (lf 128105521160357) (lf 98966515908636) (lf 128105521160357) (lf 128105521160357)) (node (lf 1941701) (lf 9371909859828724056118) (lf 1941701) (lf 1941701)) (node (lf 7986913395) (lf 1062968269717995608) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190661) (lf 107214061436974) (lf 8781713147352444665944) (lf 99516071190661)) (node (lf 16308936883) (lf 100066161770526) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 1135024762163953750) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457138711704186097745982) (lf 7231871349203642138632) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 48932092846089) (lf 702645112269930520) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 1134999473396514856) (lf 101717107974297) (lf 101717107974297)) (node (lf 139652943757470) (lf 1130534357749841932) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277089) (lf 7231862345302922264590) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 8707745998485074772004) (lf 11074183301)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 128108541542568) (lf 1130531060959739942) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10537246853) (lf 107212853608476) (lf 8707755016679445807160) (lf 10537246853)) (node (lf 15772016811) (lf 963856087936253980) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 7896161332227578953792) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1153059508886437992) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 13087719478) (lf 9445840982098098176110) (lf 47832447000599)) (node (lf 101716973625493) (lf 1134993975838244894) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564360344) (lf 698136016694919176) (lf 14564360344) (lf 14564360344)) (node (lf 70927023611969) (lf 9076680864566774104072) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 237595) (lf 9371657641756916432920) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 810742497369554988) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1044920335231418382) (lf 1876131) (lf 1876131)) (node (lf 3309873) (lf 8560181040999756775438) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 8781695104366632828964) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 6346436651858344083484) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 56630151028807) (lf 864790089736650804) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726061) (lf 1071957876786708536) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171593) (lf 107212987695134) (lf 8781623064364780814404) (lf 1171593)) (node (lf 1062952877763625100) (lf 10469769244) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117540287063797563540) (lf 1144019866925006912) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310421687) (lf 1153059509691744372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985488019) (lf 139651063988296) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 783718700582027304) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728715) (lf 1130522262853320712) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 9076842994153359736840) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 9371720692151699734552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548349) (lf 11543363628) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 972862741596012564) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 7969885233938512265236) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 7969876227838769135638) (lf 1204357)) (node (lf 1297071879068287000) (lf 864774697781821464) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 1130531059885998102) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325701) (lf 878297595049787416) (lf 8707755006783841157158) (lf 92919001325701)) (node (lf 57727112224777) (lf 9371720694350722990108) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 963870381587365942) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017630382) (lf 1044943975603830854) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83418980840616371656237074) (lf 864785697394393132) (lf 8781713137456840015942) (lf 83418980840616371656237074)) (node (lf 7583834159) (lf 94568603549726) (lf 7583834159) (lf 7583834159)) (node (lf 135804250415255) (lf 917582) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658288700) (lf 8707538817509052563464) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31337759301641) (lf 17047249022) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 1144006672785145896) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338127) (lf 828747552983023628) (lf 6510338127) (lf 6510338127)) (node (lf 3178773) (lf 9445705820233207054348) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 95119098552453) (lf 963853889584152600) (lf 95119098552453) (lf 95119098552453)) (node (lf 532537) (lf 9371810776238875213870) (lf 532537) (lf 532537)) (node (lf 1908841) (lf 1062939682415673380) (lf 1908841) (lf 1908841))) (node (node (lf 1206988891270258692) (lf 878294296783290396) (lf 9445795906519405789222) (lf 1206988891270258692)) (node (lf 1044936279962468516) (lf 100066027552796) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1941645) (lf 138550679928886) (lf 1941645) (lf 1941645)) (node (lf 16577880243) (lf 1130538760896692312) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 11678277678) (lf 9445804941206451241048) (lf 117108525670533)) (node (lf 31339638464533) (lf 9298023791147809767454) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106505241) (lf 917600) (lf 48934106505241) (lf 48934106505241)) (node (lf 140204310388959) (lf 8707610875103090622472) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715094462601) (lf 6198817661073102192664) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703145) (lf 6715398563727063498796) (lf 106115288703145) (lf 106115288703145)) (node (lf 12987084341976450695256) (lf 1153059502712422412) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3260709) (lf 7969741115451901263886) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3195253) (lf 7969885242734605287460) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 6420178592157042720796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 9298122879135705120814) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 1130534359494672422) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 1144003926019784732) (lf 9445777902016500924472) (lf 43433863667727)) (node (lf 3020201997) (lf 1144000075715428380) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 9298113881832055013440) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 1130537662727225452) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 84022336846697872777953286) (lf 105564055928896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322458773) (lf 1144001175227334686) (lf 134702322458773) (lf 134702322458773)) (node (lf 778323) (lf 698140414741495816) (lf 778323) (lf 778323)) (node (lf 70926084087873) (lf 8707754990291166740488) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1269907) (lf 756688306724732952) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 7896026213243641315372) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1130534357884059662) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 9445705821332718682126) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 9445795905419894161444) (lf 11208351879)) (node (lf 1384489) (lf 7895963154052764991516) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 105565196386356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135037413930598572) (lf 1153059505665212472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1543675923) (lf 13087522846) (lf 8781713136357328388164) (lf 1543675923)) (node (lf 7449468943) (lf 1134992876326748188) (lf 7449468943) (lf 7449468943)) (node (lf 9003002018649834291348) (lf 963886874261880904) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805189939383) (lf 6051171642093026263048) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782210711) (lf 139648916504654) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 7822230227550390878248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 1130533257969762312) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 9076861008551869251592) (lf 3178761) (lf 3178761))) (node (node (lf 105014031999119) (lf 7822203197156533583896) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 116559775957036) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 1062934734143586324) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 8707836061681529323540) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 7969885235038023893014) (lf 1335431)) (node (lf 319523) (lf 9371810764144247308312) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 819750796135940142) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 1130537656955863062) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 107212584845336) (lf 8560262118987189125158) (lf 1006739467)) (node (lf 57728185999369) (lf 783712103512260636) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 100063074959414) (lf 1663051) (lf 1663051)) (node (lf 70926084202601) (lf 1071965573368102982) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 99516071190675) (lf 94568939651116) (lf 9445804931310846591046) (lf 99516071190675)) (node (lf 7583834153) (lf 7895990176750040891422) (lf 7583834153) (lf 7583834153)) (node (lf 135804116066455) (lf 117661971955796) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 7305649318299359805448) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825410069) (lf 6420169582758764707864) (lf 3825410069) (lf 3825410069)) (node (lf 31339638497305) (lf 116559507521576) (lf 31339638497305) (lf 31339638497305)) (node (lf 8523604055) (lf 891797947766325260) (lf 8523604055) (lf 8523604055)) (node (lf 3211543) (lf 9445804899425009385484) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3260777) (lf 7231952429390097743908) (lf 4630683653)) (node (lf 125905424130181) (lf 9371909843336049639448) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197728441) (lf 11677532206) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282160193960349040680) (lf 1130504672680280102) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10537246859) (lf 878297595318222876) (lf 7305793459875714990136) (lf 10537246859)) (node (lf 1044936279962452104) (lf 7822284264148849655836) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 43435743043599) (lf 1135012667535720512) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329415221) (lf 1062977065811017832) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7822122132367603810436) (lf 12080930868) (lf 9445804950002544263272) (lf 7822122132367603810436)) (node (lf 93089501971846011145191444) (lf 10603839518) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287234073) (lf 17046683744) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099197104318) (lf 8707691939896383438856) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119307280490633) (lf 6715326495137909162008) (lf 119307280490633) (lf 119307280490633)) (node (lf 7084382990303170461848) (lf 7822203208151649861676) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 827459) (lf 828747553117241358) (lf 827459) (lf 827459)) (node (lf 3211559) (lf 8781478919489890746382) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 96218610196615) (lf 711654508266242076) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953868501719538221060) (lf 1135002771931267118) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943787) (lf 882806692436803640) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 774708756708950046) (lf 9445840952411284226104) (lf 10671480971)) (node (lf 95119232770189) (lf 116558702215196) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 9298122889031309770816) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 1130538762238869612) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 1144019866924613667) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 6420241649148895789096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643)) (node (lf 141304291885248) (lf 8560262102494514708488) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 4093878285) (lf 7084324427007554584600) (lf 4093878285) (lf 4093878285)) (node (lf 2056383) (lf 7896071249239915102252) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 738675560972320788) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 8707538824106122330132) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 9445840941416167948324) (lf 13356032135)) (node (lf 57727112241189) (lf 9297915703657241051164) (lf 57727112241189) (lf 57727112241189)) (node (lf 117661100425350) (lf 117659824472116) (lf 117661100425350) (lf 117661100425350)) (node (lf 62129856700463) (lf 1130522266879852612) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161436819) (lf 878297596123529256) (lf 9003083072441500418116) (lf 14161436819)) (node (lf 131403384938639) (lf 9372080982320913285148) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 917576) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 8707502788712033533960) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900690) (lf 117660831318102) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802102669479) (lf 819747495990444072) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 1107970729612066824) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 9445831918823750402056) (lf 3293449) (lf 3293449))) (node (node (lf 999903581552459918) (lf 9297942723055982067736) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107741) (lf 9298122878036193493036) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 1153059503249293332) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 9076861015148939018260) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 9445471638550141501462) (lf 90119)) (node (lf 4362330137) (lf 819738701508034584) (lf 4362330137) (lf 4362330137)) (node (lf 12685058221) (lf 11543642156) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 1130504671606538262) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869319544422404) (lf 878287699444989976) (lf 7969876236634862157862) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 774704903049543708) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 864791188845625398) (lf 57729259987013) (lf 57729259987013)) (node (lf 110620845065368920025317422) (lf 1071964473856475204) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004465171) (lf 92369916264488) (lf 8781623065464292442182) (lf 29139004465171)) (node (lf 1071961176664227982) (lf 7895963155152276619294) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 116555749425230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 7305577260705321746440) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 1335408) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 105564391079976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 698139315498287116) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 8560172032700990390284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3490139) (lf 8781623039076013375510) (lf 1597587)) (node (lf 1351717) (lf 83570400542744) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 864786791201767470) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 828752501791981604) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 107212585173016) (lf 9445705834526858215462) (lf 13624270987)) (node (lf 128105521160359) (lf 810733700068573212) (lf 128105521160359) (lf 128105521160359)) (node (lf 1941707) (lf 963870383332311094) (lf 1941707) (lf 1941707)) (node (lf 8657969261) (lf 1153059506604736582) (lf 8657969261) (lf 8657969261))) (node (node (lf 86321931657349) (lf 107214061289518) (lf 9003056061838852423768) (lf 86321931657349)) (node (lf 3691421747) (lf 810734801861902366) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 139652204838996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70927023792239) (lf 9002749773083725561864) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 3825410057) (lf 7822122132363240767512) (lf 3825410057) (lf 3825410057)) (node (lf 11511056563710483300376) (lf 1134999473396383784) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 17114587351) (lf 1130531059214909452) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 8707538820807587446798) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3309933) (lf 7305793448880598712356) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 1134990677303492632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922744) (lf 7896161322331974303790) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638249700) (lf 972868789379727398) (lf 15638249700) (lf 15638249700))) (node (node (lf 1286285) (lf 89620667432988) (lf 9445615772429915291704) (lf 1286285)) (node (lf 11611234443) (lf 9371810766343270563868) (lf 11611234443) (lf 11611234443)) (node (lf 14430150867) (lf 12885540928) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 1130537662458789992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 963870386754863158) (lf 9076897092324469669996) (lf 1237015)) (node (lf 134702322573477) (lf 963857188119035934) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311374647448) (lf 139654889193596) (lf 119311374647448) (lf 119311374647448)) (node (lf 70927023841345) (lf 8707745983091911983112) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 7969822186296669536392) (lf 711652311524687896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516147) (lf 810742495758942252) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 1130512367651176462) (lf 1925349) (lf 1925349)) (node (lf 3178801) (lf 8781532962685419290638) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 9076770951952484466724) (lf 4764917767)) (node (lf 100617059360903) (lf 86871887822876) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276495052932) (lf 7896026217641687826484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429788193594314407980) (lf 1044936279022436408) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 783713206178758790) (lf 107212987547678) (lf 9445624786226239815748) (lf 783713206178758790)) (node (lf 1062944631225090188) (lf 117658213859356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704738771093) (lf 1144019866924875840) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826975031351) (lf 1153052355081388059) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615582834823) (lf 589859) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 94569274638376) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 891797947497889800) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 9445705818034183798792) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 774702705234247704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056363) (lf 9371810775139363586092) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 1130511268542185492) (lf 7852597349) (lf 7852597349)) (node (lf 3309881) (lf 7305793440084505690132) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 8707610882799672016918) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 864774696573861912) (lf 6509797401) (lf 6509797401)) (node (lf 16980091053) (lf 9372080991117006307372) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 1130512368188047382) (lf 7986815079) (lf 7986815079))) (node (node (lf 11342520455) (lf 774708756306296856) (lf 9445615762534310641702) (lf 11342520455)) (node (lf 7046766629) (lf 774704905331245084) (lf 7046766629) (lf 7046766629)) (node (lf 57729259986953) (lf 105565330604086) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983726) (lf 1153059506470518852) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801187861) (lf 13087604776) (lf 8707908146763358076998) (lf 46732801187861)) (node (lf 7583686701) (lf 7084324430306089467934) (lf 7583686701) (lf 7583686701)) (node (lf 122610110881943) (lf 7516979278) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 6124994647185017716744) (lf 2056427) (lf 2056427))) (node (node (lf 1677910025) (lf 16912769148) (lf 1677910025) (lf 1677910025)) (node (lf 1515577) (lf 92366493515816) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 738675560435449868) (lf 16980353181) (lf 16980353181)) (node (lf 3211535) (lf 8560262104693537964044) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 6789149506826970382372) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 954846691403137048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 864786793483468846) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 972867689868099620) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206980094170578948) (lf 734173611149213724) (lf 9445777892120896274470) (lf 1206980094170578948)) (node (lf 128104447385737) (lf 819740899323330588) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613965) (lf 12214599734) (lf 1613965) (lf 1613965)) (node (lf 7852679251) (lf 1130533263338471512) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108257235077) (lf 95665028186147) (lf 9003074076237361938520) (lf 117108257235077)) (node (lf 12282388627) (lf 864777995108745246) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 1144031961552912470) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457101795695841518534718) (lf 7305658325498614562824) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84122774184073) (lf 85772107743256) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719529) (lf 138549740404776) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338137) (lf 1098963530625744908) (lf 6510338137) (lf 6510338137)) (node (lf 3178789) (lf 7969732108252646506510) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 8781532974780047196196) (lf 13221666949)) (node (lf 30239724216359) (lf 9372080980121890029592) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 9298113871936450363438) (lf 581699) (lf 581699)) (node (lf 15638249640) (lf 1062940781927301158) (lf 15638249640) (lf 15638249640))) (node (node (lf 11610988677) (lf 10940022812) (lf 9445624779629170049080) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 85768350056476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610181) (lf 954868680561950784) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 1071986464089030764) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830836371475) (lf 1144014371850010678) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025317) (lf 1144001175227203614) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 1130481580922486792) (lf 778333) (lf 778333)) (node (lf 70926889525345) (lf 9445615746041636225032) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 253979) (lf 6346436649659320827928) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1130531059349127182) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 8560262105793049591822) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 9076843009546522525732) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 6420223628153316507676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435608825863) (lf 7822284277342989189172) (lf 43435608825863) (lf 43435608825863)) (node (lf 16980484325) (lf 1130534360702631992) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155209) (lf 89620801781790) (lf 9076770969544670511172) (lf 1155209)) (node (lf 1433647) (lf 1134992876326617116) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 138551351017536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310323415) (lf 1153056753127964699) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532435) (lf 13087014990) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 783718701655769128) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 1044920334828765192) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 9445777875628221857800) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 6715398552731947221016) (lf 1302559) (lf 1302559)) (node (lf 4362575925) (lf 7896161321232462676012) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 1130522263658627092) (lf 7315693605) (lf 7315693605)) (node (lf 3522875) (lf 8560181044298291658772) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 8560172038198548529174) (lf 1335429)) (node (lf 1297089471254331416) (lf 864774698855563288) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228309023) (lf 7084369475098456277038) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 1062934734277804054) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342651529) (lf 819744752580083736) (lf 8781541983078813581350) (lf 11342651529)) (node (lf 3825541129) (lf 6715398554930970476572) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745161) (lf 100063074910262) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144045712696983726) (lf 1130531063107223622) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840614172431630340) (lf 107213927022636) (lf 9003074066341757288518) (lf 83418980840614172431630340)) (node (lf 4362444841) (lf 6715398556030482104350) (lf 4362444841) (lf 4362444841)) (node (lf 135804116164807) (lf 138546787516494) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 6125057697579801018376) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48929945346057) (lf 5829873772398985314328) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 92365419823144) (lf 35737953558553) (lf 35737953558553)) (node (lf 8523620447) (lf 1130504670935449612) (lf 8523620447) (lf 8523620447)) (node (lf 3195157) (lf 9445777877827245113356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 8707610890496253411364) (lf 2483134469)) (node (lf 125905692598437) (lf 963853890657894424) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575993) (lf 954858784151896110) (lf 8657575993) (lf 8657575993)) (node (lf 57731139051561) (lf 1071946881670430756) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10537246859) (lf 774708756574732316) (lf 9076870032243798425638) (lf 10537246859)) (node (lf 1044928033423917192) (lf 9297978754052024352796) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906414733) (lf 139650191573046) (lf 15906414733) (lf 15906414733)) (node (lf 16309182643) (lf 1153040260453302299) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136348821) (lf 13087653934) (lf 9445831962804215513176) (lf 117110136348821)) (node (lf 64325255864357) (lf 9371810767442782191646) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332425) (lf 138546787516512) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099734106334) (lf 9002758780282980319240) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 119307280507017) (lf 6346391613663047041048) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 7084333445201925619756) (lf 106115288703129) (lf 106115288703129)) (node (lf 843877) (lf 738675560569667598) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 8707610878401625505806) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3277173) (lf 8560181053094384680996) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 6641539521041959993372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1130537658029604902) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448981879698046982) (lf 1144021518205829148) (lf 9076861034940148318264) (lf 9961448981879698046982)) (node (lf 7315234853) (lf 7896161312436369653788) (lf 7315234853) (lf 7315234853)) (node (lf 102762974726248130400632852) (lf 963875879816708160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1103514964915290292) (lf 1108015258624950299) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84023517438318590189256710) (lf 12886237248) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6936804533563976614036) (lf 138549069316126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 1130485978969063432) (lf 680011) (lf 680011)) (node (lf 141304359002305) (lf 8781541966586139164680) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269899) (lf 92369177608216) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 1130538755930636302) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 9445777878926756741134) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 9076870031144286797860) (lf 13355835527)) (node (lf 2751782949) (lf 756690505747988508) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 9298023803242437673012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 891820488761327684) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 774711505823563816) (lf 9003074065242245660740) (lf 10134659219)) (node (lf 61026049777679) (lf 1144000075715706908) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 14227767368) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365782) (lf 6124958618387998687240) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782145159) (lf 139651063988302) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107957927) (lf 810740298346299432) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 1071941932593037320) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 9445795890026731372552) (lf 3211529) (lf 3211529))) (node (node (lf 855771350710796430) (lf 7895990173451506008088) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107765) (lf 9371900847131911159852) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 1130534358286712852) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 8781623037976501747732) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 8560181045397803286550) (lf 1597575)) (node (lf 1351843) (lf 954846689523990552) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 819750797209681966) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 1130538756467507222) (lf 16040927463) (lf 16040927463))) (node (node (lf 80396297311661228071944203) (lf 107212584894488) (lf 8707836071577133973542) (lf 80396297311661228071944203)) (node (lf 101716168335525) (lf 783712104586002460) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302214667) (lf 954863184077553718) (lf 5302214667) (lf 5302214667)) (node (lf 7584211049) (lf 1130534361642156102) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108257235091) (lf 107213927350316) (lf 9445831952908610863174) (lf 117108257235091)) (node (lf 1369129474180087848) (lf 783713203023888414) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 9076798002144061571270) (lf 9298122900026426048596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 7969732104954111623176) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5972893717) (lf 6641530511643681980440) (lf 5972893717) (lf 5972893717)) (node (lf 94298575369917379513745432) (lf 117659019165736) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 6376054815) (lf 1130512367516958732) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 7231790287708884205582) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 7305739405685070168100) (lf 4630814725)) (node (lf 99517413499013) (lf 10201333784) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 1144009971320029230) (lf 106115624304824) (lf 106115624304824)) (node (lf 108807456308923179341512744) (lf 882796796832153638) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10537246853) (lf 864780749122306076) (lf 7969876246530466807864) (lf 10537246853)) (node (lf 1400875) (lf 864776896805077020) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 1144019866924679232) (lf 61028197523471) (lf 61028197523471)) (node (lf 64329148440629) (lf 1130533264412213352) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7822230220957885309074) (lf 13087703092) (lf 9445831971600308535400) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 1144001175227056158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691760790363645214744) (lf 1144052852273938528) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9408965512754617893054) (lf 9445561702846107680776) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119309428007061) (lf 7084261376612771282968) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495992488) (lf 783720899605282860) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 942183) (lf 1130504671069667342) (lf 942183) (lf 942183)) (node (lf 3227943) (lf 7305793436785970806798) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3277175) (lf 9445624768634053771300) (lf 1543626759)) (node (lf 127005338443943) (lf 7822131141761518780444) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 1144009971320225838) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023324234301610) (lf 1130511270958104632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 878296495940796446) (lf 7969885260326791331908) (lf 11745222795)) (node (lf 130304812884133) (lf 9298113862040845713436) (lf 130304812884133) (lf 130304812884133)) (node (lf 134705007239381) (lf 9371909865326282195008) (lf 134705007239381) (lf 134705007239381)) (node (lf 69826975260759) (lf 1153059509154873452) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118207768879251) (lf 1144019869408149568) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 7084324435803647606824) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 828747552714588168) (lf 1810635) (lf 1810635)) (node (lf 17249059008) (lf 8707836055084459556872) (lf 17249059008) (lf 17249059008))) (node (node (lf 6241361933) (lf 774702703623634968) (lf 6241361933) (lf 6241361933)) (node (lf 1466539) (lf 864785692898099244) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 747682760227078164) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 6125057704176870785044) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3506559) (lf 7231952430489609371686) (lf 1122313)) (node (lf 3825541159) (lf 9371702679952213475356) (lf 3825541159) (lf 3825541159)) (node (lf 126457193447558) (lf 12080382004) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438324303) (lf 1044942876092203076) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 864783498371137576) (lf 9445804930211334963268) (lf 7748434236364146507923)) (node (lf 855780147877691534) (lf 6346436652957855711262) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 138546787516488) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050110474928310) (lf 9002650693891923230728) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7896026202252887867526) (lf 14362894422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 7896026211044618059816) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 1130538755527983112) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 7969633027961332547596) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140077751713934) (lf 7896017195049270280216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 9371909854331165917228) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 738675561106538518) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 9445795896623801139220) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae61788254a56f0bbc07352b590124a9412a52b3889e186427c8474a56310c4957c5ab03f5210642087c4a55b0d9419c921124f94aae008801f0c0a138c23352a9a362200a953c4e706a20502952c8290f85143e2f286408a17143c2858576a5471904950d21f106d4a7e17982548a4f11342f884cf08c1149629285650a4d4a7603e91d0a537134423052998c0a138c915516188a2458294bc18f010d4a561b7927c90831fc4420863c8f3f113c23a81570f3e201a949c6190a0611d2948d26f00ba20fc043928f90521df2946c1b7090301b404c438b8c5a01c4240438987120f5c1c5528b80be07c40ab52158436485293ec21d24f94a262129182a50f0874178825501ae4a163df928390ba1e42940c015002205e293fc21d050a095491e8086a4fb184c032825688f7114c23d527b843a03d40c5836504ae49e60ac87c10f3f212c3cf436180ee11fa1aec361079e0d7240dc07d103549de0b285a90a4549d6288847a830317ec323417d8302006c0be5273843e012c121527181ee04ea36dc6c115b91b5636d85c90da949be3088640a4db1824125526b8c0a1b4a139c429085a09ca934c4270705499e2ef8028a4cb03dc0bd52638fe22102116c21b006e0b6c116526181ee050237fc0f7014200a237dc6fb0ba21bfa913c3cb244e21aa8bcc1d322f215da92fc2210c5e09ca92ec421238d1fbe44083cb0fe61fba43ec3750fb321f443287d8a4b7189c39886f8a4b31be437b83810a41495e1bf852083d707440f5485590d2215292ac7310d19494e11182c7005148c602e9230a4a30d9c12b524f884210fa926c2ef0d21492e00e85e0a4931874239c44f08e5491e227806908e9491602d80691eb1215e3da884b10ad490e027813ca483088431585e0a47f08740c7836f0102095c91ec6950ee9136626c922aa47702143d8c7b1247321a43bb47cb90ba1f2a91bc63f04aa48d634a8836a467219c3e35231889e11cc042922f9002219c3ba522d858a0bfa40cc865103148ae228804708cd1ace2f0870d0d6615da914c61f0c91489e43c87e8a44b086c8d48230a447113422f5221889e11c290fc867100148761b38b7ca437086c116521985fe1a4290bc61f0c8d485619a85eb007608ba909c5e909221902908c3a30f76219c3f0520f8d9a1c7a906c0f70279482e2d584310e7945962149164a4131c2c2d386f30e751b1636486c50bc107ee0e981faa40f15ec29b85b4a40b109439e4d3f8e8634f269bcd3719ce33843a18ce49a6f34fc69c87471a6d34fe3a587511a7d1c862c58720828b1c2438f87210d6217fc2f0413f827e00540a24449843e0114303834f05560922223c449079a111a3b4c00f0ed21d9a241c07b090514768ac882a8907114c28e862d0905480e2fe82a30c954806110837b054e09c28ffc69f0c1a190a8fec5eb0459478e22991e2a3f710ac39c51f98a2212028fbc38123d1477e2fc86488017002c00091de8fc747ac3f151f590ce20da8f9c0f702fd1cfe385873e8fcb212c3f251e788a6479a8f8c451043e014401451ef898e15da8f6c34706a60faa3cbc8690f2d212643388489ba737546e985768ffb20a43fe51eb90d21ec28f4c6b10df9479e289847ca3cb188c8ed51e38a26120250fc4d1143d478607b87b9809a0d540a0476f8ede1ee2054c1d70151477e2f48641233e1182411c84b10454776229847ca3b7114c23f51d98c52475e3188300a3a3114c8e851d58caa1a328dad1b510d5474e38582730c5618bc39f51d18c6211fa8e7c62f04e147361108272a39703dc0bc4811902221e44154123826a048c01451c9823e04bc01451c7858a0c120f4c58903d147162c284eca387114c24151c18776461a8dfc4530c62120a8d5c1d1235546f6110863104e546ee2018444a3731fe43c3c85d0f0d46de2028444a36b21e4408479990961e62422c85d108946ce3848720a36321a43fb481b8c6209c240ac87910351dc63b88814a35f21b4416481d906220728d6c7571a8146760e8919ca357163420181eaa3531ff441487b6a34f162c25c51a5880245fa8d1c58d01a146762c7919c8e731c2c39c51a1801600042f4845f0c82467e3fb88691071467620881eaa337195433a51998fa621944385197858a0c028cac6210c8d464e2fc86d30ba2191a328c5c50df1193e32785c50ca146462e885d70d19463e2e285c70d194636330917e90ef189c37c484d90ee21e4426518b8272119427a48518ee221428bac3f922e946268ac886aa30f100421f5185877610fa8c1c3b722a94606111822507d545fe16282e8a2fb1eec43387f4a2d71c2420786730e45459e38291668827104c8b5517b8466101c171517981f607ea3e8c86f0fa145de22a84570aed45d62c186630e2d45ce1949171858a101c1f5516f881204a48a8516d83d6079c2048140a2d70c9c1ba5169876607228b3c5830e2945960e9816303f5458e2fc8646a2c3181423348338f5e1a5643387ba8d271a4c2e786948ecb1d9441985c2a2bf32641c88c78a2bb03dc01441fd83a607f28adc4c709dd21b6437886c8f4b21e43d247a790fe20c43d3515990f221da2a9c5530981455e1da915587fe10fa068c1d101a210340f547a38b2a166459e47738ee61e8a0f4c1d1025607a28a9c5d70b9e074c0fd816502c61bf28a8c1d103d1453e32f83e50aed) (ReplayFast.packedGroup 6 0x48fe02c923ea50f01ac8ed527f85024c2291bc061250d484602d927ea41f123c948516d83a245b28fec613246d21862f28860a3a7184c956518b8c264d2a139c1d304e545d630a92b4a29f016c9084113833e044a2ddc0670b7521e603492f290df08848e948698e1e453a433c1bf254d219602b932e90bf1a6c971485d80b64ae2425c06925b120d62279292906301a497e482f843647f2414c709241d20962c2918a8e331c1438c4231843608c2115c21b045508be10d822e83c307340f0445b889a116a22ec44d08b9118e226846288270e4420941f3839e07ca12cc21d04b1094610e825088eb113c23a4255843a0952129c21d04a51cbe383872e8e571c1c39547298e0e1ca240bc70522e91c56382871488ef113c23b47178e0a1c5a396c7070e591fce248929a8fbf1fcc3ef480f906220ba3f8c831102d1dfe3f8877e8edb20a43b64809905220223c5c8290f151fae432880e8fa721943e943cb90de0f2a2acc8790ab11f5e43c87d68f5b212c42f47ab90961eb23c2c85d0f551dae43487848ec7219c3b145c3906a170a2acc8250ab10f2e3f583ca801f1dac00747638ec6003a3b6c76d001d4d5e2eb8674a5df0744977530180c64c0295dc06925754b5624692d486c3114c1b0526d843e49b2116c5ef0459492603492488e431c243905215852648529aac421230d48163859204a3cf01ec8f351e380f6478a901c625240503fe0ea80fe8d731c3435c42cf84460b3a39bc70b0e6d1cee385873a8e7b1c2c39e426f844209ba136c22104d907960e881e483cf07440f341ed83a207b2125c21f0495092610f8248848b087c1224247843e091a135c22104d5197e387865e8e3f1c2438f471d8e121c72198c2250661090e10f824283f3074c0fc41ff83a607fa0fbc1d303ed1c8e3848722a2cf0ff48b351cf80f2473a900c079240148262159208a4171c2c90551bd80fa46f28b5c58b22d54d4e1ef83d907094a8e01485d304dd11c6308844f254611c29a4c15b0051216e06e80288fef12443fb42ed854a206a12bc613043a4d2412b42e785ce0f4417648278d3218ea3f6c55907961fb441347678c5a476a23ec45309ee11f22e0c839106e21a4433876710b6003c2e086e8a53700f494d5237850648da9a8c071269f18a48ed51f580e247421c5c4530a220e2a3ddc6110f7647d49375173884e45ca3f6c8310fd94d3616880aca6670ccc0a0532b80de0a943c047c58fe21f12430c2992655200614388608f77087422787bb1002095c23a836309ee05fa956c28326650566356850306de05623f3c6270fcd48de10e82f30d3e48da91ad2350c7d218e023928c8fef00f4909919f25351e8614392ac82b3056437488630f41117e01e844f107221a43fb845ea6970a1c0449349a46a19028e7c2210702473a9a3c299172109ce110827303ed4d162f4926ea68708841be862f04d91e061108780a4eb18b493a529b889a17a494d534189f233e299ac44f26694cfe03e91bea67b087417b8254a6771354230c44d08c14ce62f38640a66f087412b4861843a184c43052b5843a4c0417b92b48fcf1cc437b477d8efa20a43f392c69037088440d533589f611d2999c6a90c854a7e10e929ea66313940df854890370dec40d532f8c264ae2051c0a30aed4cb603b91c2a59f17a4306869f0c7d204e2f3926e8f0318bc967409f8982027c409886f0f01495632a9254a4c71dfc931863ea6571a9431f531583764c52994d23d01014c9e3e285c30fe220d296fc07b25bd4c9626e8576a4f7019493d53238b0a13ba990c62308ff114c038847ea63f114c03e847ea63b14dc518484390d2210a908c28506ce4844044478d90ce1e32971c2d90bda4b8a98dc19b010149e602e818901ea49e2919d23306414c6601080e6a4f30dbc281927925750c8e10e8322a62f06f498ac04301314c4e2718548a62317ec95e48598f8a1b0c3f888588fc31eec43387e126194c3e0068154a61b064496352bd89ca4af23f4c8790fd20f2a985c62303014c2610e82f1000248f4128479183261e42983c0f5031a4c16268803d022d4ae610e828125714c0e35886f6a5e713ec97953018c2a12fc23952ff8bae1a42979c44f050a187497992fd86ca4aea97dc42522ad207e4008867103e14fa97cc22110354bde37488630f894bd62788cf689eb06bc04c44f189e2157427a4113807203d426881db02251e7e31091e88f23018c22784fb03e211d43cf8805001a21743c880d688cf114423352f3a54a11d2978c0d925062012977c58903cd4bb632492eb8b8e1a42974c6210c910c8e12a8323246748cc3dd52e787a20bfa972c41f07060f3c21f479b90ce1e6a430c36504ad16ee2de85bb0b6e140c9498369101221843744089843a0222971c6530cc91ad635a83eaa5c313dc37d52df8c46478a96ec5d30baa00a296dc37907d54b66227836f25264aec952d2a510114b5e28a817ea3f3114c31091f8a5ab017495948638fe2218a969c67d1a852186414886084e3088413852d190ce216a928c5fb0c99022e3938d428113186c92840018112000404552cf86fa09c2966c44d00661182965c6550d214b260d891f2a58f10d41d252bd88a24af2962c2cd07d548e691c87f6a58705ac51052c18066149a95fc21d0c360dbc12b52bd809e119a95dc21d0c3a095a900c6252401)) (q (ReplayFast.packedGroup 6 0x7c44db5347807e121c9ed822ea6434ec441c52b5a62e067a402c2a1008a01bc402827104d6171412380ef268d20160cf838f054201140378329100a09bc2e28247080e4c5c1ad4805865201141c7819f084e4a341c3479185420114037863125f24a341378329084e0e1a0cfc8050f2201c40cf9073008a4ad412492f58b8a476a95ac79100e24bd489d8805033e41cc0228099256a4c848ed86310c5242cc8a182f301de2dac9a385c5048d4d1e203917ea6430a6414190d721660eb497c52f5a6421e4295ac79100e24ad49e6515b8262456a95ac79100e220140cf9073008a02642299131092243e4304846701de09241238131080e4d9c17484c707be494c941c15f01fd20163c88071033e41cc13a82a105560abc85990d722764f240768fd9086a4f2a3c8c19f20e644c488c87912276122c0778805012e0aac95a90d6900b4bd40cf9073008a3e649418249080e2012941d13122321e4489d848b0c22067c83980450c12181c87c9147268e00e429387f5243e4cd49ee902c900b4bd48bf82e9226244643c8913b0916067c8398045250642cc40293df81da3f62941c3d907be01bc135809904de0eb41c385d302ba494a402c28305e22daa3c8d2f52232067c839804522623b7476c82af0bfa092420393d721661874034879101da03bc7ec8f9922fe192c178809d0c3e450c25f80d918864a0c298880508ed1e4676c8edd033e41cc9eb90b325ea0abc02285fd0492101c3c88fd900d603a404c82e907b2460c9ef90d7086a09fc5c153df9f324bd42039119033e41cc898834d036a3ff40f2902d0a4a076c27d8ac88f23446476c8edd033e41cc9eb90b30c3a4bd415780450bfa0924203913105e203bc8bf8b6b0f2209fc81690d727bb01b40da8098a7af0abc022806f27854f462fe8246a5eb44640cf907322624bd404b82ab055e435c89d81ab091628829e2c42122ad4bd688c819f20e601148988243048e18242fe860721f2451c24284cf268e0d3497a5347a2764d1c86b419f81da067a9d7d1eb107218fa0cfcfd9275e40b403693cf01de3e6401b82d5033e44648f2913b279220bc3d787b30d2a1f2c9ad8325216610d49eb419f9fb203bc7cc809d05aa00dc0cf93af205a4f3c03680472262018c9ee913b01621e0c3c586950f6e486c11585b727a24dd49e28098a7bb17ac417848b27b747ac41c926ea7b320fc32253d785da435a9d7c1471fb2089c89880ef1f320b9c16a819303e216f47fe93af012e06ec86b828b086a2bfc9b88b5ea75f26dc4ef81f90b52279c29889e48b7b07c404e82d5006e017c10d80f503b602b43c187890f161e343b187ab0f6e035c2de82150622486a0cfc21b226243e40cf902d275e09d41478277051644ec85990d700de189407680ef1fb23e6498a91df00be02747fe914706764c1a987c05f0f1a1e6c98780d6a75f43e401f85f501da03bc7ec8f99013a0b5490d87b30f0e02c20cfd0f9033e03bc7cc419fa79e067c036803f0bea44c416a921b0f661edc3c387fd275e4f4c2308ffd099a06bc90681d901da02b404e8fd8a75f4ebc898419f844e44c40218041012602447fe8f9905ce0b540cf89cea7ab01a430e929ea7a7134423053d1835e06d486b83351ff94f3e1478277051644ec859920121ad4f368f2913aa7970184178861306454f2634f93b4a3eb47d488c53c7895e43e29e2c2a921654ebe2488485275e44ea9e1c6250bfa4f06138826f049245cc12353bf8c1209229dec401087e0f6417453bb8c12091a9dcd33509f6207a9dbc04504854ed69a79142a60f00f422680f5001e4c1a9d9d32122314ec68f5822ea75f479488c53ad8f321ed29d5c38f07120d945bf53a989ce05029d3c129081216348a85333807e118411784cd26654e96309828904a94e8e3b0875908761cfa3f3c7310fcd117601e845ca64b0bf431591cc90b703dc42d9264a5270bf494944e189c24c929d0c0f50316055299ac067266947de31791f6a6030ec421f52f180c64c0417a92f0a73f1ba43d6883c859b0b342f0539da33e19129cdc1f10a062cea06dc05f01b54e668cf863aa72f09fc4185395884a11129c9c42308894b6631392d8a37317b404e803905b202c48dc9222a72329142998d2aa71f463c914538d8c3e4d7a06dc1f101b54e2e3c680d68fdb13440c6853e88bb134422e41df88560faa0eec1dd03be1fb29c4d1910e014e1e1e881ea86f30de40bf480180ca20029c2c6292385053e0a78768a70710c49c0c5ab03f94dfe2f48640a6fb049407f537b8be211829bcd337254a11d29bbc09d246d4dd61788254a50b0bc4942537383ee10a4216826aa6e3108c0fb536f865603fa9b6d061050640ca9b5cc4102a63062981c62126054a6e94d9041050640ba954d2a908e9191632285b70c854da641b863aa2c313a48b0536780e247729b2c07125214d8e25180a89c5b38ac7168576a6c32cb41c98b288edb1db43e1535f8bee192a9aec61108e54d6e03082f10c2609529acc5e90c7d4d2e95292baa65f17dc32352a7a54e4922984c5e70c894bf612d868ea5e702bc3b5878ea5c702dc01452d9a3221bda95cd18f242d1f9e8c887e6a3ab187c8ea52b583562882956c3630e014a1606c928504a94a9e40587c504a94a6e14c827f20694a4e315826e801f1e6400752918c46470a92cc62f24b1) (ReplayFast.packedGroup 6 0x67c7ba928520e617ac918869f0c7e4fa641f928f000148c69189119033e3dd40d4818f2262479c81653e1833e066c7ba5285a50a3ff48a180db22761ed40cf8f7503360004947883f23fd4a169f0804b250a067c7ba80572286036c89d860d0f6a1a7c17a80850ef24a3c3e5883f06424d6431f82d121f2179c9368355228d4f9617b93a4a463450c06d913b0c1a1ed40cf8f7527ca4a1491853e5897e4f860758fd8a78717a49115285833e4fac7ba40db81b61ed48a1819f1eea3b7476c93e1223201749f289d9091a12247cc913121f200b49888ffd27d21ddc3ba91eb0d2a47d4859862500ea4a1483982d50b5a08ac2f98335228e4f0c86b53e9a6223ff40cf8f751f3200b498d53e5a2864f8488c8615033e3dd402e87b527ca43e49f490b305e609543e1928f095e02140168f98a7d34f9487c93e12232067c7ba805d01b61ed476e8ed900ea4fa4942c05125094fa62578f99033e3dd48398031010a1ddc8f582e705aa16b41158b610be60a9c8a390d7066a3ff48b0c04f22c14f968a193e12232067c7ba805d0f6a00cc04287770eea46c434a91f52166480c83985f524454f869ed80daa7870a9c8ef529f8be616b2942c2a3278547d630b929e81b7450c0cf8f751fb20bd49f090d723ea1a543c693e52166480481680db097e4fa28fad3e121ae4fbc0cf8f7500ae1ed48a187750f06021404093f11f3202748fa8ffd256a062488c902d0c2a12fc9009285216547d69f88f99033e3dd49f990f90912124c8fa9118a7e74fbc02793ed20e60b5405853f1a78e276488c819f1eea124c8fad13125be47d29f7c19f1eea00ac018802f20e63ff49f6c2ad0bfa4f9e1a68248a7c3067c7ba93e11f324f9c9f5c033278d4fa688c807d23c94f9e0cf8f752286015c3da93e30eee1dd48f5869527ca42cc312920320e6458c9eb9146a7cb185c42e53d7866e4f5a9f0c19f1eea450c17a80570f6a00b404e93e30eea1e349f080d8a7c7067c7ba8085010206b40ca81a1226240b47fe92df2622446424490f8a7c3067c7ba80570f6a450c25f93e1223240b48f2819500fa020485987750c2e1a5442e53e1897e44649efc07b23c94f6e3118360a7af17cc117465f8352021a250c4a10cbd1f8e3f183a2a75b4eb408b53cf835244c29e6c24d21ae40b41c493c986ca2df29dac5fb21f14ece042923d04a94ec613a864ea68f17f4326533b8c46193295ac19f1eea06240d1902d25be44c290ad33b228d47d60c7902ca29318c413747b5833e3dd43da828d20e527660cf8f7509124f1a431c19f031e3dd23dac19f1eea1ed414090b28f6b09d40cf8f75053644ec2fe85458c4a1922139c06f0131067e077819f04ea09cc86b82a5216615148168065056244ec30982ab20e63e6401b82d5105e1ebc34a937527bd067e2a2902d1f3203b47ec809d03e2067c038806f223242cc30e923705061e46327913a833f067c13990d7038203b47ec8545205a3e6498a80991ffa01140c385bd20e515167cc819f0a8a218c87c803900da09cc86b9315251a3ff40229073279e0b542fa85ad0f661e1c0768fd9013a076c056454584e6435c13a82ab05620a94839913b216617ac2d687af0d2a4d6c9ef450b83b6266a22fc4bf250909ce13990b308be44ec285861d2765142e28585448b5b00dc16a921a8a17067c2d690730be617d428545ad88be44ec13990b304fe0e3c0cf82af0f2240b41c483651701151622f913b04e642cc13f838f0b5a40b41c4836509b21ef48f5854520e60abc5c0454588be44ec13990b304fe067c3da90f925324c448a38ffd067215123dac27321660d9413f819f0f6a3ff40de8191141116b622f913b04e642cc13f819f036e4b7c88c806901da3f649ba87bd23d616b487c879120e61ed401f8ffd045e010c07b8333066e050427391468f6b00f419a822e8f230114157928c8b5b117c89d8273216609fc0cf92992622218c8a38ffd055e0ce48398545807608ba26cc06506ca4cda22fc273216609fc0cf861308be446403893c90a8a18f441b869509b20194816851326cd15160cf85e90bce142e87c9299228d1366309825505e64ed222fc2732166117c87c819f00d2184c13f8edd1db203b40778fd91f320bc49ba809d086a1efc942923727961f2c25f81ef03e21aa418f9143205a452416a90730c12129425584d90a1615dc39985ac88bf09cc859806904fe067c2f4848724de095c1b2902d08be06dc03687bb01ee3ff2139c79122760a640cf9347054241cc2f58273066e451c94c90f9007e47d4243926f107246c491142738f2244ec9a382a120e617ac037854504e63ff22a2d347054241cc3c8913b0532151490a87b50fca4ad483980ef1f320b9c16a819d13b14d1e3c8913b05321514037819f262e3ff45bc8339066a451c8398045100b181c12447918a8a01bc0cf8edd1db20aa49eb8625262e41cc8ef8ffd0516451c19d8b788a8b20142a2913b055218948ef4545833e201494c90f9066601bc1c782990bd21514839804505421e4488c848724de20f43f28099256b0614915c435074d15162f4806f268e1512402c33300de0e3c8a3880520e60d742f9827384e615168e8911884e701bc0cf907305164ad4154913b037a3b7476c934721f2139491585c501de03b425284ab1f320b9c7ec85450a160b5481682730322))) (q (q (ReplayFast.packedGroup 6 0x860109415227507d626a937a822313dc1b193788043067c7ba87b510c600840888ffd009a500c1a691470492179c58241118042218c06d800d05a642cc0cf8f7500b61ed401780870eee04441a791470bce483a088c19f1eea00bc8d89215049201447ec90f88043218c06d800d05a642cc30e87cf033e3dd402d87b51dba3b6486b836d25263ff4017808724221ddc3ba928f05de46c43cb8695243e20fc90a92bb08ea0d8c27b9339228e4ad42f490f900a209241238333068e0d4c088802123da07d40c14111833e3dd4017800d1dba3b6407391f103ea03cc1f5811105ba076c7cc52b58f6a067c7ba886306da4a4c7fe802f241d47b600980a523da0922949c7cf0f6a00340cf8f75280603dc8a385e7241e00cc01690f91f3202848f84863833e3dd4431927f834e435a431c19f1eea218c1a6819b1ff9218e0c28863205a49fc945d3e11ff949fe3e7819f1eea036c00682d32166016c3da804d01ee09242f187ba8f9f067c7ba800d00e640b40c787ce960b182487c8033241d1f3e0cf8f75001a01dc88c94152276123c06d82d321661874039902d00b61ed43e787c3257600043ba921f08ea054c0708b049fb346c4432c03327851f3e3da819f1eea4a3ca02808686db036c00682d321661ed49e642d380ea4a4a006c19f1eea4c7c85992b5001a09eca0e804d20e50036a06800d033e3dd47ec805727fe43e401980850eea1a5495a931f21660b4c839804d27da2192169c19f1eea4ffc87c8033001a3f6402b80850eee46c4a0692b5284606fc8988527251606c48168185071e47ac080931f21663b5c76d921b045e0fcc169927f06d60db43f487cf067d50963098640a8474c7c859819f1eea3f6402b800d27fe43e401980850eea1a549ba940d001a067c7ba8fd900ae4ffc87c8033010a1ddc8f591b1256a4c7c85985b70c3a184c88c913b27c641cc2d68f9900924ccc00d91e4a81b435c006819f1eea3f6402b93ff21f200cc04287750d2a4c7c85982f126b6503489d5421880610fa945c00d033e3dd47ec805727fe43e401980850eea1a5498f90b30b6e4dd2006c0db033e3dd49ff90f9092a44ec30f8489223211ec27b849322624b7c816931f21663f6402b94210eea1e343cd818f03e24a2c00682f101ad50869ff90f9033e3dd42449119092644c424a913b25be40b40198fd9283f015c9f5541da56a4c7c859819f1eea09ec142828920e6435c9f6913a90cb219489d52ff8ba24bfaa0cc2f1063d505e19a822aa81b4c7c859819f1eea0a147ec8057281a095295acffd033e3dd495a90d703424c7c8598285005e3f6402b82f1282e020489d87750d2a4dd4a06c2510c3a0d94a069118a56b3ff495a941722754fee30493faa82f4c7c859819f1eea0a240178fd900ae036c9ad87c3251e020404281890346123c8169131223218a48f152b5833e3dd4017931f21663f6402b80db0c3e505c839827b28324ad488c861d26ea1f0c9478085283712240c090f8a833067c7ba941720e6036c30f802f1fb2015ca049163228d505e15694158bfa48a406d540da7be40b2a04c28d0be60cec04087b1045d4f8e02693eca63f4c7c89d93e321ae0a9c32753e3a63e44ec0cf8f75052e502483980311fb2015c9f1877723d64f5ca069146a66717d499954138b5207f2a04d31f2276502406d54118bfa48a2a07c011049150362fc80db0c56191a05ec04908a213a401480bd028550262fe9408a817178c3235409854648a2963d2c721ad4c3e0f8930ea80b00cc016940521f148562f186090c0e485487c540780f20dec13853cf81b618ac0cf93cf1ee9500e026860706aa092298fd4032232036c315931ea807500c9ff90f8a80b12bc7cc5403833e3dd4247829b1fb2015c01980850eee50068d893c2a7ff067c25780f08a37146c8e153fd8bd616b29fac41f23054f66000928f27b14f9632e82cea76b067c7ba8489276a192a9e7c48f263e44629d7c033010d4a5e947883f033e3dd4247926ea463175c2e386d6a28717ac306869f275e16b2321c02d00ae021223ec0f7069a050206dc0db2276450c34f847d251e20fc9f2914301b644ec30687b50c85206e14f881a88fb11f481693e50f6a067c7ba923100b601748598001252e44629e3c513237d4a5e318819f1eea478c9e75231a7ca067c7ba92311f3200b43da808488fb4f940cf8f7524623e6401687b500b24a5c3ba921f0d2a4fd4839819f1eea01649f2914301b644ec30693fd22624cd40cb9119278e4ffc23e90f8a7ff4a3c41f914301b644ec30687b5242511f63bd88230c12014423384cd27ca11f429f53fda51e20fc9fa907301b644ec8a1869f27ca450c06d913b0c1a1ed431f93590bc6179c87c914709c64fee0288466a7f320fc9478084a7ef498c04253f581b644ec2f5819f1eea01649f292311f3200b43da93f3810a1ddc9f8d1eb0b594f969f893e520594fc606d913b033e3dd42479119092e479c89853e5a4623e640cf8f75005a1ed402c93e527d7063c04053e5833e3dd406d913b092a43e424b9131091e446476e8ed90eea1a549e393e5095612949d653c781b644ec8a1819f1eea01f403b93c6a7cb067c7ba80db2276123c8ee9118a78f42cc9f28fd8a75b14342848576a463036c89d819f1eea48c424a93c6a50b4eb41175231a286036c89d860d0f6a) (ReplayFast.packedGroup 6 0x1d0422347a78842461219ec229067916962d2841d0dce1e9a9d0c3ff076e110a9c4c07504d549fe93f8870a6f719ec98cc41d0b4a1cb2816c4250eae110a7bacf7516721ed45f4902d08064c6492783bb06322e429bcc12903c94c963018246a63f10848c14f759eea2ce298cc30f18794c061ff8ed68f4f054c39787a703e54b1e3018244a56b096c180529787a20f341e7825b06021cc41c25293848a181c3018722a357031c8d5528b8d2644f2787c6c11e1d49fe40c84d684cf099c93451318b4244c2932c41f260148ee1fb86c10e291ed63da8b389037206c283522f875e10fa8f6c0c123d9168e2d1841d226148563128646a42319ec39651ed817200a28aec2330565020e3bb8082909b21343555155864e3c3e1fb8f0f0e29446603a83048f6b1ed488c5147899203fa89dc0e305fd44c633c872ca23333ec1058cba8f6b10047ba87b5084a10fc222918307620eec3a08757193233ec88c902d21f3031487c5119857e31e420b83271a06073c382857d07ee1fa443587150d8240b40f48cf6a1f3079417482e3024e42ca86bc2e32167180c12447b58f6a3412805c6610e2d1ed6200900b0e4a111c3da8758a0173dd486b90b3076e0ec4200844507b2402a87bc4011dad435e20087b5a05a163c3da500b9a06402c3a28cfaa017402c81650b38e4a1d62839c0c5233940b667d82051595402e0f48cfb193231e467b857d018a0c9c1fb86c103ca0b8c38a8101044e21c43e9834086e7093c1b94ffd818a07920f0c58303c13f6603a80289eeb3dd45104f9990ea203c2da4f75841233ea797c0c905d13b6e31393888fab1c1c37383271db51dce2028ed68e3318b423d41e1864e0fdc360810f067e1f543e9877310e2078438c80ab0cc20ba2789c6830e593c3e8cc833e9dbb0f641724137826e454276dc7ef0e5d3b5e2108444960b108418244db89b615da4ecc6e70e55224e1dd844690f310948dd486381ca0c1240dc81d10fd1f8e316847e8f9f181c12247b99f9e07c481147b5818a07aa3cdc1db1fd10ea620f83a922a91e1627386d48efb0134121477984b60bfa2d6c3af0c9d14062fe8244893f29141008af288e701ec8ee439f883e0ec422142dd85ba0e7c03480671e1d0e7e16e8f2f00ca3c4a16ec05900b6017480542c380b6123430e8087245e11d20f1c5f50b5907760d79264833f17f40aac045048d050e9eb83370fc5036e2fc85fb21ed027e02b8080813703dc0d9804927510086024814303a2078c2bb400d801a067c7ba87b5013e0774010809b0f9e055204dc0db0136187ca0541dd81b600341b691190136187c0cf941b1ee9055683980db013617f490b402181b600341b69119013600840cf8f75005600c4019802f005a4fbc83990f91ffa3e6486b821f0546114498880a113b242cc8988879205a0546039915c817b187412a409f81b600340cf8f7500ba0db488c409b8f6a003406d819f1eea44ec76e90730136016402d805d205a42cc88c881b05fa4f3c8de90d706c6218c3be80008137026c58291188137067c7ba9405033e3dd489d848f0c22113c76e907300421ed400680db1fb21ddc3ba8779251e1a5490f879b0f9620fc23a91ed017a051c99a9131013e4e94859807505fa0a7c0ee90d706c64ce48a386070136070c0268355086a092c0a7c2d1063d026e006809b03de4e840aa8ffd01e6054204dc89301ce26e404d814e83bb01d4992415189ce1ee204fcedd20e6067c7ba913b091e3f643ba921f0c221a5423a91ed0ef61f9401087b5001a036c04f90b300ea4c9414f8363258d027e89d8611033e3dd42478fd90eea487c23a80bd0a021a548f684730b364a3c41f87790f0a113c3da800d01a6036c33b8ed71db6087495d841506d6054c0a88763093e0b0c04f81dd2421027e24f809e817b003489d8611033e3dd42478fd90eea487c23a84f7205a1ed434a80bd21664aec1b193a505de48540f780730ef21e14947883f23da0e7c86b92c91ffa48ec16e8f98a477076c908521580e64c640c15211833e3dd489d848f0f6a085418a8644873f067c010838f057502f600680731dba41cc0cf8f752276123c7ec87750d2a184490f847523da4a3c41f877b0fca1de43c287770ed6008406d932505fa0a7c86b80bd1ffa3b7483987b5033e3dd489d848f0c224ce48a3860706c600340398435073e0ccc90880eb1f31484621a81db042a07bc073801301364d3412540bd9dba41cc3da819f1eea44ec2478611251e20fc99c91470c0e0034039821f009a0d5407b9297049617a487c8451017a13a492982e9081a050a8f6c4f71dba41cc010819f1eea47b4908902d242a0a7c93f5215833e00843da90b305764aec1b192c92515484601087b5033e3dd40ca814d21ae4aec14f90b2a3db1ed4006807500e642cc816814d25753f663da819f010a3dd276ed13b160a446416e8f99033e3dd43da805d091e00c491d93fc960b036c31483610019218e006807701b618a48e1819f1eea06b40ca91310a2640b23c8c1ad00010b76075800c80431e4401090730bd60b740cf8f75004241cc01880db001a0b4c859805b0f6a1f3e04280eb0eee4fc47cc42dd801a036c0cf8f7506da446424782dd22750db603b934e85bb036c30f93b48043036c0cf8f750f9e00849a79119091e504489d40218f9e036c010934f2231)) (q (ReplayFast.packedGroup 6 0xa343bb877523d6487c90d822b27fa505c2db85f306663af47358ed30f3e3ab4237930b1d311e7e27186d7030111be02e848d03464b545b0847513be3b641d984f70f3d11b604e80b0820715d42b1810308b212e2081c3d307ca0ba448d87cd020636bc5e494471ac6013c6a8934f1ace089c16c81d103a61ed40ed80f1285e2a1c17782fd08de11b46ad943704aa20cc1164daf8ac615d4a224bc980563524023804500863664a138d8f24c63694a298d871b1e36641e9856307c215c46d7835f09e62f22931c5ed0d4a0a3c41791eb10724d3c6ce84870c2218fa081c7cd0206498c9a78d9ca7ef1ffc9a3c77f0001498e08187cd123600ac9318d852372369430f934727ee12240c08d98a7ef00ac8dc8da500ba02143bb8775236247ac34a93f728760a8c6c8861d26e94fde6c785ef27ed50ee01581d503ae47c40268d991b0e07d48ef8daea68f369413a828d268e363a9fbd4272436363a931c05d005650bc17782fd1b220a0430e825528861f0c6cc928f009e02040cd8d8682071f3448d802b289650ec02e810323723734a1782ef05fa392c140861d04aa51043de848923d639fc11680511c6146e602e86a50bca0a6c247861127ed040e02e844f05b200ac04e9263237239fc028804f1c6237c410d828d045a1ebc3d987b70ec61e1c94780ad020602028dcc4892371498e35285e50536123c30892630c8550ee015934f05b23a54352829b28b21ddc3de87c906420bbca1d804f1bd250bc6e2935b013e390c0c481a10c564734706837b1cc151662f2857503aa15ac2b1857103ae46c48f5822d1c5a47c473b84952445515e02d86132881514e2fc9216a89750ac3e654358bfa191aa15c61f0aea158c0c084b89c4f075c0e982fd01cd357e03f80f090d30f842b8878128551f362b18575123615ac2b8886907ca0f6ca2583010f9a09d46af828d05360a5c71384b8908f50d4423542ba8461ae2713c01700320f842b880511c62514c7134d5f8f9a09d41f283db28960c042b1856b0aea15c4434891b002e00641f0942b28761164a23828f051635bc6af94538c4a17ec3c085e123be1ae2a15c3e507b6512c07683049793135419d8bc88f9b512c177891b0f9a00aca15869b28a6352402380451b32509c6c785ed0642486ca2ad1eb0f91514e34d82d906421f2442191eb10be08b4a23d44700a2011c6ac54479ac60114714542b8aea158ca2347cd87ca0f6ca258301060a0bbc48d802b2856509c3e685ef24361ecc3e583210d4a1a6c7608dab0c4a4f6c74e805d27e612240c08e868f9b00ac2ba856b0ac615c4a138d8f1c6e1a6ca2983210f921f34421928f10be38a40278ddd28ae020402e9454a8af07540e98185034206247138dff06f605e2a2ac3611c59514e30586310c4a38ac718805d0bca123c9fb544ba896513aa28c0e701e1513ea1780f0a89b016c8fa544b8ac615d4a22891aa8930bd419054479aee511602384b8a85715d40ea856303ae50aaa1ec511070d246e2ba81d50ac6075c48d942ba3e212e2a13d43d284e36a248dc91b07a60f94174857503aa0f6c2b181d7097211440148221060250bc6e98913287a50ac6d4543d85aa0b6471a4dd39ba60bd41788e529ba715d42b585630ae236e41798dd2a85f075c0e980e6a85736446c28d8f05e20b5c489521983aa075ca1e491ba85e0f4c1f282e9285607540eb891b05ae0b646c7821f0052172c123827505b2114c6ce81d703aa0b5c6c791f11b32364490c944380d218740768d4900661224a2052198bb2174c1f283db243151060eb81d301ce0bbc9d9543fa47a0212a1ec247043e172c014491b923650ee2b18575097150e61008890911f08044475437a86e09dc1468d5aa86f388c1408d58a86750cc14782831c4550ce71882771c95246e1e983e505d207440eb81d508a200a445b81d311ba081448d542fa85607540eb8da91c9e50bc014821f0b9a175471a827723b63a64a1987bd23d64ff43238ebca867075c0e9861d00d250caa17c3d307ca0ba4a158e4f1b52075c0e9845108a63a0c74c80390c3a01a4a178e3505aa17d413b921b286e1ebaa17ce4f08a63a64034861d08a23a0c01c85cb03ae074c123824b04ea50bc75e82af1ae612240428775286f1a54a19d375256f095495b8dd0a85f09d472784531d3211447418039090e17a4a179433286b1ff491154338f864d6ca18c0ed1ba150be2288e8308a63a64243863504ea393c03480391ae60aec1a6834f010a37d47698777236207d2a15c1d503ae0884a158028a85b09d4325542b8ac615d422884b8a85347ac41c863c922707540eb8913122200a2a13c2d71b1d20a62c3840b1051207e27c881f2565508e1a78244a83b088c11082fea837162405380a10aee0f540f5417382de05cc01454158a4a14a4263854ca8230b2c18246c78d8e1b2c2f0540d885216a40ba81fa8daf17442e286d6a81710a40b181f6a80b16a40b281f8a7ff16a40b281faa33310a40b881f6a277108c218875e9eeb163c7ba434387a20f3412e913a860f46641a141298b1e04a2181c30707b20c0a095c12b25dd4de62049378a7e319e48a653ef899e33da9a9d35306014fb62fe824a825304a47ba53e1818e46727bac41122a11ed67ba87b5197633f418d8be8a79f031c0f34f759eea33f29e6c42106014ed6317826ca753) (ReplayFast.packedGroup 6 0x390c5dd8e609d8b0a3c9fe8ea9890e38aa5ddc3ad04e124a62e5810703a20f6c0e988b511b624a412480992306080c480492988a607741f283d305c64c2c98d93f3090e24120eec10712524ca40ee49298c9e36941f283d3043e005c11082e31c6250cc16a930a83bb193c6d2810700120f940ea83d303a2075c49480ed1b9a07745dd8ec505c638c475482d51be222e402180289d8b0f940ea81d107b6075c3018045049208c401488cd06260c7445e88c105fe0ea41384ea9a86638c4315828b0b7a399ca038e12977707540eb81db1be2010c01484531d2a010c73f809903a606f43da888d890a3aa20eec64f1b4a041c0768dcd00120f940ea83db03ae074c5dd81db1be2010c11880292596236c17f81f1040209c4709888d02d607725ddc64f1b4a041c1f281d507a607440eb88b5005201141718e3105aa29b2494c64f1b4a041c00489291d8a193c76083e507b60c146e682f517753b1607681069777193c7608da5020e0f941e980ed229209bc6e68e95046212fc02282e31c620b545dd49299d8239fc1f281d507b6158c2b881d71c960c041799429286609fc30180450492399c0148449069a3b142798df109aa24a2a14c1d503a2075c53788fd0052010c0ed8df0a82f46a491153fd9cfe0a3c7145219808a486298dd31b1b314f1e102895292274f1c48953f38aea15ac2b185711b3a0b5471653c781262d72994c1d503ae11440238028a56f0f941ed92b6a6370b5471448dd9146232410088ec916f087c0228028911f025c447802911be50e445c488f83a2074c46e888f116d4c2e0ea81d711ee23e4014530583b629b2933c1a70001450e97485228c87016c99491f4820f041c3219142820f041c9338009095a3a546b78e7f09121172978c1d503a201341a681bf02754b7614b8e66a56f0c04a175287805a00cc6cc52678c8600242fb83e507b6513c90a8300a4c72f7c5428205161d4956156864ea3e320cc8fa4e2784060c7a321c0091826190a499c933091a122473d49339cee124c7484869851a078a321c00924aa12b40838da51ade39fc0168869126638c40f185f50f6e4a3c8f893f30c86016c6e68e271c9547c624491f090d3195413a8281051a0a5c7258e311cce08843158603243221a400c85e0a4ab002408383e507a60b8c499c603126611728f8d34f1d29475e30f868c9db3234410288f49827187c997493383ae07548f8934f125e485c6b7492f925e122490b8e94925f485c73f41078012117408384ad269e170424a848f1db117066b384871ac5041e22e8009020e170424a848f125e12b46cc492f925e24cc5b7c4ad1d0d24ce3b4829b095a1a7c7148dc105aa4ff4a2a9448925f0a6c2ba856b0ac615c47168e9d0bd64ff434f860d285117060838d491aee356434f860d0bd60a3ca1493fc820f11741f281d507b6075c8f881071a9235dc6b1869f0c1a121c2488d671ad61da46a683050b8209d414191491ab517060eb81d5043e114c014804d1aa202748f88d63007217a4226927523ce47748ed8d7d1aaa13dc318805f01ea356c31e836f0b81041e0eb81d523e2087c14d8495091e36647438e770d3e114c01481070ed30f941ed81d703a6039c8eb8360820f01346f2802d1d0e0f940e883db060a370404e805705ea24cc5b78a9f125e08e4609810702121da43bb8080a2870f941ed81d703a6476c318830128a13b669a78e769d9f01a48fe4daf813a12fc9784bc9886a076c5384b618c4e49524efc28f27f9246e02e84748f9b195492047b183e2265a3cfc1d503a6144c0bd47978c1e19022dbc1d503ae1774933446f80ba0a440d68086858723ac1018950846307540eb92dc843713e416141058d3218f2081c7b10101002648d83d307ca0ba40818da908de3a0c0048d73008a509c2db94311d32011471a85f50436010c6fa844d0056074404e806303b602b404887830f16266c3b187b7020a08c22dbd34f0206246c0048d73008a38d4a1383d307ca0ba42378e831b523b3c2db81e30f661f2c8f28ebd0d3e5124a1845bd830e16f22dbc3e507b609d413b828f1c9e3af4312826f250e0c1222ec1d30f69002608183d307ca0ba448d846f1d0636a401587cd1c6a01340048ebd053612546af845d1d3216dc76792cf06c220dc3188695289a393a2dbd42f05fa515c727445d892a0a6c0eb81d300ba1844042928f01ce510441f8e4f259e0bf476740099d061f3471a845d001212248f28e9888bb17f413a82810a8a393a004ce830f9a38d42fe8df50b6e1ddc3ba91b10f2e1a54004845d1d321e7c72782a30a891e7e0eb81d30c3a217495b445d8bfa188c22e91f90c9a003415182ad1c9e0224735445d9bea3a0c22e8eac801317f4004805d00b6016474c8e4f1c2e188c151940725be09147358ead0666068498245b78b6e1e7c0428ead1c2e017496f8e988f9b0a340f187b7251e1f3475e91e51d32017424480848f9b0a340f187b7251e125432180852286374402d8ecf285e0bf4727446f80560144023804f284e38d46b98df5051a11bc2db8ead0f3e385c3e68ebd105e1ebc34a89df00020204247805b1d324f1c72749df83aa074c0c281a1250205ec73583630a260dec74c92bb1c9d1f36015879f1c2e4b7c74c805d26351e7e02c8189010116de0d18001013e123424b8dd11d324f6c75e446f9b52)))) (q (q (q (ReplayFast.packedGroup 6 0x80454d4187830e1ec60088041020d15d60ea81d70ae907762818c40831b189c348418784ea03bc083806f031a180c124834d030d063613a864f2865061e077810700e201bc07684ad071e09d42b185710c06112412484f3031a061c6ef828324aa37c20c3c14704ea07442b5857103a6152429492e90f6a061c47b89d103b61ec20c6c3db07ca0bfc0838055028e07442b585710a4228ac10e818d1bda37246d082f103b6061c4ce418d866606346e28e771bd2367404e9306831b074c0c68de5090a1ed20c6c4fb03a206340ee930b135128ae2b8856309da15ac0a385211c8e390c71f8ddf03bb13ec268818d1455002600480111ab63a0c22e8d7d1c9e07746e8807700d601cc74c8d731c2e123c2468ebd1d5a12bc2fd9311255636a42338df51da62c3401684cd01ea062471a827b176717cc19d928483bb35f4727845d1ab63a0c004801107ca0f4c1ed83e101a6077470b806d00f635cc74c848f091a3af475684af26224aac6fa8ed3161a38d4175835f06760bfc178942717652c3698884af07ca0f4c58682e927752c361f283d307c20ab4174835b24d907766ad8e83095e0024586808f03b92c360698d7d1c9e356c741800900220f941e983db03a6361c6b980ef05fe0ba417893bb03e2509c5864d8781a635f472783e507b6074c17f828105e236160f88b009afb11746ad8e830012015403e806f00f23a646b98e17091e123475e8ead095e17ec3129311255636a46fa8ed3005a062432682a3281238d26b3d43f10b9356e0e987b51ace35cc24a84890066124c75e8e991d5a35f4004801f0022356c7278e3504f6002403d8e17003e00446ad8e4f24ea00346c0c61b247d35f6004807b1c2e007c0088d5b1c9e01dc6e880550bfa35f473582ad267535f614082f1032a0d9404f923d04a1359e004801107ca0f4c035806f00e201b46e88e4f1d3218742438ebd1ace0abc9e88d7781de0ba26b3ce171c9e359c0778da89acf38d40f8809d04ee48da004c0091ace3af40e980ef1ae61ed424a84af1d0535ae419921a9acf359c6b991e51d32074c08384af1d0612243da4d6781de00226b1c0ef020d356e0ea81d7044201f40144d55853a065400048b783aa075c45b4d518462476a6a6c1d103a6353455d8a5d040e26926a6cd4d165e08045074d4d841a080c4e04d498022039a60fc5e5051218fa5ddc07501cd2d965c28a7704062c225aec58307fa1c5a57fc18f0c8527460838dcd01e2273e25680711b82121c6e2492d91320804471492980fa4522489cdcd050636e23f3c2810536392a3c5c9df28aa0c822dbc107002207746a680750fce0f4c1f2878b05d201546b98d4905b250ac6ad83e507b635dc18082f30d3616dc13a888e8f171f9c08381dd1a9a01dc03a8d5b00e60f941ed85f7122635dc18082f3232a1e2a489c7e7020e07746a686550c3e038c34848e185e6307a447c2f3246647d23f3c10703ba353403a8d5b1a921f9c1798d7705de35bc14180731aaa01dc6b383e507a6074c44782e91ae60b6435287b5091635ac6ad8d6f050607445b28a8f056e0aec0ed92f11aa1223e6b3888f0caa212c34886271af91f9e6a680751ab635bc14180771ace1874039805504aa1efc3e186950f96202441b845f1ae6038c3c5888f08ea13dc2568d6326b24b3c3548d770fce3602447c4ad0b811e2e6aa8d5b1ace15ac1ed83e10ae235f41c685290a060dbc60d4117870609fc1b28b68801f003c08b45b7a7a250dc5ae445f85b21a9419041dd81a603c2083c009020e12b40ee83e507a607441ed81d308be0b8c11b82350cda087c15082310b6e1e2c2f0445f8012041c25681dd03aa075c22f821f008a0a84014823107ca07441ed81d30f1703b417f92cb1ba624b43b4c8bd040a238222fc009020e12b40ee81d30ed21ed43c5888f05aa09d407680931b6e08c48ed809d27e6121c0318e310552304c7118e370c3a117a447c1d503a2075c0e98093111d1e2e0048107095a0774714931b01da00dc13a83e507b63704236878b0f6e277c73f82a905fe38fc1788912920700fc2fa941703c51da608381d30f6a1da40768d85001212b40ee83d307b6024c11892cb23b636ac47b8d9d05ea0ac425f8d95087e10d461347698012041c25681dd07ca0f6c494830506021da448149298012041c25681dd07ca0f6c076934f05fe240e15488f79b3236942438d9c911b1ed43cfc88d0f3e121c2488e90911b39dc73f848b1cf51e7e4468e948aeb172c2e6802883bb0774327810707ca0f4c2ba821f04420b8ca1988f726361e7c16a80ed044236441ed941d1b0a0bc447d479f8baa087c8ed8ea9120515d60ee81070aea0f941e981d10ad6158c2b881d31252011402182e31776273c98d89d11b1e37740ed8a5101da02446db87b503e2121c2488dff1c5a1e7c71749d1820e24a41e983e5008a0b8c5dd89cf0086274416a8d8693a32eec1e983e5020e24a402282e303a23b146cc81dd020e0f941ed81d301da02446c287b5090e12446ce8da1269e1e7c6d583051b160bd40c389d0939f07440e98aff14da080404889ce9d8b0b549824bbb820e24a402281dd0c9e1174a1991d11d8924a60ee81d703aa00a449485cb08a6193c5dd8106a617366472e81db069a37925ddc283053208c40e980990f6a3b14124930b090e38fc5dd8e5ca617) (ReplayFast.packedGroup 6 0x15742b684b89c7708943784e3782c24d2271ac15b228d38c62d591649c5f1b441ad4e2d824204cc0144e2b995e0e5c51f4e2982e607ea437c86f00ea4e02711c5c525d50b361ef83d107ca0b3270bca3502a62712709c11d005132960fd917902fd2cae5038ca502962caa378c32b00511bb637886ec9c1b0c047068304859b460416683ea9c1b01d4138432d865a0faa704c18d1a993816037826a9c0302941674dff847e0b9a1a2c34507d537d63a88d349be316ac218873e9bdb1a2c2f046ed8dda17826c3c5891b0d128616484a09bd310a41f54137881204da6f2c2cb0ef10bae1ef82ea9bbf10248a84ddd858a0b926c8cd8f1b21273e24389ce83af18740eb4571892615c2321c2810c85307e3098c1e9ba70744a0d446f891a11ba6e8c2832795373620d9210904f18344134dc98bce1e5a2e0c5f30b810de601e93d281f303e41bc4dc580c24dd23d0c18b0f41276620c89d8817b01a405e4dbd8c0e508a06dc5f701b536e62c0923a9b6f10148164dab89264b020fac03d03e9146e314851a826f162409b4da98a2a47da6d2c28326b536862299274906b019c41a4d9d880607a24e8c60313a1366602893ba833f0abc0cf4d9580a249b26c8c5ab241635348b286270df9363e21193fe9b1710bc345825f232d361e8a881eb0142048a6bec40b02621b341ad4d7384b649a24ecc59d13b135be06293789abf031c0954d598ec2482a6a8cda31b4215da007c09d006a003a3bcc4270ef135362d584310e75304e0b1842907052dbe0fe87b496330f7c1e7823305c92bfe180830501423f62515c58d03d5287e339872093a3012c170824a939f00cc2f4920f0c2217a49378033107220dc8d8921f08c214bc48d46858ca61a12499c0310bd6483a47bc05b274922de8d891eb2665209e2f28826911b011c04c41dd80da03dc0d7817e83af4cd495284d883ab07540eb81dc90cf144437d47e78c521a323d8c71b0eb1170619d822e8b6f135419d8b7488bb48d412a418786ca095a047c3bb0565020e22e808300e21ec46a84083830e00240e98867010616dc25b85c10f69020e433808f0106002425680ef020e22dc036806f111a390c6ce8e0d0c261f9a45bc06b03a6273c3da488d80da01bc30881d30f6a121c47b8e3f0fce3822433c08f030e020c6b78e9501de041c6d2806f00d601b47258dcd1c2618743f3c09d03e248da35cc0690fcd15ae0349174846318740348695249a0952047c23108ba023c327445d830e002425a85b687b700fc2fa921a8463002435c80090bee08c432341878012061c4468009030e304c004845d0ad6219c45b8aff05e60f6a45bce43091212b471f4867895a24ca1edc009116e11742b58aff030e020c0ea81d1095a287c1ed84891c86016c8fa86430f7a06148f5819b034e37a473088670276495475083331c5617c411743db9c7e0f941ed83010c86274495b80731455274673b81d103a6370425f89d116312bfe74e848916dd28ae71f8e8715fe382250fc4ad096a4a1a4d1c01f249515ae0c3856b001124be108820b132d244e10289a2916f1ae400447e78c3a4a9a35cc011096a041a2b8c1a3143d15ae311932e8a8b0a9c99d4187830e12d400441dd843e012c0144187830e00240ee845c87c3187442e41dd83ba3a5424a84ad1ced07762478489095a39fa0c3c10700ee357a041c00904ea4ec40c387e70d721e04083807d04ea4ec40c386b90c061e040838011048e0b4445b8249069a1f9c03a807900aa0f942b583db0ae20a6c74a8df11b4a384c6e6802f0312020c1f08545060a3b042948ec905ea0772041c09d1d2a180c25f8ec1095a02c4497876b01051ae614d828d1c61061e9d8818704ea16dc6b78781051e35621f0c655276209d41f085710fce22dc14d828d1d2a3734718805d0c061e040838da5003e0044016809d24820924123834f05a21ae49a182ef01b21e3c3b5846c916f0a6c96e488d8c4a4cba3c0c04b111915161f283db268644643c044818d3a348a0c3cd63011a358c038806f00d60f6c0c383d3087e35cc6a684811226151445b84bf1ca60a1c76045458a8a399a240cd6300e215ac0358d7307b60f9403782ff030e0f84240838304ea15c40e9935f0c4214a45158e051b7a38ec7308b0d1cd928ae2b584811ac601c42b8827526be188429481d30f6a0f6c0c383d3087e01ac6a6806f145609fc6dc4d7387b6061c1e9843f1a9a19541ed81d31ac601ac1f2806f05fe01c4240856b0ae21a440c6861f0a521ed46b1806f00d6244c2568071030e28ac7338e61090e3972515cd6300e201bc24081d3116e35cc23581f10322270a446c60305c2091a2bac5750406082c4644575a78e2302240c27503aa075c0368107008228ac2ba943304424ca401484530902074c0db888c8aeb01b408380410aea08c4a1648ed91ca22c410888ec9ae709fc70048b784fe390a2a2c299050638ea0c3c2750ad615c40e98187038206d46b988b704421e0499485230a8a46fc44645458bee151245bc187036a070413a856b0ae235f445b85f722864d9245bcd731afa114c45b94329afb35cc0c382751afa0244118935e9afb061c0e081d30f6a12b43cf4d73811a061a6adc4bf2735326e60d8c9b0d0632b2586c2f7097e4dac58c418784ea061c6b1806f00da3804141864f1c2528ae170921893a3)) (q (ReplayFast.packedGroup 6 0x83c4e64999933226d41078a50a89f299c52cc20f139126f64de820f14b151364f4853317f54c7629e931c933308141048998a05f084c444489984162262709ce13205d4a8e11092a2a5070474941544b8aea239410888b0a8930844599544780f6470aa22c6310bc150c6a178f4328623d72a21c5c5238515b62b6855f09dd51061eb83cd06b150e610f94388b1f163c391543f8a9613b2195c4c9065537a60e98de89d073a0c14b829b1cd150ee22b85dd0ba61be428f542985e650a2a17d42f21d21224881543984460b92a19d42f1e8650c62438f50a85f123c24a90dea85b1984041528389964a0aa15c5f90bfa0d62a14c6170645509e2be857b19a9508e3738cdaa83b507450885331999507629c852d14253cee699852d1a4d1b1e20586c70e453cae1b38b809d3b3a7479d828305323caa79dce9d1e6609fc79d537d818600a2195c32b26f905563018154a5070cac941541b840a505e1058ac2a7a72ccc1088a6689bf4f4c299853d19f1136e26f84daa08337c4218848303f524be497820b04222942817c8e3040a22fa709c20b042222ba497c92f160529c60248e12925f08145384913925e244c49789bf041e296a497c213125d244e10489129e33010c7098098869304b4029434586920d120efc70b0652077a149d041205e3c6413e8295052540be820829d050e0a4a78ccf19051240ba820d041282e09e41488292a82f420413d8f3aa083410481a82851e415026a04941704fa0a5479854179e3e0a248195409a0c23d7413d909ca7974f2c51c852d146133de29c853d19ed1bc68c086f107d5428617a82f121414ff62e885c50da128ae0638a2a9133082444c53f3850602f29f2c02d2371175e20481d10bae38041964cd399a614dc65d53d3947214c45104e2fa28638ba9e5c5330a7234729e3c53319b5167e2ee85d30df907ce2cf815303e519ae218866aa77f2bb41008a3ea5d72c4c10089e6a313462438b4ffd864e4eea595d2730efa07921bbc3eb06ee0bfa0a4c149165538a62fb919a9c2f181c36947d98b1207aa397c6070db105260a48e168197032c09381e48cd7074c38591810cd502561dc8239012a0aca1b9c4190dce1cbc3ec837294c709ac70280790385073e0e681cf14c517fe2ff86d8819b163409380cc85f7057417d4c1d85824baa56cc3b1088d28b62d48e28935710347fe47cf8f9e28b44d547cf82122b6238ec7cf258e49cc6ca877d24790fbe3e792c70e390cfe1f7833e819b03340f34c1198220e4460e46b38c5a1aca9ddc2c107e60f2a319c6930c65287e2078a1ea76b103c1f553a5881e1d829cdc46500a54e062129342a677338c99d8caea6eb096c213919690fb106439786e7029a21f292fd25f195d4dae3ac90f6a45f107c917472f8b3a1cba56cc10d15b13ab675686649a73087c11082b49a1f343c69c8c5e819f08d406782e69a1f343c62c8c438cf2310a687c67b1a1d46162119184a6d30534735535b8c264cda9a4c42326871004222533b872231fa3b6c44f0ed94cce37d8632a6531e9c5d246678856199a98dc6230bc134e66898d389fb310a47ec4a2d8212043c51642f984b61de418183df05f11db6034876d01794c1e9838778a617093406982fea60f0f7c6b953058c36095217dc32f1ae5029617d80a4a5e30ebc22352eb882a19ec2ce87d4a5cb058c97252dd805649c2962d20b1a9a454c0c64e6b88321b9c43e89d89827502c0b18e6b18254b06301804504914ade2fe82e6a54f1064898528780a24efa942c5f90da549d60258804a4db01349065269995e34f492fc6e71a5137b60c181c28d131a246f652558c561a32926c5eb045d04f6008813ca497010c159523f88161b342c38722a47b161425c856d09e548ee8f7804506ad14ee29d8a3e9c5738ac671523587fe493a79ccd830d4635d25a3c2871e7105260a68149168d48ce2eb85cf0df90906120835ca43301e418142f98e620be2908c22304420c028fbc5a70e7d47be1ab9143048d474630186748e5f1b9c39751bf8e1e4b1217cc2f9070946f62fb91758c9245462e78674a29305c40b680289d5321bc03c82fe865b1c34196486f860a0bfc31582708e4321bc67146b18b0a47ba052c0a527c919ae2c587210cd63aa2328c6b10ca21b428a1c3570c0e0d6a6f4c3291bd1155e301919a8a0f13042ab85069d833b0467146e586521b9288cc6fd1be140b621181fc9fb316a40ba81fe9e2718b437c4ed38c5e1be2764c423230539ae735838685273cac78b82931e653b162b7856109d93b063a58d3c9d7b16ac8bb4e778c3e39da756c8451075099e0b382669d531c246a6920b0b56189c2d04ea18ba617643464e9d852e0a6c14090809d331d642234e9583f601cc0fe4e91880e04cc06581e49d0f45644ec4e839ac20a646b84e7fa452192473bc6210e7d39b61ef82e29cd718bc03a826e9ccf188437c4e618c421bf42e486489a1f1a0c6874d138cfa344a72ed0831e720a4481d4e5380da05fa727c06f04e1392e30f868e9c8f0af415a806f24bd1b960ba83868a7733ec29d8d208dc31b84372876526d137d69da91bd04d601e4292486f9bea34ea334c5ab086221ba333c6f30e7d16e633485b90ccd1d2e3a58d3485d7101c17583569c8708cc17345a1a2ee051208cc5a11e2504560dc81fa800b046400281149c7f) (ReplayFast.packedGroup 6 0x121c7058e411cbe0d9472083e70e1a0f74385887706021bd4744449fa8d20f8c1ee83831cc639147078e79100217a434a8837093e18f235ec4e70da1127e38686a90d3e3a9c92d8e9e82b3067423b947705560a8413a83d507ba1c24385849f28d2365c0ac86bd1cc639147078e79100217a434a88370c7a1aa475387a1887e1d7235ec4870fc105662b4856f0a5201141ea83e30c124fec94c84cd09ca0d6c12589ab02b239cc72c8e1f1bf61e84775415987aa0f8c1ad946907ba0e0c35e8e3d1c0e398c6f18e7106de140c07a815918ce042455946bda8d21af47018e451bc2395c1b485030672319a35ec3670d7a38746ed8e0f0bce0ce4356885925751af640087c10f5a1af42818dbf9d461e846f546bd86ce1c2493d8cab18ce1ba435e8df89b2f15a42b7852928d20f8c1ee8383290a51947498e631c8a383c752836509fa32a2489c2f318351f867058e411cbe20041b287e0893f01c49a782a107c60f74155819d070611dc13a809701da03bc8ed860b093d2386489875ba77e2d2a24fc3d507ba10fc384870b0eb6127c9868a4519620e5c674449f8e121c2c1ea83dd087e1d6c2b081eb1c7a36fc6cb930d093e4dda0cec19d23ce51dc0ce848300da11dc15582a12902523c248934f11c1523e1f183dd070a39247328eb506ce32c434f93511d6123861f383dd06020f8c1c28e8d1c82397c74483670d3e2382a40c2a107ba06741f182ab09060e14a40548b8e121c2c3ad930d2397301c630830d19d1368e1b386f585e630820cec2a107ba0aaca3b847704ea368c0ce946f0ad215bc8e5851f0dea52061ea8561095e10fc0f587090e16025ca46875b122634dc7158e74a397368c0ce93fb09ca522a0cec06d07aa0f741f19485036e1454a468385087e472ca4084871cc63914752819d1bd552061ea83dd087e0f8c1c28e8d1c82397c6f3819d86ce06726d1c3dd07c6368c1c29481036e05f4a46c56907ba03b40fe548b808a0f9c1ea83e30c124a641ad824b29130324a43c4ad05d152061f183dd070a51a41f383d5290a51947318e451d4a0d9c25684af087e3a6c1748d9f086a0b645e85465891639247328eb528ca01a404485e50d4a21026d1d481290a368ca375485a90a121c2458e7ca90b3a4c2488e789b470f9c1ee8627060252141f383dd06020f54243848b1c9239947588e7d05e612b42579465087e0ba46d1843505b22edaa42ce451d3e520e34f82f318c152060db854aa8e710d46e8483b8bca179ca2f87c7895a3b52190c3210f8e1f2c34a883b017a18f42f38e56a61b1aa434f8ee888ef51dc15582a1055e09d43858e691c9a520474b80690c3a4c34a42836306ce3b2ca4186271d8647d43e188090df613dc23b84bf28e5520e386870b28de520c38054859cd20f541ee9485087e10d464754859c9a3a5c1f383dd07c60e14a42862706023b0c1798e6907aa0f7421f843518615216386870b28de1bdca41ce810a2a1214755530d855e0a8472694811d2e0aac73482751c2a20c41b287c10fca4c347345481855e0a8472682ab290652047268e691c2a0d941f183dd07060f9ca43836d06025212a43ce4d1cd238541b283e307ba0e0c1f39488a9070abc1508e4d055639a41f383dd07c6120c765838506ce520ca43948985fe521673483d507ba5212a43d483055e0a8472682ab1cd2120c765836707c60f741c283e707aa0db41809485887e10d460b5483855e0a84726948185e60bc4761836d1b9d51fe3168360a8fb15a41ee8820a8f710d461254799cc601a471e547781da15a41ee8b6ea8eb18a434b419d886a0674502547381da373aa38c6270d2d51be387870d043e114430485e0a6ff12b476853098e1e1c2c9848e5f259e1f9c737530988a61c3c386821f26121784305862926fe47fc744546d9da24b3c74253098c06181ca3586131ca2395c3529308a8d7218499c8ed4a8d318443098e44a8cf1c2c3495465895a3aba35cc2f30d71518e74b8e81091235c2a2fc5e90bce3a2aa2ec61d04ee371441983da88bb0a0c034845ca4370b5c90d5275a4ea121c2458f84a4eb3e0c2488f8aa44b17a4243926e9eb7133c2f886c290ab13e430c86e888bb184c22e482183f61ed22dfc5f5244909e61a7927483af09e40eb453fa77213ec2df853f0d86215441044f580da010c27a4719a8ba517c7ad45198a321c62a30cdc508da1e1c3df4e5d9cba0a1413c8f28a8bf439c249910ca8bb51747b3848921e15176242848d1e9d516e07a800ea07f00b481f524780b640fe140808490bf187492348478072211c42f485790ae08ba81ed03d090a40fa3ecc4030fb148969128462827b006c09e545981920b9aa2bc03f27ae46a68d484629ec73d7c7b387131ec528b62118a2ca2cf160c2da91af22cd4da61939368a8a70edc8c19451888e10943ac540f8802499223dc62308f51b2633786c90e451fbe38382c10fde373293fcdb90d8249fa9d5c26d04d61714a0752e58486091400885c504e148461d892e48e971d343a54933852a24ca237c03108dd07ce20b81f285f70ecc17d4e35823e38d208cc41b0231170601d85c08a3701ec28d50f987ca020c33083d305d11eee03487ba95ff484457f47d588321f52535c40d21f129460a393aa90b701cc42d415980d20562445ca511162083c4454a51840a082444349b594d6))) (q (q (ReplayFast.packedGroup 6 0x9d438783e707ba1c2c740803315660bfc6e786970c16359a559c08b055a05646b88e81006625342858e4d04ea368c41d87c3251e491a41dc05b0e1e1c2c5598ecb0c36095499b82ef0d2e18a474b883b10161dfc923483b90be4b5475581b91075368e4a6850b01160ab40ac8d711c9a016c13a8e1501d6369c81f87750d2a2acc95f8eca95671c3c386870b0c4e21dc34b836305de09424a6c50b01160ab40ac8d711c9a016c13a8ec323ea1f0c947894d1d0225b60199246929b393402d8ec323ea1f0c4a2d28f207e127a49dc34d1b2920ee27b80730e160d8c37392c9149a066c6f946ff80e600b40178da70dfe37ca285c08b055a05646b88e4d07ce0f742858e8128c6124c75587e306023b0c1798e4d07ba0f8c8f38da11c2a0e34765836f18411f8e38783e707ba1c2c314836d05fe1a5a285c08b055a05646b883e707aa15849fd87e310763a5c2468eab0372139425784ad1be6369c0f68ebf05d20b640cd850a90b31a6c447483ba8de022c1568e4d02b235c405586291b2a3b0c1a68df3005e066c32147e3a8de1824228808b055a39340ac8d710e1e0f9c2b983e90ad20f742b083e3043e38543f18e9701561acc3148d95071a3b2c1808ec3069a0ee41b782f31be606244f747e3a7f60ab40ac8d7104ea0f9c38683d50e16123475584af095a13941748df3231636540c492790756190c76588771d8502ae055849f895e369a055c3e707aa02aca434477834e021a0b5c70d0e161bdc37c84f706c6368a088ce9702b209d4042808128c612340d093fb12da3aaa045c08b02b20aea045c1110116127c0ac83d50ad20f741f1856f043e17f498d816b0c42187c1c284771076147c3d084410fc621645108c99072e32ea42cc70d07aa1c241f18541036638ba41dc7a10e121c2c64c8d031a0a33f467c87430dce3bc23f1d15f197511de1f183dd070a087c2fe931b08ee4fec3f18ab31d491f8e1f183dd070a0f5424687a108821f8c42c931109c60d6c4a2883b1bc224ec72b49459bf63bac49dc437067231d242cceb5107639223f1c3e707aa0f8c75d931109c612b4257835b05d2365223bc3e307ba0e141ea87e310b21e84220883b12c23a9a0b5c21f0bfa4c6c088808b093e0564387870d07ba0f8ca3785e1127639140b58477128a0e143f08ea4928b1c3438593be82d71c3438589450dee1be428a816b1bb63a4a4a2ce4507ba0f8c1c28ea506ce251249dc94d09124a9449d83e307ba0e143f0870b132a1c244c889890e861e8472d493b84ea0f9c1ee870b1cb249ec180893b1dc94a964a6848904ea1c3438586f70df213dc28a816b06c6368c7248ddb835a22aa6d1d34b10bd253613a870d0e16390430e894d1d1a1bdc37c84f70a2a0d8c23b92bb254a246a4a6c94d1c8104466ed808b093e056410f8d710bfa368ca3781109b4735741f383dd07c6188430f83851afe0c046d18d7882234c6c6b48d5d0e1e1c3438585e1275e35fc0888477277f145437b41118c3a01a413a870d0e161bdc08886f8a75f35744a6c3dd07c61b741b3838512994c6e387870d08a64c6a9bbc70f0ae60fa42b485611d1a39e422986b2a61b06b40d08deea31700b40178d88987f188c15d408b987e397ca37870b1bb639a4310861f1ce639bc3d08e750d42022a61fc159057605646b0918b1cc6122471e827507ce0f74385821f0bfa4c3430f83011cde1ae617986b9187e19e461d530d9c7a09d438783e70e1a0f7438585e124f60c04737893b85e624ec35c527b8e163a8249dc93b0cf226228c5c70f0e1a087c2298ddb1cd217f498d4ddb82b218d415d4dbf9c8212b47284d9780b6462a64dc70f0e161f9a633c495275d061e02d84530e1e1c34385821f28de17842f1860718ce326c0c387010a22365a0c3c1871c3d365e38685690e1615bc37c85229937319c386870b1c2a3b2c7408ec7032a1c0401980870a221ddc75591b11b55319e386870b18ce3b2c7408701092614447554c678e1a1c2c24b84951d1a39f44d5c5110e0125b62728df2820b179408246f59d56123c6b6449f87c60f741c1815907ce15a42b782bb033a127c30f8623060214a44b68e731cb2387c77283650de925b61ee83e3070625b44d58ab387ce0f741808e451b463a7a4d5c3e707ba0c0438589ab1c0639541b48503193526ae1b389ab0dea386a4d5c3670a0632a24b6c3e707ba0c041f183831c7a381c7318e6f12270dbc281891290770d9c41d49619d1e12246c1483b8e121c2c6478cb50e8e32da24fc21f07c60f741c18159057617f40ce870f0e1a51bc2f0845307c60f741c1849f0fc620ec42ccd7f1d4a1224746483b929a0d9c1b78e068fc7357472284891c811f861b3894c8f430f541ee87090e161e8224fc5690ade114c29483e307ba0e0c385894512c225b43738e731cb20d9470f447788ee35b474984891cf911de23b8d65091a39e223bc485092635a20cec70d0e16399a0acc27505420aaca3b8477033a05643f1849f07c60f741c185690e1615bc29086fa893f0e2c24f946f27f64a6427287e11cc639146df8e0e8fc30e2c24f84e5253220ec31383e307ba0e0c38586fb0a8251a4384870b0fc21a5441b863d0eb24c323f0c3d507c60d6c42c87e11c06378472b818b0672280242cce3d1cde51e48fa47e180d220c48fa8e1a893f0f8c1ee8383093e) (ReplayFast.packedGroup 6 0x139e6b083d507ba10fc24fc43512b10d56088808b054605640178d710c22019c41a84751afe13dc285400b81160a8c0ac802f1ae2026c6b285e90222184414f8d6104ea180c303823d047635eca358839236207d46a9800b08ea13dc1aa8d57106a142c6bf4355a36207d46a981b301ee0504266845a80171844033800b1aae13340d992608137022c14f83d507c6026a088c08b054605640178d71053e0f541f18487091635946b6809b82224fea017c46901160a7c151815907aa0f8c04d802f091a518c9fd8eab0223138c272835b129900be04582a3013601742348355005e202c3bf8111005a127a017c09b01160a8c1aa946f0c5e0994131860b053e39a413a891b09ee00bc0d3877b129a1f94199922a86ab022c151809b053e01742348e8100660d54088c08b05460a7c0888e6886ab1dd490f83551d96139c76187a11cd20f541ee870b08823b3421b872719e1139e387870b24a90d56387870d0e1618bc28586f909ee096c48d86150d2e3b0a04dc08b04ea1c3c3868611091e026c228860924820d5428791ff26fd0d56045809b28de18bc132826304ea123c3088837243e246c27b883f251e00be02e8085005a00bc273814700020614257835489cf12bc6d988351b190d566c491f31b19026e247861100ba022c14f82750136397c1aa93590d5213ba1aac03327f1026e2478275013600cc1aa44b78a2a142a1aad2250343500441c409b8dfe3a2c04d8185035a06840ca8e7d1bce382c27391e08137123c308827506aa026c48d4355a68e202a04dc4f70dfe3a2c303808b091e184402e8275096e382c1c08e8d25aa39f43978d9b102620fc9478087005e379c1aa809a90271c3c38488611bb63a12397c48f0e1a1c2c016800123724a3c742883f23fe3a2475087cc87031c34385862f07021c0225bc4f70e1a1c2c41a84b71d191bfe247861101160a7c13a86ff267220fc9478001034e397a37fc275091e017401993f91025142e386870b096d13be3d08e74896f18bc37b408b82b209d4045850b096e35742778e41092a1bfc7229345107246c425b850b02b235742778e41092a022c13a86ff1c8a273c72489451cae07d46f0804d127613340df834d028203dc701805d107e4a3c0c78c6688fb013423e46ff892a1cbc72489451cae18cc72c8dc9107246c449d84cd0dfd18ce386870b0c651cbe22984950e1e15cc1f485690ac2087c3978e590d66180c3038e511cae1a949ce8daa90cf20e4322472f892a17a4019870d0e12183c3cb87f7107237848d8834d1276149c266872f1cad1bfe2b483dd1b5607d47248de1009a0d340df814101ee2082277c4b70116142c1f383d507ba51bc2778e450c520c0472a869f095a12bc1748d95076a472a277c4b70a1605646ae84af095a364c9f28e50896f09d40ac850b0c2612dc04586ff106e1a545598363243e20e44a28d7b0bce219c6b68da31ad23c4c24884ef1ac93c4e6bd8d6d23623c4ca378d65099e116a789c3e707ba18a41808d7905e630f276ac70d0e163c4a6d1c70b00d2122c959885f25c235fa433c50b02b212dc04582750c261bfc41b86951b4a353c55988671afe4a546ab8da31ad201a405e91f505de519c6bc4e17890e07d26d1c0730a264e141f383dd0e160c046bc82f318ca1b9c6294ab384a64aec17782f31ad2359c6bc486790ce0d8c1bf927d1aad219e386870b10ce21dc6b493d51af11bfe25b81590dfe3594045850b0c2609d44e8863d0bce25146bd49d18d4a12b46ba46ff82b212dc285861304ea17a4912863d1ad21a7c3f18d788c6718b428886f6896f022c4a2850b0c661a5441b8ab3091e09d425b86ff0f864a3c02d903f0e1e1c24a2f89d11b9236c46ed8ed493a3142c3198695106e09d4559848f00b6022c25b91fd0dfe1f0c947903f1012217c27b870b1b46385c37d8627075651b44e88dac9c2f1c3c384800d1b66376e17091d09b471c3c385868d02d63b9225bc50b0c661f0c9478695106e2acc247805b207e1bfc285808b04ea49bc2f384b7129924ee2f48495259913be25683e707aa15842b793fb095e13bc174893a956718cc34a88370a16184c0458275128a2acc3e384ad1b461a9431e4da387ce0f7474d87e30602520c7684ab3811625143198695106e142c309945f04ea2acc24a86409567517c13a8e790fc63a244b6c69f0c7918ce02d850b011609d43198495091e25b411983b511ee0bbc3858693291525b68fa894d1cf21f8c744494d9b2a20ee1f383d529111f1e2f285e70f8d18ce045870d0e1220ec2858633129a20fc947896d00b609d4045850b0c6620fc9478837243e47d46d28613266e0d8c47b82ef1d12370c55992951c1601cc6b38e7910be13dc9648085005e379a6b3c70f0e1651d2559ce890e1e1c2ca388e8c929b517c13a9424928b1c34384883a896f0d3c76a84b71b61217603991f290770d3c70b463384ea142c6d2805b23ea18cc41f928f207e20ec47b82ef28cd20ee6ea80eb1b5918ce13a805b23ea51bc285808b055a1bfc319862726fd18ce37f805b23ea51bc9bf86290c651bfe3528c1e8c6751bc47b82ef0e1618ca285c08b055a056413a821f1ae23934285894d15661144028946f0c1618a43138e971d96212c70a89450f8621746e786ff1075251602d894495672534285808b055a05646b88e4d00b6)) (q (ReplayFast.packedGroup 6 0x45c734400f808a022c00583e707aa026400784510b96174c12382491ade03bc174809b290a192c7558e97090a3a0204dc09907ba174c8c180ed01de0f5438583e3251a4c5c0e084590f62477c04d80f3090e398c6cf8deb05322f22079c56907ba07f42288dc31cbe382c0f8843511c9026e2b483dd03fa3b346f98e691c2a369c6e7843703e2076c52d400f87ce15cc00780ef093d003e005804501320614045870f07ce15cc38683d50ad20f742b083e30ade087c01480f3013603bc07680ab06663c6407f81b502ba48ec8a1886f05d2178453184ad290a003c7498eab1aa239f46e58e651c92187c8508039013a09fc10e876c801f11c47228d9f1b8e39e46f5821d00c21134268800e88e312146cd8dc31c82379c72f8035013a0874178827f0ed9022e045847100160114038809908a60f9c2b9821f01de03b4054802901564a0c9b340ab80160f9c1ea82430492180c174409ba51a4c5c07f408b813608ec0458e810476002c0558d988117026c24b84790536022a271d29d1c81022e229800b0e1e15cc1f485690ac2087c0458d990c124a1ca3793fb05a2044435983330c1618a426684e709de3ac477284e31dc21ab436188530d2a4a548f38e1a89df51bc305896d001636641688839106e210c34a84ef0b87194c34c866489df15a4229821f0ac21c3c2b983e90c121acc256800d1d5e4a548f38e1889cf36fc72a86530d323ab4082408b801639f42738e8b0116390497c807d267e0d8c9a784f70a223a24746860d12da1ab49cf408b849a184c02d87e31d1225b441b8695266e0d8c8f3808b1c160dbc74644e788a611a4005870f0ae60fa42b483dd0ac20f8c10f8607128a04443599377070a397c7958e4088f3026c229846900161c3c2b983e907aa15a41ee85610e160f8c10f85e30c6e179408886b31b7e11e4a2f93771d0a25143d883851cbe3a3c2208367086e2dea23cc00b07ba0f8c94393fb0f8e0d3c27183851cca3cac75a447181360d566b283098016056641d8d988137114c38783e70ae61c341f4856907ba158438583e3043e113404d85e9092a0d5408886b30bc2182c314815900aa01ec03b807108f2355c1c683091a9e35746bf8d7906de0bdc10e8c1b1832308c12c867f0dbe4c9a0acc09b092a087c1aa8111092211c46ae870d0e1e114c2f086290ad215842b983e90d6635fc6b6800b07ba0f8c8f38d57071a0dbc6bc8d5d07ce0f74180828302b111c610f870d0e1e114c2f086290222002c1f3857307c615bc022824705a211c4946931701fe00a48f6849f81da02a2238ceb101da372c724869f050601844474459a62e07041ad43558136124424a82a38c0e180c2e285e9089a0d8497a805500f601f40388d571aba35b46ba8d7b1a9e184c3f18d790ca60bdc15186331afd0a8e10e86ad06de170c3e2825884c7114c00583e70ae60f5410f80ef013202a417480292506090a04dc23b013635c403892f5001608ec04d8d7100e20114229821f02220924726825f843a0ccc04c8185089a0f9c2b983e30ade03b40778dcf1b4e02a403080291e3203cc07f8df3001e4a342688eaa8477087c2fe931a8137124c00583e707ba3aac3198ecb23ce385404d92f91c9a0dbc3f18ec306020a040acc2f316d1026e31983dd07c64a741c6408b8e1a1c2c31689aa805f4be4a1e933e8017022c94e802f0016022c15181591ad23a5c24b84951d26026c73c402f8016022c14f82a304ea00bc11d8e631d2e097c005823b01160a8c74b870f0e161a7c92a8e9e847b01640ca8c66847709d404582a3053e00bc10f81110c06181c13183550c6208f411d845928f9097e12f864488b31c3c2b0870b0ade478c275845908e21a9434f868d1da111660198e691d8e3aac22c93f70a4d11c601984711ce239949ce852688e34f6422cc18524c24c321aac263005e002c045829f054609d410f8e791cbe3a0431881110c063a143528645107e4a3c0008d55035a382c8f18e7c84c700bc005808b053e0a8c13a870f0e1a087c22886092482044474f8e631d2e1a7c04d8e930c8a06b49f4425f907e4a3c93341118e1e1c342299444805f002c0458159253a35a2005c08b053e0a8c0ac82750e1e1c341ea856907ba1c2c2b78469005e35c46b086110222002c6b68355106e487c1318d6508a21824a37924104be18bc6bc8d7f0a3e13e4910843f086a139a131c159005e002c6b681110ac215bc22c82630c0e35ec27593ee84c70564017808b054635c413a85e908e204441aa88392362113c387870d0e16087c24f8d7512ca34044b192410bc235e4131862f0ca6325c3708d7e893f1c3c38491d105c2352c01c93c288e30564017808b054635c4387870b0d3e49546bc4355a44a19144e88d648017044404582a302b200bc6b88611053e358413a870b013635942f4800b101220fc43093390c7e35d46bd86a90f62360a005c08b053e0f541ee843f043e1c34387800b02b2022c14f802f054635c4088809b1aca0d546ab84b71afe17a423884ef0bc2127c6b044ef9aca09d491288370bd218446b0844f07aa0f74385825f04c618ac6bc843f086a13bc8d0935c89df139c277895d192630d437186810ec913be3738683182d139e66f8683185511c66b082750e1e1c341ea83dd0e1613dc23884e70bc2097c21f8435248235e4618868319e1) (q (ReplayFast.packedGroup 6 0x4f22143c06900660a140b586271d8615ac6e782870eea11da143c695243e20c495d885f1c2a0d8c27b81b310b9062e7348e810d76002c387870d07aa15841f1856f043e0d6c2798df304920ce426a8019008a2dd42f08d710c5e0a14726406784b203cc0338eab093e019c0798259001600141b58e6907aa0f743a0843708822e0a033c25900160f541ee870b00ce17a42f2945f1cbe3a1414c87b108823a3c21b8b8680cf0014005856907ba062c41c88372362139c0338e8b08ba0d546bd406786120014005821f0c0e019c1438e8d08eb487c34a870f0e1a1c2c4828b950bc218bc3138e411d12492434180bc850f002ca018607000a1c3438486d1099a118449d803d0072354c0778d888317139c3088259000a11e432080678016500c303861104b20c24002870d0e12062c7398e5f1bc600f436884cd08c21fd490f82871b52142c70384f700ce11d2143c61108d2001400583dd0e160f8ca3c8e3d08ea0a2427b8d610df613941c1418b800a002c2b483dd053a0a1c0c583551ab9062e00594030c0e0014387870d0e12087c22c8d7f1aa636a431786d10a16355c2f085410316227223cc0051ce20a643204259861203cc002894504b23b1c775861128be0b7472b8479106e0a0c0b5863f0c4e3b84007869d1dd911e616e8e5700d21844386870b243e11d427b86f70c4e3b3c77042598c12251418480f3000a09647658e8d0c22517c22c8d7f001e3bc4354863b107246c470b92cd1bf613340df847d1d1a11646bf8033128a03cc765945f1c3e063c22c8d7f0536483a16ec70d0e1618bc1be86f884b318244a280f3000a1c342b0870b0ade003c16e84f304b2184423c86f70df213dc28a836306fa18547208de11c0607d403392a888f300140798609001e0b742b0856f128a13cc12c862f0c4e11e47208de11cb6395426a848088f318244a2800501e6003c16e85610ade13cc12c870b0c2a0d8c37d84f710be200c40491b1107e11e230ac945001e185400287bd0d2a46c441b8479a3a611e230ac283257509663858e811be607d426a87f50d2a487c30a860b0c5e189c7268ec300d2217c92484f704b21bea30ac70d0e161bdc37c84f706fa217c72642dd81e600140058471069a06fc3be85e30b8a180c1e0837f06fa045c16e8d711c9a0a040b542dd8c221c2c38686f709ee11a416e8475101220fc31d8f390c2a39443518e5a8c2b0a240b54609861203cc234800500161c342b485610e1615bc7558e7d1d6a18444a284eb1d6618246f784710b8a1bdc92b86f88c1311a4386856f0e1615a492c8e4900d207d426a87f50d2a487c924885f09ee4b6437d8eb104b30d8c12c86830cfa34922ddd2591c9113be5c98b8b0d822dca22dc5e90c7620e48d8845a89cf3acc04dc6070135127e7418459800a002c2b483dd06ab13944104309801e0d54079845906123aac76180f31d02127c75f870f0e16139c92a8e4c89cf1a9c079800b17561a9c002870904fe39a44a28cff0e263b1a24fc00500161c3c384878123a2369c168803909ce488c3fc849f0f0e393423682d31b9d139e002800b07aa0f742f88ec7128a39a422084370b7638542728e83170d127e034800b0f02369c00287f50ffe487c3bf8835207e38542728d70861311641aa8619000a002c2738eb11d1217a424f8ed10f0236b401c86a90611127e2f48619000a002c351863b107220dc90f88351c36139424f8d7889cf1864002870f0e161a4c34682ef0c56139c41b84ef1c8217a4354863a89df00148e944e7800a487c41a869527e6002c7248e0309ca3574354829b17551396022928c893f46c422ec033244511661aa80f3000a1c3c3858ecd1dd23a3c2f484591dbe1a94349868d05de18ac22e8e5a88b317a4002800b0e1e1c24385878123a236d4168803924461fd43fc86950f0e11b46ec82d30d26396c17793f286ab116434f835488f33bb47478e171bf911c602693e688b303cc00780050e163b3439386a11a010dae0078ecc86ab001467e4309a732488a04dc00b0e1a1c24a01809a83233b84a018df6822f0f9c1ea8d768157133c27c8d1c81373b14368400581e60012045c05b0d360a04447400f8e121c2c3ac40058136003c045800b28c635c474b8d99250e4fec24682d10666133437a84af09ca369c6f9918b03b6066c05a80050f321e2204dc00f0136123c24383548137022c0078d69092a0c2473c400f801e011407780aa801f0f74007806b0ad201b40ff806f0116002c1f383d5022e03bc0c8809b090e0dac22c94871b3111661ee83e705fe39046e182f1050636121b5c00b02b2382a04dc08b001e01ac037806d022e002c077801f0136193c70a409b83220f742b481ff0e1e1c342b7821f013639346dd85fd0bc2188430f85291cb2356c72a409b83220f741f382ff0e1e1c342b483e30ade087c04d8dcf0bfa1784310861f071a14a46eb89131ba9026e0f882f103220f741f382ff0ad207fc4dc800b07ba15a40ff8b010ac20f540f58a5504fe0dac6d3809b03b60d346f9436b8e160f742b481ff164a1c3c38683e30ade087c2fe85e10c420e342948b17163a2c341b5887c832315841ea81eb07ba0f9c17f856903fe002c6e38e451c1e367c17881f114aa26e458081db03220a0c6f58e6327c63a5a08bc08d001d03ce005864e8137385472683dd07c6) (ReplayFast.packedGroup 6 0x3ce318862d1caa365c772407f80fe001c31a8001000a002c741810b0c26183c352818b2362191441f928f01e639947248eb5047a473c708418b8c6a01fc741800510cd042e31a807f1d060004002810b236220e4287410b8c6a01fc74180010bca0014387870b0d4a18fc41f928f01e61f9c75840f3800a36ac3c8800b1cbe399473887f32806378a042c00528ed001e00086610016001c042804500e203b408b82632886091a042c0070c1a000434c85e5000a02146b2829b0c7e20dc34a84e305e623da042c0070c1a000434c85e5000a002c42380f3010a352c13c8d7b27321834002800b03ea354c23882a3099e116a042c0050bca211c33b8661001600cc14d92cf107220fc8d8928f010a001400583e707aa0ba46de8db103ea36241a6877c81e7000400285e5108e18d474192cf107246c407988651a9503ce00286351d064b3c41b8849000e183400086990ca6002c1f383dd0216062c34280f30d0d062e17782f312523572085c00b000a4b3c0198677000e20fc947808481e719dc341929d06022daa042c3e707ba03ac9238085060a015c4948dba800f00042f28067000a39e44238d9f000e4b3c41f928f01de35a401980eb010a015c6e3409b80ce39e400284491d4607d40c58dea800f019c00080050bca39e44238d9f053603bc6b4400180ce026c73c8e9b001600046b4815505a21e046cf803901e63a5c00293c30ff21e1c23680ed1b8d000600587811b3e00e40798e97000a1c3c385829b00024b3c74f92551c8a4f0c91c9246800317a400587811b3e00e40028839107e46c43b5928f03261184000808505a213340c2800700b202b470781d9021649b46f5409b800a002c387870d043e114c11d809b1d023afc3c086031b4e04442f080391c9a182c3148ec305e606646b8804500e2097c12441998502016c9d9409b8e1e1c2c3f3809a8323149c8cf92128137026c94e80050ad20f74141829b1aba03b45b7409b813606420c9c00500164c9401593c28323001400583e707ba087c7428e890c06044472080ab86020bcc5b5409b88a60014387857307d215a42b0821f013651b4967860302221acc9848ee5128a3724770409b906e1a5441c91b108a60014005870f0ae60fa42b48561043e026c76887810c0636b408886b30072395477292951c36479c75887f30a4e064204dc00500161a7c5c7406780ce14ac04d81930c2202ac033852b000a002c38685610e121c2c2b7821f09d6517c0d18e8b0c8220dc41e921f0fca4cd4705819909a6379c12b8d6509de4b5448d8333069a3a3427b852f1cbe11d41d185c525590666295856f0ac213ac0cc41a3832602ac03389cf0a5615bc2b084eb0c2200140d184cf09a235ec6fc82572426387441b921f2669068e033852b0ade158427580ab0333002c5ce41938156019c29580f3000a002c2b0856f1d02064c2758ec7099e2e2a0c9c0670a56026a055c0670a5603cc002800b0e1a1c2405581931d0235c402e81990c0e500c7628df30db215c40d184d1069e071c40f8e691d960a148e78e4c833303cc0c98e8100ce14ac00285610ade13ac9f78ec6832702ac0c9829b1ac9064e07980670a5602ac005870d0e123a0c0c9860728060d3c76286d88327019c295856f0ac213ac055800527de0a6c6bd40ab80ce14ac04d804500ce14ac079800500160f542b083e30ade13ac0558e811d8e064c0cc8e1504ae0d6c12482430c06045a12bc04507aa15840d7920d01de07aa0ccce69099e17c4295846907aa15a41ee856f028e13ec0cc85210a7e0e6421f8ccc832717c4002818b1be60de43fd88230326385427d87ec8327011400593dc8157019c002800b07ce0f74308945f01563a2c12c93351c3a064c12b82831cad064e055819284b3001440191b106f237e40c58193853239c20c5c00b08e20d3430181170ef902ae055800507ce0f7438580ed01de0bfc34982831b2636ec6d78e548157019c308852b0ade158427580050016062c0559335100e1eb40c984cf09a63a346f386ad10aa0d8c1b48e4f1cbe1714238419389f615a4234852b0ade147c68e40ab8ad211a4033852b0ade1584275818b0a3e002c1f383dd0156095c70f84f90325095e037837b01da21bc70241938e1234c468e86c1099e134c63e834d1bcd02ae033852b0ade1584275818b053215a4234852b0ade147c73980ab1cbd062e033932b0c2200140c98257099e062a12bc2991cbd064e00591cf26560a64703418b83264ee2033c00506120964033818b050e39f473282991cca3ad42f3861108d21c342b4870b0ade4ce441c883723621a5490f8e1708ba37bc6b685bb00d2200412b885f1c220d8c27b81dc867312ec2ac42878316019c18480050e061c24385828719f6341468187410bce1844227857d0b2e16d4415882d22b221b43958729078a0f2420d87170d32194c413883710921a1c25d85590d5e259c3b242878316096418480f3000a002c1ea856907ba110c1438e7310422e4425b84e51d390a1e002800b0e121c2c5c88d051a0632ec14e8747000a002c2b483dd06aa360a0c5c30901e63b2c75580050e1a15a41ee870b0316171437b85151041062e18480f31d9609647558e8100ce0014005870f0e1a087c0c582870c5e178424f8904850f39a4002800b07ba0f8c72682871ae2139470a8383093e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17642e98027003e025c07681c7224a01fc34691290b56169c0bd90230f72140c47440d98296019c01782750432114433b80ed01b20abc1548303043a3f047bf8faf1f6a078c03491f0843b19dc25f90a1124d03660178219012e019c2288f8f21d23f3c01c8063013a12fc17a889f12de036410792f2834b17642e5870907aa0f9c00082e30ce9052e2588067090e069401782190bb2174c013801f08a20874876868d0b561ccc2d3809721e205ec354901511e225f40a588a6843b114434f80ed1f8212fc4b941af91162372033c02f0432114c22890df00ce424415082a920aa440c01f81af0f661e1c07680ef1f963e2c16a846c835f114c0d740f381e637120d7c9df01de3e2a0bcd455063d019e2298067038e440a033c45300ce415410c80ed01de3f2c7c58da501e720cc4ef406788a600bc13a82190bb2174c013801f05560abc86491030c26025c07680ef00ce3f2c7c5869f0d520274883910d246e07bc079868d0d2205e421582f880cf03b4a398fca805f174c2e5864d005e000400c801f0432174c2e5845308a21e7c9e08067035e43a48438283021506be10c8019003e114403380ed01de00bc00085cb0ba6114c3cf93c10132091c1248d6f066606142258487213a3e3c7e7821d00d218740d7827f21a206d4224834d2046449c7f984d528b506be7e7809d116a48dc0ed87b9035e3fca033c019005e000400f85cb0ba61144229879f2782086404c8247049235bc88190910506184c45a80ef01da3e2c7e581db013a3fb491b81af01e500be2e985cb08a600bc033864d2205019e229802f20aa114486f803f0032007c10c8099030a174c07780ed1f163f2c16a89df013a1ebc3d986950f0e3694056909103b609c41378fed06c60bbc0d7930f203900be2e985cb0c9a006400f8219013206142e9845308a203bc076802f00ce121c93a90491f8200dc04e82d513be1ebc3d986950f0e369405690870f3609c413781af06c60bbc987901480cf174c00f845121d241847c78fcf007e027416a81e328ba1ecc84e87870f9609c413780ad28160bbc71388da805f086400c801f08a203b407780990ba6098c8308f8f04ee0a2c84e90d104e209bc0da940b07620bbc017944b00cd0a1e229845104f2121c93a82d921d509e683082d72245098e243828f2091097e2e985cb0c99086622884530432071c12cd42f091a125c24990e084af12142458f44848700fc2df423d88d625ba10cc45108a6174c2e582192866191c7ae42198b96174c229823d090a086211ec5cb0ba611447a184531e82122c3238f44847712447a942198922191c7a942178ba617740b2911883eb10b40fe41a588a206920e3c5d30b96191a0d2ce7d1cf645da0d1c4d508c5068610482051359067e5908c590416081461791ab153d06661b382f304a5064e2f9803f10ae3d6a0c5c7cf16ed053e037931482171844022818b01de03b47c28fc1029e421c08590bf086a064c0aa8243048e43ac2e282d91c9e0ea45af410b80de3f0423493dd265640549b990ef0a4a07c4085419385a2011403780991f8202741c78435032640549b981f1160610049aa92651c09064e21a804500de02640c284f51fd21e6c01a80ad0f121dac3f287c9074e0e9418f833306c60bbc9d5414f813a01141788da5246e1efc0f887cb202a117c9ee90eb217e4c9421a814e83170aac85f82a1210e01140768fc1086a0bc46d28dd10f7e1f0434f86a90d4a1f2c3f290ed21e243ac18f860316c20b44877824b06ce0ccc1d0418786661b4a0acc3fb0cc615f438b4117834a0e8a085c503160d03ce80e81f11f9502ae4978b648137111c21f84050eb102162ba88ec80ff1cd43464067830a3f3c04e87b92046017c06b87930f56085c10c81db086a3fcc0dd90d0805f01bc7e7827500ce0264021802f079a0792033cf8f04ea4de4048806714d6090c830828b21a24c540da8ff30b7a408a033c27507a20b140f28b2b0376418414590d0805f01bc7c78fcf04ea011402190611fe6079414585bd07a24344811837b10dd002e5d28d350c7233ea003c03f08c100060058159000100161778d668003019c0008661000e001401780851ae100be11d8d69022e067a002c0070002019c002800b005e39e474b844d0bda17f403f93e3128a37ac75181f50fea1924305861f0c42189474f8ea51c8a194c356821d0ec901fe033800b07ba0f8c731807f0c4218947528e45070a0a14795407f80ce398c2fe800100161c3c386870b043e178414b890b0d361a3474f402f800e00bc11d8c9b1d86001400583e707ba4a740558e4c805f08ec140929d1c99001e0338007005e39e464d8e88805f001c000802f0d4a019c002800b0ac215bc03f809b1ad2398c22c8e930532191441c91b10fe637aca018ea309d6133c5cd409b8e1e1c2c04d407f8e1e1c2c03f809b810a1f9c6bc407f8002179403380051ad2026c8d888390c76183ca34932b1d4900be000806700161c24017807f01e62514751800f1d4e1c4c14d8bac81e7019c002800b1cc60a745c7407f8d4a0002017c00700020014005802f128a326c77086a50066179403f8e550342307a03fd2f906c60df4772860f0d5a18ec41b92d10dd213dc99f402f800e00042f2807f193618d4002800b07ba0f8c737829d01e6478c01783831c3639545be8369030d) (ReplayFast.packedGroup 6 0x172c124890f055e0be6838828320750a8e2008edd26850a5e200918483eb03940fa426fa3124c6210cc3d106f60bfa0d5c0e510dd021622a8451035608641ad80850b1a031c25c42199d420d3410c826f035617642e58675096a467404242198bb2172c1b541ab9d42086421291b703560a5c4c282f906b60d3401a852b07320c2415185b5105a264443681591245097e202939484330d6c4c2829711160d3414b81ab04323a843998731006a174c2e5845308ae191c2a18529037206dc1ad89850bb2174c2e5801909661a4491a80f104960bf415e8293074108662ec8ea10e661c2c01a85d322ee0f4c2a182190a9906ae14b8ea1084a0d3438580350bb2172c22a8451074a0e9c3ab86750b0a45dc1e984b901d610fc12f81bf03550e9e2c283a51d421c2c2ec85d322ee1a441e98ed6874b3a8401a85d90ba6172c2ee845108ae156c3998691074a0d5498f84470da606fc27943a59d4226142d58297111508663488ea10b4e00d422984571dae493c398821887470eeca1042979d421c2c1d2829687330e8c1cc898a874b3a843998878846308c43d7806687331d3c4c4434da3463a842ec85d3069a0e621adc35b1d410e8e3a7899087333a844c283990e1600d42298457289606bc2008425270210fc3988733037245dc29485850a850e8645a820511b50e662ec85d307a60f94041866105ca1a441e981d3130a172c00c944b035e4c7c3d3824886fb1d5c50f436b8b1619d21adc5d90ba60d321aac4250eae46da1a6c691064b03949c1430991e208144664263818e467413142f98afe15ec46242f5902216d216cc21111a109be0e9826e855f243c49f822912450aae2d3859e854716542cc88e6852f07442c69176850f16142794279915614cc4bf42178bb2174c2d58431270645940fd80e50d22085a137c70b1d79098e2ec85cb08aa11442c680c70972034433a425fa05a06ba11ec027003e0dfc96b421d88624ffa10cc1b90a51078e2c693ce838f115422886730192469a0d5c5cb0bba114422b858509e6514c36941a5876e111a0abc1af034a4d244438157119106960d781a5114608349a48952834b08441079349113505e6455820f1309055e10988c0829721b46dc40ad8a3a16d203fd1a30ce9017e1478277213900d64b5802f805e00d4298805f12fd00d602f897b047a00d202fc02f00be261429e88aa80bf01fc0178d8f130a14dc4bc88f51b3a081446840398846504a01ac1c708a2114c02f8219005e00d43cf803880ff00d44ac403988a2114c8708e790ba6172c00f801901da03bc7df8f830072026403f904704924f04842828305e2240498f88fc80ff114422985d3003e0a3c4ef82d512021ebc47c8695080236949328271210900e6229845101de3e0c87085d90ba609d401c904713be0b543d987cb064a0c7c34f82ef0d22439201cc097055600e403f405f806a00bc10c85cb08a6007c00c849100be026407680ef04ea3f347c680ad21260bc40a590570556432c0d5889b112a4d5491a824a82970b540bc81e2815b114c7c682a50542432c82b81ab05aa226c4488401087e0f64171405f88a600bc2488e9708a21e7c2e985cb003e006402f90cb015a09d4145827f20ae4f0484940ad88a600bc2488e9708a21e7c01a82190ba6172c00f8019015a415c07680971f9a240412493c1263e424c17888fc81e7108491640ad88a600bc248805f006a086405680f32125044ea0791cc81e7174c229801f01de025c7c6890104de0b549aa88f880bf00bc248821908a603b4077809700be3f32056c02f092200d410c8453015a1ecc3e580ef01da3e347e682d5283102b601784910432114c0f180ef1f1900e60d588aa806b10d410c80ef01da00bc056848b0072114401a8275012e03cc0d282a51f863e1c844809d0c3a48dc103820b114503ce13a80ef01da174c229845100fe3e047dd82af0552458c81e907f218a18746e28833253d00d601785d30b9600d4325807e806b006400f82190132061407780ed005e02b424580390b9611440d293dd262a3f0c7c390171fd6018c04e84fb03e203d40ed85bd006a055c825879d048e1dac9a640ad807208642e58453003e006422880ad013203bc07684351f063efc85e93dd262a404c7f381db0b7a411c124937911a102b6228803908a602b4870821904ea10d485e82ab054a411c842861301da03bc7df80f31f0502b601c845308a2069421a90bc807310d410c80ef01da00bc248848508a6052c0d28f8d1f9a00e404e805f04ea0aac152905721260b540f1806105e21ebc3d9878d0f0e035c10180ac80bf114c7c6809d0072172c225801f003202649ee9315203e3fbc089805f01ea076c2de879520ae1d8c12493791105069610c82b104bd052e24884850ba6172c22986472195042e2f7921a80ff114403f84850916430203fc45308a2432c24890bc805f071c017406785ae0f6a017c45100fe019c01782750432052c24390eb01de042c352828705ce247a0a5c14b00fe019c7e79123034a449425f869b12e5069603f912302963f3c22890e900ce00bc13a82190bb2174c34882ef01de3e3c0d2803905b2427430e9460834b09d415282a121a2418413c83db0f661f2c21a831e829703b410c40d9885a4ffa03fc21901de036422a84b108ae00bc33080830432052c0d2857700ce)) (q (ReplayFast.packedGroup 6 0xf8c1c28079070d01ae73a80011c7200146c182910e1e1c342b4856f00d601f403c8ea71c420224778852906d2140c5bf8c9504ca258424789a30bf63b32044c70d0e163b4a035c06b1de202240ccced51d4d02260358ef11cb639d40008e39000a360c148870f0e16187404487c3017a13641778e2100e6376417b94711dd1022672d861d00d63bc473a80011c7200146c1829100621c34385928f0ffa11bc75d80891dda4f5c3d78695017a136471080730a2a376438082f70c4e3ba2044c7090e161944955819d099a3a3c49d8ecc80d7396c02a8e75000238e40028d83052200c4387870b01121ef43e191eb10124f5c776819900e601ec6ec8ea700d615ac1ed8ee923ae0ae20ccce75000238e40028d83052200c472d805501121f0c9478e21032a0202035cd8325aa25849558eba800b39d40008e3907ce15a41ee83e30ade0a2c002806b00de01c40368dd905fe396c7538e2107060bc41b281991de214a42818c1a800b39d400281d707160e040008e3905160f541f1835b06b211041548b7888831c341ee870b07c60e141c18621277d0d6e000870d07aa1c241f1835a8717000471c870d0e120ccc19b92851dd90e060eb8005000238e473a828b07aa1c3438483e307020d6e2fc835b25090e060ce8ef11cea00041ea83e306b22de41548e5b06ce31a2129c0011c721c241998337066a3bb43c28dfc83af3b34002825307163a9c30881d71ce9094e77880011c7239d414583dd07c6094c72d82b5070a3caa129cecd1de2183c73a929d1d4e075e0008e390bd60a2c0eb91eb107218f491286a51d1e12b476f41d7800238e44ef818181de36d2002c0051cb64a7438685690e1615bc0c092590a3d060675d8ea7022e51f41c093411de1045e00c82210e1e1c3424584851d9a3a3c31285fb0bc1001675d80011c7239d414580051c42045c753939703ae1ef48f58252822f0f741f1824d07063b54710824d1d76000471c8e75051615a42b78ef10a4613f494882b514a1001612680011c7239d414583d507ba11041f180050f821eb408b84831de20e1430d836703020ad45c0418180321c3c38692910c4613dc37486ad1dda17e42f084351281045e73a8ebb000a1f043f287bd23d609340008e3905160f541ee844107ce3a9c08b81811dd20c04179947b04a7000471c84851d1e12bc2568db5045a3b7a0ccc0010e1a1c2c5b48e671c8d045e1268ebb1cea000471c856907ba0f8c2b78ef1070a147c1b381dd1bfa0cd408b4181800238e4145862702d6189c24584851d9a06047474005800238e4145870f0e1600147538069017a47d404482ef1dd251c47784005800238e414584831de2186c1b3819904a6001477443e98c4e05aa1edc3dd07c61b741c2921c829f000471c814f051639d20a7c275000238e414682771b06053c72d43c98ae6158425c4107858a1de421383eb1ae6020c0398661020e0b921d0c42523ed0d361ef83d106ad0ce614782d50f1509e613c9263151a080c5894309803202ec9be42d9803202fc97142aba83a0aaa0eac0190c061f32083c01903aa041a155cccf19ae14bc50a427984f208141058a8484f3294c1088b0e84c7098c529820f136d098e102820913350066131801905b2261211ec0e52815085e2ce8707098a15ec2da882b22b2205439587290a0a0f2419c41c78ebe287a0d7c0e5085a471a0abce210227140c7784085885a218a01ac597004702b46e6401f8b5207d200cc959010a0064200801f084a10fc01182171be216ac0fd823d0069008e00f80190802109421f89850226008c8d583bb0ed20c2418983a0803f044c4c2834d003d044e00c808524ba10dc0728113004746ac0d7401f930a055c8d581c70612044c49b8019080249941f4801f0046039c155831307420eec13c42ab8cf619f44bb42798ba6177437c80851f723f6c3f08fbc82af112c00c89852356055c3a083db10fe203c2da89852356222c13c85a9281a0aaa1f4c985126e11340f7820523560fa2226c8f5038f00649a481c70eb1112e00c89850af215f42bf80d1038e234a221c5ab02f10e662cb8dcc8227006420080850ba6044c21082c50f4e0e6470641138032174c00f8112886f10848cb43fb88021e9a1f4c8b101aa230a1f2c0c505c50aae229852b055505e63ab9204803346ac468801902f10aaea1d8278849303e41f5402fa5360a2c14782772101009e20d87ee8033009c1dd8985010a006421087a728420f4418280e51db100662e985cb0c8e009c1dd80970ba6172c00f8019057a0aec12593f52399009e4c2802715b200bc12489890e922652124c02715b2111c1db85d30b96192400f8271049100be04284250e7a0aac2128738804f009c0178917120a0c644b243d38afa0a4e7cc8158804f172c2e9864b130a46ac013830907420c641f488b8804f00642e5824707a61764013801f0bba008c0e9842307ca460c16792a324220cc41f5843d07f60a4c48588f9061e23f21fdc0ed036e4dc21f4c20511bd0f9621180850ba60394182937106060f44a03843e87b70f6c10788c311ae046445e43db915a227c08c8894869b165c1a643d387aa0f74384870b078b1d6422243a785ae3b7a086c581098a043493f43a5851a09dc1478f3287330ec49aa436b87ae460a1adc6bd06ad0d362ca8976855f0ffc9c942498032) (ReplayFast.packedGroup 6 0x396c92c80071d4e00dc75d848b0ad215bc037cef10a3e4d02035c48b000238e42f5827d00d201ac778879725424aca035c0011c7209f424583e8806f001c7538611000238e42f580050e1a1c2c01b806b05ba396c03784871d1e12b476f86a500e221dc1b18841257501c60008e391dbe0b5c1f383d505ca396c1ee8ee906020bcc5e0406f800a01ac16e8e5b006e000471c85eb000e3a9c0b586271d9e3ba2035c0071d4e01ac6c1848f000238e401b85eb24de123c0008e3900ba00c49fc406b9de200dc00283e707ba0704035806d00de0a941bd928d1c0a06ac940406f800e3a9c72d8005006e000471c806f00e23a3c07789031b6901c603681c1000238e42f592991dda37243dd883901ee47ac0438dfc80df396c01b80071d4e18440008e39090e3a3c94c84ad01de3b7c6da80ed05b61a946ec82f1064101ae77880071d4e000471c83e707aa15a41ee83e30ade3884294850300d6396c1c6884b06de121c74784ad05ca3b7c16b8bd480d7001c7538005054a01bc5c68099090e011c747403780020a3c71c4007800238e400380371d9a09f40354037800e053c6fe8275000238e41ea856107c615bc31191df1dda0d7c19d92511d1e13cc26a8c7a800f006403a8ef1000a1c3c38683dd07c6001c75d8071006e3b3431192df0bf64c449288e210a8a268c2f08dfd0562396c1c69291002e360c1b784670312150444b403780e2000471c85eb006e37f404387b3108a326c77484af1b6a000471c85eb095a3b7c16d85c2806f000471c8071000e3aec95e85c50c023b7c0448db5006e0b6c11683610f6637643c3846c811312bc0384087800238e401d870d0e1208bc2e0833324d63bb2038c0071d7601c404391e71c41021e2b483dd028e2082038ce8f000238e40388ecd092a360c9a88ee901de36d423f86311cb61a7c179833880e3000471c8e8f007e001c75d862325be38840388d8327b64cbc6ec8edf00ce01f63db928f283d01c63118e8f000e3aec00280011c720f542b083e30ade01c4158931723be37f41af8eed09e616da003c0751de215a41ee83e30ade14ac03e8e8f000e388429184fd267e396c1c6836f192a12442498ecd26ca360a003c07d00ea3bc400393df1d99001e0008e391d1e17d401f80050e1a1c24307849103221fdc9098eed1bfa20e41a880f7036246c445b8007009213342ff83c880fb0f9c1ee807d0c62188c3148e5b1d9a3ba404384971b060c04a4682f30d3e067a043c07500fa18c43118087000238e476685eb1cb63bc43cb80e9107220dc6c191eb0d2a0222043cef11cb614ac2b483dd07c615bc7108523071a13f41b78ca880fb14ac03a8ef1000238e42b4856f00fa3b342f580870f2e20dc34a81051c42148c94a933f1cb5041603a8ef100fa3b340008e390bd6021c3cb88370d2a20e48f580891b0600c441780e91cb608840888601074d03a60008e391de23b342f58797006220fc947805b0cbd022600280011c720bb472d8da513be37640748db4810f01d4778807d1d9a183c29580050ad215bc24b8d8300e24d3c256836123863ba476f8dd90a46041417688371cb61a5417b806104a901f6387870d0bf6268c8ed40758ad20f74241882100ea3b343198ebb0c5a1d9c387870d00e2268c6c185fb09263a3a03ac62d00ea11fc6c140758906388400286331d76000471c8031052a01640cb8497010e1dd434a82dd1daa396c1b1935a80d74a7472d40059cea00146c1806b00ea3b340448199000201f471c40899de201d4766806b000a360c73a80011c7202247538143057a4be20a1ce75000238e46c182911cb60ae479540898bd60a44018848f126649bc64c8395264101d673a80011c7200146c1829107aa0f8c03a8ebb035a022477881431dda0d6419b86ad18f224f48a78193091a396c7478ea70bf604420a1c01901123bc40028d831cea01d475d81ad000238e414880310e1e1c342fc81430bc24c6c3128ea70436396a0a1c0891de200146c18e7500ea3aec0d6806b000238e41108e5b06ce453c4a18335092637f48b08e8e811301ac0ce407580d601d40ce8ef080eb006473a838b00d60014000870f0e1a0f541f1835b06b231e4634893d06ce0da472d8e210c4a478c2f08ea70bf62582035c0051b0601ac7668075044202247538111000238e473a803105220d8c0bb81431dda18147478495267e15a41ee92c3104105de03a80891d4e18c40028d831cea06540d68e2123c63aea035c0750442022475381110c6201ac73a80011c7200146c1829100620f741f185f90bf63bb474793d70f6e1ff46d58ebb23f2478c1c34089803201d411080051cea000471c870f07ce1c341ea83e301123b3431285e10bf217ec2fb942b1dda258476f82e5066e0b5c5e34089800238e40028d831cea01f60d3893280eb0d8c73a80011c7200146c1829100620f7438583e31cb60e141c184831d4e4aec3de87c323d64a3c9eb846f1dda3aec1298515045e4c0c2f58ecc80d739d40008e39000a360c148803107ba1c2c1f1806b06c6022403a8e5b070605dc03d8ea725761ef43e191eb251e4f5c2378eed1d764c0c129924d1d9901d603580051b061c3c386856907ba01d4130807d04d23a9c4d181d71d9a123c5b741d79cea000471c80051b060a441ea83e30bf217eca158eed12c20cdc5b9408987ba))) (q (q (ReplayFast.packedGroup 6 0xce417682750c920e1c21d802e85db0ce417685d50b9a0e1c21d801720e60d443238d38870f1c2417bc2f7002d0ce6202844506720e1c3b985db0baa1094347841f04be08841c58939129e093c85c867d12e90e2e212841f0bb61754347894b044224d433d824f21710ce648682ed080a28ac4498338870f1dcc2ed85d5084a1a3c20f840514560bb44778931119626344a48387049e2424449820111490e1e12f822121721a0c4b8425f930e260c1c387410e92255c12f8992870f0e1c4c342e58bb6175417243878eaa260a19fc391064e0cfa1c1c955124a19ec4af42ed83a61c2417643819176232c33d88d480d750e49af806a86ff0834101888886f350b4a1c4369840623ca190c221044610b419043658b2e1cb21b0c98f0ea2261a1acc3591222249418d893086b30d6448a831512390d66186830f12a90ce647988a90402233a00bc0170672108c47940d58d0603542d24339930608148d588ce85bb0c9c013406f8582489a00bc01707aa1114007801680d7088410f806f00d638ca00bc0170446089420283eb0ac6020c33087230baa458c00b8223044a10141f581d305ba088410f8339286e0adc1a8c8b311b208144834339803a358a00bc01712410cde10f8221011f00bc012c2750baa17343244017802e263c3318986802f020c8c08017004a023c48689210632261a190c0e505fd00962018338802f17542e68321002e0ac43264017810646041ff8403064210f41a883591242005c0e0890d0442087c11482f9130616cc9b64017802e009409d88a9121a08a419b8221043e3f7c1418fe085f3088410f82f886b7088410f906b04ee42a21acc3ff12790d4604191810806025c19cc8a9119e083c4c143378212233a190c221043e0cd469c8320866b17542e68646811f088410f808e864300bc48642f7844608942009439285a0faa176c423080a4602161ce130586231a172c3250d22482a16ec1d10e1210448c042db8ebe46ca166c6cd22b50ae6182815705fd0a56339875885234be421b428d84ae3d0213ec59b04d311ac2614265885a03940fb4105820a1cea130c0dd003103a637786eb01d1075616282ff22fe075417142538b4e1cda126c097039508c6018827b00b635ac99b422d850247d2115c0a10092006210dc1fd03db0f340f541058c4e46cc32a810483bf01dc8ee41d78caa18a40744167883a1d0c898415d82ba059c18441518dfa077c37b4019803205420d6c019145906ae00c86c6833f006471d419d80321bc20ccc01914e1065e00c8f18832b00647164193803245220c8c0191c6d061e00c868883030064166417780321bb20b9c0191b0d05ae00c8afe82af00643e6414f803205ca0a2c0192391048e00c8122828700648f641178032216a089c01924a5044600c86c4820b00640a240e980321782014c019005102262e385c50b921cc497e925a810f131403ac58124fd01c613192eb151901be000828f05063892035c28f04ee393201bc18f0c8500160078004800f001c01b8c510cf2315a01bc6830cfa34ba003cd0d188219ec6844005800238e40038ea7006e3b34037814f1bfa01c474785f500ea3aec24283790fea487c0028e5b00d2217c95984f7010e3bc2002c005000e3a9c01b8ecd00de01d475d814f1bfa000471c80711d1e17d424283790fea487c0448d8309a215bc2b084ed240201ac9958e21022633d2044c0011c7209ec96a8e5b05ba3bc203ac06f000238e403a828d1b0501d601b8ecd000a01c4037814f04ea001c0008e390ac215bc0e082771cb6189403591df09e61522038c06f04ea00dc76680011c72494431282771cb501be03780371d9a001c75380050e1601c403a8ebb091a360c1588bb080eb00140038ea7006e3b340378075000238e41f383d50ac21c2c9888dfd095e36d417181ed05aa076c54a407592c20ac4327407180de00dc76680071d4e00140008e390ad215bc038862105ba06740438e5b06c60dfc30e92bb0a421ef403a91eb25d249442fb89611dbe08b40c04071806e3b340038ea7000a15a42b78ef10c3201c4035851f1cb6193c03ac0071d4e01a403780371d9a00140008e390e160ac46c18961006217ec98884af1bfa36d416a80750f5e1a5412a91f505de1a4c7744075800238e438687090b8208ac0c38eec80e33bc4038806f006e3b340038ea7000a01d471080891d7603a415382b11cb6360c4b09279266237f2074c071173d02267108ef107ba0f8c24681171b06396c1c682b106de2dfa03ac07100de2e7c01b8ecd000e3a9c00280011c720f9c1ea83e30562360c4b0848d1d7606e49899331095e3bb46fe835f1b6a0b8c19d82d5179501c603780371d9a001c7538005000238e427b80711cb6021c77884f90a061b9c03a8ebb1c424aec15881b90f7a25848f5931326623bb42e08dfc810f1c3438586210ded01d60038ea700de11ac5cc407189ee4804285815680df00dc766800500de396c1538b9080df00640038ea7006e3b34387870d00de3ba430f807112d21782038c61f000238e438785fb0bee3a3c1188ede80df19dc12680071d4e0f9c1ee870b06021ae2035c5690ade480416e8528806f001c75385690ade00dc75d848b00de001416e8e5b000e3a9c0358ee9006e3aec24580011c7217ac767406b800e3a9c01b8ebb0e1a15a4385856f00d6) (ReplayFast.packedGroup 6 0xba430182e2896f12dc3aa87531a8112de674874f19dd0b36678874919d1094e2c382cc81d303a412943698e620da21c5c117256106562c5819486d30da407441438716050a250c57b15b9127e2be857f158912062bf857b157905a6291851f02d24d3a16cc1650b520b6493b447f808e013c0e2447d85920ba219cc70b058a0ce2118c61b0bea08c2138c3310ba209c21c6c32907190a7614e8284872f0e5c505839114050e5e1cb839b18d511e62af80a882bf05a40af802888ef2d5c3a78b5088eb11d45aa874f16b511d63a2874916a511be3608a3088db0de408c8a2688c31a4c85c4141803600440a0445f9a561d24699445d99be508c644445b884e4ad222cc62f0e01115e2e4935688ab205c5f740cb881a032a229c75923750fa62cc83e8853b0a745a3445195d60464566444f9a5e0464684444d8842100416292db26a9112e2ca8acc8883152c2b6441d8a964c8a0a8c32d02a110462ca8d0c87d3165459d43e788420f121f2c74f1a550f8e218870903a6101422187571b22029435a8d4c87bb4e24135807926e10f5616581768717195c8d941ff8b52045c0ff43218bf217dc1c5421f8862087a0f4c1e902560f3c1e680bf016e0f520e8c1e3018e1634066811b0641028e2d484c70b1207440fc81fd0436045c1ee80a287b710c437986e482df132c0b7812126dd0f5671a83bf02e607da0f6c3bf03d90c860f583cd077e07dc10d8161064205ca1dfc0e1077d0f26a05835b077f037401443a582e64ac21ccc35b085216240fb81fd02da159c0d5827706690d6e070919886b30be49c143518b56005a19ac0f525dd0c862b3827685f3038417c41d7a56246747ba81d727050c2673b864685874e0c1b682c285f3037407a81e285ef0444014846509d90b66a3f852084630dbc11842a19a6e0a843a9874d1a8d0a8669b82a119dd017e02f936c85431d146784285a1aa3dbc14290ae850733e429b8d1c84ef06ac9c380a884e731fc69086c11a75097e0b1940b038603740708110802f1094202858b002d094620681ea84570c9c7874225885e465a111c0e506050886178806104a104161508272802f005c082421f802e08920ebc0170455057600b815c835b005c0eb40e9802e03a20d5c01705b1066600b83088033005c00c4197802e06b20cac0170355064e00b81988323005c0cb4187802e06520bbc017032505ce00b8190829f005c0c34145802e05da0a1c01706a1048e00b8172822f005c0a74111802e051207ac0170245023e00b814280d7005c08b4065802e0442014c0170051009603292be803b01441c140178442088c10f808f004a1d0400e8957044609d42ea8017080201ac012843b05ed007611183170039009607a825f004903d61ad8283004b088c0128276807700ec07a4223866a0be41df8223043e0cdc1908358866b0be448683bf0442087c19a82b7012e0e941cc43bfa346005a17cc2f912ae0d6e1ad801685f3233c486820d05f222a21d2c3a511d60e6444c820711410e9e2048a2a874b2264817439991c622644a8427b9cba420c822827b1e7d0e562be8f991b7108de11b8ddc856b08fc0cf40458576011415a40f581ea2eca1c5c4110b1d0e1e1d886fa83db07e40fb855b03d90e0e1a7880482ff0054008817e84e7011413943819ade29aa166c5410599068e01e81a284af123412b437f872a4da21bcc749073108b602d822c86ef162c364417987b205e21b4c66d094105663a7815886c33a5465243518e1216821a2c42706ed0bb61f98c1c85cb16743ea42c38b5641020c0c001068905e61f38180820b1d5c082817884c3500c1734225a55e09849c141bb881e19cc797401d803a248417691a3080206ec8d18321058506ee45d8925042224aa00ec9210446087c1ad8225066e06eca2c801d12b6087c1118337117e25543308b5d10d64564161895105ca0e644af401d881e0de400e41bb862a06ea112c2ed06b64e9200ec223044a00741a8435b88020bb21a8c70927690ce621783ea866f10341f242ed8446087c14dc0c905c50a0e1b089568377260410888ca803b0f34515801d05da0cdc1e682ed0baa17341108223043e06ec190835905c603bc14141bb85da17542e68221043e0a6c0dd433791fe24244598315040623ec19088d885f317542e68221043e0a6e04b82838c8e0ada00ec25f0baa173413a801d0c9209de11082f904ee0a3c857401d879a28ac00e41bb83760da44578207110906ee49688be803b0e1c1c5833704ea0f3417685d50b9a177c324801d064210a41a886f9078606ec19c401d8442175413a85cd0c920e1c1c58337079a0bb42ed801d075a109c347835106720a3c855838306fe0e0200ec2ed0baa09d42e68649003a177c10f86f907860a6c1408277050641bc79081b503824014830836f23b613f429289468537087c11085d5003a06ec81a829b1e2e07043da90330916476c81841bb8baa088400e8225043e0a3c1d290ad037606d40e0835f201a017c38d91db09fa50e41ad852505ae24621c5c2ed08620b0a1c3c33704ea0bb41c3842b077d0e1e19b8275079a0bb42ea85cd0442088c10f8649077e109c1ac82e306a20ce407783a486a3176c2ea868f043e09dc141906d07060bcc18e89308673176c2ea868f0442087c81c903507061a7c188893085db17542e68221043e)) (q (ReplayFast.packedGroup 6 0x5742c88198853f49cc31d41df9b721b04087830683174b2c2e2919a827f3d5c7b584871e9103fe1e780fe80cb005400881828033062c207867322d61574a2c81bb07b200641a7843e8033062c2ae81bb058e0b241ec840f019219cc8bf837d0b16343c349945920e645ac0ef81850c8a4ef422480f101c2006409f8065053e4a1c2728e3f287d0a7e1d780cf055a0a7c0cb91dd266504fe0c2854d0a763fdc0cd8f60803304fc02684e90032469c2b381fa8c9706ec1ec840f087d14d629a8d2881ef03dc921431d818237fa188c64b063a31641888ba28c9730b46708313170919260bf92708c8b062c83981df030a1d6a276c0110275077e276855d03be28fa1c1c34f0135077e0c581bb058e0f6433980c905ce45ac207917f0e4a49949de91c108920e0c00e80f10022469c32780e70ace002c6c7811524be1bec0ef8f6d04b233ea306c5c5231e38322aec4ed0e4a071c0c544ed8aba18342768ce68c1b062c50f875719c515760c5840f0ce603248bf8c5b062a34d2172d40525060efa0c9c1730aba156c0fd81f907ae03841df819301fd0b061f982c105c9182e06f94108b230cbc08f9146831734d46008319031513b61aa8d3c831718343058405265218340c586490846455c5d2831918010dd69c7920104450d1632289d483171924306860b0ee61d04202924f071e0d540fa801f04ca16440a3818b1a7a497c65784190e5622043ef8375064e31fa0c5c60b03ea1594132801f01ca074c3068355080a493c8d5858b0e1248bc1ad834502da0dec94982cb033200a411180f1231e48a402180470016152c276853b00be062c7f946498c1a46ac3ad46459612080453b46418ae621ea31fc09722d118f631e8d1318bd0f8e1f193828c7b19ec621460d8c1a338a29ac53519f50b6e20582da8c77365496384b88c6f12d430741958cde0652319c31b1a690b6616c940485cb1a0c172462381ba025c08e81c2876710a4609425f812e0ecc12f40cb858a032c1c041e7858a188a065c40d019603140f2860f0236038a093c12703cd18c6162917f05c64b04078462f811e03c2311c265047a10b4072815b02c217a4047860e8c431d8430c4435886a436230ec08d005118662d584312589185618a8c5a8c23080c5a5460d8c1a34d2307c09701e1183618d8c008c1730041878c5a823b0474096802889c708cc1dc84e2863b0c7418a8b6c86bb0d7438d82ea8c131b9c5044491a1fe44d4248913c8c0f19ec4264605948a27a418789fa8c072eec15b4601863627aa2a4c5a90a9117d64d086e7135104862048ddf024206ac0f540d182de034227ac63913ad0a36a1882590519110e33d84f4859f110c1674133a5620d6c9c1816d035604cc1df414d93b205342fa45ff859600a22f7c20b16ad09269a482488b7b083c2b0c5bd15f50e66107812395e61d3c57c40f586b60e6406e8123066a03d41e780bf035605dc8a340d1881a031408980d080d71034062806a888702942b042498b5610c474a92b12706074c3858405088636dc052824880d74ac49c1817f00d607922b0d2331be109466ac87611c11034674880d103ca156c09083bf0bdd044e062840d1d2209440f2835b0ac204840898de887ab0f546f445f58dce206a2f9ce87105517c607281fc82af083c56340f381ca108c20082c526aa497407985e92322463c0ab829f1bb917be0fc85ed83ba03c22acd423191d07f621481fd03ee156c2ac45eb8dce40a210bc6e7042d17a60728ea904c9179e4ec8a9702322b4a2acc35b073205b40d5916d01e2010c0f344ff89fe1562208c5930821179643681588bc346bc0ac45df94321d5452245dd97a24a9c5ec45db8b2a165c66545d990d645642d18a0e8bab082c50c45bf8b7e2d622e9c7730ae916266068749180d15d62ba85888977103416280c509751746162833681c7037c07180288b9b0b343a587551a85172e1078ac28b870c3c4f445bf8e922d422dec74915e516ee2ba8afa8b6f267c10289ba8b4b14dc1ca45a18412299a2cfc9c90b3b08144d7459b8b2e02b4394458f8412083c53345899a861d3c6a34587849e2d9a2bac7490e8a35022b9c41b0e0e3ff229cc9e90a722fd22b8c5950b2e2cfa2b7cb390a7a2722120c6cf027209022b6c639187915ae97d87588ac7083c550452f99ee4c7451044fd802213f2086c52f0219157e25b8720834717c40d14181a6aa0b1421090f90802060210bc52d042d0e2e2ca8599165d02e606080b90715152608b81fa88f3010c07840a38b52131c0518dd301c203ac19a421b842226ba051c5890b52028c05f821a83db14e41ca416f8b5205bc0f680bf016e0efc08b81f883db16a40b7813303da045c1df84788a8b02b408c453f943208245994133881204cc0f245278cf6331223cc1fd07b211e410d4523949a1d24522451f9f8e0bcc7d9451d8caa392a287c20f15f1142e522874f149514161dd82ba8a07169c398852889fb005411a827089f704440e5418183020b8a27ac67913e513be4eb8539173913ae2fb92b688fb4b2c23e42618ce609848b544e78b4e199a272c4231b1e50341e0843e89c70d348bd447d88fa1a4226cc57d0afe2be2268c2bb098739dc144429da53a30fc144c2bb286a0aca142c285053a3cfc1449082897f0b1420090d723490db62ad856709710a461b682908977) (q (ReplayFast.packedGroup 6 0x1cc90c424184ca05840ad823d01ca10b4048809704810b2e0db92b0829f053c18042819efa0a0485d428d8afe2b0a054c2cb01be128c05d80a884b3164c1f442578d161bbc1d041958b8a171c0ca423ba8620a3412c825704750f6e2cb841087570c0c17f861f02f10d1e1ed8a1c850b13dc37d817104f7151c9e5913882e31824526416d82da05c2120c5ff10dd08e614293d104f504e62ad8565085a074c09c824109e6014c33a8347237d05c61d5930682db096c3bc8171075605b4165823900510d360ee834c8bcf179c34d869f2245179e89686a5224908e611c924b0699175625a80f0865b0394216933f04460bfc8c8918f0c5205e20eac0e5085a074c1628407035e032419681d4822f094c0eb80390bce045c2ea85eb0be608144d983a90c3917ae2f381170baa13dc09b85472796272452683a902fa1bec50481530bd518764d080d5134917562ea89c8822f179c0b7842522ae045a2f9c9c90bcf05bc1b4c20f04120da22ebc57d0afe26c22cecb4102b22c42271cb510eaa2cca15bc2b7041208144d442b79386083c530425384a60adc0eb80391692082410284e3147235bc57344e39692082427194531692082410284e302522a2c1878ae489c727941878a3684a70adc0eb825309c64a242ce45cb861e2bda2cec3b71d324e9c10283b70b3a192c548459da74e15c6102830f15e515761278a6c8aa70edc74c44e384a60e3415b4441841216721c6c205041246ac4d74253856e075c01c838d076e4a2474c9289274e094c19885bf0f6a15c45ac8b43167a14dc2a243df812218721c6c2b700720e321e1c9cb041e29a21c6ca5906d346ac533435f938e083c532435d8afa15fc53443318afe15ec52f431d8afa15ec5a242eba40e1ed215bc039056e084410583a714cd0ade599820507850a5e599820515850986298857d07a616d42f98bb4849314dc1e9421f8a5a14dc61c41d78072075c591820523562a820ebc0391646082c61841ad823a072a0b7c3a711c102fe540831b153d02e623e8874807302fc01c80b9182a3b2461840b9807230544fd820f074e2a8201cc0b9007202fc63a816f052e32041898b78833f1d5c124418d88024e0c06e85ab086250342a484e50cd2033c04982350ce20c2415b41878e9e320a0bac5ab08621c2c2c2844106c105be640830f179d02e601c80b9071a2ab205cd1ab0171054635b8330817300e405f8c74808732143a48c80807302fc01c84310086460c958938301ba05cc04884310b563a5408e815b04c219a49ff80f9080e023c11f84e302a202e41ae811502660b34a048b8681f32f8c1878ce8814b4e0c2d584311c0202948a98df08173101c3b0815080d710c48c14043807210c405f80f9008602e48ab83a900d6045a099c5ab086239840c68df0822f291407bc31313ad01ae035820f15e603461898a7a8173286407c80d10b95010e203938301ba4ac42d584310e16074c0b78175030e02e408b8549002e19a48ab823f063a0b8c33883df06d239fc6f892ff035a04cc17586d106be03dc021852f0a9a50c4a0489d282670c7433881ad047e101c17183df05d61b441af80f7008614bc2a694312812083c53940f981f2170c52240f98862154c09983ff22ae0ea49c180dd086216ac74a92b102fe03e410f819f23dd04ce2a985cb03ae4e0c06e84310b563a54099455382de083c29ccaf30a530c3c5484117822e1d840c3418d9cee4bb20a8c43103a6482c6a6818d0c4e0b240a8412d8a66286201cc0bf00723b24096430b86162ec2293cbd3061e3272273c4e7151504b60968cf0859b336c2988cba825b1d7c16682610d2604b437d84fb8ab24534195c6830a4d04b616680b7025a0cac29584810b2e151466344ef8a6216d223ec80f0fe2154c2da43838a5a2b72157c119055d00e605f8039078611f421184090706108c8ab8a91061e0c2c53c44e98dce2ad2273c30b14e911f68d583c288f31b9c2cd43c3874e2b0a157c37915a100e601c82af081611e4205874127250abe3a082af054100e62bf80bf078611f41078a190846293408c887f101e16541c1842322ae16d401c8539061613ba01cc52b0d9a03ec41283bf007251341879390870745ac339838328b111f605f820f08122862214c5950b69102621183c587fe0f121edc9d914090f0e1078a28875b27740ac8a16817f0eb40e880bf04222ab21d6c0bf042628021c6c20f14010cae2a0812c85d7129c35840bf874e02fc092c211154103ee195812501f64c8a0c3c0c9080e3534905862708f904ce09981870b5610c474a92b102fe067c9c18409026e175c07c8e2e84c310a4194940b075a058c609835b0c45045e8b580c90ce6390c13086cb081619ac2d5843102ea0da41e181171be109860648260822f0324339840b05d608fc0dd847d058e18a408b417588623f6427383db0de605d41c683ab05a511469f08afa817f084405f80b7062a2bca05fc211042602fc06889ae85cb179c22841ffa5a6346208bc1ff022e14a426583be817f02fc05b81c58422064e1868a90817f084410983a7135d02de8b79379017e02dc0c9412d85ca04b4172816501220712250c75f105111e63a0866b0b990df62bf84a0809349c40248478859f281c52186e7146903e638581d301f20b3c1f543078a8213ea180c17906010bde2c282f682bb) (ReplayFast.packedGroup 6 0x159c0b0815b035609dc0938028825b2f6c0b68c2881f7314c1878d2a8173190408c40b789d22bea043c37d010d02be33c859a810f03ec05b8087015e02e4691830f17e902be6c780af07c602e401c810f025a0a0c01c816f00ea15541ca416f9a5a0c3c5fe412d815e00e41f180b90c3214b408784c500ea46b4056c30f1815021e07d80b7025a363c1ed80b9039a02bc2118087015a085c295816f0762058c31f81c91826024419783c882df073405780391b1e05bc6e6887b10da099c22a8d1e84cf02bc01c826705da056465142679b1e0fa210bc423042e0ec404d4217815a363c1ed8039004605ba0c9c759112502b65fb830f1a49021e05c80af0072363c211810f010e502c1d88163042e02b4295863f0392304c048832f077d02b620d83db015a13140c940ad821e01d4056821f8232373468b42179b1e087c29684c500ea085a10fc26717fd085e10f8d44810f043c1ed81cd010e106c10b852d000e1cb443d886d1b7232ac2b98bfc842f0f6c0e68023042e329c5fc8641089d085e08784c500ea345c10b8cb2810f021c296841104cf0c3c697408784ce35140438d2e84cf0f6c1ca821f861e303a096cd8f07b602e40e680af007210141339185025a349c0b78dcd004621ec1f48573194105be5f98d07193e0b0468d412d87b60fd40e6812d0a5a3cec1f48d2b05ba32a2096c3db025a106c0b78193800e02b4396416f8a8a02b46e689d9193904b61858c0c817302bc01c8d8f01720f8c0968bbd189e311c6258593102e21d440785b50a6230da096c21f025a315462086c10b2a459a096c10f02dd02e60578c4d017202bc01c810f1b1e0f6c10f8039025a00e40b7c4c500ea318a096c39518a902e60578d8f04ce31346328c531842085c62240b781f602bc01c8d8f02de064c9c183e301a602dc56d830f151102de09680b715262a1c5478a8b1b7219f429680b8816f04b413d8db910ea203c05b4193815e064c19482af10f621b41428adb1512056456f428586520abc43d886d007236e4549827b861e2bd20c9cd8f015e00ac2c5840507062a448c292930326099e202926483271a4c096803907ba064c05682e483272b5457b8a7f157219f40b8c229049e40e20b7c0af154105b61878cd082af14b404340fb815e03ec108814d81f230c209bcced061e2f9a096c593089503ee05780fa82532a041148a6e81f702fc5428ac1061e2a6205fc193017d02de2da92070a5a2b22015c3a7016e00ac06bc441289d00ae19980b7022e04a406b8137005616c42bf857d0aa2153c192801f075203ec2eb8ae915fa053455b40fb81ca099400f923f0d9a152c2ea80fb1ca504a606b8137016e00ac2bf857d0252175c1098ac482530ccc05b8117064a128406bc0b700560e9c19981170b6215ec2bf85510a9e269c1098481064a007c1d48ae115ae053455840b7866604a401c80b701ae4a24015857922de0a3206bc02b0af245bc219811c816f0ccc0948039005615e48b7857b0afe15f405b812d01ae154c1db836b1af904b6015857922de0df205bc433041602da094c02b0af245bc2bf931f158600ac98f80af0af245bc08ec20b27a5035e250849e816f29a42508a5e815f090413280e502c2056c0cc80f080570ccc05b811702e205bc0728265003e0c9405482ef025204740b681770056030c2a584df08e61d7c3278fd51f2a4434895809d00c6035c3c7876b015e083c1088a1709ea283208ec333016e045c0b8816f064a007c1ed83a70ebe055c2508267023a16d49e3812d1425099e108821313360c6c4d641578df609ec133845d0ab2055c14242678422084c2fa89b2847b14f42988a12823b20ac416915910da04741338139041e0d1a09cccdd02b2336208ecbe10bba2f9a05bc293066600e4132815b02c207d42ad823d01ca0c9412080b7085a4ffc0b880a9033205cc08e84730ebe0b6c09c834905f608441c143498a860f6c2da8f951ff620ac0ed838c8273058408e817302b6159c2ad856505ee11940dc84f309720d241a98138871b1bec1ed854315a644e475c8eb71faa443457384bd09fd0b6e3af840b09420b6c38f8543095a072c1a7834885f70ccc01c842d27fe0b32149d3a7025205c49e9419594ca0844598415f966a084453440df839203c406f815e82e346ac1998293022e0ea49e282fb003e09940bf83250df60ffc76b924f06ea1d642a584df02e2083c0ca824715f62b9c274838d2252419c1478a7882e31bec5268a3902e229141c6d1290d3e166a17dd1ab071a0bec149812900e20d7c1e1815910ea203c2b885950ade16d22b8ca5d041e27021c6c3330526045c1ff8ed70eb24f8414983a902520d7c4da89bd0ade165c05692a716790a4e764812916a204a41c68b1506664c7c12985710b260a4a1c6cec9071911e633c8478871b04a41c682fb16ad0e36199931f04a60e342b8c5310f690e36199931f04a6164c0eb812916b2008c5a84129874e506c1c69289074e506c8d581288653172c54a4129841208144d781290aa50bee1998db70eae0edc3b9811682530bec1058209065204a450c4329a8360bee17d83a708810bee199931f03ae04a42b8820913d208140948a9084cf2b140ac8ac0812b0ee4194825b05f6099c04a802901be37922f5c159196110465fb852d17fd0e0e1c18ae687d32fec2968bf48603))))) (q (q (q (ReplayFast.packedGroup 6 0x2260448205000e1ed408e80751b3a2bcc08e816d030610941dd843f07a2025c0b880890b3201d46ce81c9057a18d40c9866302b203e41e988730a560c3c42881cb15ce2a84355812f023e037c33b816a839300ac08e80751b3a02242cc8425077610fc1e780071b2a072457c83d30a560a7411d41c9884a17f49019195242e092c1c283a1002a00440978dec8327367457c4183823a05b40c9817182da04741dd808900ea3674202924f040a2bcc1878aa082db04740448075040a367453d831915e503e62c980f88113001c5a88171000e2d440ef811d112605b421283bb087e0d0c03a80070eae025c04482bd0c6a2d5c331815910e6214435586770c16044418381cb04b214ac1e9408983be04740b6800703fe056443a880f023a224c21283bb087e4a5c1a183d100ea3674003875706ba025c01581e903960724097811f0222038c125818328220bfc04484c70b4e05a20f4c52b0a8207a42da41ff91261d5c5ab41df800e077c5a8416d800e2d440b6811d0326077e003821682e3001c124416d82da001c12f416d823a101400387a7042e2d4203ac0752356047203ac16d040a01d4548416d800e01d458a415da1d63fd426a912e80eb04748d5815d040a2b7403a80070a6e1ed20aec007168601d40038537167101d608e91ab02ba001c0b6807502e2081456e41718b320e5203acb5114ce2d0c08780750aaa0f4a0b6c007005609120aec11d02da05742128171074607fc6a04171800e05b40b88b5682bb04748d5816d023a1d6456c802b02da04743ac889303be05742cc86d504d20814130822904cd09a610286db02e1099e83d92e5276e0a020efc11d02da1d64449800715b200ac5338b2907f22d5c585822926c2077c5a1426194f20f4c53e424582ba2ca20b6c11d06aa04748d5824503ae09142cc837d040a2bec2da882b22b205b2122c11d2356047400382450eae1dcc12fcb5104930c3c5914245800e0474202824506620ec4927803596b22d4401a8b22848b00ac003811d16520fcc2028b5914ce2d445968597039a0c9c0138b230f4e085e18c8b0a83ff0c645d741e98b262d220ebc20515e505c61028af882df043c0ab415d840a2ab208ec16f17c605c40b78007023a0e2c9f08d5f0f6a05740eb85a50259075e675830f186505c608e81e30236033406380a901c607a20b7c20b000e2c5408e80071abe4f84105831d14560f441f681e30236040406680c7005607fc07185ef02de05c4438881903ae1b0410b85550b5e135a10bc007023a357c06681e30236038c0b88a2b07da4f8418e816f10ea203c17541d7964e0c3c0eb41ffa6c607a6014808d01e105c65a0830f163505be01581590e2a16743608b268287050c695416d8b462b4a0b1c38b0b69047608e8007052d0476003811c82bb00ac6378c7718e609245e240fb9c7e471205cc5850aee128c17b40af864e0e4473540ad8372026a043c53108f1001e0038087015a0c9405740ad800e0c9471880b9010e001c9c183250b2600e406981e9064e02b42be80bf039a03ec20a815d17da301c5f4867d0a620bd4134415d8afa1c142c993bb105a16d418781438a6233f207dc5931786318461e80f98a620f4a05fc539154102b604381e9000e0c9405f861901f603e48d683e3015903ee04381e9000e0c9405f8c3107c6318a05fc211017d02e65eb8c21061e32c2057c12901f62fea003c087005607440b68039015e04a40038c531a6632a45738d0b17f6073405c4007810e00ac0578129000e05b401c815d0df6050c0b18527023221ec43685eb17ad058e38886e713b221ec3ac8693229a3bbc33d8573180d057604381d1005605b401c80af000e04a40a183db196e15f43828327082a2bec60681cd277620b42778d048287319461083f713b2164c2be887b10fe21b440787170286198c1308bb88287164c2778c3a815f16148b2940b06b6058c12f856701ba05742c8829f00520444048939a800f021c00380af1a6204a62a0816e815f021c015816d000e318c01c81d11a8e2be465a81cd08361c1c19389d910f64eec6054007815e00ac043816d00720744349814303fe05c420d81291b1e1014003918506ca21ec27381cd195215cc5fd41298ebe04a410b417182da1a4c1338d8f080a001c6568bff06ee46145d083dd048a05c2133c75f0252337a0ffc1430056021c0b686930072074427b86fb03fe085c202918507ba099c6588bd706322e02133c9d910f6099c0e68573180e276443d85730dce19ec2c390b684cf2bcc373867b1dc642dc176855c842f1bec3af84fa83ff050c015808702da1a4c01c8cf1080a0ddc8c283dd048a32dc0e2cc0d03fe05c45d8414383a20712094c7090b0a074c0a14125879e38d2057c02b010e05b409280af0252363c62941298e1216140e98c2b0ebe050a057c087005605b4092869309ee1bec6328217080a0ddc8c2824518420744015808702da00e4094857f0dce318462280af0a6230f2094ca9b153e13a4094867920ed085e27b86fb0d261d7c6138c2f0ab24fc2092c1d10249050e2d493ff02ca1504263852124ee1ac41e6862d028505b62c281f504ca039412080a902da159c0b0815b02e606cc0cc846500a6183c31d416f898e0b620b6c1f504ca02a42b2816102b60bda07fc56501fd021e0e88086824f07d413280e50ab6) (ReplayFast.packedGroup 6 0x28644fd85c3080248bc07b40798372000c09491ab2346078c0808157010e285c50889dd061e01e44f84087837204a40f1810102ae468c8d584f7000605a41328147011e01e418d89e280f3000c27b8129235606e40f1810102ae09940a3808f015228ac388875d2346031c19980f5066a04d404381dd068601e407c83bd0472274a0b4c1b90252078c080815714560f348d191ab09ee000c0b481f7028e023c18d89e301ea021a047ca2f01ea023a094c00309ee06e4388875902520ccc10d80df2692071c07281f504ca3b5c2b2804907a202148c791910da610720e3c0030c0906e600181b90b56071c9f091a303ea291c4f5830f13f9071e00181b91496000c1a880348373000c0dc91ab27c2468c50d8601148d06e60d08003036a15fc06f8a4d09ee000c26f859309ee000c2da854b1056456423681b9080a292a0dcc9d909ee29144fd8a0914522884132924f245e13d423584730b5a440a0dac003135d0686001821a83270824a2741838412084c59a4181819206020b6c0fb003a08144cf416985f2278c508830d13e9058650d820b1395050e4db820b13b904a619986d52796151c2379136806b00d44d741178006291206fc003143102be51789f5061e278a047ca37142e29240578cb081130c944e4408793da27944ee80af13b500d61088a188047267410889f0803b03ec01c89ba8007001c00181a10006008c003801d084a470461e8cfd06262e4200ec0870007000c10280070112079c01187a3085e0b14001857f167a00d4200940f06aa4e0498f83fb16ae2ca400e808f10ea203c214852b0a622d242d38257098e38343988168811f05b45ae4035800e00d4044c003040a008c0038089084a4704200843f281e037c08b808f0a6204a2047c0230112001ca0784252382100421f811701be023c094c183084a470410e81c8811f008c0448007281e0d5421291c1080210fc32780df022e04a4001857f0b2616d4416886d16ba19840c1938325620b0c07080dd02b605cc0dc81b5011e08ec02882e682532d5c65a8baf256219a431c824f0372427208bc0df16a232c45d592b1043a0b0c334824f1a2a06e40a18d2b08d6424206fc64f18c22c8c5b892b1043a0b0c2b68c450372314c23585312205022600182050006001c06f83330112045a06fc02303262ccc06f86208047008c00381a1004634140948007004630f43da8cfd0cf6503c64c84010112363c2119185064e33e404d8b91071e0dca094c023010f000c1088cba8047001c0118087080202e41f34087800e008c01ac1e7022e000a011c003000e04a40118035040a2d6201ad40f196e350c63284011b1e46140b08d191a660f743278bb101c211ac127863923ba424a011c1290006008c04380350eb2224c1028b5103070c4c5854035800608140018129000e503c011808708361c1c2bf81cd16a200d4596837903060c9c43d83f507960afc0dd4087840a2c8a011c597000e503c20080030afe363c8c28087038e008c29881c986262e7a0e3c5971a2a050c2a2408798c23114610808718a504a60018129042233c2094c003022e000c1088597000615fc6188ce90252008a0d0c1e70f69064e108800282530b340948cd2830714c405a8b2882c31004211843f26e205840ad81b50c5d045e1029448803b16945a14003800646ac579800323560072068c89323760f641c0401d822e001c0018aa1003a10948e080d0803b000c08b8aa1003a1d6444980d082e312c425387330aed045e0c181710b32001c00e80cb15f20fdc00e80070196000c57c8401281e1e9c56984d921ee003c210931f058a03248d290f90c620b8c25f866107d6193c565829101a64b0494381170e2e08ec21b88750a5619dc23e4171800e032c0b84183800e000c065931f15590076003907315e6060c0038003019245ac3399459003a0d3c9de4183800e02e616281ba803b41cc1aa8709019245ac2c58673143e51640dd90f90d264ef421d82c707761124402801d0c9e03c400a80111c7e12e407385671b1e045405c83830bcd05c60f38a6682db03248c640758c6a1aaa001c003000e468c56140038006082c00391a314cd000e00391a300ea1c440f38621000505ae0d0835e82bf1d3c1e94151884e4d4a097c9990689049e2c0822a823f1d3c69f411d824e17c208bc23f09f90446297853a81fb173476040fb8666045a05ac33304a502ce07e81508007001c0f381ef019201d438882d1030a1d7434980fb1582085455d8a990f5219f43b58f9d016a000c05940fb95e6001c0f38315154101d603a8205042215fc003811d01f62cd40f386211992165400381e7186633cc10f854510fe203c65e92070a6233540948cdc81f7081410893d301bf001c33980c9081e45fc50f916b023e38c49c192b101be19a406e80e102e60444232809101f6033c32781b91d3a2e1a08fc1c7000d0476003833301124f4a03ac075000e04745628af5041629a40f3831515450476a0b93d3000e19cc064840f22fe287c8b5875f01be38c49c192b10cd20374070817302221194048805301f608d432781b91d3a29ea06fd2310ebe44ec36b821d1c6216ac34891e90e7d01d60038333011201d4562820b02bd02260f3803880eb032420383330ce645fc01c941714cd001e044800700ea081458a40758112047403a8d9d1521)) (q (ReplayFast.packedGroup 6 0xe6001803900be1c44201800707cd017e00391a30072017c07b80030e22005c00f80e500ee337c5ee8139198233644359159254e07f46444077802e468c015805f000615f40c3807718e62f140448c6c80ef000c01a91a300be01dc00b810d06fe01ec07a817a80f7005c0018cd117b603e465c4077802e001c6768be701f232fa02fc0172346017c1048b0f000615f4598815910ea203c0b1853d0f69017e00b80f7234626fc02f8003075a176450b4039a35602bc03d800700ee176c8d1803901ee000c05c8c2f176e04a40968c25014608f40af40b98072005c20d832b06ca21ec4368db910fe203c00387110bb6468c2be85b5025a028c2998174815f01ec00b8077007203dc0018079029627c203dd1a3000e04dc61a407781ee14fa02fc007166e082450e402780ee01ec9b84003833e009c57c819f004e035c0578157003e2b9c00b800302ae039405c802b04ca012400f8007065a07bc202924f05de061c03c805f07821bec27482750a963f4c7fc910b0336018c7b282b1054a44a48528613246e0c8c04e86a51f2612d4006405f82ae061c00f8265002e02e40158405249e162c0018007245e0dec94983750a96017c53d40af95e6067c0978157015e005c00180fb154214a421180170006101433981bb087e0b1c1e080cf032e2b9a057c039000e005c03c837f015e2aba0abc5a1002e06d2097c12f281a2b9c00b8007015e2b4a097c405245e005c00180fb02d604bc0ab831904c5055e20f8405245e0324339916b087e06eca2c8449058e20146a480f081af067c5618027a3564f842cb8007002e1d74675800314560e9c06b8a1b23460fb463b8be5199219e40ab8c9106fe0c9c66e801f18661a4c773802682af005c00180d71992078c08091a317ca0e9c63b8a2b07a20fb450d8597281a03d415594270b6a1514415882d186645643e880e50ef20d945c483c702ad067e003819f19e646ac57e419f800e1142079c26503ea15a40e980f2832b007c4ff40f3889a03ca0c3c0170a6601e20c1c0c9234905ee6438c8d01f22f420bac13917b9055e1ce833c829b271c00f8a368297283c5098119014621ec0a58a10828f001c52641358d7605d2094c01703d9037e51b89e5061e27da06bc183143502262f08428810f0f449b14035802e037a003c087000e084c107820915862ccc8d185ab03ea0532003c00701ee468c0438034800f005c00381290416022406b4023802e01e401189f703c65034080833f13dd04a60438017000e286207ec82d0bca2a0a047c08f0b6d021e04391ab064a163c043832501f9048e1d79297245d021e1aa8086811f083c1048a56810f023c04381232356061407d813515ce063405f408f841e048a043c123041e46ac55081352706034c00b81232356021c094820f0afa005c569867d011e2b2a09ac369024504a609191ab0a1d048e00b80d701fa00e419980f700f2063451c40fda356167c07bc0170005035e00b81c6816f18941c440b58b26165c51e404380da05ea00bc741016e035c05a80fd01ee010c00b85a718f903f606b874101fa224c09480d706aa035c07e8741084a46ec4498146816b4c0405a40fd81fa4ea406b40fd8666048c1e080d701fa04a629191ab0b7903f607e80d7016e1d0490493e1033e0ada07ec7410aea482407e412382464f8406b81291b1e0d542df82050ac104a606b80b706aa117a091c0d70e8215d421291bb024603f46c7815681fb02dc1f280b71a61035e07e80d70eaa157c10893e115e5035e2af93e1016e336c14b8ac3043a04a205bc74101ae02dc2e980fc816f02dc06b8135064a035c3a0877302ad02de06b8135016e1d043b98122826b035c05b8325026a1d5414b413581ae0c9427180b703ad035e06b80b70ac204d4107852281ef061c64040d7826a03dc05b84f7028e067c06b416f841e08144e44169832626ba0a3c3990a1504d607b80b70e82224c0b78135073e0ec41e784050766051a09ac16f0e8203dc09a81a5008504d60b781350e921d0407b8893196e15d405b856102d20ccc2028c6526920f7434983ef038905be07b87410c3202dc1aa812302af081423b4135826a03dc3a08157073e10142ba4157826a02dc2b08157007205a20abc135016e15840ab8169840a16fa0abc13518c232c407b80b70ac207343a093491a2a16241608d42828f16ec1028474826b1d0409a82050c322d4209ac0b715e503de05b80f7026a1d540948ac2826b03dc05b8ce915e608342ef4129841e177a07bc0b70b261d042d981290eaa1d34108820b032a2bdc01c8d4d24164e0c9588e310dba19dc069814715a232c407b8412825302dc14b87410c3203f208bd1dd08e601dc0fb40f78fb61f743b8881d0a0d02de9f085750e8221e425b40af8d26021c03c8039041e14cc00180af09ee1bec07b867d016e152c89940f7954a0dfc54b40af8d26021c03c820f000614cc1ad85630cfa13dc2a591dd220e11ac565408780f2083c5794079800601e401c8a0103aa00aa03cc003037201e42d5808723460d640fa81e30202055c057408780f20c940dc81b5010e05bc0018a30810f000c51480792562045c0dc83f70afa0ccc2c984f70006021c32485850e1616ac2188361093a4e0c06989fb02ea19f435d84c1236a1c52043c1170342021a047c53104fa204421440878006) (ReplayFast.packedGroup 6 0x562020c30f063604a201ac0190eba0a8400580a3006a0394181929d223a10b4a08830503ea099400f855b0602048402080f11ef612bc24490fe80834a74082804104b60a941a6404181320644020804e81234e2c3c140478d4a446c352848f1eed00d68c8918f01ca10b400c82a1000a074c01a82c522e245cc15c8b190bd100d613281f50ace156c8c780190016028c8cd80ad00da00d404c8047008212e201ac26503ea146c00f9191231e03942168019054200143ae8093012202ec06c82ff0ef20a9422c81c5006a437206cc3d102f20f543138035224244e4245914081770aa41d540ad84ca07d428d801f01ca00643ae82a10016028c07884af014b152c38c4091803e152a035c1370cf2050a027d11d20023e740ed813708d6061a005c00b009e090404b8091036e06f40e081d508464dc421f81fb01fe0efa027c04f0415014e2569144809f013c005801900a6030c05d817300d64dc2029c04f00160064078805300d70efc6c784230eb2150c092844480a7028c02780f101ca1a4c0eb8d8f0846045c005805308ca150a029c423003202b40fd836d00a64cbc0f482952691014e09f8053091e12248794053a2221254872405180ba0202027c00b0b5610c41929383256238c410e866905963a5408a80dd02b606cc1d2804f03a202fc21f854308020664232805309a21c72027c325003201ac310400b8146002c2d5843127064ac474a80dd02b60f7c06c804f076e06b2027c2c32562056c9c180dd07be0e941928e310cd2087402881cb009e013411d82b30265014616180d902ca4ac40ad938301ba0f7c1d2821d1c620c9421885ab0e16074c21e83bb026608ec02884a5095a12aca2c8577014a05820b2c3250c31036619280190c41002e05180190016363c06c8165280a0b642af875d03ae1a4c07080dd099644d41ef80291ef611fc24990fe80170064005820f823e005a005c20b00321d640054209836a0c640ab415186260c3c0a8400b91262b64223838700160822105c1d1017d082601a864f22810816047839300bd07fe8d580b882c302cc1f540fd82c2198c07e41e98b8a454208ec0190eb1044e0b180230736017c0c281c5041a081c05c80770226047403c830d0071067600c87608183101c1f5819d056a03040f441ed81fa05bc101819e83d702d4189803883d30f3c736400380060b3a0f3c0030eb5077e001853483bb000c68741d7800618f20eac0030621073e00182728017000c0054149800605220e6c003039d0726001933a838f000c60841c5800638aa0ddc003138906e600189e6836b000c5df41ab80062c7a0d2c00313f106860018c5c833f000c57741978006322a0cac003199d064e0018c48830f000c57141818006335a0bdc0031a5105d60018a1482df000c672416d800631c20b5c003148505a60018a4082c7000c51f416180062c4a0afc00317d505660018bde82af000c5b6415180062d8a0a6c0031611052e0018ba6828f000c55f414380062bc209cc003175104de0018ace825f000c5cb412d80062a72094c0031859049e0018a248203000c68840fd80062d3207dc00319cd03e60018b4e81ef000c62f40f580063012079d3fd22c5037e144864e817f02fc011407b82a61e943eb807a81af187c0a840bf817e000c31940bf816a02e400180bf1802079c30a40bf8006184205cc00315d902d60018d348033000c00c40af80062f346018db917e1021e2c681ab0052021c0f540a3800633ea047c003195d02260018ba480f707cc985837080f3000c600407780062d2a02fc00318fd00e60018c5a806b000c934402b80063482011c00319c500760018cc2802f000c69d40079a7a000e0018211000e084c07b820b132e00ac4d4801f133a0c544d64007805603dc001821304160e9c003801d032a26ea003d1a3005603dc00182130416001c00b801f13ca0c6c0a640178006082c10980f7234610cc0a1831b138d001e01a91a3005603dc00182130072017c00380170146037a00bd1a301ee000c10989f5061a278a003c00701ee000c1098433002e36e4360886b10e245643e981190045017e8d180f70006084c4f9830d13c100e68d180f70006084c1058433028626e418789c6806b468c9f0802b01ee000c109843302c228ec4f5801f061a27f2003c02b002e03dc00182130416084400389b3139a28f49f083a703c6028ca068a4f140604045198a0b072e049a015c01701ee000c109820b00f22722001c0170006083c07b802b00be0222015c08900f601dc07b8003041e00ac01c8035281a037a044c0f702de000a03dc0f70006083c0ec8205002e01e4a27407781ee000c107814680bf007c03c8a38807300d41078a45002e083c0ec816d039a110c01c841906ca27ec32089e8807327bc18789da806b005c107807901f615fc00380c908024d2414a82e9058e00d44fb80b5147a288c26f8544806b100427280cf032d00ae001820f0069000e0038017000615f407b803900be01dc03d802b011e007c5538aa9030e03cc55580fd085100ae00b8181005501ee03b808904ca0ccc072804900f60394132801f002e1084388800701e61d6404d8ed707a2021417f918f2322466c31586d3280e0a9426f854b1ff6066c7b14089832601ee03b80170b3e007c03c89a880ef05a400387110eb24d2405f405f9586))) (q (q (ReplayFast.packedGroup 6 0x178c13a80d1027e01a47988f171e6a06fc01f8132828b10e460482a319d504fe3fa87af007a0ac42fe85f70bc609d409f803f00ce118c7af84cd028706fc2a6413f8fea0ac47918f1f037e04dc79292b900ea15342a58f290032133426e876108c6140c1da91ab25b904de34d80b480d309d42fe82b100d2034401e8695017a47d41778e231e4a04d601f82b10bee178c13a8e231ec23dc40df813380ce1edc3fe80d988c613342a6403d854e0ac42fe85f70bf209d409a803d026603647ac8f371ee6042c92287af0d2a02f48fa82ef1c463de209acf071e063c047848069007e042c3d78695017a47d41778e231e1504ce09984d5056217f42fb8f1d1eaa0cec16b82428267135401e82a7056217f42f1827508c61fd43ff86950ede170478b8069017a47d41778e231e4900ee26a81890075030600c876107760ed48d581cf018213c2098c47b0a1a14246d093db054e0c0c95c8019085e1cec3b083bb076a46ac2a680c1050d04be08f8236824b3bf407d8fd081c304947aa80d11ebd036682e80d51e4d033e09780cf01b203847af40cf9eaa033c882412f9ed2448c06e910e825b3ddc88d80d521f5049e0938f551ebe03447a34127824a43ac06e90e2824b03ec06a91048247035479f4121808202d208fc3cd25cd03ce8c183ff07ae51041ab813101e504661d7875e822f00941b792f6822b025c327410d829a4dec09c4109804601dc1038162820b0224011831700f1028e24d80a281ff126405140fb8926028a072c6390145038624780a281bb123405140d98916028a06ac4890145034624280a2819f125c05140ada3b202b2035c42b00d5002e030800a8183006c276406f87fa1c14037881680eb01d405a40bb825e19e409c40b389521ac2058c4c909e501d600c80750abd02b699f932d05fd01d63a0800300ea00540448893084a02968dd81e6809f11ac0514015800601dc0528425237602e41008163002a013a052c4252376000c9d081e680eb006403a8016813b131c1434099800602d2049c1df02c502462c1812d0b02357c0c94007802a001c8c14015802a461c003c42500321d640034015802a0eec0f58088802b001c00c8759001e0eeca0784010122060c20086612166020c00a8011067209c40598171086d0246162829a800f03442008ed7007210041cf808f080211141ec8447076e0e3c9a4938100323b5c449839f0172001c080807700be022400b81e10d060354127802b02f615046fa80b5023e1182042c023017208340b14073a56201cc9c14045885e053a01ac3bb0499009e02280190842114c05c8045004e011400c875915b200d203ac11f016901161928045076200d40ff4045a6aa0114016c02d0169013e18c8078808b4bc4091811c806b07640f3402d80f200a618c8088803b0074145829920d50076869828f2085002e30b933c800700b40228041008a000c01a801c800700b400c8d59006a16ac218870b00ea00b402281d50006038406e8049001605d400c825103a6196c32e86550182033c0b680290a9245e40c08585009d01d600591a3008a02b2001d383000501161928002805b000c21185ab064a4ac49c18085005a19a404c922f0802007a016c0490122011403a81ff0846455c9588325235600b403c91c1230e06341c7864900be160c047817b02c60434084802b026a4552022d38301ba4ac42d5842302ee0ebc04984c30089024604880888133473c169873e81230c4c042c325007101d6192806d861e00e2016c02d023d01ae0a2838480c707749454053887210d2027c10d0329012600c8016806b000c016c7410032157c19293490072007e187807880070064107800308460064005801d01ca007c132802702fe00b403680990eb2026c22282a525cd00b60018423003a007c08b80e50032002c05180f1095e1d64052402784ca039421180190eb2026c10c8444803b00643ac869303ae000c00c80a32692111c00e911d004e44f40169145006a0ab483c804785ae01e201ac151041100b60f4932e804f121c352805321fd007601391db23ca07a489e86a52289000e00c80a303a60a843ae800303ae1a4c02081d52346007433084ad0962129c016803500d62d7488e887310a201d487f8005227a124424a93ad26ce3dea01ac12d062a051a016c16f062a068200ec0190eba0a84005914528b21a9489e82ad0226436a001c0190eba0a84177842d01ca00748c7919100060b1417f82b9253a0b4400580a303de0324a2c81052406011c7eb91131f2e3dbc031809d005a02440584003806a021400e800b01f602a400c804f231e466c072875d054207d4132801f0092000c1ad8177018603c41b680931119000e76d80bb0cc600347ff831b000604240b6408581ca10b4005801f03fa07dc0f180c70bd9007600580a3010a088c1e8929d145606bc00c875d0542007488e80d901f7051c18d8a9081b3013c3ae82a10176198c03540bb82b208340dc406b96ba451443984ad10a243fc24386aa806b002c01a81d701760e9c00ec06b003a19e40b5820d01f5007600e820d024d02ee2168019078900d600c8409001600d405d8040809f05bc0cf820d02d10106020804e81770e9c0ea82330032010402782a1015a05bc0a380fb003a04a42c183fd023221ec436900b28b102b618a812d041a0692027c1b5062a) (ReplayFast.packedGroup 6 0x36840c79024804309d42fc85f70bfa0ac41538005001200dc01e93df0016133426a8021204a050c7ee40218012135426682750bf217dc2fe82b1000a00f49ef847b09ee0a9c01b85c523b6002c01280330bf601f401090631fc606fc0a0813d069628aa010c4cd006617148ed801b09ee178c434822f06661afc01f800d0a32368428b8eaf02ba3e442548020807f186c08b40259e2a3dcc7af8da1001a186c3568116801717242f180fb1e463cd478a8f73007e133c23187f50d2a002c11080251ee20d8c006925b00ea3dda01ec047007a00dc0048005054e0ac42fe85fb0bf2178c13a80190ec210cc1dd83b500aa016407d80571e4d016683280578182479202ac019007e019c16b87b30f6e1f2c3fe831f08c60bc42668111039e428a023c037001209d402a803300ae016403380470f6e06143fe80d080b3002402a8033000a4b7c03a82a70bfa09d402c903b200e36046d0907c80b300149ed82b101e202d400180190ec2031c1dd81e680ab001496f8037056217f42fb80551e1a07c405a94590032000c07e40558c6a0014234852b01462034436800904ea019c3db87fd05ae00fc03a85fd0bee178c00c8463099a15341dc9459015d00f601e8009056217f42fc85e304ea01d47948f7d1ece00fc03384cf235100f600485fd01f601d4834800901f60a9c03a90a7000a4f6c2fb82d7011644d4711812f00f100de0048037006600149ed82a7056217dc13a803d1f6e049496f8fa700a336046d0800c807b002401b803301f600149ed82a70bfa09d401e8fab1f6a019c96f87b71f424a3c02c93ea807b00dc02d8009006603ec00293db0bfa17ec2fc85c504ea11ec8ed93df00a21434098803d03f20bcc34d86432852081c59040519f5e3e940c78046807b00149ef85c523b600dc00493db0bfa17ec2fc8da10262388c7d88fa91fb60b5c1184037801200149ed82a7056217f42fd85f70bf217142f182751dee3bd477e8eff007e019c3d787b70d2a1ff48ed805508c6068c8fa84cf1de604d40988efa801300f400293db054e17f42fd85f704ea00247d68fc51f66016c023818f27be3e8a004c03d00ae002400282a70bfa17ec2fb85c704ea0144826908b006200dc0d48643010243d43ba87e70e621a54039800c806f1d04234863501fe43ac3f592df109e02d480c80370d55014601e80570012001415385fd0bf6171413a805100c200c4023810b030a063c3d7869500d2120ca23851321de421c039c61b1b8901a680490151b8a152c30d85112035018682492df016a400c00c8003031e07c43b083bb0375014600285c523b617f42fd8275007a015c0d480470bf2414429580090bf617e406040478062040c085403d800a4f6c15382b10bfa17ec2fb85c704ea3c6c7968f471df20b5c03088591e9247943f38e2327be01cc0978f1103e22c52004c2b10bf6002403a8f4e8013002400293db054e17f42fd85f904ea01d484790530062042c16b87b701164a3c87f91e51c4604c48788fc90352027a004c5fb0bee01d487d4005800a17ec01e82b11e8217e42fb85fd008e438c13a90470062042c3d78695045a43943db928f00b601a41588f4104ea02040d4809d21bd00162fb85fb056200f40028f470bfa3c6c16b85f91e9601a42e480b50d363d240708f4d013a3d0c27c817b00f21494275800909e2000c06281b103cd0026088802b0362134c7824005807a17ec2fb80dd00a243ac03480b50bee00243a08005007a006400187610eb20eec2a5854d0b4e02cc2fd85f70bfa41342758f890fb20b540384051803202d434d80dd00d21d0400285f90bee17ec2fe803d008e0a9c15882750ec20ed40289049013a413a028c759016a1a6c2fd85f900620b5c08587af0f6e1a5494780bd07c20bbc06c8051039e046407584eb00f104667e0851f1b8203c4399819b095213847cf40698bee17ec2fe803d056201d409690e71e9e414c00c85f90bee17ec01e804704ea00c416b810b0f5e1a5405e822d05de036408c86a70e2601a208cce2321fd036671190fc80d317f42fb8144808f0a9c845804700ea423a023c2a7210a0ac479680dd210e02d434d809d211900f615385fb0bee17e401e80d501b2011c84a8137212e01a404e909a80d300f406a82a70bee011c84a82750bfa40c403387b3108a0b5c2fc80692131011e08c8133007a036406a85fd0bf617dc2fc809d00ea417ca2c8046813b4ae43998731016a0064001876107760ed41d791ab0a961534a0a928124e20272099c03d00b6036401980d50bee172413a80750232446c71180e100320bbc00687610c360eec12a917d01a1046601e805b01b200cc06a85fd0bee09d405a81330eee1ef4116911502321edc3fe80d1030a0202099c0b501b200f401980d50bfa17dc2fc8275236247ac08c911720b203442e081bf1fe10466033869b20b5038692d87310231036601e80d501f60a9c15885fd0bee09d4070909120aa019c02d87af0d2a08b488380d9221a4ae4711873105de4c1488540d9807a03ec06a85fd20aa09d42fb82b101c2019c3d9884505ae17e488480698d4e1c4c2dc403d856217f42fb85f90bc609d40348f1d1eb23d5401f80670f6e1ff401e8f51099e118a01ec2b10bfa01a478e82750bee3d5403387b70ffa00fc01e81bf01a3178c06c4069807a0a9c15885fd0bee)) (q (ReplayFast.packedGroup 6 0x78c08d80cd011a03b40434007800201d405a8019033a073c36a913f0d3e452a002d1ab0007058c05c8099039a003400380b500f2000c013806c8007001c00c803100060edc98f8013000a0222001c09900ee023c20b8075000e01e405a8019002e205c43583fd0e0a000402f832700de1fa401c82bf0842002401680970776000c15e824b009a00d40e1809b0096019428a860f05fa47da004c421011e017c193809900ee105c03a800700f202d400c8017102e21ac3d2803101060004004800f0eb20404005817b015a054c0f9807b01a6081404482ff160a18dc307809704ba1ccc254804f019e12bc0cc84b32042150c0d984db0161002e047805f064e01d40038079016a006400b881710e21f4c1fe80010152002c04b83bb00060af412e8227006600ac0e7810f0681002e01480b48013108405a88930c1a0054044400580020064002826d04d617140f48011048e0072002c001016a00bc74e815501ca42a413f90d28007000404b8504800300043278003242900063278001012e0ac400180190c8e187c0028759004a008401c8053088e044a002c0030002191c30f85cf0076025c15880090132007c2a58093006e002c002806a806f02640a4817d202201540894009800202d404c8019022a002432780030562191c01d85cf0c3e07a4012801f029205f42a58093204a1a6c813402580321d642238040803f03a41d0819c80130004004864f0017000c158803c8013000408a80990032002c3ac819d0856193c00182b1242e00ec1d080088017002c00f81050043000400182b10c8e00ec06b401f8242002e04c841f15b20292004c385000b0cbc0214001800246ac00080050012001c02340098072007c05a4001800a048400093b1001200342fb840d018a002c01f40098012103406282e700174f8c0f240098132516415680aa800b00049d880050c9e0ab4a2c8019002e01e4000864f055a000c9d8800500ea02d4331800920ea0b547cd86470c3e03ac1814009816a198c327800327620004002811d033a0eec32380270132095c2a58149012605f4812400580ea026400c86610bee00140a5814d001204e4005931910f621b45ae80b9004201fc0288e290cb24f32005c0bb016900262fb800500124e3411240058bee00140048d8b0c8d002600c81e908ae0112002c5f70032001471486750cb24f340044005803200149b58040800b47549ba4001801617dc01282b300020124002803705c20b7c11a805701e20104071832f020d00de00c81e9006d015e00280251b16037a01bc0190aae474422b8659008a002622d8040800b0124004800b0a3a00643ae8025056601d401b82e101e212b49ed81dd0009002602480250566002c2fb803705c2457407884ad27b60022029c07521b60bcc8414009833a01d4323803b0012187c8fd81c8806f002c00c80368093002c00c8055006f07a406f4025801619849d8863500ea02d404c8037009200949aa918702ae109408686070271012604c8049234602aa024c099258e0e9c0554037801617dc9d88019006e45d404c80ab007f006403f82c9066d00de02a80258092002e00582b30c9d002e00591a301924ef4006c0bf0109002e005800d0026193a006c19d2762026400583a7015600ec04280b900ea02d404c801903da09e41878663004a436485a8053001a02541b38196802700642b58446801717f404c85011b2a092c01f80130022030c07891e501ce0db401b8075003206748c9923d001500de21080370135015600c9451230d012600c91bc808f02640f340418092008c1f880470132006405a80750eba0154020869303ae075418a80f70356024413786610d4a51640318233055a071c86d4055816a008c02380990636015402b80f880ab026403b8023016a0c6c03a80470092016402a815e80b300640b3887b10da080c05c80cb018e4de409580ae80af03d402ac203019602e2028d1a30209011e04c8108807f0acc15d804d27d900f601d80b70c8d00ee3278003232900de18480030c9d00ce04b8306804b04a410181aa8043031420685d1097611c40f2400b8daa073c0054009a19e048c8634005a1fe447406a8f7a8007002407784eb006617dc2fe800500120aa403a8019012e000c3b0811321b1000ea2c809701da02d400180192356111c3ac8425087e047c01c830f00e1002600285fd0bf617dc2f1827500124a7403a8019006e04b40938025007613340108f3d219a03548614021807a515c010403da0b23c8c06a904c80771d842a680f3039d00868718f4700ba008201bc5fd0bee5164019c019006302d403c8663002d00860d38020804b17dc2fc911701b603547b94009800a0022010c03102064f5a005c00b1ef9006e05380a10971002e88080d5223d00262e28288800b00f401b8009000a0a9c15885fd0bee17e413a93df0016008400293df0b8a476c23d85f7007a00dc00482a7056217f42fd85f90bc609d479a909f201e42c481b80331b421434098803b1c463f940df801b066601f4117401b8022006c2fb813b064201d49d190b4804309d42fc85f70bfa0ac41538005001200dc01e847b27be002c27b80250066008489780512055008600482750bc617e42fb85fd0562001401e93df08f613dc153803700160094019802108c61fd43ff86950efe371404f861b001a) (q (ReplayFast.packedGroup 1 0x58c00280030002026400c8d5f274e03342c680c72346078c08d8007001203c4071818b1c46119c082824b0036180a003c003274e357c00280068013) (ReplayFast.packedGroup 0 0x1030a02640f391ab0046026403b82070003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32422 : (runProg 6 (evenMask 217) (s32422,get4 s32422 0) p32422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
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
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h72 h80 h88 h100 h102 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u112 := (R u104 (R u102 (R u72 Z2071 72) 102) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7289,(R u1 Z3 1)⟩,⟨(R u16 Z778 16),(R (R Z4988 u60 60) u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2554 113),Z6242,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3886,Z7582,(R Z162 u8 8)⟩,⟨(R u24 Z995 24),Z5088,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1815 u100 100),(R (R (R Z5647 u60 60) u120 120) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2803,Z6548,Z2803,Z2803⟩⟩,⟨⟨Z459,Z4272,Z7767,Z459⟩,⟨(R Z1196 u88 88),Z5194,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2204,(R (R Z5785 u100 100) u120 120),Z2204,Z2204⟩,⟨Z3051,Z6750,Z3051,Z3051⟩⟩,⟨⟨Z563,(R (R Z4694 u112 112) u120 120),Z563,Z563⟩,⟨Z1406,(R (R Z5360 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2335 45),Z6026,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3363,Z6982,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,Z7365,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5018 u60 60) u100 100) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),Z6292,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4102 u112 112),Z7614,(R u65 Z221 65)⟩,⟨Z1018,(R (R Z5112 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5690 u60 60) u124 124),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u24 Z2849 24),Z6590,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z491,(R (R Z4358 u60 60) u124 124),Z7796,Z491⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5231 u120 120),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2237,(R (R (R Z5844 u60 60) u112 112) u124 124),Z2237,Z2237⟩,⟨Z3208,Z6800,Z3208,Z3208⟩⟩,⟨⟨Z579,Z4909,Z579,Z579⟩,⟨(R Z1435 u60 60),Z5407,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2396 45),Z6074,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3430,Z7055,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,Z7516,(R u65 Z62 65)⟩,⟨Z929,(R Z5049 u112 112),Z929,Z929⟩,⟨(R Z1654 u88 88),(R Z5560 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2652 u60 60),Z6412,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z285 72),Z4148,Z7691,(R u72 Z285 72)⟩,⟨(R u29 Z1044 29),(R Z5144 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2001 u40 40),(R Z5726 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,Z6658,Z2965,Z2965⟩⟩,⟨⟨Z509,Z4470,Z7842,Z509⟩,⟨Z1332,(R Z5294 u120 120),Z1332,Z1332⟩,⟨Z2272,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2272,Z2272⟩,⟨Z3264,Z6839,Z3264,Z3264⟩⟩,⟨⟨Z611,(R Z4929 u103 103),Z611,Z611⟩,⟨(R Z1463 u124 124),(R Z5427 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2503 49),Z6130,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3503,Z7130,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3856,Z7546,(R u1 Z100 1)⟩,⟨Z970,Z5067,Z970,Z970⟩,⟨Z1736,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1736,Z1736⟩,⟨Z2734,Z6498,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z331 72),Z4200,Z7735,(R u72 Z331 72)⟩,⟨Z1140,Z5177,Z1140,Z1140⟩,⟨Z2175,(R (R Z5743 u112 112) u120 120),Z2175,Z2175⟩,⟨Z3012,Z6692,Z3012,Z3012⟩⟩,⟨⟨Z543,(R Z4568 u100 100),Z543,Z543⟩,⟨Z1359,(R Z5317 u100 100),Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z5988,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z6865,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z696,(R Z4958 u103 103),Z696,Z696⟩,⟨(R u93 Z1494 93),(R Z5460 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z6184,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,Z7209,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z7322,(R u1 Z9 1)⟩,⟨(R u16 Z784 16),(R (R Z4999 u60 60) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1532 93),(R Z5504 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2558 113),Z6254,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z166 u8 8),Z4054,Z7591,(R Z166 u8 8)⟩,⟨Z999,Z5095,Z999,Z999⟩,⟨Z1822,Z5657,Z1822,Z1822⟩,⟨Z2828,Z6556,Z2828,Z2828⟩⟩,⟨⟨Z471,(R Z4298 u120 120),Z7779,Z471⟩,⟨Z1200,(R Z5203 u112 112),Z1200,Z1200⟩,⟨Z2217,(R (R Z5824 u103 103) u120 120),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6759,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z567,(R (R (R Z4712 u60 60) u120 120) u124 124),Z567,Z567⟩,⟨Z1410,Z5371,Z1410,Z1410⟩,⟨(R u109 Z2362 109),Z6036,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3376,Z6996,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7381,(R u65 Z34 65)⟩,⟨Z894,(R (R (R Z5033 u60 60) u103 103) u124 124),Z894,Z894⟩,⟨(R u93 Z1591 93),Z5535,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2613 113),Z6362,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,(R (R Z4110 u60 60) u124 124),Z7618,Z244⟩,⟨Z1025,Z5121,Z1025,Z1025⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5695 u60 60) u124 124),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u24 Z2858 24),Z6630,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z497,Z4396,Z7821,Z497⟩,⟨(R u93 Z1281 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2241,(R (R (R Z5854 u60 60) u112 112) u124 124),Z2241,Z2241⟩,⟨Z3232,Z6805,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z583 16),Z4915,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1440,(R Z5411 u112 112),Z1440,Z1440⟩,⟨(R u109 Z2421 109),Z6082,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3470,Z7064,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,Z7524,(R u65 Z66 65)⟩,⟨Z933,(R Z5053 u120 120),Z933,Z933⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5567 u112 112),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6424,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R Z4172 u112 112),Z7698,(R u102 (R u72 Z289 72) 102)⟩,⟨(R u93 Z1077 93),(R Z5151 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),(R Z5730 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,Z6666,Z2989,Z2989⟩⟩,⟨⟨Z518,(R Z4498 u120 120),Z7848,Z518⟩,⟨Z1344,(R (R Z5300 u60 60) u124 124),Z1344,Z1344⟩,⟨(R (R Z2292 u100 100) u124 124),Z5954,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3272,Z6844,Z3272,Z3272⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4934 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1475 29),Z5436,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2508 113),Z6142,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3546,Z7136,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,Z7551,(R u1 Z104 1)⟩,⟨Z982,Z5071,Z982,Z982⟩,⟨Z1765,(R (R Z5595 u60 60) u124 124),Z1765,Z1765⟩,⟨(R Z2760 u38 38),Z6512,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R u72 Z380 72),Z4232,Z7748,(R u72 Z380 72)⟩,⟨(R Z1145 u88 88),Z5181,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2182,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2182,Z2182⟩,⟨(R Z3023 u60 60),Z6700,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z547,(R (R (R Z4578 u60 60) u100 100) u124 124),Z547,Z547⟩,⟨Z1370,Z5328,Z1370,Z1370⟩,⟨(R u109 Z2320 109),Z5996,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,Z6869,Z3320,Z3320⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4963 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5470 u60 60) u100 100) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),Z6198,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,Z7250,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,Z7346,(R u65 Z19 65)⟩,⟨(R u16 Z793 16),Z5005,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1536 93),(R Z5516 u112 112),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),Z6268,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z178 72),Z4064,Z7598,(R u72 Z178 72)⟩,⟨Z1003,(R (R Z5099 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1832,Z5661,Z1832,Z1832⟩,⟨(R (R Z2836 u103 103) u120 120),Z6574,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z480,Z4314,Z7783,Z480⟩,⟨(R u24 Z1206 24),Z5215,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2223,(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),Z2223,Z2223⟩,⟨Z3158,Z6769,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4724 u60 60) u124 124),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1414,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1414,Z1414⟩,⟨Z2382,Z6050,Z2382,Z2382⟩,⟨Z3385,Z7017,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7492,(R u1 Z38 1)⟩,⟨Z908,(R (R Z5039 u60 60) u124 124),Z908,Z908⟩,⟨(R u93 Z1595 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4124,Z7624,(R (R Z270 u8 8) u38 38)⟩,⟨Z1035,Z5131,Z1035,Z1035⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2921 113),Z6640,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,(R Z4406 u120 120),Z7825,Z501⟩,⟨Z1304,(R Z5264 u120 120),Z1304,Z1304⟩,⟨Z2247,(R (R Z5860 u60 60) u124 124),Z2247,Z2247⟩,⟨Z3242,Z6811,Z3242,Z3242⟩⟩,⟨⟨Z594,Z4919,Z594,Z594⟩,⟨Z1445,(R (R Z5416 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u16 Z2448 16),Z6092,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3489,Z7091,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7528,(R u65 Z71 65)⟩,⟨Z957,Z5057,Z957,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5573 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6432,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4180 u60 60) u124 124),Z7712,(R u102 Z293 102)⟩,⟨Z1095,(R (R Z5168 u103 103) u120 120),Z1095,Z1095⟩,⟨Z2151,(R Z5734 u120 120),Z2151,Z2151⟩,⟨(R Z2993 u124 124),Z6676,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z528,(R Z4534 u112 112),Z528,Z528⟩,⟨Z1349,(R (R (R Z5307 u60 60) u120 120) u124 124),Z1349,Z1349⟩,⟨(R u45 Z2298 45),Z5962,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3279,Z6849,Z3279,Z3279⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4938,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5443,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,Z7153,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,Z7556,(R u65 Z118 65)⟩,⟨Z986,Z5077,Z986,Z986⟩,⟨Z1786,(R Z5603 u112 112),Z1786,Z1786⟩,⟨(R u102 Z2779 102),Z6524,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4240 u120 120),Z7753,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u24 Z1154 24),(R Z5186 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2186,(R (R Z5751 u60 60) u124 124),Z2186,Z2186⟩,⟨Z3043,Z6712,Z3043,Z3043⟩⟩,⟨⟨Z555,(R (R Z4634 u103 103) u120 120),Z555,Z555⟩,⟨Z1381,(R (R Z5337 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2324 109),Z6008,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z6874,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z729 16),Z4968,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1504 29),(R Z5489 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),Z6210,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3613,Z7260,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7357,(R u65 Z23 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z5009 u60 60) u124 124),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1566 29),(R Z5524 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),Z6276,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z191 u100 100),Z4078,Z7602,(R Z191 u100 100)⟩,⟨(R u24 Z1007 24),Z5104,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1839 u40 40),(R (R (R Z5669 u60 60) u100 100) u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2841,Z6582,Z2841,Z2841⟩⟩,⟨⟨Z485,Z4346,Z7789,Z485⟩,⟨(R u24 Z1214 24),(R Z5227 u103 103),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2232,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2232,Z2232⟩,⟨Z3183,Z6795,Z3183,Z3183⟩⟩,⟨⟨Z575,Z4905,Z575,Z575⟩,⟨Z1424,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1424,Z1424⟩,⟨(R u45 Z2386 45),Z6062,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3417,Z7029,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7497,(R u1 Z42 1)⟩,⟨Z923,(R (R Z5044 u60 60) u124 124),Z923,Z923⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z5545 u100 100),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2647,Z6400,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z276 72),Z4132,Z7629,(R u72 Z276 72)⟩,⟨Z1039,Z5137,Z1039,Z1039⟩,⟨(R u102 Z1975 102),(R Z5710 u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2942,Z6651,Z2942,Z2942⟩⟩,⟨⟨Z505,Z4418,Z7832,Z505⟩,⟨Z1323,(R (R (R Z5274 u60 60) u100 100) u124 124),Z1323,Z1323⟩,⟨Z2255,(R (R Z5865 u112 112) u120 120),Z2255,Z2255⟩,⟨Z3259,Z6817,Z3259,Z3259⟩⟩,⟨⟨Z601,Z4923,Z601,Z601⟩,⟨Z1453,(R Z5421 u100 100),Z1453,Z1453⟩,⟨(R u49 Z2491 49),Z6118,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3496,Z7103,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3849,Z7534,(R u1 Z90 1)⟩,⟨Z962,Z5061,Z962,Z962⟩,⟨Z1712,(R (R Z5577 u112 112) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2714 113),Z6444,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4190,Z7726,(R Z323 u8 8)⟩,⟨(R u24 Z1111 24),(R Z5173 u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2164,(R Z5739 u120 120),Z2164,Z2164⟩,⟨Z2997,Z6682,Z2997,Z2997⟩⟩,⟨⟨Z536,(R (R Z4544 u60 60) u124 124),Z536,Z536⟩,⟨Z1355,(R (R Z5311 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u45 Z2312 45),Z5974,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z6853,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z671,Z4953,Z671,Z671⟩,⟨(R u93 Z1490 93),(R Z5456 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z6168,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,Z7165,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,Z7563,(R u65 Z128 65)⟩,⟨Z991,(R Z5084 u120 120),Z991,Z991⟩,⟨Z1811,(R (R (R Z5614 u60 60) u100 100) u124 124),Z1811,Z1811⟩,⟨Z2795,Z6536,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),Z4256,Z7761,(R u65 Z446 65)⟩,⟨Z1187,(R (R Z5190 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2197,(R (R (R Z5776 u60 60) u100 100) u124 124),Z2197,Z2197⟩,⟨(R Z3047 u124 124),Z6738,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z559,(R (R Z4664 u60 60) u124 124),Z559,Z559⟩,⟨Z1389,(R (R Z5349 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2329,Z6016,Z2329,Z2329⟩,⟨Z3353,Z6878,Z3353,Z3353⟩⟩,⟨⟨(R Z772 u80 80),(R Z4974 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5495 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),Z6224,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3635,Z7276,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7310,(R u1 Z4 1)⟩,⟨(R u16 Z780 16),Z4990,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1529 93),(R Z5501 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2555 113),Z6244,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3902,Z7587,(R Z163 u8 8)⟩,⟨(R u24 Z996 24),Z5089,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1817 u103 103),(R (R Z5650 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2807,Z6550,Z2807,Z2807⟩⟩,⟨⟨Z460,(R Z4274 u100 100),Z7776,Z460⟩,⟨(R Z1197 u88 88),Z5197,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,(R (R (R Z5786 u60 60) u100 100) u124 124),Z2209,Z2209⟩,⟨Z3105,Z6751,Z3105,Z3105⟩⟩,⟨⟨Z564,(R (R (R Z4698 u60 60) u112 112) u124 124),Z564,Z564⟩,⟨Z1407,(R Z5363 u100 100),Z1407,Z1407⟩,⟨(R u45 Z2339 45),Z6028,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3372,Z6992,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z7377,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5030 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5531,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),Z6350,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4104 u112 112),Z7615,(R u65 Z227 65)⟩,⟨Z1019,Z5113,Z1019,Z1019⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5691,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2851,Z6592,Z2851,Z2851⟩⟩,⟨⟨Z492,(R (R Z4360 u60 60) u124 124),Z7818,Z492⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R Z5232 u60 60) u124 124),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2238,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2238,Z2238⟩,⟨Z3209,Z6801,Z3209,Z3209⟩⟩,⟨⟨Z580,Z4910,Z580,Z580⟩,⟨(R Z1437 u60 60),(R (R Z5408 u112 112) u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2397 45),Z6076,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3456,Z7058,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,Z7517,(R u65 Z63 65)⟩,⟨Z930,(R Z5050 u112 112),Z930,Z930⟩,⟨(R Z1655 u80 80),(R (R Z5561 u103 103) u112 112),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2653 u60 60),Z6414,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R Z4160 u103 103),Z7692,(R u102 (R u72 Z286 72) 102)⟩,⟨(R u29 Z1056 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z2002 u40 40),(R (R Z5727 u103 103) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2970 u60 60),Z6660,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z510,(R Z4474 u100 100),Z7844,Z510⟩,⟨Z1333,(R (R Z5295 u60 60) u124 124),Z1333,Z1333⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z5870 u60 60) u120 120) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3266,Z6841,Z3266,Z3266⟩⟩,⟨⟨(R Z612 u80 80),Z4931,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5428 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2505 49),Z6132,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,Z7131,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3857,Z7547,(R u1 Z101 1)⟩,⟨Z971,(R Z5068 u112 112),Z971,Z971⟩,⟨(R Z1737 u38 38),(R (R Z5584 u60 60) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2749,Z6500,Z2749,Z2749⟩⟩,⟨⟨(R u72 Z332 72),Z4210,Z7736,(R u72 Z332 72)⟩,⟨(R Z1142 u88 88),(R Z5178 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2176,(R (R (R Z5744 u60 60) u112 112) u124 124),Z2176,Z2176⟩,⟨Z3015,Z6693,Z3015,Z3015⟩⟩,⟨⟨Z544,(R (R Z4573 u100 100) u120 120),Z544,Z544⟩,⟨Z1360,(R Z5322 u112 112),Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z5990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,Z6866,Z3317,Z3317⟩⟩,⟨⟨Z715,Z4959,Z715,Z715⟩,⟨(R u93 Z1495 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z6192,Z2522,Z2522⟩,⟨Z3582,Z7210,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,Z7323,(R u1 Z11 1)⟩,⟨(R u16 Z787 16),Z5001,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1533 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2575,Z6256,Z2575,Z2575⟩⟩,⟨⟨(R Z167 u8 8),Z4056,Z7592,(R Z167 u8 8)⟩,⟨(R u24 Z1000 24),Z5096,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1826,(R Z5658 u112 112),Z1826,Z1826⟩,⟨Z2831,Z6560,Z2831,Z2831⟩⟩,⟨⟨Z472,(R Z4300 u120 120),Z7780,Z472⟩,⟨(R u24 Z1202 24),(R (R Z5205 u60 60) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2219,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6760,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z568,(R Z4716 u120 120),Z568,Z568⟩,⟨Z1411,(R Z5375 u100 100),Z1411,Z1411⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6038,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3378,Z7002,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7389,Z35⟩,⟨Z904,Z5036,Z904,Z904⟩,⟨(R u93 Z1592 93),Z5536,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,(R (R Z4112 u60 60) u124 124),Z7619,Z247⟩,⟨Z1029,(R Z5123 u120 120),Z1029,Z1029⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5696,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2861 u40 40),Z6632,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z498,(R Z4402 u112 112),Z7822,Z498⟩,⟨(R u93 Z1286 93),(R Z5253 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2242,Z2242⟩,⟨Z3234,Z6807,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z584 16),(R Z4916 u112 112),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1441,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1441,Z1441⟩,⟨(R u109 Z2424 109),Z6086,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3471,Z7082,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,Z7525,(R u65 Z67 65)⟩,⟨Z934,(R (R Z5054 u60 60) u124 124),Z934,Z934⟩,⟨Z1659,(R Z5568 u120 120),Z1659,Z1659⟩,⟨(R (R Z2677 u100 100) u120 120),Z6426,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z290,(R Z4174 u120 120),Z7699,Z290⟩,⟨(R u93 Z1082 93),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R Z5731 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6668,Z2990,Z2990⟩⟩,⟨⟨Z519,(R (R Z4502 u60 60) u124 124),Z7850,Z519⟩,⟨Z1345,(R (R (R Z5304 u60 60) u112 112) u124 124),Z1345,Z1345⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z5956,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3273,Z6845,Z3273,Z3273⟩⟩,⟨⟨(R Z617 u80 80),Z4935,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1483 29),Z5437,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z6144,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3547,Z7138,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,Z7552,(R u65 Z115 65)⟩,⟨Z983,Z5072,Z983,Z983⟩,⟨Z1770,Z5597,Z1770,Z1770⟩,⟨(R u102 Z2768 102),Z6514,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4234 u112 112),Z7749,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1146,Z5182,Z1146,Z1146⟩,⟨Z2183,(R Z5748 u120 120),Z2183,Z2183⟩,⟨Z3037,Z6704,Z3037,Z3037⟩⟩,⟨⟨Z548,(R (R (R Z4580 u60 60) u100 100) u124 124),Z548,Z548⟩,⟨Z1374,(R Z5330 u100 100),Z1374,Z1374⟩,⟨(R u109 Z2321 109),Z6002,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,Z6870,Z3323,Z3323⟩⟩,⟨⟨(R Z721 u80 80),Z4964,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5483 u103 103) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),Z6200,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,Z7251,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7353,(R u65 Z20 65)⟩,⟨(R u16 Z796 16),Z5006,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1554 29),(R Z5517 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),Z6270,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z179 72),Z4065,Z7599,(R u72 Z179 72)⟩,⟨Z1004,Z5100,Z1004,Z1004⟩,⟨Z1833,Z5662,Z1833,Z1833⟩,⟨(R (R Z2837 u103 103) u120 120),Z6576,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z481,Z4316,Z7786,Z481⟩,⟨(R u24 Z1208 24),(R Z5217 u112 112),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2224,(R (R Z5831 u103 103) u112 112),Z2224,Z2224⟩,⟨Z3169,Z6770,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4726 u60 60) u124 124),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1415,(R Z5380 u100 100),Z1415,Z1415⟩,⟨(R u45 Z2383 45),Z6052,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3386,Z7020,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,Z7494,(R u1 Z39 1)⟩,⟨Z920,Z5041,Z920,Z920⟩,⟨Z1606,Z5540,Z1606,Z1606⟩,⟨Z2626,Z6380,Z2626,Z2626⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4126,Z7625,(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1036 u88 88),Z5132,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5703 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2933 113),Z6644,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,(R Z4407 u120 120),Z7828,Z502⟩,⟨Z1307,(R (R Z5265 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2249,(R (R Z5861 u60 60) u124 124),Z2249,Z2249⟩,⟨Z3245,Z6812,Z3245,Z3245⟩⟩,⟨⟨Z595,Z4920,Z595,Z595⟩,⟨Z1447,Z5418,Z1447,Z1447⟩,⟨(R u16 Z2454 16),Z6096,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3491,Z7097,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3842,Z7530,Z87⟩,⟨Z958,Z5058,Z958,Z958⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5574 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4184,Z7718,Z300⟩,⟨(R u24 Z1096 24),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2152,(R (R Z5735 u60 60) u124 124),Z2152,Z2152⟩,⟨(R Z2994 u124 124),Z6678,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z531,(R Z4536 u112 112),Z531,Z531⟩,⟨Z1351,(R Z5308 u120 120),Z1351,Z1351⟩,⟨(R u45 Z2299 45),Z5964,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3280,Z6850,Z3280,Z3280⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4942 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5446 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),Z6154,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,Z7156,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,Z7559,(R u65 Z125 65)⟩,⟨Z988,(R Z5078 u100 100),Z988,Z988⟩,⟨Z1788,(R Z5604 u120 120),Z1788,Z1788⟩,⟨(R u102 Z2780 102),Z6528,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z406,(R (R Z4242 u60 60) u124 124),Z7755,Z406⟩,⟨(R u24 Z1155 24),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2187,Z5752,Z2187,Z2187⟩,⟨Z3044,Z6731,Z3044,Z3044⟩⟩,⟨⟨Z556,(R (R Z4636 u103 103) u120 120),Z556,Z556⟩,⟨Z1382,(R Z5342 u100 100),Z1382,Z1382⟩,⟨(R u109 Z2325 109),Z6010,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,Z6875,Z3337,Z3337⟩⟩,⟨⟨Z750,(R Z4971 u103 103),Z750,Z750⟩,⟨(R u29 Z1505 29),(R Z5490 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),Z6212,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,Z7272,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,Z7360,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5010,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5526,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),Z6280,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z4080,Z7604,Z194⟩,⟨(R u24 Z1008 24),(R Z5107 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1843 u40 40),(R Z5681 u103 103),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u24 Z2844 24),Z6584,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z486,(R Z4350 u112 112),Z7790,Z486⟩,⟨(R u24 Z1216 24),Z5228,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2233,(R Z5839 u120 120),Z2233,Z2233⟩,⟨Z3195,Z6796,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z576 16),Z4906,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1425,(R Z5399 u120 120),Z1425,Z1425⟩,⟨(R u45 Z2393 45),Z6064,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3422,Z7030,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,Z7500,(R u1 Z43 1)⟩,⟨Z924,Z5045,Z924,Z924⟩,⟨Z1639,(R (R Z5547 u100 100) u120 120),Z1639,Z1639⟩,⟨(R Z2649 u60 60),Z6406,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4134,Z7631,(R u102 (R u72 Z277 72) 102)⟩,⟨(R Z1040 u88 88),(R Z5140 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1989,(R (R (R Z5714 u60 60) u100 100) u124 124),Z1989,Z1989⟩,⟨Z2946,Z6652,Z2946,Z2946⟩⟩,⟨⟨Z506,Z4420,Z7835,Z506⟩,⟨Z1327,(R Z5286 u103 103),Z1327,Z1327⟩,⟨Z2257,(R (R (R Z5866 u60 60) u112 112) u124 124),Z2257,Z2257⟩,⟨Z3260,Z6833,Z3260,Z3260⟩⟩,⟨⟨Z605,Z4924,Z605,Z605⟩,⟨Z1456,(R Z5423 u103 103),Z1456,Z1456⟩,⟨(R u49 Z2492 49),Z6120,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3498,Z7118,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3850,Z7535,(R u1 Z91 1)⟩,⟨Z967,Z5062,Z967,Z967⟩,⟨(R Z1733 u38 38),(R (R (R Z5578 u60 60) u112 112) u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2719 113),Z6448,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z325 u8 8),Z4192,Z7729,(R Z325 u8 8)⟩,⟨Z1114,(R Z5174 u120 120),Z1114,Z1114⟩,⟨Z2165,(R (R Z5740 u60 60) u124 124),Z2165,Z2165⟩,⟨(R Z2998 u124 124),Z6683,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z539,Z4546,Z539,Z539⟩,⟨Z1356,Z5312,Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z5978,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3312 u120 120) u124 124),Z6855,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4954,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1491 93),Z5457,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),Z6172,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3577,Z7168,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,Z7565,(R u65 Z129 65)⟩,⟨Z992,(R (R Z5085 u60 60) u124 124),Z992,Z992⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5635 u60 60) u124 124),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2796,Z6542,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z4258,Z7762,(R u65 Z447 65)⟩,⟨Z1190,(R (R Z5191 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2198,(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),Z2198,Z2198⟩,⟨(R Z3048 u124 124),Z6741,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z560,(R Z4676 u112 112),Z560,Z560⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z6020,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3355,Z6880,Z3355,Z3355⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4976 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),Z6228,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3637,Z7277,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7314,(R u1 Z5 1)⟩,⟨(R u16 Z781 16),Z4991,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1530 93),(R Z5502 u112 112),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2556 113),Z6250,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z164 u8 8),Z4050,Z7588,(R Z164 u8 8)⟩,⟨Z997,Z5091,Z997,Z997⟩,⟨Z1820,(R (R Z5651 u60 60) u124 124),Z1820,Z1820⟩,⟨Z2809,Z6552,Z2809,Z2809⟩⟩,⟨⟨Z462,(R Z4276 u100 100),Z7777,Z462⟩,⟨(R Z1198 u88 88),(R Z5198 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,(R (R (R Z5787 u60 60) u100 100) u124 124),Z2210,Z2210⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6754,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z565,(R (R (R Z4700 u60 60) u112 112) u124 124),Z565,Z565⟩,⟨Z1408,(R Z5368 u112 112),Z1408,Z1408⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6030,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3373,Z6994,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7378,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5031 u103 103) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5532 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2605 113),Z6352,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4106 u120 120),Z7616,(R u65 Z232 65)⟩,⟨Z1023,Z5114,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5693 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u24 Z2853 24),Z6596,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z495,Z4378,Z7819,Z495⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5234,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2239,(R Z5849 u120 120),Z2239,Z2239⟩,⟨Z3211,Z6802,Z3211,Z3211⟩⟩,⟨⟨Z581,(R Z4913 u103 103),Z581,Z581⟩,⟨(R Z1438 u60 60),(R (R (R Z5409 u60 60) u112 112) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2398 45),Z6078,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3460,Z7061,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,Z7521,(R u65 Z64 65)⟩,⟨Z931,(R (R (R Z5051 u60 60) u120 120) u124 124),Z931,Z931⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5563 u60 60) u103 103) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2654 u60 60),Z6416,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u72 Z287 72),Z4164,Z7694,(R u72 Z287 72)⟩,⟨(R u93 Z1070 93),Z5146,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),(R (R Z5728 u103 103) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z6662,Z2978,Z2978⟩⟩,⟨⟨Z511,(R Z4476 u100 100),Z7845,Z511⟩,⟨Z1335,Z5296,Z1335,Z1335⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z5871 u120 120),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3267,Z6842,Z3267,Z3267⟩⟩,⟨⟨(R Z613 u80 80),(R Z4932 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),Z5432,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),Z6134,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,Z7132,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,Z7549,(R u1 Z102 1)⟩,⟨Z972,(R Z5069 u120 120),Z972,Z972⟩,⟨(R u102 Z1756 102),(R (R Z5585 u60 60) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2757 u38 38),Z6508,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u72 Z334 72),Z4212,Z7737,(R u72 Z334 72)⟩,⟨(R Z1143 u88 88),(R Z5179 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2177,(R Z5745 u112 112),Z2177,Z2177⟩,⟨Z3017,Z6696,Z3017,Z3017⟩⟩,⟨⟨Z545,(R (R Z4576 u100 100) u120 120),Z545,Z545⟩,⟨Z1368,(R Z5323 u120 120),Z1368,Z1368⟩,⟨(R u109 Z2318 109),Z5992,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,Z6867,Z3318,Z3318⟩⟩,⟨⟨(R Z718 u80 80),Z4960,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1496 93),Z5462,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),Z6194,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3585,Z7222,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3653,Z7326,(R u1 Z12 1)⟩,⟨(R u16 Z789 16),(R Z5002 u100 100),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1534 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),Z6258,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z172 72),Z4060,Z7593,(R u72 Z172 72)⟩,⟨(R u24 Z1001 24),(R Z5097 u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1827,(R Z5659 u120 120),Z1827,Z1827⟩,⟨(R (R Z2834 u103 103) u120 120),Z6564,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z475,(R (R Z4302 u60 60) u124 124),Z7781,Z475⟩,⟨(R u24 Z1203 24),Z5208,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2220,(R Z5827 u103 103),Z2220,Z2220⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6765,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z569,(R Z4718 u120 120),Z569,Z569⟩,⟨Z1412,(R Z5376 u100 100),Z1412,Z1412⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6040,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,Z7390,(R u1 Z36 1)⟩,⟨Z906,(R Z5037 u112 112),Z906,Z906⟩,⟨(R u93 Z1593 93),(R Z5537 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4120,Z7621,(R Z268 u8 8)⟩,⟨Z1030,(R (R Z5124 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5697,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2895 49),Z6634,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z499,(R Z4404 u112 112),Z7823,Z499⟩,⟨(R u93 Z1287 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,(R Z5858 u120 120),Z2243,Z2243⟩,⟨Z3235,Z6808,Z3235,Z3235⟩⟩,⟨⟨Z585,(R Z4917 u120 120),Z585,Z585⟩,⟨Z1442,(R Z5413 u120 120),Z1442,Z1442⟩,⟨(R (R Z2433 u103 103) u112 112),Z6088,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3472,Z7085,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,Z7526,(R u65 Z69 65)⟩,⟨Z936,(R (R Z5055 u60 60) u124 124),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5569 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6428,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4176 u120 120),Z7700,(R u102 Z291 102)⟩,⟨(R u93 Z1083 93),(R Z5166 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2136,Z5732,Z2136,Z2136⟩,⟨Z2991,Z6672,Z2991,Z2991⟩⟩,⟨⟨Z522,(R (R Z4504 u60 60) u124 124),Z7851,Z522⟩,⟨Z1347,(R Z5305 u112 112),Z1347,Z1347⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z5958,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3274,Z6846,Z3274,Z3274⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4936,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5438 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6146,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3550,Z7139,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,Z7553,(R u65 Z116 65)⟩,⟨Z984,Z5073,Z984,Z984⟩,⟨Z1771,(R Z5600 u103 103),Z1771,Z1771⟩,⟨(R u102 Z2770 102),Z6518,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4236 u112 112),Z7750,(R u104 (R u72 Z386 72) 104)⟩,⟨(R Z1147 u88 88),(R (R (R Z5184 u60 60) u112 112) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2184,(R Z5749 u120 120),Z2184,Z2184⟩,⟨Z3038,Z6708,Z3038,Z3038⟩⟩,⟨⟨Z550,(R Z4588 u100 100),Z550,Z550⟩,⟨Z1377,(R Z5335 u112 112),Z1377,Z1377⟩,⟨(R u109 Z2322 109),Z6004,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,Z6872,Z3325,Z3325⟩⟩,⟨⟨Z722,Z4965,Z722,Z722⟩,⟨Z1500,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2528 49),Z6206,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3595,Z7258,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,Z7355,(R u65 Z21 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z5007 u112 112),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),Z6272,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z181,Z4068,Z7600,Z181⟩,⟨Z1005,Z5101,Z1005,Z1005⟩,⟨Z1834,(R Z5666 u100 100),Z1834,Z1834⟩,⟨(R (R Z2838 u103 103) u120 120),Z6578,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z482,Z4326,Z7787,Z482⟩,⟨(R u24 Z1210 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2225,(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),Z2225,Z2225⟩,⟨Z3181,Z6774,Z3181,Z3181⟩⟩,⟨⟨Z573,(R (R Z4728 u60 60) u124 124),Z573,Z573⟩,⟨Z1416,(R Z5381 u100 100),Z1416,Z1416⟩,⟨(R u45 Z2384 45),Z6058,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3412,Z7021,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7495,(R u1 Z40 1)⟩,⟨Z921,(R Z5042 u112 112),Z921,Z921⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5541,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2628,Z6382,Z2628,Z2628⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4128,Z7626,(R (R Z273 u8 8) u38 38)⟩,⟨(R Z1037 u88 88),(R (R Z5135 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5705 u60 60) u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2934 113),Z6648,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z503,(R (R Z4410 u60 60) u124 124),Z7829,Z503⟩,⟨Z1321,Z5266,Z1321,Z1321⟩,⟨Z2251,(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),Z2251,Z2251⟩,⟨Z3254,Z6813,Z3254,Z3254⟩⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨Z1450,Z5419,Z1450,Z1450⟩,⟨(R Z2456 u40 40),Z6100,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3493,Z7100,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3843,Z7532,Z88⟩,⟨Z959,Z5059,Z959,Z959⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5575,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),Z6436,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,Z4186,Z7722,Z320⟩,⟨(R u24 Z1107 24),(R Z5171 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨(R Z2995 u124 124),Z6680,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z533,(R Z4538 u120 120),Z533,Z533⟩,⟨Z1353,(R Z5309 u120 120),Z1353,Z1353⟩,⟨(R u45 Z2302 45),Z5966,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3284,Z6851,Z3284,Z3284⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4947 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5448,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z6156,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3569,Z7157,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,Z7560,(R u65 Z126 65)⟩,⟨Z989,Z5082,Z989,Z989⟩,⟨Z1789,(R (R Z5605 u60 60) u124 124),Z1789,Z1789⟩,⟨(R Z2782 u120 120),Z6532,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4244 u60 60) u124 124),Z7759,(R u1 Z408 1)⟩,⟨(R u24 Z1158 24),(R Z5188 u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2188,(R Z5768 u100 100),Z2188,Z2188⟩,⟨Z3045,Z6734,Z3045,Z3045⟩⟩,⟨⟨Z557,(R Z4646 u103 103),Z557,Z557⟩,⟨Z1383,Z5345,Z1383,Z1383⟩,⟨(R u109 Z2326 109),Z6012,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z6876,Z3351,Z3351⟩⟩,⟨⟨Z767,Z4972,Z767,Z767⟩,⟨(R u29 Z1506 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),Z6214,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,Z7273,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,Z7363,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5011,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5527 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2591 49),Z6284,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4084 u100 100),Z7612,(R u1 Z195 1)⟩,⟨Z1009,(R Z5110 u112 112),Z1009,Z1009⟩,⟨Z1871,(R (R Z5683 u103 103) u120 120),Z1871,Z1871⟩,⟨Z2845,Z6586,Z2845,Z2845⟩⟩,⟨⟨Z488,(R Z4354 u120 120),Z7793,Z488⟩,⟨(R u24 Z1219 24),Z5229,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2235,(R (R Z5840 u60 60) u124 124),Z2235,Z2235⟩,⟨Z3206,Z6797,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z577 16),Z4907,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1427,(R (R Z5400 u60 60) u124 124),Z1427,Z1427⟩,⟨(R u45 Z2394 45),Z6066,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3424,Z7033,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,Z7512,(R u1 Z44 1)⟩,⟨Z925,Z5046,Z925,Z925⟩,⟨Z1645,(R (R (R Z5548 u60 60) u100 100) u124 124),Z1645,Z1645⟩,⟨(R Z2650 u60 60),Z6408,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u102 Z282 102),Z4136,Z7688,(R u102 Z282 102)⟩,⟨(R Z1041 u88 88),Z5141,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1990,(R Z5715 u100 100),Z1990,Z1990⟩,⟨Z2953,Z6654,Z2953,Z2953⟩⟩,⟨⟨Z507,(R (R Z4458 u60 60) u124 124),Z7839,Z507⟩,⟨Z1328,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1328,Z1328⟩,⟨Z2260,(R (R (R Z5867 u60 60) u112 112) u124 124),Z2260,Z2260⟩,⟨Z3261,Z6834,Z3261,Z3261⟩⟩,⟨⟨Z606,Z4925,Z606,Z606⟩,⟨Z1460,Z5424,Z1460,Z1460⟩,⟨(R u49 Z2493 49),Z6126,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3500,Z7124,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,Z7536,(R u1 Z92 1)⟩,⟨Z968,(R Z5065 u103 103),Z968,Z968⟩,⟨(R Z1734 u38 38),(R Z5579 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2720 113),Z6494,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4194,Z7732,(R u72 Z328 72)⟩,⟨Z1127,(R (R Z5175 u60 60) u124 124),Z1127,Z1127⟩,⟨Z2166,Z5741,Z2166,Z2166⟩,⟨Z2999,Z6684,Z2999,Z2999⟩⟩,⟨⟨Z541,Z4549,Z541,Z541⟩,⟨Z1357,Z5313,Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3314 u112 112) u120 120),Z6863,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨(R u16 Z685 16),Z4955,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1492 93),Z5458,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),Z6178,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,Z7183,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,Z7566,(R u65 Z130 65)⟩,⟨Z993,Z5086,Z993,Z993⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5640 u60 60) u124 124),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2797,Z6544,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z452 65),Z4260,Z7763,(R u65 Z452 65)⟩,⟨Z1193,Z5192,Z1193,Z1193⟩,⟨Z2199,(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),Z2199,Z2199⟩,⟨(R Z3049 u124 124),Z6743,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z561,(R Z4680 u120 120),Z561,Z561⟩,⟨Z1395,(R Z5353 u100 100),Z1395,Z1395⟩,⟨(R u45 Z2332 45),Z6022,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,Z6882,Z3357,Z3357⟩⟩,⟨⟨(R Z774 u80 80),Z4977,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1510 29),Z5497,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),Z6232,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,Z7285,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,Z7319,(R u1 Z8 1)⟩,⟨(R u16 Z783 16),(R Z4997 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),Z6252,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z165,Z4052,Z7590,Z165⟩,⟨Z998,(R Z5094 u103 103),Z998,Z998⟩,⟨Z1821,(R Z5653 u100 100),Z1821,Z1821⟩,⟨Z2810,Z6554,Z2810,Z2810⟩⟩,⟨⟨Z465,(R Z4294 u112 112),Z7778,Z465⟩,⟨(R Z1199 u88 88),Z5202,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2212,(R (R Z5819 u103 103) u120 120),Z2212,Z2212⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6755,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1409,(R (R Z5370 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2361 109),Z6034,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3375,Z6995,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7379,(R u65 Z32 65)⟩,⟨Z883,(R (R Z5032 u103 103) u120 120),Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z5534 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),Z6358,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4108 u120 120),Z7617,(R u65 Z233 65)⟩,⟨Z1024,(R Z5119 u103 103),Z1024,Z1024⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5694 u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u24 Z2855 24),Z6600,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z496,(R Z4392 u103 103),Z7820,Z496⟩,⟨(R u29 Z1255 29),(R Z5243 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2240,(R (R Z5851 u60 60) u124 124),Z2240,Z2240⟩,⟨Z3216,Z6803,Z3216,Z3216⟩⟩,⟨⟨(R u16 Z582 16),Z4914,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1439 u60 60),(R Z5410 u112 112),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2420 109),Z6080,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3465,Z7063,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,Z7522,(R u65 Z65 65)⟩,⟨Z932,(R Z5052 u120 120),Z932,Z932⟩,⟨(R (R Z1657 u80 80) u88 88),Z5566,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z6422,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R Z4170 u112 112),Z7696,(R u102 (R u72 Z288 72) 102)⟩,⟨(R u93 Z1076 93),Z5147,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,Z6664,Z2979,Z2979⟩⟩,⟨⟨Z512,Z4490,Z7846,Z512⟩,⟨Z1342,(R Z5298 u112 112),Z1342,Z1342⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z5872 u60 60) u124 124),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3268,Z6843,Z3268,Z3268⟩⟩,⟨⟨Z615,(R Z4933 u120 120),Z615,Z615⟩,⟨(R u29 Z1473 29),(R Z5433 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),Z6136,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3545,Z7133,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,Z7550,(R u1 Z103 1)⟩,⟨Z979,(R (R Z5070 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1762 u100 100),Z5592,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2758 u38 38),Z6510,(R Z2758 u38 38),(R Z2758 u38 38)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4224 u103 103),Z7740,(R Z352 u103 103)⟩,⟨(R Z1144 u88 88),(R (R Z5180 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2178,(R Z5746 u112 112),Z2178,Z2178⟩,⟨Z3018,Z6697,Z3018,Z3018⟩⟩,⟨⟨Z546,(R (R (R Z4577 u60 60) u100 100) u124 124),Z546,Z546⟩,⟨Z1369,(R (R Z5324 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2319 109),Z5994,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,Z6868,Z3319,Z3319⟩⟩,⟨⟨(R Z719 u80 80),(R Z4961 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1497 93),Z5463,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),Z6196,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3586,Z7248,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,Z7327,(R u1 Z18 1)⟩,⟨(R u16 Z790 16),(R Z5004 u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1535 93),Z5508,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),Z6260,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z173 72),Z4062,Z7596,(R u72 Z173 72)⟩,⟨(R u24 Z1002 24),(R Z5098 u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1828,(R (R Z5660 u60 60) u124 124),Z1828,Z1828⟩,⟨(R Z2835 u120 120),Z6568,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z478,(R (R Z4304 u60 60) u124 124),Z7782,Z478⟩,⟨(R u24 Z1205 24),Z5211,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2222,(R (R (R Z5828 u103 103) u112 112) u120 120),Z2222,Z2222⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6766,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4722 u60 60) u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1413,(R (R Z5378 u100 100) u120 120),Z1413,Z1413⟩,⟨(R u109 Z2365 109),Z6046,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3384,Z7016,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7490,(R u1 Z37 1)⟩,⟨Z907,(R Z5038 u120 120),Z907,Z907⟩,⟨(R u93 Z1594 93),(R Z5538 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),Z6374,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4122,Z7622,(R (R Z269 u8 8) u38 38)⟩,⟨Z1031,(R Z5130 u103 103),Z1031,Z1031⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2901 49),Z6636,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z500,(R Z4405 u120 120),Z7824,Z500⟩,⟨(R u93 Z1292 93),(R Z5260 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2246,(R Z5859 u120 120),Z2246,Z2246⟩,⟨Z3237,Z6809,Z3237,Z3237⟩⟩,⟨⟨Z593,(R (R Z4918 u60 60) u124 124),Z593,Z593⟩,⟨Z1444,(R (R Z5415 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u16 Z2442 16),Z6090,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3488,Z7088,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7527,(R u65 Z70 65)⟩,⟨Z941,Z5056,Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5570,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6430,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4178 u60 60) u124 124),Z7704,(R u102 Z292 102)⟩,⟨Z1091,(R (R Z5167 u103 103) u112 112),Z1091,Z1091⟩,⟨Z2150,(R Z5733 u112 112),Z2150,Z2150⟩,⟨Z2992,Z6674,Z2992,Z2992⟩⟩,⟨⟨Z525,Z4510,Z525,Z525⟩,⟨Z1348,(R Z5306 u112 112),Z1348,Z1348⟩,⟨(R u45 Z2297 45),Z5960,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3278,Z6847,Z3278,Z3278⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4937,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z6148,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3563,Z7152,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,Z7555,(R u65 Z117 65)⟩,⟨Z985,Z5074,Z985,Z985⟩,⟨Z1772,Z5601,Z1772,Z1772⟩,⟨(R u102 Z2777 102),Z6520,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4238 u120 120),Z7752,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1148,(R Z5185 u112 112),Z1148,Z1148⟩,⟨Z2185,(R (R Z5750 u60 60) u124 124),Z2185,Z2185⟩,⟨Z3042,Z6709,Z3042,Z3042⟩⟩,⟨⟨Z551,(R (R Z4632 u103 103) u112 112),Z551,Z551⟩,⟨Z1380,(R Z5336 u120 120),Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z6006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,Z6873,Z3328,Z3328⟩⟩,⟨⟨Z724,Z4967,Z724,Z724⟩,⟨(R u29 Z1501 29),Z5488,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),Z6208,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3596,Z7259,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z7356,(R u65 Z22 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z5008 u120 120),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1565 29),Z5521,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),Z6274,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z184 72),Z4074,Z7601,(R u72 Z184 72)⟩,⟨(R u24 Z1006 24),Z5103,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1838,(R (R Z5668 u100 100) u120 120),Z1838,Z1838⟩,⟨(R Z2839 u103 103),Z6580,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z483,(R Z4332 u100 100),Z7788,Z483⟩,⟨(R u24 Z1212 24),Z5223,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2229,(R (R Z5833 u103 103) u120 120),Z2229,Z2229⟩,⟨Z3182,Z6793,Z3182,Z3182⟩⟩,⟨⟨Z574,Z4904,Z574,Z574⟩,⟨Z1419,(R (R Z5392 u103 103) u112 112),Z1419,Z1419⟩,⟨(R u45 Z2385 45),Z6060,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3413,Z7026,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,Z7496,(R u1 Z41 1)⟩,⟨Z922,(R Z5043 u120 120),Z922,Z922⟩,⟨(R u24 Z1624 24),(R Z5544 u100 100),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2644,Z6386,Z2644,Z2644⟩⟩,⟨⟨(R u72 Z275 72),Z4130,Z7628,(R u72 Z275 72)⟩,⟨(R Z1038 u88 88),Z5136,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z5706 u60 60) u124 124),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2939 113),Z6649,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z504,(R (R Z4412 u60 60) u124 124),Z7831,Z504⟩,⟨Z1322,Z5267,Z1322,Z1322⟩,⟨Z2253,(R (R Z5864 u112 112) u120 120),Z2253,Z2253⟩,⟨Z3258,Z6815,Z3258,Z3258⟩⟩,⟨⟨Z600,Z4922,Z600,Z600⟩,⟨Z1451,Z5420,Z1451,Z1451⟩,⟨(R u49 Z2490 49),Z6114,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,Z7102,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,Z7533,(R u1 Z89 1)⟩,⟨Z960,Z5060,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),Z6440,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4188,Z7725,(R Z321 u8 8)⟩,⟨(R u24 Z1108 24),Z5172,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2159,(R Z5738 u112 112),Z2159,Z2159⟩,⟨(R Z2996 u124 124),Z6681,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z534,(R (R Z4542 u60 60) u124 124),Z534,Z534⟩,⟨Z1354,(R (R Z5310 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u45 Z2306 45),Z5968,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3294,Z6852,Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4949 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6164,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,Z7162,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,Z7562,(R u65 Z127 65)⟩,⟨(R u24 Z990 24),(R Z5083 u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1791,Z5606,Z1791,Z1791⟩,⟨Z2787,Z6534,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4254,Z7760,(R u65 Z434 65)⟩,⟨Z1167,(R Z5189 u120 120),Z1167,Z1167⟩,⟨Z2189,(R (R (R Z5771 u60 60) u100 100) u124 124),Z2189,Z2189⟩,⟨(R Z3046 u124 124),Z6735,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z558,(R Z4648 u103 103),Z558,Z558⟩,⟨Z1388,(R Z5347 u112 112),Z1388,Z1388⟩,⟨(R u109 Z2328 109),Z6014,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,Z6877,Z3352,Z3352⟩⟩,⟨⟨(R Z771 u80 80),Z4973,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1507 29),Z5493,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z6220,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,Z7274,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,Z7364,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5014 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R Z5528 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),Z6288,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z218,(R Z4092 u103 103),Z7613,Z218⟩,⟨Z1017,(R Z5111 u120 120),Z1017,Z1017⟩,⟨(R u45 Z1886 45),(R Z5689 u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u24 Z2847 24),Z6588,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z489,(R Z4356 u120 120),Z7795,Z489⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5230 u112 112),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2236,Z5841,Z2236,Z2236⟩,⟨Z3207,Z6799,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z578 16),Z4908,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1434,(R (R Z5405 u60 60) u124 124),Z1434,Z1434⟩,⟨(R u45 Z2395 45),Z6068,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3427,Z7043,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,Z7513,(R u1 Z45 1)⟩,⟨Z926,(R (R (R Z5048 u60 60) u112 112) u124 124),Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5550 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2651,Z6410,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z284 72),Z4146,Z7690,(R u72 Z284 72)⟩,⟨Z1042,(R Z5143 u112 112),Z1042,Z1042⟩,⟨Z1996,(R Z5716 u100 100),Z1996,Z1996⟩,⟨Z2956,Z6656,Z2956,Z2956⟩⟩,⟨⟨Z508,(R (R Z4460 u60 60) u124 124),Z7841,Z508⟩,⟨Z1330,(R Z5291 u103 103),Z1330,Z1330⟩,⟨(R Z2266 u60 60),(R Z5868 u112 112),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3263,Z6838,Z3263,Z3263⟩⟩,⟨⟨Z607,Z4926,Z607,Z607⟩,⟨(R Z1461 u124 124),(R Z5426 u112 112),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2496 49),Z6128,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3501,Z7128,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3855,Z7538,(R u1 Z99 1)⟩,⟨Z969,Z5066,Z969,Z969⟩,⟨(R Z1735 u38 38),(R Z5580 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2731,Z6496,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z329 72),Z4196,Z7734,(R u72 Z329 72)⟩,⟨Z1139,Z5176,Z1139,Z1139⟩,⟨Z2174,Z5742,Z2174,Z2174⟩,⟨Z3011,Z6688,Z3011,Z3011⟩⟩,⟨⟨Z542,Z4550,Z542,Z542⟩,⟨Z1358,Z5316,Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z5986,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),Z6864,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4956 u100 100),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1493 93),(R Z5459 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),Z6182,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3579,Z7202,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3885,Z7578,Z141⟩,⟨(R u24 Z994 24),Z5087,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5644 u60 60) u112 112) u124 124),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2801,Z6546,Z2801,Z2801⟩⟩,⟨⟨Z455,Z4270,Z7765,Z455⟩,⟨(R Z1195 u88 88),Z5193,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2203,(R (R Z5784 u100 100) u120 120),Z2203,Z2203⟩,⟨(R Z3050 u124 124),Z6745,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z562,(R (R Z4684 u60 60) u124 124),Z562,Z562⟩,⟨Z1396,Z5357,Z1396,Z1396⟩,⟨(R u45 Z2333 45),Z6024,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,Z6894,Z3359,Z3359⟩⟩,⟨⟨Z776,Z4985,Z776,Z776⟩,⟨(R u93 Z1527 93),Z5498,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z6238,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,Z7286,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32422 ok32422)
