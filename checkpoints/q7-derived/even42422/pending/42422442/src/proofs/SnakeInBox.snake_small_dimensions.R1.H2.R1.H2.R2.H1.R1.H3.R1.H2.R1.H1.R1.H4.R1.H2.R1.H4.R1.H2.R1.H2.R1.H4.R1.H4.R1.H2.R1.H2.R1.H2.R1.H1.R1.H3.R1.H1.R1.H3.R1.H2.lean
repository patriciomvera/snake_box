import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 140748495257636) (lf 57349)) (node (lf 96218610196615) (lf 13423108168) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512007) (lf 7527172396562072010796) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 118755510911044) (lf 7315726437) (lf 7315726437))) (node (node (lf 110512261111943) (lf 3178833) (lf 17180917840) (lf 110512261111943)) (node (lf 1433647) (lf 7379454313390888255504) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 8265060178308352278580) (lf 16040681671) (lf 16040681671)) (node (lf 9224444023324234301610) (lf 9127460872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957263) (lf 3506559) (lf 1062977062656868420) (lf 5435957263)) (node (lf 135802102669491) (lf 6346436652957855711262) (lf 135802102669491) (lf 135802102669491)) (node (lf 103366625961301253300994070) (lf 7822338331533634011208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419347177) (lf 972854491232108556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5972860937) (lf 900814488306475052) (lf 5972860937) (lf 5972860937)) (node (lf 8389107757) (lf 139648580960286) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 16845488142) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719037) (lf 8707908119275567382548) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3326247) (lf 11140726822) (lf 1597579)) (node (lf 57728185999399) (lf 1135019264605519939) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 9372026947921477763116) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008067021611172) (lf 138005219033168) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 11476787339) (lf 3440987) (lf 140753461313646) (lf 11476787339)) (node (lf 1071961176664227982) (lf 95667175669776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192781) (lf 7527136373262611120182) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 74772159954952) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 1080971122617221136) (lf 1044953867785797712) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 9371720695450234617886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 8855446073854818779212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329169461) (lf 9002749776382260445198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 1080959579020197934) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 8264961092519480180776) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 1130537656955863062) (lf 8523604055) (lf 8523604055)) (node (lf 141304358887615) (lf 108861718052886) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 9445831935316424818726) (lf 10000375941)) (node (lf 128105521160329) (lf 1080987068958376032) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 8265006131814288850990) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 5534689829625983565832) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758505101) (lf 3260777) (lf 9076689898154307928120) (lf 13758505101)) (node (lf 93089501971846011145191444) (lf 9371765723749927010320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 9298167919530025418806) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574767) (lf 1098953083654373384) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3691241495) (lf 900806791724818462) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719529) (lf 8855256897381701435422) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509781) (lf 138552827412566) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041811574325428) (lf 9003056021156922195982) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 794641) (lf 864791188510081078) (lf 794641) (lf 794641)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 6510288977) (lf 1130533259983028262) (lf 6510288977) (lf 6510288977)) (node (lf 70926084087873) (lf 82468741349398) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 15972810820) (lf 10134560903)) (node (lf 1417261) (lf 17046683715) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9298167915131978907694) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 7969669054559328321544) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956871) (lf 3342711) (lf 1062958370958917700) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 9371864802941729341456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 116561118134336) (lf 134704470319253) (lf 134704470319253)) (node (lf 16040911023) (lf 666609715228344332) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419851398) (lf 1144001175226966046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564861) (lf 112160789856286) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 74771354312712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050110474928310) (lf 129752305074196) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99517145063557) (lf 12885450816) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 16846323828) (lf 1892581) (lf 1892581)) (node (lf 1157563658807279808) (lf 9003074039953478221846) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 8781478931584518651940) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1135017070347386952) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 112161729380396) (lf 14430036103) (lf 14430036103)) (node (lf 7852630117) (lf 138005219033156) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261177481) (lf 3375445) (lf 134154915053656) (lf 110512261177481)) (node (lf 11142328850567594852390) (lf 7527046280379342618640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14966907023) (lf 8265096207105371308084) (lf 14966907023) (lf 14966907023)) (node (lf 68726792478765) (lf 130851011411976) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435957257) (lf 878294295977984016) (lf 1044943972181082182) (lf 5435957257)) (node (lf 101717107859607) (lf 7895963155152276619294) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 9371864833728054919240) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753663541480) (lf 9002983962463372509196) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 729145) (lf 11543273516) (lf 729145) (lf 729145)) (node (lf 16980123837) (lf 8855211866882985787432) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 16845537300) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 738672806824542230) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1089541) (lf 3440941) (lf 134151559610406) (lf 1089541)) (node (lf 57727112224777) (lf 963886881576763476) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 7896017207143898185774) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 1130534362850115672) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 3408225) (lf 891813885987291192) (lf 42334217707533)) (node (lf 16308936883) (lf 7527082309176361648144) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 8265042165009354391606) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057627309) (lf 1098953083654275080) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 1134986279256612880) (lf 1062977062656868432) (lf 1220629)) (node (lf 35737953558581) (lf 9371729702649489375262) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 131955086458956) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 118756785979406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 104464276177038) (lf 1144009973803499566) (lf 104464276177038) (lf 104464276177038)) (node (lf 8523341871) (lf 8855301938875533361192) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 11006148635) (lf 1843423) (lf 1843423)) (node (lf 9445881521099197104318) (lf 129752439291926) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1105927) (lf 3473723) (lf 118759604551736) (lf 1105927)) (node (lf 8560118005452542083208) (lf 1135030259721961539) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127556839325832) (lf 109962840309806) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577781927) (lf 7969660047360073564168) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 3285391) (lf 1071957873766563896) (lf 112711552835717)) (node (lf 101716973740181) (lf 8855301925681393827856) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 138550679928886) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 8707836055084459556872) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546408279781031942) (lf 918841536971112478) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717040857256) (lf 7896071241543333707806) (lf 101717040857256) (lf 101717040857256)) (node (lf 1008925627905638600) (lf 9372026976508780085344) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13798700558169410289718) (lf 9002686729286012026900) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 319523) (lf 12215148598) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 9298122875837170237480) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345490649) (lf 1153059504457252902) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358904033) (lf 1098960780235669526) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 118760544075846) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 6346391609265000529936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 139649654702126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 9076473698983914684424) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938911371) (lf 3375485) (lf 118753162035268) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 9371900831738748370960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269854716114) (lf 117660629778496) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856946281) (lf 9395798028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825393685) (lf 864783498371137576) (lf 3825393685) (lf 3825393685)) (node (lf 1564851) (lf 8265105202209998159902) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1130522262853320712) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 828743700665794580) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 1135014321366990912) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 7896017206044386557996) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 1130512370469748792) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 6789149506826970382372) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 8560262117887677497380) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1008918473160097859) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 1130531063107223622) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812294115631238) (lf 3490133) (lf 130857453863016) (lf 900812294115631238)) (node (lf 131403384971407) (lf 9297933711458680799248) (lf 131403384971407) (lf 131403384971407)) (node (lf 122059348295822) (lf 9298122882434240004148) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722466349) (lf 828737102790721544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724123619464) (lf 864770297789153296) (lf 1107994367903793222) (lf 79724123619464)) (node (lf 135801968418983) (lf 9371702681051725103134) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 131954818023496) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 82472901722126) (lf 16443662547) (lf 16443662547))) (node (node (lf 221203) (lf 1144021519279570988) (lf 221203) (lf 221203)) (node (lf 1548461) (lf 8264925063722461151272) (lf 1548461) (lf 1548461)) (node (lf 16980353237) (lf 1130537656821645332) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 8707601875600417259542) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 9002839861568947552294) (lf 2483134469)) (node (lf 92919941079177) (lf 14228676692) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 7084369475098456277038) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 1130537662458789992) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 3514795) (lf 1062950674377506872) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 98965710602256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632368042000) (lf 112162400469046) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298240007368016167116) (lf 8560181037701221892104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283283) (lf 1144021517400522768) (lf 1153051255569743952) (lf 117110136283283)) (node (lf 4362543159) (lf 8264952079822667284510) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348809) (lf 139651667968076) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664461493) (lf 140747018862606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 999903581552427150) (lf 864790088998453300) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 7527172394363048755240) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 1130537657895387172) (lf 17114587351) (lf 17114587351)) (node (lf 70927023841377) (lf 140747555733526) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764803079) (lf 3440961) (lf 134152767569976) (lf 4764803079)) (node (lf 3154485291) (lf 16107044931) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 7896161322331974303790) (lf 7181279307) (lf 7181279307)) (node (lf 62129453998121) (lf 9076464691784659927048) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 3457393) (lf 9076770962947600744504) (lf 25840603766799)) (node (lf 103916265447589) (lf 7896107262643771342864) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 7896125303430559924288) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734831) (lf 8707908112678497615880) (lf 17114734831) (lf 17114734831))) (node (node (lf 100615985488007) (lf 1008893184392585246) (lf 100615985488007) (lf 100615985488007)) (node (lf 499763) (lf 9371810767442782191646) (lf 499763) (lf 499763)) (node (lf 123159866671304) (lf 138554572243056) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310323415) (lf 7969732111551181389844) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1466531) (lf 918839888039215168) (lf 1466531) (lf 1466531)) (node (lf 140750441922744) (lf 9371954888128416448552) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942040) (lf 655387) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224686273) (lf 1044917583902015510) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13356032135) (lf 3408201) (lf 135253218738246) (lf 13356032135)) (node (lf 130303739125925) (lf 7084261372214724771856) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 7527136372163099492404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1049465172316979368) (lf 9002749773083725561864) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480967) (lf 3473789) (lf 134148203872324) (lf 10671480967)) (node (lf 65424767508503) (lf 123154966773776) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269854716052) (lf 9298167925027583557696) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 70926084186193) (lf 129751768203276) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 729111) (lf 11275624488) (lf 729111) (lf 729111)) (node (lf 2056371) (lf 8855446048566051340318) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1153059502443986952) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1062930883168206868) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 1144021520621748288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 9297969755648862617644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1130537659237564472) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 108862657576996) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 9445795905419894161444) (lf 1335431)) (node (lf 31338833174565) (lf 13691543628) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852103) (lf 123156845821996) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1130538759688732742) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033287691) (lf 3490135) (lf 134156257230956) (lf 5033287691)) (node (lf 855780147877691534) (lf 7527055287578597376016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978770662473870) (lf 131953475846196) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873069) (lf 8560117987306438590472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82814444134824463330082835) (lf 918813493921603600) (lf 8707908146763358076998) (lf 82814444134824463330082835)) (node (lf 135801968320663) (lf 8264916051025648255006) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 8855392030659290234956) (lf 118211661586583) (lf 118211661586583)) (node (lf 16309182643) (lf 6789140487533087719438) (lf 16309182643) (lf 16309182643))) (node (node (lf 14765162636) (lf 878307492130979886) (lf 14765162636) (lf 14765162636)) (node (lf 4362592311) (lf 98967321215016) (lf 4362592311) (lf 4362592311)) (node (lf 2072797) (lf 1130504671606538262) (lf 2072797) (lf 2072797)) (node (lf 115457138711704186097745982) (lf 747680006079299606) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 1044926379995037734) (lf 4630814725)) (node (lf 128104447402121) (lf 14362894422) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 100067235512366) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1153059509691744372) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940485) (lf 3342691) (lf 7969885253729721565240) (lf 9731940485)) (node (lf 64325255864357) (lf 7527091316375616405520) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 117659958689846) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 972852292208951304) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283269) (lf 878297595452440606) (lf 9445831971600308535400) (lf 117110136283269)) (node (lf 3825639465) (lf 7084369466302363254814) (lf 3825639465) (lf 3825639465)) (node (lf 6510288981) (lf 131955623329876) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980596) (lf 1044913185855504398) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 4362330129) (lf 12080930868) (lf 4362330129) (lf 4362330129)) (node (lf 17114325175) (lf 7896125290236420390952) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 137999849914406) (lf 17114587295) (lf 17114587295)) (node (lf 70927023611969) (lf 9002839852772854530070) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 655428) (lf 2617434119)) (node (lf 11745452171) (lf 16912769148) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 9371900848231422787630) (lf 1925323) (lf 1925323)) (node (lf 13282128667113555558440) (lf 6789077433839769534472) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96216999387275) (lf 3309941) (lf 9445831945212029468728) (lf 96216999387275)) (node (lf 134702591025317) (lf 7822338300747308433424) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974708232082422267924) (lf 9298077853035035983936) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203773485231) (lf 9445795890026731372552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819742003734659206) (lf 13087522846) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516147) (lf 7822338308443889827870) (lf 516147) (lf 516147)) (node (lf 778323) (lf 1130494775062216712) (lf 778323) (lf 778323)) (node (lf 1144050111280365782) (lf 108861583835156) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274414894044026257412) (lf 1008911880586788928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 139649252048936) (lf 581699) (lf 581699)) (node (lf 843877) (lf 16846225512) (lf 843877) (lf 843877)) (node (lf 1157564759124345024) (lf 9002983967960930648086) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4899282953) (lf 3391821) (lf 15838576720) (lf 4899282953)) (node (lf 1062952877763674276) (lf 86871082516496) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 120960038027404) (lf 9298023803242437673012) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040960235) (lf 7969741112153366380552) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 3383707) (lf 1062968266563715140) (lf 1187857)) (node (lf 93696104703966975552176150) (lf 9372026932528314974224) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 9372026958916594040896) (lf 65426915254295) (lf 65426915254295)) (node (lf 13577380161132188991568) (lf 828739302619283468) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 172041) (lf 783720904101576748) (lf 172041) (lf 172041)) (node (lf 4362575917) (lf 131951999451166) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130512367516958732) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 1098959680724140052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88859811084653856798556166) (lf 954873085252239432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 8265006130714777223212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 108856349327387) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3391763) (lf 7305739405685070168100) (lf 90117)) (node (lf 127005338443943) (lf 13422362691) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 109962706092076) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 138003205521476) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454789) (lf 3211601) (lf 127557845188696) (lf 92918464454789)) (node (lf 25841409253391) (lf 8264898028930557345808) (lf 25841409253391) (lf 25841409253391)) (node (lf 13624729743) (lf 8855355988668131672116) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 118756383326216) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 3539327) (lf 1099005860212703300) (lf 1140957193)) (node (lf 105015777091751) (lf 6715371534432717832222) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 8855355999663247949896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011731837160) (lf 972854491232206860) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5973155861) (lf 900827139401121836) (lf 5973155861) (lf 5973155861)) (node (lf 12953559221) (lf 9372080983420424912926) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 1130533258372415502) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 6125057705276382412822) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335443) (lf 3375401) (lf 118758396592166) (lf 1335443)) (node (lf 57727112241161) (lf 1135019269370642508) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 138550008840236) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 140754333728848) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3473755) (lf 135256305746036) (lf 13624270987)) (node (lf 3691421747) (lf 9297942718657935556624) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 8265006136212335362102) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823917) (lf 972852292208853000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161207443) (lf 10939924496) (lf 1062968266563715152) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 7527055295275178770462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076770979996205891734) (lf 123158993305676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781667380) (lf 101164599672846) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2080563215) (lf 11678277678) (lf 2080563215) (lf 2080563215)) (node (lf 4228309023) (lf 100066832859176) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1130538756467507222) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388959) (lf 10066984982) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 12348588088) (lf 11074117765)) (node (lf 828755251310133384) (lf 15033720928) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 105564793733166) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 3309929) (lf 9445624779629170049080) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 7527136352371890192400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 9371954895824997842998) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666995246) (lf 1107960283043332104) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5838725143) (lf 900806791725080606) (lf 5838725143) (lf 5838725143)) (node (lf 106115288703145) (lf 100066161770526) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441764553) (lf 139652339056726) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023543) (lf 6789077440436839301140) (lf 2023543) (lf 2023543))) (node (node (lf 794689) (lf 900827140072210486) (lf 794689) (lf 794689)) (node (lf 11806492703664705601592) (lf 116559507521576) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8657838169) (lf 1130534359494672422) (lf 8657838169) (lf 8657838169)) (node (lf 141304359002353) (lf 972859988790247446) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 16375513156) (lf 11208302727)) (node (lf 59926403915789) (lf 17047249022) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 9371954891426951331886) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 8559964864919107715080) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938927759) (lf 3449251) (lf 1098987168514752580) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 8265096187314162008080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007239381) (lf 9371900858127027437632) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718383) (lf 6051207673089068548108) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026205551422750854) (lf 1144021518340046878) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 9298077834343338311710) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 137997836648456) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 130851816718356) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229469349) (lf 13087801408) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 95669054717996) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 16846340214) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 9076897045045469675542) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 9002839860469435924516) (lf 1106053)) (node (lf 127005875364007) (lf 1144024269602144328) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503777927) (lf 9371864818334892130348) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 140754333728836) (lf 7315693637) (lf 7315693637))) (node (node (lf 756683911430455428) (lf 3391829) (lf 135254426697816) (lf 756683911430455428)) (node (lf 11142328850567594852366) (lf 8264916043329066860560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040648847) (lf 116560312827956) (lf 16040648847) (lf 16040648847)) (node (lf 68727060930661) (lf 134149546344456) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 79724190736521) (lf 774698305241579536) (lf 1062958370958999622) (lf 79724190736521)) (node (lf 135802102669479) (lf 8264898036627138740254) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 116561655005256) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753663525096) (lf 9003074034455920082956) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5973155849) (lf 13087637548) (lf 5973155849) (lf 5973155849)) (node (lf 12685058221) (lf 94569274638376) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 1130504671472320532) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 7305649325995941199894) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3457325) (lf 135251071254566) (lf 872488965)) (node (lf 57728185999369) (lf 1080980466318344259) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 8264952088618760306734) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 1153059507812696152) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797105876965343236) (lf 3440993) (lf 101160439021624) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 7822230214356251344912) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 109963377180726) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127590605) (lf 1107960283043233800) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704687637) (lf 1135014318145765392) (lf 1099005860212703312) (lf 5704687637)) (node (lf 31339772813353) (lf 7084360459103108497438) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 9298239989218691383372) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 127552879132686) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 122056462221454) (lf 1144021519413788718) (lf 122056462221454) (lf 122056462221454)) (node (lf 8523341855) (lf 105564391079976) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 11006861348) (lf 17114603743) (lf 17114603743)) (node (lf 9408965512754617893054) (lf 130851950936086) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 127555697705016) (lf 1006706695)) (node (lf 1044936279962468488) (lf 1144037461594194016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044953874296258696) (lf 7822338317239982850094) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758734477) (lf 3342703) (lf 1098979471933440056) (lf 13758734477)) (node (lf 134702591025331) (lf 105562780467216) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 139650191573046) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735783) (lf 9002983960264349253640) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488019) (lf 954849988058832926) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897448) (lf 8855301933377975222302) (lf 105565532897448) (lf 105565532897448)) (node (lf 123159866687700) (lf 138553498501216) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310421719) (lf 9445408587055846572052) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1351843) (lf 12214362166) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 8855446054063609479208) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 16845832248) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358904001) (lf 1107967979624628246) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 127556637229126) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 6420178585559972954128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827885064449117683724) (lf 9372080992216517935150) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 9445408580458776805384) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671480971) (lf 3391869) (lf 127550328799300) (lf 10671480971)) (node (lf 1499191) (lf 8265105194513416765456) (lf 1499191) (lf 1499191)) (node (lf 990910679573217428) (lf 9371909865326282195008) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856946257) (lf 108861046964236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5972877333) (lf 900827139132686376) (lf 5972877333) (lf 5972877333)) (node (lf 1564843) (lf 8855401012569777553438) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 1130531058946473992) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 7969822183543728963604) (lf 2089211) (lf 2089211))) (node (node (lf 6641602578041397330052) (lf 1144019866924613667) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904130) (lf 8264952087519248678956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 138001057972280) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 7969741127546529169444) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 9002983975657512042532) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1080976071694614604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964805) (lf 117659287601196) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 1130533262130511942) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812294115631236) (lf 3359063) (lf 134155988795496) (lf 900812294115631236)) (node (lf 105015105872015) (lf 9371720687753653223440) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855441318030) (lf 123157382692916) (lf 130855441318030) (lf 130855441318030)) (node (lf 68726792233005) (lf 7305739390291907379208) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731948684) (lf 878307490117713936) (lf 1153030364848586822) (lf 9731948684)) (node (lf 135801968418967) (lf 6641602572536254922782) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 138551887888456) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 675618014800035854) (lf 16443662515) (lf 16443662515))) (node (node (lf 12684796045) (lf 810743601377476654) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 7379508369780556333096) (lf 16980091053) (lf 16980091053)) (node (lf 1810645) (lf 1153059503249293332) (lf 1810645) (lf 1810645)) (node (lf 70927023792239) (lf 8781388851895389683734) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 91264834371622) (lf 4630618117)) (node (lf 128104447402149) (lf 1135023662652096579) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 7822239238048180518958) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 1153059508886437992) (lf 7986798663) (lf 7986798663))) (node (node (lf 11610988683) (lf 3162467) (lf 1098979471933341752) (lf 11610988683)) (node (lf 1482805) (lf 9371756716550672252944) (lf 1482805) (lf 1482805)) (node (lf 12396716465226405969936) (lf 8265096208204882935862) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9298240007368016167084) (lf 8707754990291166740488) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147925125) (lf 756694358199435294) (lf 1099009158747635792) (lf 12147925125)) (node (lf 3825655849) (lf 8855247890182446678046) (lf 3825655849) (lf 3825655849)) (node (lf 6510288983) (lf 9372081008709192351820) (lf 6510288983) (lf 6510288983)) (node (lf 139104664330421) (lf 9445561706144642564110) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253969) (lf 900827139937992756) (lf 253969) (lf 253969)) (node (lf 17114341567) (lf 7896107275837910876200) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 1153059504323035172) (lf 14967038111) (lf 14967038111)) (node (lf 70927023841345) (lf 7305739397988488773654) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543626759) (lf 3473729) (lf 135252279214136) (lf 1543626759)) (node (lf 11745468587) (lf 16107724912) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 8265096203806836424750) (lf 5167996939) (lf 5167996939)) (node (lf 13282160193960349040712) (lf 9445399573259522048008) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961376916589078724614) (lf 3482023) (lf 9445705844422462865464) (lf 9961376916589078724614)) (node (lf 103916265447573) (lf 8855337954478412857360) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 8265060184905422045248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735727) (lf 9003056017858387312648) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118208171532423) (lf 1080950779504255006) (lf 118208171532423) (lf 118208171532423)) (node (lf 499755) (lf 7896107270340352737310) (lf 499755) (lf 499755)) (node (lf 761939) (lf 139654083887216) (lf 761939) (lf 761939)) (node (lf 140204310323383) (lf 8560027921910960783380) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29140078370853) (lf 918839882200670272) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441906360) (lf 131952670539816) (lf 140750441906360) (lf 140750441906360)) (node (lf 140752589668572) (lf 1007696) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224555201) (lf 1062931982679932950) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1122313) (lf 3424585) (lf 140750776959046) (lf 1122313)) (node (lf 130303739125901) (lf 7379409277394614468624) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 8265006135112823734324) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110232232) (lf 91268592222216) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11745222791) (lf 3506557) (lf 135247849717828) (lf 11745222791)) (node (lf 65424633258023) (lf 9298167898639304491024) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 9371954901322555981888) (lf 1761367) (lf 1761367)) (node (lf 70926084153425) (lf 134149814779916) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3825393673) (lf 11274838056) (lf 3825393673) (lf 3825393673)) (node (lf 2056363) (lf 123155906297886) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 16845471756) (lf 2056403) (lf 2056403)) (node (lf 70926889558125) (lf 1098959680724041748) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8412526040113556504708) (lf 918844280247222339) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8264961094718503436332) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1107986671322202139) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 11006509092) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 9445831934216913190948) (lf 1597575)) (node (lf 22542605918217) (lf 13690830915) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 9298167914032467279916) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1153059506604736582) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3277145) (lf 135255768875116) (lf 9597722763)) (node (lf 1071961176664260774) (lf 7822203192758487072784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 9298239976024551850036) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639757) (lf 9076626821371245559816) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 954842291477438480) (lf 9003056051943247773766) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8855211861385427648542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 116561923440716) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 738668408778031118) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14765490324) (lf 900827139535339566) (lf 14765490324) (lf 14765490324)) (node (lf 4362592303) (lf 7084369471799921393704) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 137998776172566) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 7305658333195195957270) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3473717) (lf 1062940778772955174) (lf 9463472261)) (node (lf 101716168319113) (lf 1135024766928781398) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527523827993837576) (lf 9371765740242601426990) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 1153059509825962102) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 3178857) (lf 8560181064089500958776) (lf 95117487743109)) (node (lf 64325255864341) (lf 8264961079325340647440) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 9371909859828724056118) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 1044909887320621064) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087049461892) (lf 864780749256523806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543145) (lf 7527091324072197799966) (lf 4362543145) (lf 4362543145)) (node (lf 5973385289) (lf 138552693194836) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513849524) (lf 1098956382189256718) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6509813777) (lf 12080144436) (lf 6509813777) (lf 6509813777)) (node (lf 12819226783) (lf 8265060171711282511912) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (node (lf 70926889525345) (lf 9076626829067826954262) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 14496235588) (lf 4764917767)) (node (lf 15772016811) (lf 16912449603) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 117659421818926) (lf 1663115) (lf 1663115)) (node (lf 13282160193960348811304) (lf 675614715459846152) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9731956875) (lf 3162487) (lf 108857020432452) (lf 9731956875)) (node (lf 134702591025301) (lf 8855355968876922372112) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 9371864829330008408128) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040943791) (lf 78074720927756) (lf 16040943791) (lf 16040943791))) (node (node (lf 963857191810515078) (lf 1134993975838007326) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516139) (lf 7896125284738862252062) (lf 516139) (lf 516139)) (node (lf 778315) (lf 9127026696) (lf 778315) (lf 778315)) (node (lf 1144050111280365750) (lf 9932767252) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 99517413531813) (lf 1008911876090257472) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 9372080988917983051816) (lf 614467) (lf 614467)) (node (lf 876645) (lf 15838699628) (lf 876645) (lf 876645)) (node (lf 1157564759124213952) (lf 9076770944255903072278) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 79791760605864921497911300) (lf 3440973) (lf 15972810832) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 9297870661063897497616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129756131049612) (lf 9371810779537410097204) (lf 129756131049612) (lf 129756131049612)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140973581) (lf 3408255) (lf 1098997064119550020) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 138548129792016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 138551351017536) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192107241) (lf 8707691942095406694412) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 466965) (lf 864785697394393132) (lf 466965) (lf 466965)) (node (lf 8389140541) (lf 9298239963929923944478) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 1130522263121756172) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 8707836061681529323540) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88859811120682653817520134) (lf 963880284506996808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 8855301941074556616748) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990819) (lf 138001997414468) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 130852890460196) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548871) (lf 3277079) (lf 7969822192339821985828) (lf 548871)) (node (lf 100616656707719) (lf 13423370312) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 7896125292435443646508) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 138004279394372) (lf 7047258181) (lf 7047258181))) (node (node (lf 110510650499205) (lf 3244369) (lf 129756868477016) (lf 110510650499205)) (node (lf 34637770711055) (lf 92368640737296) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040681615) (lf 112162266251316) (lf 16040681615) (lf 16040681615)) (node (lf 68727060930667) (lf 127552476479496) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361882121) (lf 711647910458277904) (lf 1108013059601662020) (lf 44531361882121)) (node (lf 105015777091735) (lf 7379454321087469649950) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511405016791359471638) (lf 112163608428616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507124990184) (lf 1152998479011381260) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 466953) (lf 1080958476085649452) (lf 466953) (lf 466953)) (node (lf 12953559213) (lf 7527046293573482151976) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 1130493676355878932) (lf 8389369933) (lf 8389369933)) (node (lf 141304224653501) (lf 90170020102166) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597587) (lf 3375405) (lf 127554489745446) (lf 1597587)) (node (lf 31338833158153) (lf 1144026463994478659) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852101) (lf 139649520484396) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 1130531064315183192) (lf 7449944167) (lf 7449944167))) (node (node (lf 909820592747806859) (lf 3318163) (lf 140753863966836) (lf 909820592747806859)) (node (lf 12282405043) (lf 9371729694952907980816) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 105565330604086) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091597) (lf 1044909887320522760) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161436819) (lf 9664225296) (lf 1098997064119550032) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 8264925058224903012382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 9298167931624653324364) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724904574675183108148) (lf 9530015758) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86441664369572064459407374) (lf 11677491246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 7527136365566029725736) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 1153059503383511062) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 118757322850326) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 108863999754296) (lf 11074183301)) (node (lf 1044936279962468516) (lf 15033172035) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127557845983430) (lf 9371810776238875213870) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040911015) (lf 6789068426640514777096) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988677) (lf 3342697) (lf 1044936275599687736) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 7822284257551779889168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 131953610063926) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 1152996279988125704) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838921751) (lf 900827138461597726) (lf 5838921751) (lf 5838921751)) (node (lf 864792845495992488) (lf 7527136360068471586846) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509769) (lf 131956428636256) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 7969669061156398088212) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6510092305) (lf 918834384642531382) (lf 6510092305) (lf 6510092305)) (node (lf 141300197744825) (lf 8265105207707556298792) (lf 141300197744825) (lf 141300197744825)) (node (lf 8657838161) (lf 1130537658029604902) (lf 8657838161) (lf 8657838161)) (node (lf 141304359002337) (lf 1044917583901917206) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 17180917828) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 1144052856904466556) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 131953073193006) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 8707538817509052563464) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671497359) (lf 3187075) (lf 1107994367903711300) (lf 10671497359)) (node (lf 9002839869819446395028) (lf 8855391997673941401616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237781) (lf 8265105220901695832128) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372026984762366017710) (lf 675616914483101708) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 188437) (lf 774711505823563816) (lf 188437) (lf 188437)) (node (lf 1548459) (lf 8855392005370522796062) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 1130512367248523272) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 134150351650836) (lf 1024123) (lf 1024123))) (node (node (lf 125905424130181) (lf 1135012670153392192) (lf 125905424130181) (lf 125905424130181)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 17181925504) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 9445831926520331796502) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 9076626836764408348708) (lf 1138821)) (node (lf 6715398561535624495238) (lf 954875276826345539) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 8265096202707324796972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 138001997496390) (lf 7315693605) (lf 7315693605))) (node (node (lf 900799099506311300) (lf 3424597) (lf 140751984918616) (lf 900799099506311300)) (node (lf 96218744414351) (lf 8855211853688846254096) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845455) (lf 8265105214304626065460) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930637) (lf 135249057988616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79724123619464) (lf 810727102260609040) (lf 1071965570347958342) (lf 79724123619464)) (node (lf 135802102669463) (lf 8855193846986918133790) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 117661166649416) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913395) (lf 6051198666989325418510) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573028832359645192) (lf 1135001675037114412) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1548469) (lf 9297933724652820332584) (lf 1548469) (lf 1548469)) (node (lf 1843421) (lf 137998641954836) (lf 1843421) (lf 1843421)) (node (lf 9445872513899808129212) (lf 7969732112650693017622) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 140748629475366) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 14228414548) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933166948361) (lf 98967723868206) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 1130533264412213352) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731940491) (lf 3473761) (lf 972878680487919672) (lf 9731940491)) (node (lf 16308953267) (lf 8264952072126085890064) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 7896125297933001785398) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127590573) (lf 891787498379329544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147925139) (lf 1144003925214478352) (lf 1108013059601662032) (lf 12147925139)) (node (lf 3825655861) (lf 7527082316872943042590) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 9372026965513663807564) (lf 48934106603593) (lf 48934106603593)) (node (lf 134706483601589) (lf 129751902421006) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 122058542669974) (lf 819754099167117364) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575607) (lf 9298023796645367906344) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 16845668388) (lf 15101321375) (lf 15101321375)) (node (lf 2105473) (lf 134150485868566) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 129754720993336) (lf 1543577607)) (node (lf 1044936279962452104) (lf 1144037459110920259) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127557845983368) (lf 8265060175009817395246) (lf 127557845983368) (lf 127557845983368)) (node (lf 9076870068535266164902) (lf 8707529810309797806088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 1153022668267192376) (lf 7527046280383705464964)) (node (lf 134702322573477) (lf 9298023783451228373008) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 109964048269376) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 9076770936559321677832) (lf 16175194343) (lf 16175194343))) (node (node (lf 118208171532435) (lf 963857187447791646) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532881064) (lf 105563719991326) (lf 105565532881064) (lf 105565532881064)) (node (lf 119311374647496) (lf 139653010145376) (lf 119311374647496) (lf 119311374647496)) (node (lf 140204310421687) (lf 90169885884436) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1368227) (lf 13087719478) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 123156577386536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 2056260) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358772929) (lf 891795194960723990) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 129755660517446) (lf 11208417415)) (node (lf 11068532865973856010252) (lf 6641539514444890226704) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947084) (lf 8264961099116549947444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 90169080578056) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222795) (lf 3416479) (lf 129749620490308) (lf 11745222795)) (node (lf 31339772698647) (lf 117657408552976) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070630109332) (lf 8855446067257749012544) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856913489) (lf 9395896332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188425) (lf 918826693899681832) (lf 188425) (lf 188425)) (node (lf 2056383) (lf 117658348077086) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1130537656016338952) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 9445561709443177447444) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113757855906) (lf 1144019869408149568) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 8855247897879028072492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1130522266074546232) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 101166076067876) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 9076770951952484466724) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1080976068271767619) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 9298122878036193493036) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3408215) (lf 140753058660456) (lf 1138699)) (node (lf 131404458746023) (lf 6641611572038928285712) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528078) (lf 9298167918430513791028) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104396091627) (lf 828737103596027912) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731948680) (lf 900799095143686160) (lf 8560262136579375169606) (lf 9731948680)) (node (lf 105015642742935) (lf 7527046288075924013086) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 139651399532616) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 6125057700878335901710) (lf 16577880275) (lf 16577880275))) (node (node (lf 14832279693) (lf 878301994572759086) (lf 14832279693) (lf 14832279693)) (node (lf 2072765) (lf 7896017203845363302440) (lf 2072765) (lf 2072765)) (node (lf 16980353229) (lf 1130494776001740822) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634747998) (lf 9002749780780306956310) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 972868784883269670) (lf 2483200005)) (node (lf 101716168335497) (lf 14362632278) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 8264961095818015064110) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 1130537662727225452) (lf 7986798631) (lf 7986798631))) (node (node (lf 13758472331) (lf 3195235) (lf 1153022668267094072) (lf 13758472331)) (node (lf 64324987412517) (lf 7084369458605781860368) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716473473078722576) (lf 8265105215404137693238) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8855504637150434525356) (lf 9002902895471056437256) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408773) (lf 774706001822973982) (lf 9445831962804215513176) (lf 14295408773)) (node (lf 35737953542185) (lf 98966650126366) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401673) (lf 117661971955796) (lf 5973401673) (lf 5973401673)) (node (lf 134705544077493) (lf 1098956382189158414) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 532511) (lf 918833285130903604) (lf 532511) (lf 532511)) (node (lf 12819292335) (lf 109962437656616) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 16845684774) (lf 2089183) (lf 2089183)) (node (lf 70927023743073) (lf 828744800177422358) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 140749837434936) (lf 2617368583)) (node (lf 11611234443) (lf 1135039058432458864) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 8855392014166615818286) (lf 1679563) (lf 1679563)) (node (lf 13282160193960349040680) (lf 6124994647185017716744) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9961448981879765196806) (lf 3506545) (lf 9445777902016500924472) (lf 9961448981879765196806)) (node (lf 134702859493557) (lf 109960827043856) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762089264516544363790356) (lf 8855355995265201438784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194287) (lf 9076842994153359736840) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782210711) (lf 10940039198) (lf 118209782210711) (lf 118209782210711)) (node (lf 499739) (lf 8855337962174994251806) (lf 499739) (lf 499739)) (node (lf 761931) (lf 9372081028500401651824) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 101165002326036) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274378863047984037892) (lf 918841539252813888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 9298239969427482083368) (lf 1597507) (lf 1597507)) (node (lf 140752589668568) (lf 2056272) (lf 140752589668568) (lf 140752589668568)) (node (lf 141303419248833) (lf 1098960780235767830) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2751602697) (lf 3457353) (lf 14496235600) (lf 2751602697)) (node (lf 130303739076749) (lf 7526983229984559317008) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 8855301945472603127860) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992018976014504) (lf 7305658325498614562824) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11745353871) (lf 3539325) (lf 140746078945348) (lf 11745353871)) (node (lf 65424633159703) (lf 131951059927056) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 131954281152576) (lf 65426915254343) (lf 65426915254343)) (node (lf 13577380161132323242088) (lf 140746884644876) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5972877321) (lf 13087604776) (lf 5972877321) (lf 5972877321)) (node (lf 1126004373065187498) (lf 9298167906335885885470) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056395) (lf 1130504670935449612) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658419804) (lf 8707754996888236507156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 30239724216359) (lf 918844288233209928) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504451858498) (lf 7527136367765052981292) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 1130538758749208632) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 118758262374436) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 101166210285606) (lf 1204363)) (node (lf 57727112241189) (lf 13691805772) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 9371954890327439704108) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 138003205521488) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3359067) (lf 140753327095916) (lf 11476770955)) (node (lf 1071952929991475342) (lf 8264925050528321617936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 138550545711156) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639725) (lf 9445561702846107680776) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 1008885487811190800) (lf 9076843028238220197958) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 94568603549726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 9298113888429124780108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 7305649321597894688782) (lf 2007157) (lf 2007157))) (node (node (lf 14765490316) (lf 918829992434565166) (lf 14765490316) (lf 14765490316)) (node (lf 4362592287) (lf 7379517376979811090472) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 137998776270870) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953199) (lf 101165136543766) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 8560262118987189125158) (lf 10000343173)) (node (lf 128105521160357) (lf 1080987066810892384) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906183) (lf 7822284274044454305838) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 76974940848136) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 3211625) (lf 8707755016679445807160) (lf 112709673787525)) (node (lf 64325524299813) (lf 8855256889685120040976) (lf 64325524299813) (lf 64325524299813)) (node (lf 16309199059) (lf 8855446061760190873654) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 1062924286098538504) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 864777994370547742) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 7822239229252087496734) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 123159664394326) (lf 6510288969) (lf 6510288969)) (node (lf 1103514964915290292) (lf 1107963581578215438) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6510092319) (lf 13087703092) (lf 6510092319) (lf 6510092319)) (node (lf 17114325167) (lf 112161460944936) (lf 17114325167) (lf 17114325167)) (node (lf 8657838173) (lf 137999850012710) (lf 8657838173) (lf 8657838173)) (node (lf 70926889525313) (lf 9445561710542689075222) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 15570108484) (lf 4765048839)) (node (lf 15771984011) (lf 16913031292) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 8855446057362144362542) (lf 1679437) (lf 1679437)) (node (lf 13282160193960214593576) (lf 7305586267904576503816) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 87420906365063) (lf 3252619) (lf 972886377069330500) (lf 87420906365063)) (node (lf 134702322458773) (lf 112159850332176) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 8265096213702441074752) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114718439) (lf 9002650696090946486284) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870386419851410) (lf 1135014319085289502) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 8265060166213724373022) (lf 417835) (lf 417835)) (node (lf 680011) (lf 9127813128) (lf 680011) (lf 680011)) (node (lf 1144050111280234678) (lf 118757188632596) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 95119098552453) (lf 1080969474624847936) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 7822203208151649861676) (lf 680003) (lf 680003)) (node (lf 942181) (lf 16846258284) (lf 942181) (lf 942181)) (node (lf 9482770506746634698944) (lf 9445705825730765193238) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 92918464454791) (lf 3457357) (lf 16375513168) (lf 92918464454791)) (node (lf 1062952877763674252) (lf 6420223621556246741008) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 109963242962996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726059) (lf 9127362568) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 3441023) (lf 1108004263508508740) (lf 44531361898509)) (node (lf 101717107957927) (lf 139647641436176) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 139650862661696) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419363565) (lf 9002839847275296391180) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 729109) (lf 864785690951942188) (lf 729109) (lf 729109)) (node (lf 4094074925) (lf 9372026940224896368670) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1130531059214909452) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 9002983966861419020308) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811120685952352403462) (lf 1080973869248479299) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 105564659515436) (lf 14430052551) (lf 14430052551)) (node (lf 8929278100447367282850) (lf 16844980292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 134151425392676) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155659) (lf 3375385) (lf 8560118002699601379364) (lf 155659)) (node (lf 127004935774343) (lf 1135017065582231619) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503909063) (lf 8265060173910305767468) (lf 15503909063) (lf 15503909063)) (node (lf 7047258149) (lf 138005084799044) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111941) (lf 3342673) (lf 130856380121176) (lf 110512261111941)) (node (lf 61026049777679) (lf 6420241635954756255760) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845511) (lf 9298077846437966217268) (lf 16040845511) (lf 16040845511)) (node (lf 62129722712109) (lf 129751499767816) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5435957261) (lf 878288798419763216) (lf 972886377069412422) (lf 5435957261)) (node (lf 135802505339063) (lf 7527028273677414498334) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038389123694614) (lf 9298077857433082495048) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753663541484) (lf 8707836057283482812428) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 729097) (lf 11544059948) (lf 729097) (lf 729097)) (node (lf 1581245) (lf 8264916056523206393896) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 1130494775867523092) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131228) (lf 6789140491931134230550) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 129753513033766) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 1144026468625399884) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 9372080991117006307372) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 1130533263338471512) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3375457) (lf 140753998184566) (lf 1155085)) (node (lf 12148170899) (lf 7084360451406527102992) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 9371810780636921724982) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091565) (lf 1062924286098440200) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 945853788350218387) (lf 13087408144) (lf 1108004263508508752) (lf 945853788350218387)) (node (lf 1515577) (lf 95668115193886) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 9371954907919625748556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101521842143284) (lf 9530114062) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 105014031999119) (lf 1135014320159031342) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 8265006128515753967656) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 1130494776941264932) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099733975230) (lf 127553416003606) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 738671712145571973) (lf 3391803) (lf 12348686392) (lf 738671712145571973)) (node (lf 1044928033423917192) (lf 15033983072) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118760746303624) (lf 8855337970971087274030) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781959) (lf 666607516205088776) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758472325) (lf 3244399) (lf 1062950674377605176) (lf 13758472325)) (node (lf 101716973740197) (lf 8265006115321614434320) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 9372026953419035902006) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 8560262102494514708488) (lf 16175194347) (lf 16175194347))) (node (node (lf 47832447049751) (lf 918821190502998046) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897460) (lf 7822284265248361283614) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622493385) (lf 9298240000213807661152) (lf 123709622493385) (lf 123709622493385)) (node (lf 65427854778423) (lf 8707538824106122330132) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 303139) (lf 1008906378532118582) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 117659019165736) (lf 141300197728441) (lf 141300197728441)) (node (lf 106390194929471084095537232) (lf 1130538757541249062) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304359002305) (lf 1062931982679834646) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 13288210502) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 6198817656675055681552) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 9372026949020989390894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 9002686722688942260232) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745239183) (lf 3219847) (lf 1153030364848504900) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 116557896908816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 8855401031261475225664) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385))) (node (node (lf 1543675913) (lf 783718705078321192) (lf 1543675913) (lf 1543675913)) (node (lf 2056381) (lf 116558836432926) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 137997836746760) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 140747421515796) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499013) (lf 1135012667535679552) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 7527082324569524437036) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 138001057873976) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 91270471270436) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 972867685371641892) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1008918473160097827) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646665) (lf 116559775957036) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1130522267014070342) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812293645844612) (lf 3473749) (lf 129757942218856) (lf 900812293645844612)) (node (lf 131403384971431) (lf 94567664025616) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528134) (lf 117659824472116) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727060930605) (lf 140746616209416) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724123619464) (lf 864780748316999696) (lf 1098987168514834502) (lf 79724123619464)) (node (lf 100617327796375) (lf 92369580261406) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 123158724870216) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896691) (lf 6051207674188580175886) (lf 16577896691) (lf 16577896691))) (node (node (lf 253979) (lf 1135001672419401772) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 7895990182247599030312) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1130512368053829652) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 8560027923010472411158) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 7969822193439333613606) (lf 4630585349)) (node (lf 101716168335525) (lf 14227767363) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 9371756733043346669614) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1130534363923857512) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 3490145) (lf 1044936275599589432) (lf 95117487743115)) (node (lf 16308920467) (lf 8855247882485865283600) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078755400) (lf 8265060179407863906358) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 130307497500845) (lf 7969885227341442498568) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295408787) (lf 1143993478645571600) (lf 1099008059235991632) (lf 14295408787)) (node (lf 35737953558569) (lf 7896017198347805163550) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401685) (lf 138552156323916) (lf 5973401685) (lf 5973401685)) (node (lf 139104664461525) (lf 130851414065166) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 122058542669966) (lf 864790095440904244) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953575599) (lf 9371810772940340330536) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 1130504672546062372) (lf 1827031) (lf 1827031)) (node (lf 70927023841393) (lf 135249997512726) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 130854232637496) (lf 2617319431)) (node (lf 1400875) (lf 16107462768) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 112161863598126) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 9002677715489687502856) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3408241) (lf 9002983986652628320312) (lf 1171471)) (node (lf 134702322573461) (lf 7527172381168909221904) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045637) (lf 7822338327135587500096) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192058031) (lf 9445705818034183798792) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145171) (lf 1008895937332641822) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 9298023791147809767454) (lf 516157) (lf 516157)) (node (lf 123159866687688) (lf 9372081019704308629600) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805995245751) (lf 6789140490831622602772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1400995) (lf 900827140743299136) (lf 1400995) (lf 1400995)) (node (lf 140750441922748) (lf 9298167911833444024360) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709958095064) (lf 16845946950) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304224686305) (lf 8707754997987748134934) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 130855172161606) (lf 13355901063)) (node (lf 95119232770189) (lf 6715326490739862650896) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 100067638165556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992019110461608) (lf 7969732104954111623176) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 96217938911367) (lf 3441021) (lf 130849266335812) (lf 96217938911367)) (node (lf 65424767508519) (lf 8855446040869469945872) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 123158187999296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722695761) (lf 118756651761676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 466967) (lf 1080956280485314600) (lf 466967) (lf 466967)) (node (lf 1466539) (lf 9298122870339612098590) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130538755527983112) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 891794094777991188) (lf 2056427) (lf 2056427))) (node (node (lf 8412490009117514285188) (lf 1144019866924638272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 98967589650476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1130531062167699512) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 11006410788) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 9076843009546522525732) (lf 1204359)) (node (lf 1384489) (lf 1080976073842098252) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 8855446056262632734764) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1130537660177088582) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3424599) (lf 130857722298476) (lf 1006739467)) (node (lf 131403384938639) (lf 6715398548333900709904) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783495310) (lf 9371954894725486215220) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057873101) (lf 7969822176946659196936) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731932296) (lf 900827137522073616) (lf 9002983994349209714758) (lf 9731932296)) (node (lf 135802505322663) (lf 7895981169550786134046) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 8265096220299510841420) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880243) (lf 90169483231246) (lf 16577880243) (lf 16577880243))) (node (node (lf 12617678988) (lf 864786796906020910) (lf 12617678988) (lf 12617678988)) (node (lf 1564735) (lf 8264952085320225423400) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 16845553686) (lf 1810637) (lf 1810637)) (node (lf 115457138711704186634616894) (lf 91269531746326) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 891803991053746214) (lf 4630683653)) (node (lf 128105521160359) (lf 14362001475) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 8855256906177794457646) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1153059509154873452) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835723) (lf 3309923) (lf 891813886658396216) (lf 112711552835723)) (node (lf 31339638464533) (lf 7379517363785671557136) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461164236816) (lf 8855401025763917086774) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9298240007368015970476) (lf 9076689871766028861448) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670933) (lf 878296495940796446) (lf 9445840970003470270552) (lf 14295670933)) (node (lf 4362543157) (lf 9371756724247253647390) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332425) (lf 123159530176596) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980628) (lf 891790796914212878) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 794655) (lf 1080962874132160564) (lf 794655) (lf 794655)) (node (lf 12819292319) (lf 7822338313941447966760) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 1130504672680280102) (lf 1826975) (lf 1826975)) (node (lf 70927023743041) (lf 7969822184643240591382) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 13288128580) (lf 4764852231)) (node (lf 15772000427) (lf 1135039055815114819) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 116559910174766) (lf 13758980235) (lf 13758980235)) (node (lf 108807456308923179341512744) (lf 82472499068936) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365067) (lf 3277173) (lf 9445795916415010439224) (lf 87420906365067)) (node (lf 101716973625493) (lf 9298059812248247402512) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 112163071557696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718443) (lf 9003074032256896827400) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145159) (lf 10603749406) (lf 118209782145159) (lf 118209782145159)) (node (lf 1007677) (lf 109961766567966) (lf 1007677) (lf 1007677)) (node (lf 761883) (lf 139654889193596) (lf 761883) (lf 761883)) (node (lf 135805189939383) (lf 9932668948) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414891845003001860) (lf 954868679756505152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 138549740404776) (lf 565315) (lf 565315)) (node (lf 140752589652184) (lf 16846094424) (lf 140752589652184) (lf 140752589652184)) (node (lf 1157564759124345056) (lf 8707836062781040951318) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 4899086345) (lf 3375437) (lf 15570108496) (lf 4899086345)) (node (lf 846771849111306380) (lf 8855148803294062952464) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129757137707210) (lf 105565196386356) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449976939) (lf 747672310303211528) (lf 7449976939) (lf 7449976939))) (node (node (lf 6420178585566483398790) (lf 3359103) (lf 1044953867785797700) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 9298239956233342550032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 9298239982621621616704) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577380161132323242064) (lf 828739301813977100) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5973155863) (lf 1144006675268616232) (lf 5973155863) (lf 5973155863)) (node (lf 4362575925) (lf 9371954882630858309662) (lf 4362575925) (lf 4362575925)) (node (lf 1126021967398977738) (lf 891789696731144204) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 114852675792889672658419772) (lf 1062930883168305172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88858040197222780681601030) (lf 954873077803057219) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 7896071249239915102252) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925283) (lf 1153059505665212472) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 11140628518) (lf 1335435)) (node (lf 31338833174537) (lf 1135019267223158860) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 131952938975276) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 138004279394384) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3391835) (lf 135255903092846) (lf 13624254603)) (node (lf 1071961176664260750) (lf 8855220860888101011472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388905489) (lf 139650057355316) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091621) (lf 891787497708224520) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 1080943082922860560) (lf 9445831952908610863174) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9297933719155262193694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 117661435084876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415253) (lf 7969732108252646506510) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 120958896734348) (lf 1008901984982138926) (lf 120958896734348) (lf 120958896734348)) (node (lf 8523358271) (lf 7896026211044618059816) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 1130522263792844822) (lf 6510338079) (lf 6510338079)) (node (lf 141304358887647) (lf 10066886678) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 9002983976757023670310) (lf 11074084997)) (node (lf 128104447385737) (lf 1080987063388209219) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125705) (lf 7896071250339426730030) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 6789032397843495747592) (lf 15638257831) (lf 15638257831))) (node (node (lf 11611021453) (lf 3228009) (lf 9002902921859335503928) (lf 11611021453)) (node (lf 64324987297813) (lf 100065222246416) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 123157516910646) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929839) (lf 1071931485487497224) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5838659603) (lf 878307491057238046) (lf 5838659603) (lf 5838659603)) (node (lf 101717107974313) (lf 8264961087021922041886) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691792317210438565960) (lf 131955757547606) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9298262528114529304756) (lf 8707908115977032499214) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 532497) (lf 864791194952532022) (lf 532497) (lf 532497)) (node (lf 17114325151) (lf 9298077839840896450600) (lf 17114325151) (lf 17114325151)) (node (lf 70925010280529) (lf 1130522264866586662) (lf 70925010280529) (lf 70925010280529)) (node (lf 70926889394241) (lf 891795194289618966) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 15838576708) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 17046986878) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 123156980039726) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 675614716265152520) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96216999387271) (lf 3309943) (lf 1044943972181000260) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 9298077826646756917264) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530389) (lf 8855392024062220468288) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773452463) (lf 6051198665889813790732) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870385950048390) (lf 1144003926154002462) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 8855355976573503766558) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 679963) (lf 16845438984) (lf 679963) (lf 679963)) (node (lf 1112522164304265398) (lf 127553281785876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905692598437) (lf 12886237248) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 16846274670) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564758318907584) (lf 8707908120375079010326) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 110510650499207) (lf 3490125) (lf 16509747280) (lf 110510650499207)) (node (lf 1062952877763625100) (lf 6715371526736136437776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 129757137707148) (lf 7896125296833490157620) (lf 129757137707148) (lf 129757137707148)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 3473791) (lf 1153040260453302340) (lf 44531361898505)) (node (lf 101717107957911) (lf 9372080975723843518480) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 9372081002112122585152) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419363561) (lf 9445561705045130936332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825377289) (lf 878307491996762156) (lf 3825377289) (lf 3825377289)) (node (lf 8389107765) (lf 138549069316126) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1130533258238197772) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 9445705824631253565460) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100617059377319) (lf 1080973874818842696) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 9371810775139363586092) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 118753161936923) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 135250937036836) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p33257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0435852a781ce04528fed1fd10b54a960e4863505ea07ea951c1c90c6e07ea8dfc63f237d4a86436929103f14a7e426886f24114a761ec863309ea0fe294dc3bf253316e40d65297a2fe219a94ac00b002e4a4e27382db02754a46452881ea50f21b49438652a51f15b423b528d8c821e74911928b8be61b92287c50f0a17142c2bb5289a50a1962943c8a511854a168f388baa5071acc940c5f30e6d14961eb860f09960fba291c5230ad6149293fc4cd07dd49f62a883fd0a9549ee17a88c8a4f318cc27f83f88fef22943fb527780c2023a191c64700ca1032190c32106d20c8a93ac03b021648ea939c6170ce1475e0e391d6a4e31cdc154873a91930724464526f82be057400780e5011949b640e87ff91ba1ffa935c513081949a6007800b02b1499e005815a919318ac02c81fa900b232440242e983c204e4172c2e906c60b92932c5870b4e173a44cc0711131498e2d485d2a31f16d436887a498f30ef48c74bdb86ee31e41c08be486ef0dec1bb837917e105860b087bf0f722f6a0b0cbcf0f662f420aec161002e0572930c33524b9497e0e5804303d5497619d8c76a4b7115424852598b0e1d062a385ce8e771d042f2873a8d77007405a91528d6f1aec2f186b6a4af162c3e785d281531d942c280a90f1a1a4c92ac26911e220ae469882aa4a718a432c52518cf21b92927c361249b16b40d7430781d6009a180c30706020dd2925c1b3037e24ea924c3b50635491e08d815aa48b17842f186e4a48715bc24848c5909a23123f1c7e3117549061d89145035a3b6e08d813a81f73b6c07d8f26a47f026c07b523d8b5e15da91dc09b01991d863b587690fb51d763ae85ed0ec148e683c907b0dd241da8afd15f0aed487e097921ea46f06cc0e08b70a46b073410ac649042948860e09220a46716248ed5197875e465a918c563245948be2d485cf245b159c247522b8b6e06b2914c1c1037e33ba2ebc1c1148517562eb85630ba9489e2c691da90af240c425c35f10ae212a912c2f711fa210e4718842a44719043ce875aa44306cc5b9521f8b26066a8c8c3bb232148763ad87590632147a90dc1b3243306fc5a65217875e1b9290ac5ad0b9d03ee07d8eeca42712142bb4edb8202041c76d5211839e0954013520f85de07ea906c3af0791219607081148fc71f8c43283f6a41700642fe52098c6e0fde1ec83f6a40f0f6402e83f891af232446b5205854a0dd2901c1cd0c8a17f2900c5a9092147fe11a864500c608428fec8e70fe947ee40d88ba9103479c44051f9886a106c6b251f784a60a628facdf1056e36428f9c4d323e323bc446c8e3111947be37180f7092147b62fe876d0e2a15da8f5c6390cdd47a61cd83c28eef0dec3bb43ed87ae0fb21fac3d907e9479e472886483ab071c0ea47778eca1dda8f2c0610119478e08181091dd947860bc816d030a3d0a3bac7650ee9477e3b2837f0eed47663b691d8a3bb0f5c302842707d9476e2d485cea3b31c442bb51d7856e181c01a81d6a3ab18142158658a3a7094c05080f6a3a31ccc3c551cf8b720efc3d451cd8b1e11e28e5c76b0b621d543d3472f8e5e1ca42fe478d87021a4c3bd45558ed60ecc2d587cd0f4e19041c4858b0f1a19e41e844718b56472a235c46b0aaa11c28a5c5850d1a452a8e5c76b0f9a47261d987a8a38f35146a4c7af1a9933b66a48cf319da1ebc6784d49a38e35243d98d46a38f1edc3de8d4e87a716543c643d18ed21e2c3c6870f0c3617f2049c3d306c20f42048c093001602428e2c0610121470e8a488a69017238c40551c1877a1eaa8dfc1cd061208dc10951bd89ce152a8ddc0a1051a03da8d6c6170cdd00160028001235946e61568374a36f0a9418e51b58236057a3d5c76b0f5523662c785768fd31fa446c51b3914a2182409c8e7102546c6387875ea35f04741ba48198236011416e813a8fd71fac40c51ad8c0a19648ba83ee9137232444d51ab8aee0d9c0cf509f8c4a189c84f51a98b12469e22a8478a34b1dac10a86450c921eaa8d1c649042546860e68214a33f04840ac519d823605628cdc58d2279466609a812f004d465e129829ea32b163c27551938dc612528c8c5b701ea06ba8c7c76b0b6a1b8c3d4518d839a192c10a518b870e0f3a8c4c4bb09dd1ff642e88dd0ff9461e1c483cea30b1c3c39b51838b1211e28c0c7690f1945fe473885a9133192c109489391f2224a413c8ed104d225e45888988fdb1fb444b517d8b2e45ee1c3819ca2f321844528816a2ef0e148b2513f8b2e44fa8b9c59922e545d642d88e7117945ce1ca819c919b233437b51719072238c477516f84a60a6a47bc63b0cd91abe12986af03be09e233ac5e10eb519ce33985e10ce92346320875a919b23dc47c88cc8fdf1fbc468516da29223a28b5c385079145a6063819ca2cf073c0e88374a2cb094c13e5163a2aa0f0a8b0c1db071609da8afc123035920de4768836a2bb0f841f18576a2b712e42815159854a455e129838b06e94556475884ea2a706740cc838d0275206e472881aa2a3240c42ac3c30fe31fc442a48b38fc622cc2ef483391a620ca8a7c3bd075e1f62417c8f9105d453608d8026a2971bdc3bd88cf11d723b4475480d91f220328a4c8f911ed451e1e48363063945161a1914387060f228a0c38b04f144fe065913d8722067289dc459091d) (ReplayFast.packedGroup 6 0x17049965387876e06a29c2c2ed253d4e0e1538126a70316a437f85d2a6ff1bfc336537d839a191410980270556049a983d3071fd925062688d008cbb19749ac400981a625043ff8008a6f700cc3149359252e0fe29bcc57108f14dde2b685ce8ffb221442e465d8ffa02aa32dc65d0bb2196a9bac5ad03554dce03288f8a6e316e40d8536f88ae02929b6c5b703554dae23083eca6d301848e8536781fa3b9a950c0612542003c8e85365a2ea4d9a959d3670c0a00dc45e917f07dd4a86030808f25424acc1208feca6bb116c24a52a180c24d7493b808d23a203e408d936126ca14a49508ff0a6cb3fcc206916926c6188c2a78f170b76085c9b253678c0a195a9b2cff71fce3fec02a86ed050e12d40fc8821110d4d8e321840ca6c33fcc7fb84271fdd4d7e44084b4a6bb01848e8811b1fea4d6e0be8f4ca4db4a4495141f7a4da07da9acc46123b94d2e9a59208a6af046c8e853558ad615c42485353815a009a9a8c7d501254d3e1db924ca69b16340cc534b90de20840fc53498dfe19ca996d20910d2221425a86e70ce54c1e7fb82211fcd4b8e8ed85a926714b863228210a56701848e8811b02f63d32950cff51e9a3c5c7fb80570c520fdc433917f1fde181401b92e307dd49e62c39262a4df16a492d526185d6057290ec5b7077e06ba8e8c15b02be0edc8d2c5b7035d45a6325840ca297040478b48f98c7a1032476d1db0b524cb2473c6492439238e033926e91bb1d948a548d38c5e4a82054c381015122e60e691a4916f1dbc2bb48b1883e4c1a457c05d256522961ec92789147017497048a1878249823c6c7650f19227e3b491d08aab1554238477d8b2e45a21f8c7650ef907660e381d883af071c0eb43eb87ae0faa0fec3d707e106960c781a4839307240fe41f7839207da1fcc3d907f107e60e481f88f371d9c3cd47978ece1e5a3cac7670f291de63b2877887f70f641fd477b8eca1dea3ccc7670f31224645888ae90ff22c4448484d916221fa3fcc84d0ff11f9e45287e690db22944364801914a200243ec8d310f921d6469887490e7238c439483991c620e2401c8ed10051f9647687e4823323b408c487991da21e2423c8f9108d20fe47c883e910b237444247fb91ce1fea2efc8b90bbd227645b85de8ac322842b0484991461582423c89d0ac1200e44f856086bf21241af47e5908e0d7a08cc803023100263f280088fcf1f9c00452838efe186c94153478be61aca958c05725614d162c69214a4cb150493252a380ba4a8a191c3df064547fe0e691fea31f1dac8c7520980ba48221e9c76907a5475e11391d6a6870ebc8b551c98ed647228ddc06923751c6e3b6871a84bf073c12f47a58ed61e923d3c76b0f4d1ea63b587a884230734108420f839a083a0f9c1cb03e507c60e581f083db072c0f641ef839607ba106c1cd04191a063b786808f171da43c547898ed21e223c3c7690f0d10361ef840c8563074415844c787c6131a0f5c1cb03d51e3e3b4878ea34701b48d152ff8b6a4bfa97cc64725f146fe03691bea3970ee48e551cf8ed6473a8c6c07123194d0601385ef04214cfe2948444a67b12ec28e533b81ae009a93fc42b24fd47ee2c9813a84ff08d444c41fb8c5607248fd81fa84f709ec1b2827ea673159c24a53378daa1c1299ac0e7022549ee31391fb24f54cce21f83df0a220c8a998c6790d614cbe2b1932d8ace12428acc3b522b14cae159813aa653018c11a92ac9043213441053278f3a1d72964c22125914c9617e8374a647115423e53118c824c42990c679227549fe01b91d522ea49fa8fdd1fb0cb1468e0e6831923454c7e2b88526a63b07341858649041d4c6e22a848e8d77165c35d52ad839a4ab298cc8a9111723b4445527f87ae181493f530b87b24c2a98bc1c9050e07e2980c61b26010fbe1eb83eea62b180c32c5313839207ea964c1c90c564b22950c1c925620a1c95053118f3a1d6210ac06d039a0c6410a530f8c520fda2edc5db0cad22660e68898a61b03b4013530b89ee0fe244cc30911314c2604f8576a60f180c92952ad8c924ab2982d17524a54c0e30d867926031dfc35848c5918a1fe297fc6e3238149ae037926aa5fb137c2bb52fb891215da97cc3df00de146c206449788aa15da249c4930ada125a97bc60f09a21c92463c8dd118d4bd61438c38a5e700f404748cb8d86208442688caa5e31f24977c5ab0ba54bb60d180d4a5d716d48ae484591f221141af52e987661f2c1e752e78b521732972c70f0eb14b8e264854ca5c30bb495152df807a023296ec3b322894a7e02e929f25454b6e0e68898916b1d2445a8820a5b3139c2a844f1807a022a276c4ed0aca13c294fd29f10414b5e1c28276a5ab185c37f91eaa5a71ffc43452d18b260662967c5710ada1472957c36f0531216e42d88e700ba4aba966c03b011d4b2e186815ea5930bb40fd52c78ae21472962c2db09ce1cf2961c2db06994b061a6834b076e4afe16992bd85920dd295dc4550929483e0e4920ea57348ac91f526b8c7a0f7c21e926aa56f130c29052b585fe0dd2959c3d905ea49e49519291a52221b2958c62f07ed23960ff875c862f1dfc3ec431186220c5c1ba48b5909a2382430c8e7116a177a109c1cd04251fa63f4886091b7239446d52af90ce4822907c635241d4ab61858212a5570f5c01783eea553)) (q (ReplayFast.packedGroup 6 0x11ee23d856708fd3c7e32580e704213c765768af10a562b9a78dc605260a026278cc2970c8a468278ac11b2676491a786c29725c136a6013814b01ed2c160ff80f502b92bae9b28098900b139497e427380b64c2a001c0031e2d08b6139867d10d503561d683ca80131bb47fd400784b617f2001cff30202001c06a9329046a00246d4805700c6000c207822d088618fc8df901504223e341408804845b001c06a9329046a36a47f980630006103c116864523fe084c140830900ae3ffc7c2880580a64b4c45247ff91020fda116cff71fde3fec31486050dda4a1c95840d59fe60404004800301aa110c7fa42158076022a06acff7042a36a402b8ff3000e018c001840f0c520fdc433886923ce45fc3ff88bb103a3fbc30286530dce1bb43798ff920023fec322867904223c341408f4d00a603547c281a1248d08566d48057000e018c001840f042e08e40448fef099e401c576822d202e08540b78f8e842b0c6410a85dba3220572116c057099e13fc7c7817b26ae3d4a004c0071b520fcc0018529088a08b400491bf1b5508b60808ff28013001c03180031b520fcc004822d0a52111431f82110502103c0b885db234606247c345db8bb6062480645db80ae4a74434818902fa1ffc2ed422d84722012004cda91fe6001c001840f001208b4003806315d6191410983091b552bae1f98492845b0404314805707ee21a4442822d0dda13f2458c5eb0d6108b602b83f710d21ffc03188b104220a0406a81a11b56018c2949247045922c63228189201100267f98da900ae000c207862907ee479c45d852907e6085c044865b11620404379800909ea1704575486f8cfe21ae04e825e900b08d40c490068bb73d3c02993571f0d014e02992ec839302642308b52829345d4329413f87660f3a069c3b1079d001e78b8fe71fe636a409f8003081e001c221920910de208443487ff02023fd47f785c1160a117c7fc8dab0c6e015c069828717663fea003c003081e36a47f980071fdd034e0e480d4800f3fdc302920923ce22ec435880510d21ffc433917f0c6e0404329881d24a61b9c37686f31ff23fec80086791e1a3d340038f8500c24d5a003c6ed1ff6015c0d180d501a60a040fa8007029213fc7ff86410bb53c3601b83ed07de117426893011ff93b8e274813a9b53000c6d48ff5087e3fc276fc3b1234936a66d48dab82e23e126d4c06126ae4d6a0e4c1a124c207225d9c6390c2a1bec3374aeb91da2baa5cec45f23b92d4e3fe84b2960b482444084b095a318543374a7389422bd24a1c5890b99234e1dc83748f0f162c3c348c1a65e4b9a411c3650339207630086ef0ca51b0e03092468b7f0bfc0af44fb80b24b2209fc003081e085c040813f088611041208fe71fe23fd47f69385253e3e14175815f023607ee0c18f4c827f3fdc0018ff309f6085c20781fb1e2e3f9c0298ff1115e4824469929f1ffe479c7fd82eb11764c9c09f865a83f7085c207843f1e2e3f9c029862b1fea3fbc30291d524f607ec45d88c11ffe0bac40d889b0c8e07e48d882871ffa3fec2659327200216fc0a2853e8bb71b9c37986e50f3a400227dc4fb000500263768ffb1ffe3ff4004900089f7091410b840f09f63f9c3158ff12412479c45d86590c0a3fba27dc081010e085c207843f09f63c3c78a8f1f1e3618ac302927f1e1a046c8da82eb067e07ec09d84c9000913ee10b84fb1fcd13f62e084b489f73fd47f7862b00aa181493f81fb05d63e148da8f4c899f18a41fb8605251108b61168f5103123d3a116c17b02fa4012001c00300c608b49ca4323811e00ec089422da542000c7c28235271d07de0988126813300cc9ac40098e1e4c42001c00300124dcc78e8f1525423c3c9b0920910d2221404c809101f23fcc0b885db1e3d026610b8241270a3c62001c00926e64d8495081f700063e0c0b88feb09264cbc33993810a9d000e3618ff325424d8400481f7012203e49b98073103a0c8c90488690ffe219c8bf80570c9e4e3c193849326da18e49398dab1b5208b47fe81a31046034c5a98003013213f427d88471fde133c463c60f07dd20769048869110a024407c932d0bb719cc2a786e70bb51b0e00493731fe107de10b824103ee3e1436182411fd11b0e9c28fec83ef09049b9900302de3e2a004cf1725424d840048f8503ee024407c8113064600ec7f89307011e068c0b281711fce014c904886710d245fc3ff80d300063fdc7a68ff5252a3ff4301854d09920fbc7f745db8b7612d20fbc00926c24a847c281a31fe24db410b8b53028a4a7c7f34009a6c24a847f9806503ee024404780f9005200ec01e800886470c8c9c3865c827f1bcc80040979fea13e47ff4009a6da176c02981a316a6250c09f8009012e059476f465d9766050c58245db9f1e3e24771809708c21972191cbb3028a2e720fbcff325424d840329363081a188c10b85db0d8603e41918fe700a63ffc7fd82f5050e068c0fb46c380ca023401d936715a205140a18a728bb73e3c7c18f9300aa0a1c37681f9103a206c46388bb0bb61b0a9cac08f0076044c048539386c20c929b0d3611fe610447f75361a6c23fc29c8c6d5092507de0fb80d49fd305bc7f4538f82de3fb29c6c56d0ba54d8603288f926c12ade31d867094e729cc9c38ab6a7170e1c0cd5389876206a2996cf8d1f06) (ReplayFast.packedGroup 6 0x12ec2a184eaa91f0b74a47425984b20a7aa5ac3e108ed52ce34f86950bf952c639587310bf952be1db85b302aa06b2a56c59b0b3a33aaa55c5ed0bc21cf2a54c3b702a206a21a9c0c7033d09b62b8856d0a41099e136835304cd529e1d883bf0fbd52968758ebb082e4422a51c5ed0bde17c439e921f004d528620884291d252b5e56b81b516ad527e0ff829ca93b03842048492a93701f408a54998a1a1242a4bc3950f15135e25c852f09ad2b5e56b8ccca8771664a1d54778b3251daa4ac379287d524e2f9873ea92301ac293548f8c3e07ca150c6e3053b0a841b5829c8f1b15f49eb878ca91b1a9423b548b83fe0c82a44d1d9098d51f63e486d328f9521e63e83291955521639d90a4a9071eb493154818c3207caa3fc3b90ebd51f61de87a8a8f703048b954798b1616ac3e285d2a8ef0e540cd432b814e0caaa14c58b285151d606081989a0f162c68354738b4e1742a38c649041d51be053819681530944054546d8f5a024aa35c4c3024d51a64178824a8cf0e248c0546587121f4c1e7546380d20832a30c25103ea0a22a2fd2db09253cfe7ef81a31e7d509ea1388eea8bb0eac2d28798a8b70ecc3e383cca89741343bf9050a893116c05253d18c3a07ba56bcb5727a251241c381b3036e343c56a8c030b1a39d443f94530336029c56b8d051a2a0eac2d2944b1a260e042c287af0ef623a4478914910561e64a1f86bd1892039c1d78493079204541508065046a4bca683c7d323012b5e2c683870d1e1a4456b87d31a0d4a2e2f6928aa8b316143bd545784a24d92a2ac20104120d22a29c58d25dd5146184806d2339513e38b9396a89b162ca25c7d324c551265ab944927b63442977c7cd25dd51260db8d0e90af0a8c42b5435908a20941324ad78d061a3c348918115ae0304683432b86fa0a8c19581d3058250d413654478b1a498a9d9c5872765156e236855b0b8d51160ff829aa887094447488f1105e20ac3f7828904ca087437a54418c3e18743c7487f818245f241ec0a7287d157e1618835107a211443f855f09ad50fe1288268a87b1a4c2c283f0a8770e548c054398b0a1e32a1bc45508ed50ae1bc942b109e0f0c1ad835904d20b0ca1ac839105150ae4138837285550ce39093fea8631b540738494a85f1cec86c542d8b4e174aa15c26906ba0b0aa14c7cf24c5509e44684d6a827116ca0954258e7644d2a11c6a30d3217f2a10c39f0f2d507e07382988ef30dfc3908778a7a34f445ab4503a75e140aa0ec34107914fce1c993f2a82b16242e740bb81765052a0dc25301ce1b8c1de829ea833076c16f54178d821e62a0ac0af004d504e06d80a488fb15b423e541182520b12a07c5d50b9e16ac3ec540da2c61de2102c2050635502e1e191550ef550269d68466a80f030c08b54058f921752a01c5ab0f8a1742a00c2a327ff0dfc8b88778a7e7162c9f953fd8c8a083a9fdc58d03354f561c893d4a7f345243cc53f7897e049a9fac21b20494fce3e793d8a7e31f3c2ea53ef8c3a07c29f6c3b3070a1f1c1e753eb870a4efa9f4c4bb0a3d4f9e05f9172a7cb101c2fe53e3817e065a9f0c58b24c54f7e0348026a7bb1b0446653a38bca4e8a9edc58d10654f663539180a7af23cc44885c6a7a306dc1c893d11a1e4f562c693aaa7a70b6c39d48cd919a1e629e8c1b315a936866b6816d1b4120ce3ea926286bf0a8c0fa835f10660a229e7c389277d4ed61dd93b4a79b476439e53cb8e8a34fa8b8d17105854f26173836f04f14f1e1e493c586d609e262ac1370335311e62a83e5188d4f0e688853b1a714f069d7879aa77f0ebc1e753bd875e0a7a26ec4dd0aed4eee2c6938aa7731d143cb53b7854621129d9c5a727654ed6071924ca76715042e853b18c7e083a9d7c89712014eb642688f2a75702fc0ce53a984ee4e9e12b86b0a74b186c39c93a38be61ac28a1c3ad067a450a9d0c4e70e754e7e02281ea9f3707fc14c41ed8c3207b273ac58d22f539762c6819c9cab3e6c72e805d00b6395272ecf9b1cea016472e4f9b809a013c0288f9aa73b186401f81eea6e711049b9539b80724ac48bc8524a29b019c8a653998c6e07e29cbc11d05613c660348f1885170e84145883306bd4d6e252935aa70316ac3d3537f8086045a463c4d1118d3c360348f0ca6d7211441a82c2a6cf18ac32c5365908a20941345361808607ba9adc85b07d94bf602292fc9e9f184c7a753598b6606ba389c71305614cee036830904254cb6022861f05ba07c2995c25f06e94c9e33f825ea61717cc2f1873ca60b046c16b813a8a1b14342848576a60309bc1ba52fb89064bea97ec23d0c324bb616b81f0a5630ae495852d38c2e19b2964c61307d94ac630881d6a543184c9b5529f854a0c7a94ac11b03594a2631e9287887a19c2942c64b042149ee1f691750cad498602f810b011915864468560a3ab187c0f850098072105480481d6a36300fc0475017818611ea80ac063011d403630c81eea013204c45e9252a00f12ec91e4fe98ad6173a15bc0390c263fa415b900590c61fac0eb50038482023a7f4c4cd07dd3e4e01d808c9f1f18e49bf4f8da50a0fe27c5c38507920dac13e44fd820213f27c3c06101153e0e01f81ea9ea716bc28e4f518216022a7a7c03907de075c264932a960b0c248c68b0525b5210642082f688ff1f843eb83c50f55))) (q (q (ReplayFast.packedGroup 6 0x5836747902d04364002af6c38b058e57b2b05ce6d043a39ca0f3c38b03ce56cab04c3b10799581e1998cbeac0b191437256038d823532ae0c63b2b821d6ab00c0b3014957fe183936cabfb0ffc24955fb848a1c040495567aace17f2afcc4552b9d57de3eb8092abeb1d140a28e68abe7105475655f18916148aaf7c1f51ce557b61388374abd716dcaf4c1ad00ce06baaf3c38b026603140cb55e58116085401e8196abc723a4af0d1492771577e18381a8abbb357c6e5822b1bb1576e39b82e0abb301840ac55d78cc217f2aead1eb0cde574e31d87aaaba3474c91f827cab9f0ff4ae6c5af091d572e1b78276ab931cdc17355998b5e5662ae3c63b0eb5571600680f6ab8749a47c355c18bca19baadfd0d31fba05cc76755bd80c2057aaddc64125161d6aadcc00f02bd48d6126824500c648d2102c15104094d6e309803926b556de2d09416ab6b0b5c13b55098d465422ad9c0c504ed456e297915a85ef050417b55b18da21c22ad7cd0f0a7634daa9cc5932a7156b62c284630ef556ae9aa851eab5351c48c6820d00da148aad3c1450e8a0be2ad2c153035554f6a9e8d4aab471d543d555a1860e06baacfc7b71a8956762d79168ab37076c13d425b84b6559aaccd55f0a3d565e1fe8446ab2b45741e8559383c20b7aac8c3b92b0b1b44ac243d38d4a0f4aac7c3fd092556362db86d501ea4aeaac5c1d12ac91b4e36991ceab131194855447d8ac611f2ac3c76f04ae0dd23a9c0cb0ea50c1e0788306ab0b16d43d4530d81e64c328abc2a722ad55be077956eab0714542a5435382660d4aac0d1670bf955fe91f800b247555f62978d36aaf704b40998026aaf30cc465f55778b1e11da959c4d1256555d61cd839d164955cea5d81acaae310fc248432f83ea0cbc80e556f81d2009aab6ccb502862cfaab5c2a90e351fa63f488c694830b84171804503dd28f651e8a410bf955a63478c06aacf11643405565854e009aab1c58f2a6213a23a9c597033d1d363a9874caac304b4013555f8ae2123aaacc19b2ab20672003d167000e0dd2aaec0432019554e1cd9552a55b01a4956555b80d2084aaacc0410199555e1c69555833a066c020923aa2c3474c91f9160aaa70e6461a555185520dd2aa7c5e50bc21d7aaa6c37522ce095c2fe54df87c2537aaa0c38b2a81552e0458448aa9300740af55478e2a17f2aa2c0630419550e050825eaa8309e4a9fc2c706e954f63de8d44aa7716e41df87aaaa7304dc0cf46df8dbe17f23a6c74d0bf9547e2c9951eaa6f12f42745535876e0dd29e8c2e305c204cc9e855339056525262ac38d18a954c62b88476a8b31a34a2c552f83c60932a96c401092554ae36386cd0bf954a61c6819aaa4f076c12655258b5e1252a84c38b03d21b3e12982788d931b2436785fca7bb0ea49ee535b89564d6a17dc41505f5401630890048c0318ac30050098c26402278dc41b1e352bae2138aeaa6f7106c9bd44cf882a133a35dc00d0d75505e1d49416a9eb166ca8446038c065332a74c61129e94a8602894e89e3f037ca4d45bf80e23c7a018c0312541064609085be8233064408c551b8b4a546a9dcc3a52771548e2d492ba928716a44a152c980724b22a77c64129dd4e6602e93988ef3160c3bc545b8712516a463c037118d50f61c0943ca7570e449d54c558b263152a01c58b2805229602d88a4aa2f0ec492648498b6e545a389c61d10910b3e16787129a0f0e2468354978b32525a9cec23f273945a60389168aa430674a5e80ccaa3f066c0ce809b2331547609a819eaa370eac3cb524983fe49229dcc5a1277154662d583b90f4d545e1dd80f50361145e3238517081935ee6bd8576a70f05549c3551586d60d8413c55138fa2461aa88c5ad2a1f1f542e9550d8b6e542e07281aeaa1314ac8ad4f9b876a3e6aa83c5b9077e1e9aa82c6d1239d540e0d78ad6a7bf0a6c14f809b27bd53fea7f8494aa03165c0ce54ffa47e01ac2475371877e4dc2424c04304ea07ca17dc6290c0a494c01788bd117645fc8f383ef0a5e533a17cc2fb06b20be21abc35706aa2122389c11d0e253d3e8bf88131e9d53f62c78455200d53ee03091b4a9f3050c0a28b42a9ef14443ae52a98c364aa2a7ac2bf03ad53c68bf94f0a2f3184c8bc54f381861ac29a5c05d269545e601c9178a00b231c15f9004a417006c905517987da45e40ea534b8c6e4d2a941c701250553c630283eca9df19e43ce86fd0dc953b602194eca9bb1854a6e52f780de1472392c8d70e491fa63f492f6a9db187413a81eea9d71104221851ca9d3105c1fb54e7843601eaa72c6310dda109c10e8aea8c0318041118656a2eb194c8ba8098a9c72bf43dc8acaa50b01c494248539056214aa70c4cb1461537e1ef848ea9bb1c0433754db888619c2a6cc63f0cdd535e31f82370cdd535630a86b50bd619b2a47c045291d534e119866ea9a317cc35c54cf80a20fe2901c6792405533631386589a131e4c68454cb8bd61ae2a64cb5307d9531e1f691fd00f5531631f8210a987144418f482f811219ac22446558112091a179c813117a1952144c2510ece09a49b28825229220bc3cd82f30511227e2c8838f113d530629b8ad48d2f1a5c35085fca7230ff407a9390a97f164c051809b0aee0d9c0ce54bda2e60104a3b54bb829a054c01354b98a46149c25d8550a96f) (ReplayFast.packedGroup 6 0x7be0f795c88cbb3e9482d906921064fd420a865c997b15c424c4a7f86760cc453f4bcb97963a0c0bf8f5c98bb14cc29c8d349797412473d81811ea92dc6a1c8a8e96bb14cc6744015802a552259fc1c30f960d7c592c1c115952bbe1c6815f2b7204b40cb48298b264eaa37ac3b72a190d7e072921c85135bcc1448c9286571bd447f42899a9a0e1c8e396cd05124fbc5784289ad9e2bbc1c391c72dda542c43f93bf2dd2587c049832705122c940c785a5065620a41af8c18865730d45f08c4d03a61a4459f9477065645ca59fcbe1189a1a4463086b70f5e4062414d67917e632bc0e9837d0d2209944128829229220e4a0b87af1982525ca3b871d28212c9658c8b25167e2d740e9837d2df20944348946885131d9c5858ba1170e2eec5c8818f0b4a0a8c1be86910d825ad414488fb014e505c8b987af179d0d7e1d2837d0ece0d7a577c767070e471cb668aef2a1621fc5b893bf031e0eac62e96cf197a0a8c5e593ef817e065c8c5836b04ee305e13e804527dd2f2e5e58c1706fa0944a1a868328763482b67c3872d9d5be63609460adef0d240495469a8d20992b7ac5910e5e1e2a8e3d1c72de70ecc8c551c799265bb4a85887f070e4efc8e39497287651dc8b993e70c3602b435a85f30bea17dc39e919910cb01f443251c796e635348e385a51a8a352c62f8d2306fe5bc6a0b96efa2da5162a85c5b70762542ab76d6cd15e15bae8b6877aadd3497c9cf8196aadb0dd417e829896d32da4ab655958b325652b73c61f0e715b962c9819cadc70d041a182b0a4175a8c90585fcab8b017cae2808cadc318740f95629adb258a2b3cd67917e556ce0ee95b2adab1bbc840560f877e1dac1ca91672c1d0c4e18996d4adbf478c7404e3fadbe041c0848e3eadbf3be40818e94adbb599cade56db807e022ab6cc01d002e03daaa3d15d2a8e15da905d20b004203dab6bc48b088904fe1c4813eadab048438b82b0ada703cc14e56cdad9a48a2b68c1d317995b3e1d683ce865704a41955151a2a24ee28aad15523d1034e1c280d2ad9b5acc91056cb87060f3aab9c5b32ae55b261b493608ea70e443a94335866a33baa8ec59307220314a8e56c7876248aab62c21d1d751e6e1d2879a97972f2c0e98c16ad8720ac132435f8d8209441af56c1850e40b2b5fc155109122de22c88b6ad7b0dec3bd51718c2207521f8d17107e15aee2c99006ad7359847c951ed8c8e47b2b5bc3a30756330ab5ac25106fa1f92b59c38701a50bde151832d05ed0fc61bf83f0ad63003400e813aad5f51dca5e813aad5b0e540695569904e1f9415a82649a4334846928c1b0d22351a690cd210d1a55a2690cd21182d5aae2db91670b2e1df422a915f2b4103260ee80c8ad530e4c1ba55d78cce575ab53c2770cf25a9630e86b08dd3512c374904ead47007c00c80f6a3bf23bc8ef53b787424eda064c0c904ed5a166779685197d5a8609482c0a673158c99c569f83fe5a761da916ead37131438d46df8dbe32fab4cc76d055e0dd29ffc7210b0604ac9ff56978d7a1e52b4ac7d727d5471e8e38d4aa83b0eb4a0e479b8b421e6ab49c3fd08955a461bf9458ad1f072c0e68244ad1b1784372568b828a4892b44c2ab063d5a1e1c283cead0b0ca464956838eaa4bfaad1c3b92b455a061d68341079559fe31e85fcacfb16543529436acf71c3ca55875aac3f587c61a83a518c559e61288c34a64f0a44993514783fe0ec48a35225874a1d1491293b8ace71874b3956778c3207c2b3ac229209559ce01f81f0ace3185c33785ed0e7159be2f08738acdb51c49fe87aaacd7185c39c5669875e0f2ab33c00f002e022ab32c27d04f2010c8ea47278086010416f43cd871e584c1e64723997e353436fc7451a79177639385dd0e451b6636c86deab735984adc80ccacc70de41345661802a002c066565f871e1ccc2c8878eacbb197c1ff8448acb7103c9645579aaf233ba9d6c46b275a50e2b2cd19d033534863498d20a32711548c956578c32185c17255ab87fa16bcad556558f6630725b4c14502822da2a2fd45f0539594e2f985eb0ebd59460e781cd0535096698682588deb1fbc37a564f88b2401ab26c5b10f5558be16f962f03dd1e6e3a2879aac97185433796498bd61acab23d14928b95916b0e829cac8705440a5802684b30a7412c8209004d55463b69550ac83010402182e4ac7f1914109553daa7a33bab1ec56708b65562b09d613292d4c9e0509326ac7758ec6a5560f8b3250ecb078679239d0d4e2cb838d06a558ee6a687b319dd58e638786750e6d58de2618576ab270e340999592ab4316dc8ae95a0aac331541c685970efa1aecab09528ac6b072c0e882e0a7cb1254249845927c958ce26392faac6316843a293b90a5e12e40a28502a6c358bc9b082deac5f0b7c30f82e2ac5b01bc0af4205876e0812a9ac2a52a6958ae122824d00c64682b14c06702b158661d99618ac4f017c045562588be4b22b11c3b1035d588622a9576ac3f0e841d48cc2ac3b19243ad561b844e40925bbc3a707522dda381c61b0c2e1c0ab0cc7cb2b09585eacf8d4cac2b16e48ae55d38c72574ab09c2db28ed582e2cc947705b61e3a9fad60b1fee4fd4742560bac16088c1148fe6ac23017c0318298859b0dbc1668278ac1f1da4a8391cf0b721904aca46e98dd2412aaf7c0752bdd)) (q (ReplayFast.packedGroup 6 0x16ecaac8aef0aca1474ae6c4490aa157262b78575091d556e1c1920c854f16bca6f4131801e0a9c098962eaa730e34a9c54b98ce22adc31e94b8a98312fc0fb402998aa00a2980c42f21d1474eb7e81bb29810b361c582c705ae54a40cb8569260100a616695c90052019c03591d30a525664b8f51d3ab920b3478e464d8b7615443264f1d8b761544b7d8ad6805300a4b86914307163c740769343075e45bcb28834325b6556c91885ef22c355ec0cd4f1d8052474cb86914307160b342dd95d122c248fc07b870128c638f413b80a31e3a2a1481283c52bda15446eb55c980525c348a182cd01ea03ac07883b1228a518cae481c1298157262dd85512b921c040f755c98e0a16dc0d694df0716579cae49231091e54a42ba91672af5572647c863d297617a4338555f87c617e42f7875b0a4d4e16ae490f7082e4452940c1cf04f149c68248e83044a3fd28e3c38d2af6562c8e3523b84961c14a6591a09e3b5904ae68f1c9ddf5c2483c4ecdaabe149a5b7ce6f14cd19762918ec91cc23b3475784ff16dd19368248fa5204a408cb0f938520d100a601482cd167e16ec32e864d08aa59f43ed914507620ebc8be8597247e0d4c034824a8c9b48ec2dd87db07063bbc2dd85511c7a5304326523b8fa25c32540c7db07062a0232ec0290b760b342a88b3f071a48ec22a859706a6067438294ed0d4a1f6c8a183c907620ebca7f962928c616bc244971f0cb948ee1c68a81237716648b9809b2a412a063ed83c906d22a0438293d1200b186c94086b89ddf49c491d4a81921219c452085ed0e6d242630b861905c1193683a905b2df63a0c7778461020a2b3a014c02906865c320f7d0751d06420c8118109086a088c540402983de16bcb8683830052123c22a963c805307bc2d794df2e1a0cf41e282cd090601acb978407013600a4b8b85c12af63d6c0c08e8080534b6c2dd855100521c14a768e6f03822a12014c09b25b601ac38092730ce25cc42f48619247655ec014900483df5c3419e8b3f0eba0b34b8f83c50fa20e0c2dd855103de48c40ce952901360b6c16b82c92ab21154247856b0ade16dcab5916706ea46ec1a987050c9a39bc34b81c112110d4e380847683df0f7c241848900d623e4206972f0e0a17c42f094cb013611d4a76957b06a6562c0f751e3871e582a817c74519d11cc67db90d105ea40ba166c2cd0cd61cc42244f8b875a0ebc8c647318b760b34335927d08990b3616695f923c63e2c91885bb088e152c2d795cf29be15d422d9529025a1cc4b96d7292a9b16ec9104731871603c41d892112ac90b36afc8f8b089216ec59f87db0d4e1d8432f838b24621e3c166872b0e6216ec223952905ba152c13c85af06d65532166c38b05995536a6f954cabf3478c7c592310b760e34b96844b033a48ecafc854aae5b0e348f18f8b2462103c59f85bb0cbe40340ce923b08aa123cae785b70a96317480c91432ab61d740ae8ff5204641a4741908b1f4a086c45751e39f16478ab95c01100260e3cb6fd4b10f1d478e91881332a51299e0e081b714cd38f6b6f91e3020e38f2b93cff52046086c74155418b2a11daa68c701089953262f294d0a573117c30594c89f1716ec93e8f8aa2f30e34ac582e305c2072cabd4f8b889a5cac1c683fd00d61224241840f167e16ec3808c5d2e5a5c9c8bc8f8b26860f2404d83b101ed45e6130914325b601ac1e2973322de4ae48da95290ad255041379075210a408c7fa905b1d06086c8bc572789065cc48a18c5d071a01ac91d8197025a5c9ab99c3c52e5d5cc62cb8476ae5f0e3403583df032e0674164856906ea459c050957aae5b0e343ed94890b3204b4a94572b8b7649f4226800f071a0ff4035848909062cfc2dd870118ba52248a1972782be5c9ab94c1b714f15c9e741816d1f4952263ed97250b3252243c757258fb61d842cc8576ae47072c0e68248ae27072cb8941e195aa126c56e4047827207840234323822a01941914b6f962e2dbc3498b5a817b02f401341f7854e07dab90c5e90bee1ae2a65c5e129955c7e299853d1a195c76098802689c7003400580f689bb138c26e571b8a2a153aaa6c38b2a9907be17391d903dd5c661b087aaab1356248635717940214dc516571581120452b89c1cd04854f261c593c8a58f4b1c247553f81ca5c1a81ec36906c20b9a808c2a705cd3fae8c6824685a30b44a9f48d38ed60a944694e79adb61132737d0111cde08741148e789cdf39bc1118feaa0234044763821b20795c4629e8bb4ae1f189432b5005adf64012b86c1c316494096b86901d204a08ac739570dae1a3a141108e7aae1b088c10f904aa82350446745005a0464224741905b1eba3fd410d9004ae1710342f684c69a1714e429e8d0aae133bb42329058931b0de41bd898c967f2cfc3e5970783865c160db8b4cae070e34ab2d1672aca0dd2b80c0650229590678e83fd298353045734f1d8b763c72938c7272c8249c430d86170e09421e1439086adff102462e55db83960744aed56fd8a722d9aa80c0c12a01576e2fd85e92bb55bee83a8e830852416ab7cc2f5168559e677782631fe9587e8418e832b93108c8345549871a17ccaa19550a8d3252449b943912b950d62bf857d0af63472a08c52b19c14fbe05f8116a2f3117c8bc51c7833e009c2b28126a033486c0db81c314e1) (q (ReplayFast.packedGroup 6 0x120c244811707920da41b68f8b0e4e092cb1793d10c360aa423a92fb23b2138439b42a9ae4255ea0f7c1390e0200a429b80e101ce542c3e88047167e16ec225914303de115424785af2e3e3c72153cea3084e3b1a0f7d23b18aa2a0209cc02910fe00a4382813907be14dc06d80e10fa20e0c153866b03de04dcaed957a854f00a4a8587d1008e315456b853d036e2c745bf8b6716c20f9434990f8827348c4a1b813883ef06dc5874139808e111c01492310a6e036c070950b0fa20e0c0238b3f14520f248a183690e4e54a462a812d233a576c01395990a621d740db865d030a4122098d0872045011e0148b3f0b7614dc0238131027207dc2dd80470e023154ae641398e0254bc12580db01c2039c3e881392286463209cd7232b925734224854f0b5e12eca7e94cb05d104c60238537167e16ec098813903ef120c1ef87db0ec249f41c7877f0f064bec8039635097a153cb2e94b2827304c402380290a6e036c0708b3f0b761c043ed838f0efe4f4416692310892153c2d784bb29be13bc09c958a8263011c38080290a6e036c07085bb07061f440988483091249f41c183c903de0db440241ef8706045cb6483c8826357342248131054e153a098d5c9246204c4224854f0b5e12eca7e913b2e421ae40138735027213ba023c0290a6e039459f85bb0e0a011c3ed81ef2cbe48c42a8854b2ba2197c33285af0e56537c89d85fd036e070c49d404780521c1429b80db01c216ec1c1920b0cc25c4c33586670aa2153c2d784bb29be0aa4174926b03ee009c393804685d3537c918913b0bfa1cb427782e92e39482e1c180290e0a14dc06d80e10b76482c1ef8489087a49ac93e854f297204c42f496570272009a905c7d1070600a4382853701b603840728b3f0b7648c451483c922860da44848a4126c246f4273919d0b5e576caaf91609453045c0144537822a00a2298c53113f614ac4fc45318a6214dc51451a3839a4d02766ce8104364082533c5af0c7a18ec76641ef8fb6597c93e402980521bfc0f785bb18aa0b3693e95cc805307bc01485bb0926315493e42c9ae2619c20f7d20b03de0b3416491432ab6468c37f86cd2a4e083c8128a66a3470b340f782c92346549caad91432416299c62a90252bda56a462e51a383de0e2c16682c907920dac1b480290e022bbc48482790c7a076c8d18670a3a71c1435387da96df15bc2ba8494859b00a41668c5524162bbc5b791d31e3b587c56b4b6f88962bbe37f8492859b07bc5b7920b167e16ec3ed82cd0dfe2bba5b7c38b0d4e582a166cc55067a0d0c1e292db059a57e45b74aef98aa07bc01491a307be0e2c90587010c7a2bbc99c928101664584b7f8f1ca3470f7c1c5840126720674a9480b32af653449404cbd8b5e147a577d59b04f607a4338456b8ad632f216ac06f08190b2e32585fc8553074415441ef98aa482c16591d305aa1b3436a86ff0dfa07bc9058029167e2bbc73cc4552e612bbeaf685bb14ce092c126838d090e1f6c8a1918d23424cbcb30819c890f1664a3b82dd2ba10b2e16a86c70d9a1b5437f86fd03de482c2258487090239e48a1918d04960b2a16ac2d50052482cafc849285ab07bc905802909260b5416483832bda0f247c5824b14cd0d4ea92840c85ab00a499c81ef241640641c19529033a010416a866b15de11541a94aefa6720674249963d2cc2549447c42d594ce403493842a986de0aa4ab341ef98aa07ba12ed1a30a3907be905802904ba1bfc36a81ef265e2bbc19e834327fa0b520f7c25d0daa1bfc90592bd067a0d0c9fe82cb03de57e6b2081bb2df94af6577825c9cf316ec59f83fd25791936114821b207109760148493241600a412e870126720b2419e834325b60b56533952905ae4fd2165c3fd080239e4afc42c9a416406212ec25d241600a480c82c90b5e5c7c78e42c986860e0c99c84952a520b24b14425d84ba0b6c16585632a510b2e12e82cb05b60b54382866b00522cfc2dd84950ace58a43ed864d033d58a622d84590aea0f1419e837528be097a12ec7050cca00a4afe83fd07be2cfc2dd96290ad6158c2b6856f08ee57443ed8383078a0cf48b3875d2ad617f4aac825d0d0158a620083df167e16ec24a85670aea116cae887db07060f148b39160abdb420c741822b209157461c7878ea913116c24853c986d20d8417052bd8fb60e3c95e80232911482e01485b72c465c32468c01d001e0332326d2bb092a124c22c845b0c7a5cac066402998aa234401486c70d9a1b5437f86fd167e5c343e8838b0916482ca938f0d22860f241d89629204a1124b88864ca4170e2c246848b090a16ec1e2833d06860b3478c827904f60dccaf695d1279206542bb84490aa2188490584c12bf331745b755ed8b760b6cb1c9529089215942a8851d18ba07ba940c1cb2501244e0e081c312255746af3838b059a09e413d93c906e6073c09681952b414af695e87daaaff16643c755578b761f6a468c8d10052121436a86ff0dfa555c1c1914307923c641d8824b204a5cc4abf8e3d1509555e59f85bb0fb60e3cb3e91baa57b5c942cc83e32dbd234662a88d100524c9c24286d50dfa57441c183c52e6255fcaab81970ad24af2ae8c02915df1bf459f85bb23c61f6a468c0f101d600a4993848d0916121437f86fd167e5c341c183c5067a06b4aa888d12e62) (ReplayFast.packedGroup 6 0x1443f14d6f8eda1dac324875887970f2c6da4d69808a4c124e6c76d0ed627326acc713022d0f2e00283cb1abd231e20a88c69997359c2188d68939b191c2888758915f10bc6fe43cb915e0f2c21a8dd48797085c1e588af0c56373430289cd1bc2196430288bd22fe4aac46384c91b12011416b813b023605b46cb49cd8eda1da416c96e6915f0f2c11e8dd887970f2c002824a8797372c002836706da0dc445786610c76198c18e89cd1b6e0f2c6558331199927eea438ccc939b072c30c8df506e20db418e83671ab235bc6db83cb13f6332470d48af839618646fa8e1f1b9622bc002876f0eda17f46e789cd082e49b46f1837106da0c746e38ccb0ed6298c3b48a5d14a61ebc6db8dc8a4db273420b82170eda1dac3ac875b09e614541758e0f031636fa707d26d240d273610b876d0ed636e431b89cd1c121d643ad84f30a2a0bac70792a32522533a4e6c9cd1b71387e0028d5e939b0db41b8874305de0c744e64df58ede1db41ef967e9b8710d46fe4dbb87be47b23f1c7e32629365631e824a805700ac082807a999719ac5024cbb8852387a65bc4271acd2dbe2888762915f0dc41b6831b000a085c2b7857304962dbc45786230cc218e431e85271bc639541b683710636372c6e7837306da0a6c3b58ccb1b2a370c17884ff187232ec3608cb69997483c40f886d29ae365a4fdc2ef13f5332670584171ae127ee3b4876b194a33243d98cca915f072c1b8836d06360014125861916de1dbc3b685fd07be0dc41b6831b115e27ec6ac8dbb1adf35bc70c84171c1136ee4e68d9985de0bd46cc4d599ab236ec20b8db8915f0f7c1b8836d0636085c20788af1b6a378c6e3c2ef139936de1b3836d0ed21dac6d1c3c90fb122be6db8d991bd222bc6fa49fb8ade15cc1ef852706e20db418d876b138627ec50587451bea371c1768da29c1f556c6b48e0f082e380aaadd55b1ac610846fd555b882610b46b24b6f8eda1dacae3452589ce1cda002cb6f0a4a001411d9567084e556aab3cd9d02de37aaaadcd9b02de379a5b7c005081e08ec118836d06e20184aad92f9063a559c28982dd26c62dbaab3c0050a4a5596ab2842b086237f2ab2ce03084e3872aadc525000a5526aa4841b084e37eaaa4ce0d082a37f2292c23f1bb1001611f8dd92ab608ec1188217000913ee2e78760800b206c1b683711b6a372c31584fb1b2e552445e917f2aca0c746f182ef241e4a8c02a8dcf1b02001416ec43f0a26238a002cdd71b9a000401f927f000a14946c484c91bc20b7476d5565aa9222f48bf91e70ede15d42b78569039655946eb92091b9e0f7c8f6861d0c3e37346ea8ddd2a7e3782ab2d1e72666557e9048dceaab708c411f821711763764aa48db4aaaf377c3768dd4aa9318ac32c86051b9954fe30484cb08be0faa905c389241554bea978af70d262b6aa97c6910d1e2b7aa93c605082a494aa74c387032d539e31c8645048d535e02d84ff07f51fa615d87e8a6f3163c9bc84eea9a3162493154c5835a2b5aa5cc5ad076206b246cc45511b13dfe03092f29d9f3dfc76781831ca53dfe0c5817f1efd528e060847aa9330864816542780be02329f7c02d29cd481e31b9206a7bf0afc7b453d19d2e05c472c536183a60ce47f65341870e5b92963c5710ace13a295ec5a727d14aee891912f099643b2569d2bb15a6126c56d52bb8952128c681527da36607f2567c4a7095a2b3a938c06304212e363488b8ca4770ec4ab9520b8fa61e2a8a3c58d033d39be151968a9453024c1d987d687a70e243e883d286a71de43909426855301a4a6241a5875606920f7c3530925011e154838d008e2cfc2dd87db03de1c04b0541ef855216ec59f87db071a011c0f786fd2c150b36737896a83df0aa42dd8b3f0fb616643b08029071a011c38286a70efe28a416680ad067e066c08a82d701c2039c12381ef2341421e1a091469f171ee4acf4f1d870e582278ac03529d136a630b94d68db70abcb4d425b8db6096a540c02d1fe5299e2f094a28e4f59449ef46658b5e5262298c0671e2912260338da8859b02e405687050d2a16641c685bb069653b415286f505ce045462a812d01ce0384aa191a3257e0b34226830515ae14c48b084892e2e39ba298c44d07c60f7c65e85312c3d0aa602380290fa2542c43f914306860f1408a82a90dfe122c2248c550b76154456b853d2c3d0aa608b93ef18aa02b405c811501c20aa40739549071a16ec382955d0e4e299c33284470e6e565c1ef8c5d0e6a375c8b34a6794ce17a42f8867094cf299c2b1923129be18f4939873494cf0e34a94916103de179c33847278a9649f42a885af0e4e572489d866529be5602154d4ed2e4240141548735871a55ecac582e68e5b0e9461847278b5e537c2f5863d14ce097cae492692ac91976b8381f781ca0452023c02927de011c37f8029022a0394b8391431e32092c81281f689c30ea449c42d58a260b52244c1b712650ba62d792c682730e7c1cd83991875011e0148b3f0b76011c09c84e107be045407080db09061224174838f0b323154a5e94772e4a45848bc81ef025a1c4426385e92e261dfcacb86710e0914de2db80e52575138609c80292a7e124a23ac1c3036e24fa174c139167e555a154c5e70bea1ae20f7c5ef0be255ea09cc02907061f4429b80e101b604e438081ef07be))))) (q (q (q (ReplayFast.packedGroup 6 0x537a6e3c5a90aed371621795f29b870a941c59418905f0f7c4174dc187be0f842db80e50921360e6c18a629b0f02243374d8387be0f8450e84a10b6a294c6bfc6d1091d35e63b585ab22b907f626881fc9a33422c27f8fa482930264213814886070c0c992467d8cf219f414f4d098bc217ac35a4d0380c64bca65dc04b01fe10d403d4bb18c0e195a5b7c387277d22fe1c0868f0afe1dea40ec3872a3d1d8e587865f8ca22de2313c5870b9d187e208885b2c49180e33c968d0d6118065e68d450ca2343a2ecc03907dd13f62c5920a844336d41108dca89f7039456b44b3894634a21e5c56f0ad213ea002c81d079637640e5881d0c020b2c30f85ff000a4b6c27e83cb096601cc6ea87630bb21bbc6e6845f1b8e45fc45e8de10c0657741858de30c4e194a301cbb10c0611344e68de28c0337346ea84fd0bb212cc40e83cb1bb21bbc6e3917f117a18046da44fd9bba13f46ea800529da37342308d7289fb373440e83cb1bb212cc0178073103a0f2c6ea865f089a1d8c2ec860523ba45fc45e84fd16de37bc45f86e72e1d2dbe30284fd0bb22dbc9b38dc096df13f440e85d903960b2c30f8e350c06370a32fc7630bb200145d884fd903a0f2c25981cb1bb23774111861d059636d2259cdd50ec612cc0e584fd0c320f2c6fd865f1c26117cae4876f0eda18e450e85fc8cbf12cc1e58dfb0c3237543b185d9000a1dbc3b6876b039653b46f78b6f1af21c0470a84611c3628742fe863b0cbe342470c44fd89fa20762598dce89fb20746ec8d5f09fa377445fc3df0ede1db40e5861d0bfa190c6ef44fd9b9a18946ea86ed0bb218146818653117a45fc04c84fd000a15d42b785690ae632ea27ec5d90c4a375437686050ca622f48bf8099117e2214032803f000a13f4a768d7289fb35fc7a884fd1b05340e01f85d9000a15bc1b6843f24ee531240ec3df1baa1d8c2ec876f0eda15a42b981cb1a06357c40e8e051c5e117c32185fd0c3e38c468c8e2509d2132c712856f0ad2173c2e08d169a3315bc1b68e02903b373401f8005103a25060328e10903b072c40e82cb0c3e37840e5881d0596187c2b9856909d2375422f86ef0d061d8c4a087051bfa38a24a0c9410996375a4a0c005250a1b5468c481d9baa117c01f83df0ec61764002876f0eda15a42b981cb1bbe190c2fe861f103a37144a08e071b7d25066e280650ad215cc21f92f31b0e13bc4a0481d80ca18ac6f0881d1bae384621f808e903b2074a9f4e03887e122ca814d039abe37543b185d91c22187c681481da2fe2072681c6eb0d7a1a0c2b485731b9a1c146f0845f1a0610fc7018dd69c23375437586bd0d060f7c3b185d90ede1db40e585fd1b9a1c1422f83ff1a05207645e881c9c0f13a42658d1a9c0713a46fec4cb1a31370e4e6909a996f1a343478c08896737546e687630ede1db40e58cb70966186431c85fd16de377422f8a1c9afb042c10a4b6f8ede1da437d86b08967373400284b308be11845b78e2d29da35f25b7ccb71b9a12cc2308dc2896737643b18dfd1bde32dc6e683f30bb200146cd8f0d16de026442c885d23ce2214083920909661bbc6e04dfd9bb232dc6fe8dc387e615d42b7849116df00147868d731b6a2dbc00282231abe017c6e14dfd9b9a1b9c2ec8dd91be318a430291749bdf1dbc3b496a49b87042cb6d4d9b8aea490a6c6c057261d2dbe5b78dcc9af71bfcae44cbb9c4e53b46bd4b6f9baa2dbc22f8461000a32ec6b94d6f9efe531265dd4ed1bb932de1f995c896df1d8c0028bbc82c305845b74baf8eda1dac324830b0eb52eb6b33813a96df2ebc5d387b11759206602292ec8fd3202c0c64647a3ce4a822ecc6470bb21f8e3f1841d082e37f23f1cd670822358a2ecc6470bb235946fd84291c191d8e00285750ad211e4a7684768cbb47e46b384231c19191e323805f0ade17642ba84908c8f00fc2078005011d176620786470cba00142ec46478c8e0f2c70286471b851c9638687248cbb358c323c647084e10bc20780050bb2359a323c005079632ec6b5840f0bb301948d843cb839618646fa41e58eda1dac3238b6e83c74b6ca619168800b00141e5823303c607942ec8cbb1ad517662178cb683cb358c6e18e0483c737541e587e30396078c30f876283c7387c1e5822f0466001410b81cb0bb235bc6c682cb0bfe077c0f281e30cba37643778657117a45fc6e38de702e6366a32ec071042e380c32e88190fd237bc6f38df11b161bbc95947e99b9a378c6f08d890e1a1fa232ec5750d0615a423b868306ce15bc1b685690ed20f242e787610e16348432e970c9c070f7c2b485730236009c771856f06da144c92380eb035d363670f87e3079608bc6c64dc7805e2e726c6c1851bd135be6b7861d1bb935be3f183cb03961d8e6e782cb8ede1db41ef82ca8bb3387c3f183cb045e08cc3b7876d0396188c2ec87631c2238b41ef861d0bf91d8e1e58233045e1f8c70f85d90c4e1f8c3b785750ade15a40e58dcf1bc637741ef861d23d917662ec86ef1bb1176610b85d91bce38146fd86271c1205cc6cd851b0ec517662ec802f08be0fb48bf88bd0cb637623f1c0051abe1f8c1e582331bb11f8e1e5822f1b96014410b84cf0fc5206628a8d6e8fc71f8c703818b02fe05cc7018d8d1b36139c40c47638eda1dac32483190ec51f8e10b84230c52) (ReplayFast.packedGroup 6 0x26621a7c37b070225fa17fca6305231ec452e40cb852235e414880cb0b6a183a065ca470bea179c17f86b301961ac217fc2ff05221e441f097311b050bfe14882ff069e35e4834434f85220d3c2538d7912c50d3e17f8291094e1e7c1a785cb13fd0d3e3b5915c85ff0a446bc84a705fe15446bc876b0b2645742d8854e85ff0a443b589bd05220ecc4fa82910ed60f7c6bc83b3069e129c2a585b1070e542c012801b07c6462c3ce852702b2450c17f86e315a50d3e14880210bea12a43b583b3070e0d3c1ba86e304bd282e0e0892a869f0a441d980250bf20d3cb7189f489530a446bc8a470b6a1dac2f384a90766282c2fa860f0d6228ec529c1c1124d28ee1c880bf032e045c13d89f504762062502c95d037624aa254c2911af227fc52391ef140a12a250bd49709ce51da254d0f5019617d42f385b50952183c05f86b11e0a44c42328a1c940b0a446bc89ff094e258e2dc91f9077e164c0d695832a0d2526b718374869f17bc2f383df0036004c6c3429194a60a442f785f50dca0f7c1f08949069e16a42c48491052e45746ea800507be373c6d68dcd26b636d21a7c949052217bc2fa86e512c61af45238a63095a1ed42ce81bb07c2165c23c80a72e621a0c0658a05126e233c41388cd06b60d3c1344a0587c25cc434186f692930a442f785f50dca249c1ef83e101ce4cbc71542918bde17d437289630502129c1ef801b00260f8451d8f510b52124414b829101ce490c502840f0892022c10b8a53124e179c2fa86b114ba0f7c4a4868d094a442c9a5903a929306cc4a44a05940a249c00d8013011a28e424f84ab142d490e2f385ef0cda110c92180130042033471e8926a48717d42f386b10b1a0e448ae920b800a09e27a8c5ef0bea1b944b18f5116de41a623a8a469ea328ec3eb4d878cde552a51dc60f0b5216bc2b184a7147617d42f3839527ce51dc35a91bd0f1d28ee2f785f50dca183c2b185a9148e12343b48963004a17e4010839528ee55641298a3b0fbe0ebc9a1956d06ea4afc1584a3ba7d64062513ca3b0ed2288a504c8a711524524475946928ba289c53249ff8f3e183c3f040cb87c2165c065847892c70f7c1f085b701ea1242498c9310376258a253c5f50bde129c3728f512322489c52383df088e111448385ef0bce361a253d227148e129c4fcc1b712b1129e25383bf244e291c2f785e707be111c222866f0482022448989f5870e0f22253d227148e389c56b85b923f2490c2538e2713ea27fc2fa85e70c1e164c9058a090d6241a44fc52439c4e2b5c2dc876b141547be4f187c114a5461e1d987c7230d3d160bf8f449bef038c90e44a79b82129a569c5f500420dd46fb825e947715e48ae492182b628ec0a18f12920f06dc0e08906895316d41ef801b07c200848f7848e894f129c49084a913fd129e25684a7122d2b3e56984a1159d28e61ef8a39294a10546bfc4231d4128e61ef90db1b8a44224dec59325d5262e3e1959092eb25d44de81d31315288e2bf857d1445282e2cb915c93670ee42dc81ad2a0e0c34049498387be0f842da8d7e928b14cc51c482f8fa2525c38e943b0d4e0f4c2cc83950bce17e4010947716de5484094951301265acc9748397075a0c9cb0992c51c4e20bc4c1899b1416270c4d9894506fa09443b382a3031e4daa417c82f0691482e2f385f90e72315439b4d71aa024f9c6b85209817e044a903c13d031947e63b59614a3db0e4c35387889c770e4c9ec4e3783a63fb22cac59523d937de0128013072237da719c3e10b2e38ae06084789bef02fc414813b032d37263e382889b671f446d2c6a728cd364e1a180929ae31ad4a1d4cc9872a067a06ac33d01a90b8e1c182e29463165ca3a48dfa8b21a34478887d08d521863ef96cc8e4b0deca06468986fe458c3bc460f8ed216648ae42e3854a0cf417143d5854a0cf41d6831a83b345747158725099207642e9854a83b313cc1b3800506e21c9426480250026382c2688d9302760b848fc8e2b0c1e0f7c70d87690bde006c1f1920b081e15145238a5d0e3e28c42938e3b0c66237c0ec8867240e533c6e48d71046a084a0ecce0b000a36cc01c81c70ed217d42f383d522fe204c43092c903b21a2422e82610d7238da46fc63305d60c243a48dc911be21b49034a318ed617bc2fc875b067a22960e189e28e4b38ac5188e0b000a36cc30783670ed60dc42f785f9114a0acc1708cc9081e150c2ec875910be1c9471d4cc9940a0f7c70d8e0b0036004c20a8cc9200638ca452c9bd000a36cc705860f07be386c3b585ef004a006c2fc82b91bee482c20785430bb21d6442c8e3b23ce22946d2815f061248246e4520b940a0f7c70d8e0b0822388a8fcc0051b66009400982b3057e04ec6c94e2b9c160f8c27494e11c5547de1f083e31c7215da8e1d1c30b8d47b61f0948ca36308fc0f84d798b1a35e2513ca27287226428bad13f0d6541a634692ba9a333464834508b8b4e147a7a8ce2714093b8e1d893589c6341b47f882631dd538be1c293c69c5b0ebc8fb4e279c4e38bc20c8e2d20b138be71683df20ad38b67138413084a0f7c8334e298b1a1742713ce2707be41a2713d0750822416a712c38525d1387e9c28421086e10b486f4e158b6215da703c413083e3a92702c3df07c63d4a701c42b1d6137f61dd81ae9bf71624a5a4def8b52)) (q (ReplayFast.packedGroup 6 0x369a27dcd5f137a260c0fe84cb0cb215d42b7849500be13ec002808d1b6a37546d68ddf00763734a728d72937b07f46ec498383fa26f2457c8af086a109c6b148af915e359a32cc56f06da0dc46ec8db51baa19644d384310916190c6eb8d81139a0b540d78de3064a365c0d196f88cb337646da80051b5a181c10e862b0cb222ec8f389830916557a4d5cccb086a10dc70e44cb83fa132c2b7836d1bb237544e189ab2a05270e2b7836d09163c644d383092989132e0fe84cb2aae3762265c1fd2b92377c6ec86251baa26f40e682cb1386085c6e680051b5a2ec445e86070ed200e493d845f1bba186c2658de0938715bc1b68899298926f66ec8dd51357109c6e649a7aa9237624bacdbd086236fa3f1c235053113a6264873a899725d468941fd802637943b7876d0996073431f8237175e17f433994dd24e617fc37f80051baa36b46ef8ddd1b9a37846f181c7007219dc22f83d70c5a1c3444e91b32c4a07f42148d891a06357a265cde50ede0dcc1b6876b0fc613a4265498386da15bca8144e98c7a122c37f82990dc9132e31e85750ad215cc4d3898329ba49cc27484771bae37546ee8dcd1bc2117c21284cb1a01260e4d3856f0ad21da43b589830482375c6ea8ddf1abe377421986eb140226ac68849a7a4d6269c1208d9702da357a4d5c6671be9269e4e6926b0c7a53742b4857508ee0dc41b683251b6a37546ee8de31b9a365c22f82f519611f8e6f287e31321266e6da8dd51bba187c6e64999800a36d46d6821b1abd1f8e6bd82411b9e1dbc2ba856f0ed6123c31c86e50fc626568c88ad6932335ec33949838e0225fe2e787d692eb00e48bf88130bb21c840eb4525800a1db41b3876906e2185c292966a92d709145d14963807a47924aec5e10eb1256608f915f06c2066a285c58d268a142c0d64945a6e2146c249493f897615042744937876659323d1c7a30eb124c63b4876b0fb102f60e982668163004c05880bc9257004c05c9352924f478472281651cb124865cc8337175520cea0888329227004c30e9202920f003c93348a59a621ee466b4465914a1194781845f1e011196231846521d122968918f0708c243e2419ccdd0a5e3392009c013148e27e46e08a52905f223443d48198b6616523cfc58d29051aa62d587a4829318140a4460f8fb2498a2fcc5690ade174a2fac5b907c50f7e1d683de8bdf0cf48db45e78b3a505a270cf312d824282254c3af22dd11d605f827687c71f1c8e443e18f6250e21efc33d253d06460c88374869f4c1c012c0250432586a17fc0e705390b361319078851b1a449ee41d9851a0c0a07bc3732415032e20d84351d3d004e0098dee804345d4358401b9d9a3fca009c0cb0036291c2c688330036291c2c682cd00261eb42e940138036291c6bc802113e21634166915d000a0dcc1b381d901961af407b86fd002609e46fd893f12fe2754a2e916d287103de010801b148e1634166915d03b21dc491385e707be17e407b8e0b1c36388c208834f139d008600d8a470b1a0b348ae82ff24c6004e00d8a470b1a0d9c0ce8dc1000a0dcc065801300421bf413c8dfb01990d3e2a3873685ff06d44ac42cd803616a452342918b0612e4095835283b3297400d8a470b52183a07bc1d923ed00a63d693e0804b407410e904a80370bfc48980f705fe249c254859d0522032c4c186bd0bde009400d80130bf200841a783b107c616dc51381ad07c20334b4389f50dfe00a416683410eb6057c70285290b8e229c8a4879907520e944ca42cd85fe249c2dd85e707be009400d80130042022c8d181f10d5224c422494af2e3e153c16640298036004c8a2808b00510f862fa80cb07c60d3c1d882ff004a004c01094e922f615a42c9813b07c25a1c78e825f257d0f861d885b7035a00a49208f86869f0bfc48340f7869e12a43d882ff124e032c1ef802500360f84010882f125625741f180f7134e124406885af12410f8e36a80ca869f0ec425487b105fe032ca898a0a85ff032c1a7898305fe032c1a7882f13061e7a1a7c34f1b8211d21a7c291114a288c49384a90b3a032c35e83df004a006c1f1834f1b82138448088910b8e24dc2948945197a11140ac86ff2d9d0d3e0658291114a249c254859d13061af42f383af16de1bfc37e8a3b1032038c1a7481994460f7c50485c7267e24da1a7c387241a0ebc2f3802500360d3c0d48ee30ac6057c186938b2286421c40c89751fe524e61d89512914b032c41788a489c351742708798926f171c56b85291c4d249e4938dc113f1249e49384a305222872292c52505bd24c606583df14721bfc87a9113082e3b1206ac38301a9245e1c293c52d0d1e7e4f187b914c51aa600d85ef23420f7c009808b147211244b58917138657bc4cd429187c20a44b98459581c637f21a7c0e3035d0a461a780cb0b2a0a44254c0cb1306298a1a7c34f01961aa43418595130638cc4988a05095223ec475857f0ef60e040db89368953167406586bd28ba1e641d486d51271129eb75945c869f370406586fd0b2a260cb59834f094e29943df89f0894f1ee43d889e8869f032c2ca86830d521bf4b5984a7069e24ac0e289e8869f15fc1a7877a894f0f8406586830d52165c23c80a70dfa5acc4c188e911e2452441584a7132227c4a4a958d1355129e06586bd0b3a1e641cf83a90daa) (q (ReplayFast.packedGroup 6 0x191e7038e9e86e70a7cb28865c81ef00141b980f704ee1bf43234a658b5e0ff492d4a638eca160c4014a5d88d2157426a4a53873e0e6c6638df7186d291e072936c94770eec07181a894730eec4f44a27875e4512511c2dd0f4d287606b801294170e1c2c68e5d13fe066a504c5b7140b06bcaf486588e971d443a582ba93ff52e44e1951693f70ec4b5549f987fa32f2489c25305324594489827681db094c05980ed289127c62d587cd07661e9a3d2c5b10f4927a62d6924d002606b24f1c5ab0b161e9c16e87a88daf1b7436b82ba805710a4015427fa37e09fc22248db86125512178d2b10e1a204446d874885db0bc4176902a93ab3ebc1778f96939f106c2578881261d27360178429009e531a4e1c09b0082004a4dec1af13570d840ce461380be042c96f45d98b1616b41ca819b1cba52f492681ad0136004a16ec641230219e416e44cd8c2613342ec46438cf2190c15d49a7873e16849e085069337031c23c49918972166c280497f8b4e4cf2009c01322992076009881c92eb004c91d496b80264582498c01322f11cd6009873491cf004c8e348af80265c0a44dc0132de9217e009957a8fe7004cb21474d802657fa12cc01304b11b6600986d88e7f004cab0472f80264f92393c0132a551b2600995de8d2f004c986430780260c1a32ec0132add001e00980068cb7004c3a646598026547a323c0130e4d181e00994228bfb004c3644555802652ea29fc013296514c600986968a4b004ca5844e98026466205dc01301751226009853087a3004c244435380264df218fc01324210bee009872e85e7004c2aa42dd80260f4215dc0130bf9009e0098026856f10a4b12424988364d7c6c642218fae5b320fec03f236107be32387f283cb1f3c50b93f083c707f40f7824903c60adc2ba856f06da0dc4aa481e525f20b5418e8643092a0b7445741e5aa920db41b8831b03ca088471084271c11088615d8d9906da0dc418d82210c9e00144b542bb9b7a109c6dc42b783c607bc32781fd000a09140fe81ef05e6078e15b82fb056e0aec6f281fd03de09240f180050ede0dcc2ba83670ade15a43b583532c0a1bf413c8491063e4c8c27d8c011bba37542318d7286a7078cae4431f8076498215bcde503fa07bc15b8248857737940fe81ef0492078c15d865d05760bee0f7864f03fa001412695dd17690aee6f281fd049207bc0f1800506ce0db41b88063056e0f243b082bb25be0b7c0318091011a085c0ff803b13f6379c6f48deb1e3635d215dd3b515ad0ade32781e3134d0ace2c1835283c70acc009864b22d201c41b8836d05aa078c288831f231a193c0e682b7000a0dcc2ba876d0ade15a42b9824d053e36dc073869728464b7c93a91aa856f1c146db42b386e245a4288836d0c960b5418f918d0daa36da124cdd7057609240f781fd0a4a14fc6e68dcb0c0e1db42b7876b0ae6089c9cd82b709d20bec70b86590072181c3b6876922fe204c2ec81d709920acc39f861b1c262e7470644e98c0e1da46b28d6d2012494c15988bd22fe13a42ec42b7844e181c3b6856f0ed615cc32d82b70cb322f4a6688e71c310ade15b86591b1d196e11382b72736181c2b487690ae6402492982b3117a19641e58d908cb315bc1b694c5023600f47a7453f800a06246d74525800a36b40fe8dcb03de089c12481cd059617fc15d81fd1bca0d9c1b687690ed6373401c852503ae204c45e86590cb514960f782bb03fa09240e682cb0a4a37348b48de5056614fc6f046598dce368a29fc039044e13cc2ff87690ed61cec26483ef10be45fc44d88bd0a7e196c2dd86e70fad1496002836706e21c7415c82e118f90aeeab281ee849307bc15d89ab03de193c0fe800505760924179c22117690afe8b6951a857707f400281ef0c9e091415f82bb0a4a3dfc11086e70cb236b46da8d890c0e18ac17991d68a4b0db41b383c9000a193c12282210ade0dc418d81ad0a4a24c432cc6591bd924c64ba82ed1b3e10c46ce45258ade15a45cd8b03037a173c5d042bb86da07f400281ef0c9e0914110856f1ade07f4002836706e20b7c5c98525057519662188dea8a4b15a43b48573079713ac39d42bf857e3792164c2c907962f9c3468bec87971a4c3478c828593321c5f8869119350afe2b785690ed21dac4bf41ef9bb207f46f2876f0eda1da40f782c92cd636dc29280051b9636b415f8d5f1baa08941e5452580265c4caeb43cb972610a46e642c9802600143b7876d06ce0dc448482c91bea17f431f83cb048619ca1e5c66113210b262f882c883df37640fe8de5000a0d9c1b68371079207bc1708525079507be6f281fd1bb20db41b383c90aea15bc0f78659126249ac37f848e83df37940fe899b06da0d9c1e489310e0215a42ba84770dfe15bc0d6848f000a0dcc1b38de512621c0413c86ff0aea18f403281ef24ea13ec5f281b51625266e3b68769056659ac15f4983807a018408d815f24ca04ea32cc36d06ce0f241e542bf800a372c6d682b91bc10aee00282bf1b5e36c415d8d84857f47d415c82bf1b1513ee0028dad1ae6098c6ee44cb9336373a018c7010d6500ae01891fd0055088e046803d033d07f600289bd03fa181c6d641fd89f6132c0fe8659130626f41118db51386230c3fb804f000a37546d6810927dd270e31595570cad088e00282230452) (ReplayFast.packedGroup 6 0x22fa4cec37d2ad1264e3b4959484b3594412c496b802a56e2397c5af0e5d0e8e1c6896a85a3001416842f787460bda4bcc5b10e961e9a4bbc3ad2a250f8e2d8838907660f8a4b7c2ad0e3525b625d854313f10f8e3e38a2307c525a6996827a92cf4a6450e921c92cb1f144f147df87a61f7a499c9df037e248a07bc0110046268c9df83af01ee2fc21e9c39307a51f7e0e781d100521b923d0c3612a191ba60e781d10ed60ecc1ba46e58ed25aa22fbc3bd06e911d61c88474838b0ecc90b413f8bee17a40e781cb04ee53cc94040d1937e277a014c99f143e00a44b489dd06c203442fb85f10bd24f9ca80897b13a21ad4348813f1aca0ee41da86e51ac6425a014ca1f06c203440e2802913aa0ed44cf80d10bee17a49f395010d6a1ba46b28c368dd306d449941c5838a287c1b0899f01a217dc2f885e907721e845f6859927ce540435a878f0e3a359409f896f0cde1ba2014c5f70be21b941b08a1f005203442f487df12de25dc36093e72a02259435a896d0d22425a3efc1c5133e259c2c587de92cf03449f3836101a204fca80899f038a1f7c2fb83610bd21ad43c780110046293ca3b4029805203442fb85e91342259c2cc917328ee4f9ca8080a7025204fc4bc86b5133a0c9c3c7960b0d221c74a1589929acb582c1a34bed97da25c261bc13f01a12fb6193813e949f4a4c8ed41c586c20712525c1cd186e40b410e9094943f085c1b0899f01a217dc2f48a1f27ce540435a960b069928f610b834a827f17c42f4813e933f03449f38146827f5a3cb8980890cd900a65278029133e1eb43da89df027e297a4cfca4f0f8200a60148a42838b03442fb85e91ae1034649180d113be35940e28a4287a71a9c94040d181f2007c06887d107a60e242cc8da52ab103466b28bed173a070407c83af2d4617dc2f883b30dca17a42fd899f129e28f452580d10d823cba5f8c3af17e135960df8d649adf15148ed4d659aca1f4c4ef4d6785b60d1a6b2d4970b16004401189df2776024c94992e693530e7c1cd89a89ac727744cb86c113d92fb63b48bec86570caca2e4d01a502537452a4b9b9736297a665c5f10bf6463ca3f9584999303949714cc78b124852641c5ab28f9296607291d0946b15142ea4a1985464ffa509c7b914bd2806143902093ab07340e783bb190527263e29496937f29643de8a4e935f111c1208444935b17c42f481cd002200640e5808d0cda091a425c76b077e459a3d4c7a9148513ee2cc8cc888ef26bc4d68337137d051e23b83ad09f6051c1d783b10032008c425834302b207344b88955134607d40a08f96909717ec23b83b3075a17c43ad84fb076207344258987930e0bb44ea8f9c85db0bd4176901c930f414c1768fae9097006401181588e8329643a08a4289f713ec23b46b3839a072c800949920a913ee1d689c882c71bec7fd414788ee0eb44e481630ee2051c23b83ad07660ec42f885e90bf61d6c39c90a3039a40a400c802305ea05647d644cb8f5e505a0b1c47702c60ec44aa416382c6513452c4163836e290a0a3c71d028e11dc1b0957f0e3a051c27e84770762255452181bb124617dc2f4949710fe1f4435a414788ee261c265972114b20ecc1d683af076225540c789c9070228b42fd85f10eb61c7400c80231372297c4d182510d661d0452184fb02c628d40a387451f5d13ee2c7893e89970ec41d983ad075e13ec1cb943709951ace3b2839706da0a8c4258903277253f451a44cb89f6132c5008a2d0e3a1acc521893f14b217ec2f8875b14321a4c84d8a5f13921d1451a46b38a7a296450c874109361e342ce8a5e89f7164c51644cba86e28b42fd85f10eb629643b2838114321614349909b1372297c4aa89c91346063c151874504a2211451a88e90a861dec1f087ad28e6290a23bcc7d0ed2296463e8769099617a42fd8739130e0d9c1e7876b0d661f5c6f08a2d14861eb42ba81cd039e0e042bf84770d065c8437e877b239a0a6c47880a7134620aca1f447798fa261c3598a430aea15a4008801f09f611dc06681b72a1625523a0c7b114bd1ace63e8367079e261c26585e918fa1da42ba85690bee1eb43ea81e30d661d0423b8a128e8317a42fd87690e7215bc2b48e350e8228b2265d14518fa0d9c1e48cc70be217a43388c7d0ade1dac2b981cd0bf60cf43ad89711bc6297c4e48745146a53ac4cc40318be217a433887690bee07340e58dad1332379422080310995331e6658cc718f9332e1a1968e998f25c452ac1cd039637646d6821d1b69287e0e581cd069e085c2f885e90cdd284e5098a550d22287a509c6930d1e284a64dcef304c63ff2516ca59145a26e2643cffd2052086c7454c8381c60a6263ec38722cd30de0e5900098033fb473d821b203928b63908a2c97e3073c0e8838506e92fb61d8838922cd2f9e0bd8e4097972f2c0be8187031239125f2c18502da3eda1adc8f111ea20ac3f8966306b60f0a5dac39101992ebe2fb85e9227e0e44358928092bf0e741cf895e935f0cb419889ae973b1da41ca91668eb317c40e685fb03a20c6c19083b90eb12e6e3d98a589727277c3d4c7bf14b11a0634a8b930f52158c2b6918106ca1a025c9c36106d646042b3868096071d443d24913876a094c14f839106ea0aac1568913016603140134ad380ce01bc9974a91aa5e2a24546868d1521)))) (q (q (ReplayFast.packedGroup 6 0x17c4a6e81cb039e07441a6914100620b4c1829535132100a60a381d10262085c1a6838d026229540a3821703a20c041a682d3039e54d401180290f9e006400881cb0f5a007c23a858d115e54040ce83b5014e257c4bd4029828e04c410b81d1069a0b4c01181cf060a234c01487d8860b051c098821703a20e341a6430185a6051c0e886f5129d0b4e0a381d1099909ce7cb821d1f4d051e2f885e9039a04c40e5834f042e19c420780230cde1bfc38080110032051c6bd8fed209a411c827808b01f22d4c82141478262073c0e5833b0672277c4dc9141028d07460118131042e17c40a383851a02008c1e28c7c827f158c0d640f78b1a173a011c0f70052008a07bc02307a6051c4ef8131042e03dc01183d3028e1acc139834d05b6525a07bc0f700460f4c0a3813f0f224fc4509413f80460e5407b802314be212ca018955037a290a07bc02307a6051c09880f7027e292c10b81cd03960d3c1a581cf069a0e3c4699429142504fe09882170be217a4a6d40f780460f4c098893b01ee0cec6bd40f780460f4c0a38131042e584c1a6402381ee008c0a3838502621ba46ce8217039a004400c81cb027e4fd4045808f02161d042ea9263087e4cba09fc131042e17c42f4866f004604c40a3838525021bec07b86e9042e17c42f486710e8217542d49263087a48b207bc023028e0e149408d9d0262085c0e680110032072c525960d011604fc08580f70df61382068c58d25e1008e09882170be217a40e681cf0396074401180d1069a0d2c16991cb17363794525960d06024afc338844308820c1429140d1839a04c40e5834f0d66008c10b85f10bd21ea451a8670804704c40688023099b28f409840d18d662e6c66580d0804713340e88131042e17c42f481cd0032008c0e5815b0eb20d3416985d7099a253a2ebcd8b1736175a266c1d1099a04c435981cd0262072c1a782170be217a43d48b9b17e200440118d87027513360e88131042e073c26687a91bca4b02266c5fb1736133494d45fb8262085c2f885e9039a072c2ebca4b2c1a366433844cd8262085c1a5830d2a31074613981d1173656c406841d184e6175c0e88131042e17c42f481cb0ce2133422182e513be22846bd41d18262085c0e881cb099a0d341c682e68baf09cc3d48b9b0b5638a2266c131042e17c42f485fb0f522e6c5f8873684e73d9c09881cd039658343598a4b205a400410b85f10bd200640118671081e110c2209065211a41cc266805d0c6e21648f3827307f24a747d884f32596429a098c13112e2175c0e189de8cab19ac32a45c1900a1532098c9710bae290c49989a90f4225c42eb89a9026217042c692f11736073c0e58475039a0674a80819b10160edc3ef824313a2260c0859374901707340e59167249a078c93a866b048d1f7e4b885d7135204c42e0858d25e22e6c07c890f039e072c23a89d5033a029ca80897b131a0c9c1e188511016066c09493450a521f7c039810b240e4dd23efc1f7135117064b889a90262175c2d6858d0ba61f641af81310bf625c44d485d70b1a16b42e987d910960e343b58023135a35bc4ec9259098e125c5da44778fc24272098c9a912e2175c0e680110032072c5ce839522e651dc01483b707761f7ca1d8d65186e1f3c12282430cd61bfc04692d90216290c2eb899702621704b8b904718aa11da098c1cd02611f7e4b8802913522e741dd83b7077e51dc8b987df0bae073400881cb003e1a940668da3142627b4b4782471ace0d1c044810b292e315437e855114865c5c4cb813182623ca24cbc1c3132d27b601494770bae1c04335949725b2359c82a9081211a1704abc49d198aa361a4d4c9710bae26464ef895f836a25524a7c94f13a1248e0608116805300a45ce45d78bae1eb4b5981cf0396051c23a8923036625522ebc5e9028e1f7c2fd899112be0d0c39c81cf039611d44d490a5145a248c93c85d69353073c0e5814708ea1f5452181c11245257e0a38385250207340e595fa9277051c4ef492d8b0e1532487c90f073e257c4d489d51259243e48789ed07560ea449d89d5132d2cfe59f95049b4716b492b4d9f869a41426cec1cf03964b5c0a3494f8386253c0da89d09b33110c2ea4d91871a5402509c9df1426290a6c7c0c10b2e16dc6c6c0e5137927968fd819693b3004401192590275274649d81b713b125ee4cb897b13ca274412883810d264954a1c4d8b8ed60ee48b34b9b9736277a6c4c5870a8e17326c3c5e9002200642fd801f0e6e24c26c2c6bd27f1360e2bf93d70ef136069258922976b1634008801f03362ed49a64b938d7a573a3d4cb930f5227626bdc1cd039630026bcc1df0d9d0c5610096d284bb4b6c12e430f862a0c3c1ba4d75855651aa6b9c5f30d6935c694b89a096a7117cb1286eb16a5358e25e88d89a071a4c9d64c37872a55fa5f8c5ab0b0e19c433785470f9217324d5c1ab0352158c4d54bed85b247525d7c00f0016057a527c03f2029288e3f98848943f3dac0b38e96859b0b347764259876a09624c8c7df175d14ae29589909337165c4cd4a1d8842381a4f1c4271b8927761968e6e8bcf1ed42f346818f861a024dfc03d1f0d25fe2a0897e8bb32e742ec45ef875a17ba49fc587127d268e11a8d029343106c6c641a58b4a06920fec61903f90b2e0e682ca933f00146d648bf8f76) (ReplayFast.packedGroup 6 0xf5c1ed887503ca21c443c8e75014e11a423585850d06341c51948759312237c29483d707ba160443a888f12b121d634b898111be14a443a81e49303255407c8029130226944f9899113f9269624f84ab142926069ed898892ab237c2a08a2f0b1226242d3802912aa26042e987d30faa281c2558a56930325544c48589271604a446f852907ae260416f871d09fa296a4c0c98911be14a4014888f10ea53443e981e5140d25564c48589271604a489f88df0a520f5c1ee858309aa223c446887511de25540f2869692ab160c4c485a70052174c3d687d512aa0e043bd868f14a125564c284ab1301237e2d380f686af0f6c1eb858508d221f41ee88df06ae25544ab4999814e11a24c4c09d13c125ee2c587d30ba125ce1ee83d912f5115eae9866c8873035c0a38a30813b027450d8589087229842d585cf087229842d58973013a286c2c485d30f5a51e452d852907ba28c4a80812906c20e344dd82b3145e04d40da872712ad10e64b9809d143616241ee84390a520304518947b2a0204a452d8361071a1ecc4dd82b3145e04d40da847912ae115c3594439813a10e242ac1d126e914663d681e30aed10e69198a1a86ef0e448cd80b30336031436440d187ae0f743bc872123e50276913809d01a229820f2c3d707b201dc21c40d181a21464528409d813a25cc28c8a510b4e4f542c6839f24ae06d42e987ad12ae296c4c494af06f650e44e588f50662215204ec0290a9a1464528839f036a06fc04e892518aa07949ea8a5b06ee26243d991632871265e2b084d48a3306d428c48ed80ca0232439c87310f51766341871d186d1466476917312ae17641dd83b7077e52f42c585ad08ba265c28c80ad148e04f40e889988a3352f4a3b9173072a1da41eb83d92cc223443f9955909d24d5c22d85770a32415a4cbd3d512e5264624e84a5122925ce0df892491db23b452d49678052281c24e83d707b6119c2348691014e466c4c748ed92ae16b401483d707b61a343de858506f651644b988f110fa119c237849d014e24542c68d8c8d2f00a45014507877a1a5a014c02912ae265c27989910b5a1654476850712ce291c37a813d133329844d286c11331265e2c68d6f146d25c62c587d891db00a447689568a0f25c428388ed86be2642283c0290a0e255a44bc3fd11d9141e4cb8a611322291c09e86f512ce269c2a28a5b139628dc2d08507112e1ecc48093b8934f2644523813d01ca1bd44b38cc911da1af41fe899987ba0f644e58a370e8a269a4cbcda314a1264e2c6839123361ba40cd497386f616143de8972932324940df896692e70f5c1ed84a50d1a5024a2c409d86760cc419b897312ae26ec04e89ca931b15944fc497b92262254280497991e221f42374975912a222c26a496792ce27824b8c02912ad259e014865912ad257e2d6858d0ba524a62d1818f07ba0f6c2978a631251141e1ee83d90e8a141a4aac5a514c1253e2c68d6e9253225449d48038b1a503a014d2270a8a14a44a7888b146e24a44af880314c200a40da83d707ba272438e84d30b0206cc4b248038b4606d4445818f07ae0f741ed8767100606cc2c0896509fa1c744aa82de92cb274ca3d891092bf151c51749298a8a151c4a78a370a52168c0da895f145e063c1ee83db14c616044f38a2110fe06cc494495f8b4606d4445818f07ae0f7448987651466279c4acc4d512ab04a49dd494f8a8a253c2d18a36929f22542948a3712770f741ec81430a01154e2d993e889b30e0c90242df89b2154c26d4205ac7608143df87b91aad0816b1d893b19f50276a9c8137054a0e3419f959305be0014a9a809d040a1494a60493b8f6233f2102c2a5067e564c10280229267094c1b182ab04f2459402180229257164c0a384ee92270f6c1ee8802921f0cb41988c7691f301ac47c48e78b161e3a411c60710460292469cc931a6e1c846a548a18432483a44dc5ad0a4a06b242fc379078521461d69249291607fc1b787432d2e0a6a425c5b708aa165c182881d06da0d9c0d68013033520764ac857690170e1c4fd47f3872a46ea3efc6830f5a50ea10fce8f043e40b23d4cbaf24ed1d6627c84f51f651d36011813b01665b923a5c0452ced1d0615194328e7f16a498d47379f663eec27a8fb6846308c45274011802228221f1c01107c51cd600889788e5f004451147278022259a374c0111385190e00886428daf004436b46d980221d2a16ec01105b91b260088a388d6700444f446978022259233cc01113fd197600889128cb7004450246598022282a303c011125502c600880b08027004400945fd802220722fdc01112e90e8e00883a28be3004439a45e98022239a2ebc01111351556008885e8a7f00444c94531802236ea292c0110fe513a6008874c89c3004436c44cd80221cfa246c0110e5d1226008872687a7004436443d180225682183c0110d2d0c1600883068603004432e42fb8022196a179c0110cb10b4e0088606857700442fe41d1802215520e7c0110a7d07360088530839700442924147802213a205dc011017504c6008848880b300441e8403180220bea014c01105e5009e00882ba80470044013401f80b24a9200cc0110cf2190424695468023007c00c81cf002207340988217028e07441698023011626641a68d81076e22ba011c0290046051c09882170f5a)) (q (ReplayFast.packedGroup 6 0x212a04ec09d03760be4068887687af0e449f143578b6614ac0d586971379034651b88750f6206dc2ce81c106ae24142d983b11dc60b8c0d6891b029a034448683d702660c121ebc5b3076257a4171891b01a2243426689191dc615fc1eb83d929d211a404d84a1093617ec48f891500760ff402390e686af15fc1eb83db10fe0d5ca7480a7017e02e41ee435790fe15fc1eb83db06ae029c02080bf07bb02b42fd8947126a1a4c4bc83e086af21fc1ab917b0b2604a43d8859d0ece0f64a85894b08ce167c1ee849b111a0d5456b88ef07fa56b46bb4877813a28dc17c887714b61f2c43dc1b712ad21de17c887583862782438d007293a211e22d8146905f16cc3d347338976164c399813709dd15863ab803087bb0f741ed85830ac2167e1eb83dd0b0613520ddc1bb05f106f62cc9188837706ec2cf8a5b14c206f40f28956837b16641f181bd13c1208e24585268f9716cc77183b122e651dc3d5c6e903591e9e2cc80e5035626f4a5e8697815a07422cfc09d146d06ee53082f90afe1d9434b818f0b3e06f448988a9037624943d385c713c2586443f8a510942286a3d3c7bb14a258644f046978d2e255c1af89248d2f070417c45bdabce0c122bdc7a70f561b443f0456da2aa50e22a4c4c3029a04b49c1446987ae0f6c2e3878d1152242c43c839128de11a2296c9ab0a57037406b802281a3160c068447d88d60edc2c981a9035e052c2b686071046134a235c0dd29510276235814502860be404e847d038604f449e89c1076e48aa23ec14312ae04f49c4847d0bfa28ba23ec06b00be05b41eb83d91d3d11ae17c81b708d61eb423e96b312ad14063d696b288fb11ac17c81b707b20f742cd8501112a21e40e081c30b7a171449e847d13ce1ec441789ee88fb0f5c1ed917313322592235c09d05f206dc1ec83dd0b36140444a88eb10f207040e1846b13c21da423e887f1016241223ec3d907ba166c28087ed11fa11f45068947123245cca3b80ad028e079406e94a90a5511f68b980a728ee0e542cc83d907ba166c280889510f213cc01483d707b615f423786830f1e46f47008dff12e511ae1eb83db08d6252c4ad893d120a164c2bf887f105245ec4a38935014e1a4c237446b88d6275c4f3891118aa15fc41489b112fa0dfca1c877b13a61a0ca8080c108720d8423e81ae88d711aca85891a8a5728949dc89c489a7051c968443981ba10e2235c38707620042171c3870762196a04ec029013a134c4a882e3099213cc1eb83d90a56152429690dd1d46019423585810b06284452483952a0215ec48e95e51f8606fc0a2816f13b6271c1a090ac8a5b13cc264852c8af70e54a3b86bb0efa1494a7d454980520f5c1ec8dff1bf2358421f85488a5700a404e84d312a20b8c29585810b0628445248769005251ec48e81bf1016276a295c5a107ae0f741ec816d02f225d428044d385c61324279802907ae0f642698dff1bf2152421f8d610af60f5c1ee83d902da05e44ba852a8a5b00a42a544d38af611ae2d0876707ae0f7423589731112134a282c3b1027e4e2a233c57b07ae0f748b994e912b604a43d884d52632171a171c09d00520f5c1ed82e312a225840e0859b038615ec482893d10fe251c282852d08d2119c053917312b61a4c34686968a5b00a44a884a12c32254a282c3d707ba0f6443b887b1126223429642e380520b8c2828a4d0382070c3e54505ad664a6c09e83d907ba541c3a18505112a23ac445802907ae583c417950513b62924b668a3f0b060dec48e87bd09aa51645088129146120be0e081c3108d0b8e17c81c103860b8c3e5c92f2a1627ba296c50109a7059426a42e38af6070c2cd81c10f5a132427983d707ba0f6494d921d027a14ac44a87ed111622ac26a84d30b8e04a40bc812b0e3a211c01483d70f9653a49c5854b0b2e0b8c4db84a113690b8e04d806705c62ebc49883431afa3a8a17cc02914890b7e0fa82f883cb4a6c8b994770dd2487204ec1b50b4624ec49488951116027401483d7036e29344ed8a4928ee1f1c09494970e3a0b7a04ec9290286063c014882f036e06cc2c08a49123a51ec50840298a5a027426481e5005215342ea452d93121f342c68659271604a45308871131221d404e888f0b061d9401483d707ba0f6c50189570a5a063c4cb488f93121f4c52d487183ca28da423c35f122111ae1ee83db0ece1684423409d813a27842358a2f14c2161c977446b83ca28dc4c4888f10ea28bc01488710ece280c29a8957031e050c4b98585143606cc235487180520f5c4388a5b0fa6285c87f853515ad21c652d87ad142e21c2447c659131121d60f285a10b4a19644a648718b5225ea417c7670b4225ca34bc9531c4a24d21abd50b128d07964c481e506ae21fc50d41e583ca24921abc35703ca26242d380290d2e26442c6950f123d1a5e1ab898911be150429485a70052163473a938b27aa174c05381290f5a1f4c3ea869713ee1274515469787ae0f741ed858109aa223c446887d11de11bc34b868d12cd1a5e52b943913090d5e34b81e51312237c2a0852907ae0f741ed858d1cea4e2c053812906ae246c2c08469105e13521abc9891cea029c22e865907ae514c9ea94470f5a1f4c3ea86b721da29441ab8691131d1a5e50d898903ca11ae43f892483cb255450d86971302262446f85410a52) (q (ReplayFast.packedGroup 6 0x87e10f9054947f08747f94a3d8ede593a51cc385283928de1ec866c94672be42508ae082cf059c7de4a2f96f21ed45c04a17942e148a201c4030cdd28b6333802693d3186c17343fb8c6e0fea10ed021043a41da357c3ad1139138615c93de855b16bc24289e8819308241568374816f094c06482530d5e08042709699016d21ee2d8879d0a4d197671682090cb90ab6156820b10f50b46168827694571da42c89006944b1dac70a4403880618ec2914a238ac64a3a510c5b12b45286e1d894af06920f2233ac5e50ce9286690f893c942f13043ad4a158b5e568c3aa95f089d712ec2758a15011913ae01e84ea942b018403293e892df13044b74a13a31a284a0a7c14f1ae9284e6ca89de92df1d3c4b749df8496277c1214a118496090c30c8f8e941b091ca7391a0941706dc59941df83be091a504c5af035a05341824a079fea408c10e908293ff1ec469548b19d9e3a744ff90d28cfb1784458427d875e094c1c2917704fa19f43584a05a75209ea501c67b2a4927fe0c08f6c93fb144c99749fbadb2138c09d427d84fa187413b43bb89760eea2bac5752b9e078a052c023127a02924f9ccd90f62336a21bc43708563a823dfc9f30f821efc6a849ef93de1f043dc87bf1aa927de36e8b0293e733d43dd8cfa93df27bc3d887b519ed27be67c87bb19fd27b667e87b519e927a6b1b830693cf1594a9844898912101c98d46d783d21b5a3d2c6d90f4927863aa8320938b27145bf498987261594260878b131246024efc6190cd9276e333870493b303aca4449d789021432388c73d0e2214724d3c7110a4d02de4d380b7004517de3b582530bed26d645488eb1369275601881bc8aa7165c2a949d383ca1f824e8c0672339272e1c8819a93934d5429349c1a61630da487c9c1121e32924e3d4af068d27164bd8b669383243c4e044b382ae053c01144ad895a12ca4e1c1db2281270619b8c6e937731dc67d872119c11cd61df86990d461b6439a86fd2a7526e629c8ae8936f24f489e49b595f62ac43bc8ae693632b9c57d8721156126b629c8ae6934f269c011435586aa298a4d5d4a513c635fc86d472d873e0ea439649a5816626924d4d0d31f7a05d474e49a7863e4dba4d2c0c503a126762b380a4931f094c4c74999807a13ea4cbc13b004602cc27d469d8d3a30da4c8d2fb0a4d263e1c895b28ad715ac65e493d816624f24c4c6ad0e79261636a969e8dcb0aac37249819a5e344c1f28d3a87770e442b284c3227a066c062813a860316cc1dd81af035a0534180497da7fa51c449b42b385665ca4159954c92f71c8459a497995f61eec57a497596fe1eec5bc497397021ec45bf4967836e29da4b2c1b714d525860db8a7492b706dc536495594e62b72159c5b307220acc1dd8253035e06b407481d1018a065c022827685675c340e08501056516f63d887b515ed0ace3e582b315f5156613b827b0c2a4e9a159c5b312aa0ec40d6814d1dc652bc2de82e3227e0c1406294e90252256c7128ae712ca2ac429c89610ab20aca4adcae91582255c55949558f962bec2d983b1035a053489f82e30f9650d477194af12b2256c1a48955060a5a1c06281dd22f653a413d803d0dfa1c047f5923092ab255454d8ad915562b941bf96ef0bcd25562ce896512c2255454a49659572255c55449558a7216744b08955155d258629c89571b06128455e495b8b7a3b8a4acc3b113e9255e1968a1892231524af384e9060a054c0e8831f122116f62a485bc92ab179c25091c292a7122c38242cf859e4e5c61b85e51ae5254600b800b0275059e0b38f6c929b00f45d6494b803a0474995494798ba34f21e8c5b7252a0f42395c72b03961224b2e95fd07fe49d402f848f09f6116c2aa493d818a008a49dd191187d1a76356869d004d24d662e89338a964232498c3b5288924be2f2934692534e94b3249258fae462a48fc3dd22f9247664787211a691f9e3f380289237158caaa491982be25ac08d934c913b1db48dc43778b1a0dda2abc557037e2bb2014c0291139177e01485de916700a445947e780521f9a48ac391111d244e21e8708921b0e0c9df49058f9a53422abc55716da06cc5764777871a223a2abc9050cb233a214fc8eb0eca5af414f877686e70e44008429f8aae26720f3c44f00de1262077c25307220eeca84955103ce0aec14f837301de03a448691569223116cb00490d8ad20e8a485d15722b2057a482cd3d03822bb246fd5eb099922ae0a08cb8913710fc2494895a8c608340369388911f163472e819b008222361db889b01364932444d4770dd245ca43dc2d3126521de1d6834113e921d62cc8db290971f44b09809290471624a88480b87621da42db880b0fe606ba3d5c7cd18f11c9e3ea8b6e8d2f0ee43aa857a8d0314ac0d745fb898255aa2cfc6c50d010276a9d84bb0b72208c9b8402980520274522457f8fc25b322bdc5b50af5154e2d9845514ca15dc4cd84c3060911a61d885b30f563b8a0d8c5b303a206c2233c4bb14ca11548ca86e92399101631d83e187b219ba1eec0b5018e008a1ecc6170c2a30da17cc59302a6051ca5b409d813a21d41ec85930a524e2c29e8533140628dc17c887a87b70efc39343d98a7228ba17cc5b3097604bc09a81bb297e074401184050aa506ee2d984bb0b2606ac0d789bd03a20db498440d181d6) (ReplayFast.packedGroup 6 0x20f458e44a3a286288435e81b72c3225d45bc8b3509420dfc46e4047808e128c395c1c115b914e60e0896089471e9ca858047051b06dc5b040478f4e011c14684a318ce06dc0e08b29154a1f2c0d785b3295e31ac61782e318761eec4ab8c5889470a3402387a70e561e642d984a3056616740e08a9f150e1f2c17187b515462a6c29c878c8f3307044b2472b8f4e542c0db828d164d16f62dd923712cd0a363d38047051a1f2c2de872b0f4e011c14685bd0b660b8c77194af0f960ec40e0950b05662bfc54989b914662a445748ac111e6156c4ab80a71566294450445bd8f9607043cc950b0b791e661d4859d1dc616cc17187cb03820e1ca8582b3152255542b3879909424f723ccc2b30b3a2bdc57c8ae5151a23a429c91490f1a1e645c98ace851b0a342ba455b8afa2244426855a8aeb06dc5c0428d836e011c14687b516f10a362ce81c1036e011c2ba82b312ce0a3453445e9a6421ad226cd4770ed20e1c1d684d9235e5aba2bac59d036e15f42ba84a10bce1b0447f89010fde224453185c7163a20a4b7e4575808e06dc5bc428d89420a320f0c1b7164d011e02381e1040f070455041e18f4e286c0db8b27008f1e9c023893903825ca43d380470fa216ec10340478f4e078402396b283c306dc0e08a79036e2e040f087a7036e25cc2f4857483c3011cb6787a6808f1e9c1c387ad0bd207045708871076216cc1719623143626b4aaa856703c22ba457f8ac112ae2acc0238a0924ea29420f0c3a915f6167454794390f1a23a48a487990d7a573c0f04a1b876216cc0d6814d2bd2588c1c381af0a56181c55e8a1a90e307040db8a7915c206dc2f487a7170206dc3d6857596fe0ea42ce81b70b5e2c74a1c88e922921e643cb86bd0e8615d4a4e88712dfa1e3424d8ad707fa573cac792310ae226448ce938a95c307040db87ad0bd21e9ca578a79295e21dc8a18b7f16062c845708b3716220944349838111e2074cb614b03875216741c383ad079252bc2d78b1d287223a48a487990f2e1af43a1857510e25bf43c6849b160521c62c9887127152c0e56b83fd2b9e563c9188b830ae24ad44c845e98f4e17a406980932d0e0dac15981b712e602fc23a8b0305ae53a22f4c7ad05661e9c1c281b7275602fc414856329d22e742f483b1035e06b450d8abd1db517a615980bf29d21eb458195e7025a045c08995d900be036c2f44b03836e0acc41496fd2756159c5814b9d85664eac2b38829295e450cb7e8b028f2b16748e1879496072d9c5bf8b81166a1de42ce83a911d2360c8a4849b0f321af458144a38942128c54f4b9b8d2635525bec7cb16f91cae6a987bb1aad175e8c580bf06d6024cada94e885bf0e1c05f8475182e53a216dc33305bd081ea4b85990b5e462c39585d727160eb404994bd0aa20b6c09d8edb2cf64ada018d43b0d3e21d402194970d2a00c41c3918b075a024c8b9921f0692181c330820700fa091a5c1d3272276550a1f1c59907c52d4e43680289607573c5ab4af995ee50e45464a9395fe50e45494ae1970650e45904abd8106045a29ec53d16ad280683d8a011e4d29b63468691163d0f4e4cc808c829f05540a783d2837b1da4b5d845b0b2228f42038409006206f2395c7d10b324e2c2eb94bd0e5528ce2518a3293131b1c53649558f5e5bc2052c31f0149150e25d8988895b12b44aa44678a86119a176c74305d91f9e3de87e68c874a2c3214a19872228624edc6a313b5202ea85880a89b30eb426c4aab8eda358a3d1c52f0521190632087a294eb1efca9e49ef93de33b2539c05f1af9294e1298f9a91b708d446d49d586861cea168d34304a60ebc1c282d090b7105442d435b86f20d6a285c5a70a1525164a2953a934f106c6f8453f872a14fa3c4c3930d4e1e3a2b0c7692d76116c2d78155270e03c42b0459f8732294a0e5c7c30b3e0e3c53981cb0aca1e2434f81cf0db255aa395c3fd0b5e0e54a4b943b0e5652ac98581cf1db614fc4d345d7872a166451e85d7072a527417989d494db1b3453649c98b5e2722395d43b0d2a1a7c2cc8e3b292e16bc3954a73871e072c3c547e78d1a5af20dec14703790fa605f953887cf0fa41f387e68baf1b342eb8a6d8062299637e8c3693ab166451e8769092621c420389d48ac316643b484bb028e28f44c885610379298e34886f68f4f070c3d34a6181ca5434523836106d605340a986072892065c527ca4f03a1297e0e881ac94b70de48f4456d86f615b252bc0db0aa92956089811701c2023a527c03d021d157e2c985b3037602e44de41af8b6615240d780b9015a14ac0e881aa8a5b1d94390832d054604ac2af41af8b661524528852d03a214ac0d747a78f4e52bcb8247a78b762c943d385af149e06dc52a8b51194e081467f80e52a1a291c1b0814d02a6181c4de8197035e164c2aa8ce312ae31ea52acb25036e0d7c5a64a4f949e2c92528c38d0266065a3d3cb250f2216ec3d387db149f06dc4178b4c8f4f16bc3c885bb036e2d34072950d148e1e9c1b0836b029a054c10286072892065c2aa84d3121e26ec1a3942e949b33543da8cda933b30843468c26835f06bc1b5899d137923b64cc88ec808707cc022804309f5266601d8998949716bc51593cc949346348d086cd0925190e9228642948b08ec3104a4386fe2f6a064c253019102760aa87550139)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf8e3a2850284cf229c8a493b92286099a1efc1c1008e155cb9680ef076214cc1c3859d0afa00442e3919107bd0046250801115ed0f7e453914907be2a8c2f38af687bf22a447588a722920f7c54f969115290f7e2f38011955e1e8c0088ae484cf33142f38a9681df0ec4023855713ea0c9c13380ef228645141aa88fd10862afc5508a8503ea569a1aad3b9157d099e023855707620e1c0f3cafb15621e8c0088ae682af0f7c2f7806d02b504664758b7115f500c62be80470062055c13394ad19d633e429984a10b8e22a445688790fde0f8c2db80e5148e04645ff86910f1a298c67f86bd22e651dc053935703ce11b208cd4ad19d6291c09e950d06c21bd465380e50afa12842e388a911d6222c453889313d64f9c05f882906aa33fc0cb8ce30aba1144229868d28b21dd4094935729ea13541a8871f00921d1c08c83e686ab23ac9f3882919fe338ca2c84b906a90f8e0ab87c104cf542c2ba4157806215f4023859d02ae0f8c1338967094220cc29985c7114e45242f393b9126920ce49d84a10b3a15f42dd85e70d8223fc48087ef1122298c2e38bf7105220ca4b3ccc519ce4ee43a289dd028a23f463a87ed18aa456c66f42678b3a15f413384a112ce14cc0db85c7167257844534967836e2d221f1c1570dea5c12132c37d0672074c05e8265014e0d741f14267836e2d2a0abc031036e099ca858156905b0ec405f93ab29d2158caf491b50359055e2ce857d008e20b425089670a66171c453914902ad259e0238b6c905b33145b593b90e8a27740a288fd14161fb462a94f516c9099e0db8031008e542c43b85bb124a0e1c2ce857d16f212845b685330b8e229c4549149104e179c59393bf22861f5c8b98b1d014e1a4459a882d04cd24961d693e7124924d68c88c3091e71da4438d173297a21c40568525147500c64798047006224d24b2c1ab29f6043249ac0e50dea54345238361126925868178ca4926b16ec08a94fb2b7a51dc90f87db126923ceb828031808e00c246acb8129f22d0c3a28fda8b2b038c2ca8a3b0ac623549c5878ba9f6045226bc1b716d900c60db88f32a1625842ba815d0a660e1c0db857d0b76055c47d888b12ca16643e894770f16024c094871d237a584c26b8fdd0062051459e4965836e2dfc2cd85330afa06dc0ab89011122171c24d8ad711f623aca1c8b1d017e20a4a748113022e01fc52b81b7124125861d69513228614cc2cd81b712422dfc41489610f1a2c724b0c7a709361be456b492196fe2d9c3d18b3491e7542c5b648d588d611f40a5860722a6043401e8198919b52f476d94768223038403f811090e345cc0569477072a16641db846b0c0e051c1d1894b0d2a2702428d1d30e111be607086f88f8306dc5a84157a7722d0a023c157008e1f048c88538907b074c3478ff88f83011c0db815710322d823cac69119ed055e023919102ad1d8e1a088508ea3022408b473383a63fe237cc07f022915ae02282468ab758dcb57415782ae5cb229ecb1b0d262dea27dc78d16fd13662508b788947094c23a41578386055a202d1af0e990f8eb5084fa82af06dc0ab8b4c81b3036406f80228193001406443a5993a50e45f742b38b7627b47c587c11aa50a865c087b9169909f607386d5022a044c41e949f293a4b3212dc921067249720abc047075e462c3d689f510e206dc0ab825b22e60f8c053827d2dfa0a841a191e30d062de4250855b11aa2e045a1859d074a233437c86bd0ec620f45ab42a1836e011c43885bb02ae096c13e859928ee52f43b483af13ea0d2476d813b0986039c2d792a70aee022411a8551053a120428f427d875e27d4399840484b721c40db8157008e0ebc4fa918b0b761f5c159825b0686039c97f86e305421d4441e92db267615442b5425b808e21c40db81570b760ebc8c587d7056609f435b89f506921cec07392ff0542096c36c822f046e1882202c9610691055e2dd804704fa0ebc8c587ad070e15f443b91432dd223cca5e947707c6055cb7e84d92d5e3b6c4a884c301ce4a9c04783fd13f2563c4e484430d7a0a3c3a1879516f1055e02383af231616ec13e8877228623cc1f183872dd21eb42be87a70412055c06f829d05321af41b783250e8610144b6853d09461e562508a3f0f2a2c42251c57d16fa128c5aa48f391e6011a13ec3af23164f9c13e87d691e716ec47949619e3e1e9a13ec38704a602fc16885f708ea0b7c13e94e9023a077406f874c91e75a0c3eb48dd84a60b7a438c047075e27d407386d52672563c08a829d13464e2a41ec0e72b1d20b658781d316391e9e1c39341243e181a251c49b0f290b4605f82d085670ebc4fa8207870e31549a0921f06923c7c30341e181ce1b54a2f4047808e1cac3d3950b051a011e0f082070f4e011c0f083e303822bec3d3804703c20acc1f184a32c3216c417181c1151e26b4548897907663b8c1c094af15ea2b9c55f882d1412255c0538a511561128eb9681e18f4e542c0f080470f4e0f8c0db84a316fd20b6250855b105a50fa251c7a7008e06dcb0c897507661dac2dd84a3107a3154b7e914512fa21c43468b0f11ba1adc5a181f5204d237662a8387017e579c4fa94e9257e0b5c0968559063e281c9fa807f0aa121c6b0c8b78909b0e84a30483dac322de43468b43166a0dfc4ab945916ce23c441493411056) (ReplayFast.packedGroup 6 0x54cc47845238d6e41e2281d43f10a6296a280c5b314bd13ee43089d32d99034e3ea80d289b30d049a844d7871a54a409684d58c0e067218fc1af063d12b606f86e32a591286072811289371514acb447d84ea239a236c51f0a461304911964487270e4c35686170f1d11468759121085a3aea1f3c253076a1b921efd61f1c3e191a159ca0506de27a2146ca53131e0c1a107c0f105e504662c287e68063541c018875e80230a34008872a808f0a3402380590022079429c404780220a3402381c303822b0a023c047051a155c02c8011041e16e41718118851b083c1af805884bf05140a18b3a823334bc1468c8481df4a6c235921d0296181c528852a80b30acc12f8011008e167402c80ef02320f7c0e18cd1194214cc4ee83e328ee31c425c8137199d0f7e00880ef00b2070c0db8267168904663dc8a4c81df016410783b1023101662ce825f0022011c1f381c3036e070402c8cd1168a2b0c37a8ca1277227740a2874511fa31c43f68c5522b6333a02cc1c10022097c1f3859d008e114402c83df2a162ae49dc89dd028a1d1447e8aa90fda31548ad8ad880b311440e0801100b2542c56f405988da004412f845103820f9c23e950b23220ec42ce8a99099623ec47588bf151216dc0779623035a2b6407580590f46579c554447d808e0f7a236c01104be11440e0950b15b511460db801104be0f9c2ce80470a722d6c2288b3b277227740a2874511fa2cb43f68c5522b62d62228cb6316be16ec4928b15117e23a48a485e716461f5c5b743e78f6a27fa1f1d3b9028a0f8a12fc2b304be00443dc87b1036e11441f3820e88a31eb44f996b316c50f9e49c88a484bf0044698825f0022070c0db83e708a2212c5a243e7808e00440e181b707ce07042368939158631c422989dd194111b60db81c300222d1459689dd2a260eb459d43e787ce2d6a229c76927ce21c2228c93919ad0f9e49c8cd084bf070c008825f1a610ace0088d3084bf0acc12f42db91fa1fb48ad42b38022011c68f8cd7008e00440e0859d041e2b741d89145228631542ca8cb1277205143a288fd10861fb48ad8c4b05b62eda12fc1b70022097c64281c1036e00444ee8b6115ba32c400882a11a5e0a363d18d1a84bf011c2ab8cd12a162d6a107c28d0023070c00887ad041e097c1f384512c1e0aca228c3e7041e1efc00843e784be140400843dfaa16155a12fc25f07be461cb8243df841e00440db897484bf004410781b7145d083e00887ad041e54141ef4031a39e1b143699507077e1dac387871723da0dd412f954300610f7e10796192e0d0f360a2874522b50a86235847d01ae0bcc269814706c602e4303852527ed083e1e680110f5a011c2dd820f292e0a84b5681c10b8a51dca7191bd11e61d7467e8b5d12c2449a150c0470022083c3d694970b7606dc2e19477054246f48c583ad02ba1d7446a8b6c841f1eb42dd82052d66083a18fc391017e0c7c5288197275604b42b1852b12c90f361e680110f5a0f7c00887ad0b76034c10243cd879a00443d683df8d4e50ea1e6c011041f06dc4b94191872202fc1ef401183860042018c01526e100460e08011079a0644565803106be0f320c8c0310b72011c2dd8191041e14ccb0c82e30d6e152ca858a91095a448a1e6c1b700222d340db8031008e0ecc26b853307ce0f342cd9619163a136427d43e78062461c023803109ae166c29981b72c3211b41f384510936128456b8b3316f61e8c5b286f90f4d1146299859b036e13ea1f3c57d163e2c4c2298b1a879b1f1c1e6420f808e542c57641e7828a050c53741918b720efcaf4929b243a1dac1c485f528b64c9c0c84011806215f402381b70022079c62a95e72822083c2ab8a71158a166c1df85b9243a4a6caf481e5027a2b3459f8ac909421a342e388a71152224c47594f50eea1d0c38e830501d654ec36d86d70be1083e01881b72bce0e2c05f819707b62d320f3c011036e00c4023839103ce155c5538a71077e16e40f2865b159a1e8c56241e78062011c41493e706be2cac5a48b470f462d3a008c1b700621dac02385bb0766389400881e718aa579c9f68c5d0a96083c53c85b9253657a400a890b115e22e42aa94e904de4514b6e97271509083e1c282d1105a02fc4fa914529d20b5c50285590bc2083c5038b0e83cf38941c283b3036e4fb41f38aed0b3614cc0f3846c87cf4fb441683e68023450c0188e25070a0ecc0db857d008e4fb42288aed0b3614cc23685b90cb600444da85c688db15f42de895b14f6114e25093d72d21114601893ed008e542c1f3cb6d105224821efd29b243a2ebc098819687a3594ca9d431f817e0e44af3913d032e11ac2b4812d063e54d2018c1c300610dce76d968902750d568d7813a81df0edc1b94031838200c40778aca84cf0edc08c40ef806203bc0e08afc82331da42cc94bd07a251da077c0310382011c2ab8533036e03bc08c880b2e5104662cc8769008e155c43a94bd28ee04641d883d082330e1c2ce857d14ee12842e388a722924ee42f38a6f14d60eb4129865d235e0c1a077c0ef0382099c023855706aa046447d4355a2860d52133c0470aae0e1c0e0972d0762079a077c0470aae5cb40e085330b3a15f42dd80ef07be3154af383e70b8e5a5413343e7876216742508ae50b6e12e4b1181ad01d604f42928cc52772)) (q (ReplayFast.packedGroup 6 0x44578428980220a2221cc0111a9909e60088d4a8417004467741c386c206b20e0c7690ab503b622a923c81930e4407686d504a60ed444e916f04160324169827882ff121c0bf40c7818e03420dbc11f0275004621c8011038606dc0e08b4d1b1e2b2a3efc7e1239510e621c972d0da600423e8d3b711d11f0e31f83208d5b1ab457e47c19e7a3c4c27f8f368f7f01840ad4199a4be4e7c0cc42c586fa074c19c82c48f371e6c67e47bb8ac606720bfd50106c228c4060817e8f7306d45bf472d8e5a31141d08ca68f6b0d7c56b47b1a3b21b6a2f3c0af0bcd136e2c184da8d9b085c3664259870609621f1c5a107c51d062c187408f3713cc4b046a78f7635220e5cc5d039516762f2859c85a30b4446e414f876e053a14bcd0b2b5d09561c3920c824b0e1c3534047808e30aa02cc12500b102be0578254816f0a5c05b452d86fe14b23ccc5af13210f8629483e08cbf197c5ab47958d221cca3c6c78d24191e3eb3c90848f1b0d9407393bc8f1733841f28ccc8e73186c39c47758d261e523afc879111629723a3c7211a5d1cae3478d3289b71c843bc91f109b500a693e80288e3f0ee4192432985460ca49124719933a302a1efd61f07be387c50e8e028d9716dc92d416782ce1b2a372c90914811b7e031808a8cc7198c33480268daf285c28f458f8aaa065a23cc58f08aa038405884788b6b3d1473044978ed616d424b469b81b6004a2f6c5970182469a248c6c106550e9606d8490808f30b402383a50f3210e643f8010874b0e946c88010874b011c80c42b18bda59ba150c3a5190905fe1508439025e1a6c0d440598e320ac2023c1c300b2011c3d696b318ed011e02c804700b2070c3698c7682cf059c0bf81731e951b4e2db83870efa0344b1146cd869e3e0c81246cb9cd63a740b48e5280b301641af86ca80b31b2c6c880588d97070c59283b111be0042356c745157d1a9e2cb938b08d2067229bc5b70d4e14da233d4fd03c6119c4b646ab807a045a353c6cd08aa2aac0e695768d3756f4087460185460e84b5a88408bdf0e1cb7445d98fae0a222ddc35f13dd121e21c855e853f0a7c42742a787c20a9a034c0690925114e1b19392886f595460d43e187c210dc22843e1884a10c42198ea4854f0a9c75c43cd80de056a1cbcb190d362cc21c7c61b29261ae21c4c6a71a790de605e93af0f350c06a7d8a46859f18f424941cbaafa251a018d3e70061038e4a98448817b16841e6403181c600c442580bc80630e2407182cf00620f84abc889f1a6e1e44417875d0dbe34f42a596130a5e4342018c0e3059e0e2405e83791a9a0e3c8e781cb0d9600c2167c38901c602f43d687c31a9a0b3c65f81af18aa34f4b188d36859f23cc05e42c38aaa51da134c6d505fd038e60c8269017a038c3e889392c32462c2cc938b16de525c049839702521c741938d4d19260df415182c3106a317c3b38251108a063c5b94269890e32fa071cc19090e51dca5e838904d20c04071878b147509a62438043068e55e42f78c9322e6029ca3b81290b760df471b8453059e09a42ec45ef871245cc05694bd28ee0e542f7921f028e14aca4d45ef871251dca5e8edb148d0e261c48cee8b774d845d34487817a25dc1f0c3e119dd114e6158e3717210f8605e8453071306d45b943799a9a262c05ec0bd1a890b3e5cb82a3174102f61bc950b01790a963f288ce84cb342456840bd86f2099405e8a27071248342cc887f18aa135c8f18d0907c2348c69b86f915ae18041f2905c84cb02f462a859909ae099437c86010ce61544ad7908284cb0de405e834304ca21fc62a859909ae01f437c8ad714261544ad7961f07b228dc2dd8d09090d09961bc91430179096619e82a5121219bca6c863b0bdd02f61bc887f183209948c88c930ed20de41c48265075e51dc05e82cf06ea093c906834904b21af41c486ab241909661be8379279e1eb48c382591a991aae073829d046a045212cc76716e632fc0c7945d0756215a05ec265008602f435e8c9306f20e24a0e9477297a039c12c811b179a074c78b8f8503462dca05ec37922e6029c1c4941d279e1eb48c38d4d1a46324c3488bcd017a2094b238b7284cb0de4a858b7318321b4c355837904ca580c62f4265a8ee04a46a686ad28ba23ec413883719262f341be833904c91b4e60c86ab22e6029c1bc8389283a5adc0c78c9318be32fc6a68d2306fa0a8c12887670d224d92362c11710ca02c2356c7ad05110de61bc8cee8d570de46e48cee8d4f14d4687469b83a62c2a32ec5b501ce464a19ac33519251766b6882c085f71a6c35582fa84cb09940e985d88cb70dd414783248bb3176416245c58662171a1bccc190cb6585c1e083790b8a55e40da8d4d197e2dcc2e3882f1a79196e0da81e516e517160da85c48a070de42814647a55e0c92021c3950b32510402145fb908e20122fac1d3174109a6128883b106e20ac42782690fbe296a0e5c7c313ee072a2f3c0e10045171e1cf91508b8b1bd45b94403880619ca2ddc24d0b76090a2e1c585281516f64699484866b0cd45e645bb8c7e468437c866c8b3b1b642fd425584aa504a2cdc58b0fa6174a2cac3fd246235ba2beca4701ca2b4c99c9363265d15d63498533287115762c685ad2a1a291c07286f506c226f40cd80b9015a046c0e895bd03ed14e6af194388a67) (q (ReplayFast.packedGroup 6 0x4ed462d456986be149429e87b70a5e12e41f193b50dea30e229ed3b518d114969da8c428a0b266c01889ac8a031ebc3d144f18b420b6ca1044c7905a074c40544698056209a170c61b05c10fc628684c687431784b24432d8b1250da171c92723c22f9a0c0c1810b6a062c0c18e40830339647db81811e8509be5bc8b7f0d1a2d82127c719049e1a44395424f973634b20a8ca6d162a1a3c5b141258a7a2d7a090c143028a2d02081c32d1989028619682a30e420fc2015c02b0cb2542c243402b876200ac2d981ad05c657a41c380f9014226940cb81212bca040c920412180560484050c3b1070e0f3c015812501421f2c32c87ad02a209bcb0c8a930d6e00ac2d982e3076257a477187cb0cb203ac5048103044211a42aa824e84df242447980a91201093e469873b10a508867b081791d0d05460158ee30cb203d43f2413f94e2297c4ab804682430ec42d981ad134a38f2050c0a1076200ac2d981ad134a3b8c50481031c7902861d8802b1dc628240508103807a00eca7440a18056196405083b11dc628242d982e30f96234c39d8e8b02f2040c7b280411de502861c3802b024a03e47719555076228243c88a5124ea0f3c1d8802b1dc6196407585b32bd215542b382e30f9608840508551052e3d740bc8e8281430ff422486ff2b9d00aea85802b2d8e0054050813f070e1b4c2db896b0a0a065a050c02b07620e1c0508baf018a1eec0d640a187620e1c1e483b124560e1c1d8802b014202cca8585572322196476f86e91112019c9c58501127224f450c857914fe29ec0908a2f0742093c137852f0a5a27a41a188952bca24ec2a59726827f00aca8583b1070e2ebc3be9389123606b2050c19d027e158caf4402b876248ac0a5815123a2052c0a8891f0cb222242fe802b29d224f493a854b03962f2c19e88d30e763b2c0bc8f7c805705442fe88892a1619641c386e9033a15a4015852501421552015c33d061235a41a0854b0396234c39d903f09e2404c76590fb1e124494027821b005514960e5854b1db6234c39d803d1d960614867413f832e06748da813e8a0b0ec4b1180130359140605983b1018a14049c585050ac61494af4815f023651dc4ac814b070e487c07c83b10a96072c54d81090ade3a0a54dc54b20e915beb6e914513aa234c844412187620e1c2b79623035a048400983750ad24e2a2b7c3b1070e158c2b791af271502860509534951b082c54681bf036a121c37a882692eb050c4ba4a9180621f82291ca930a45238653a87e11522211a450c92d03ea2932410c66f23d657f23a4c3632b950046008837b28150bc621492b885df0bbc38682f10e920004470882111412a667c68bb08dbf08d436f4011802255d21c4c011071100c6008803091a7004446949cf8022273a124c01104912a5e0088b68952b0044b5b4a9380223482548c0112d092a36008957895170044b034a8980222dda543c0112aa52a0e0088cb494ff004455d4a7b80222a7253bc01117c129c60088c60896300442584a6f8022351a535c0111a4929a60088ac694c700446914a0f8022283a25bc011096d12d600884b494bf004461a4a5d802231b252bc011195d294e0088ca8949b00446514a4180223302519c011198528be0088ae2944f004468b4a1d802232ca50dc01119b9285e0088c52942700446084a0b802233924ffc0111a7927f60088b3093ef004467849f38022334a4f6c01117d527ae0088c8093d3004455649e5802232224e9c011191927060088c729373004464a49b58022325a4d6c011151526760088bf29337004460d49918022301a4c5c01117f126160088bc492fb00445cb497980222e424bbc011170d25d60088b0a92e700445d0496780222f3a4adc01117a1254e0088bc0928f00445dd493b80222a0a257c011095d24e60088af2926b0044626492d80223102492c0111a8924860088b749217004467949098022349a480c0111a9d23fe0088c6291e7004460e48df8016005c4f2913c91bb01bc0308448904b31dc4128c9c845337641148d5e8e5f1cbcb4f8985072222a2397c877017e263c529809b0e5e486c46ac8bf1595233e0d98b4c917f06d453c48b98fb24eec3eb48ad8b56175449685d29153094cb539164914f169c52380e513fa174a2bec5ad0afa229a427c545109d229e2e9835f0fb1229685994a121951b2e22a858d133603449ba924f0d9601bc9ab819a903b207433283610efa0c1244fc99325351dbe3b6876f004d224e53f83331569224630c94d29117277c339487980ca103243ad16910e3120c28648578b1a54a205dc0bb022d10de008843690a73c2c0818ed6909f169ca0a484b80222fe46788cd301523102228c26d14950f860088beb18361a2460642a7854e0f844258451085243da425c4352601211e008873b11a64362422c0112dd90e5e0088396866b004419a48438022343a034d18d00d246822ecc0110bb116f67918101208d0c5600885bc8193032436a80f3062a517a420c84110861ef43d98d52908733d43d78cfc908335446ab87b719f520ee39d8e38906f00445d08bd10a722eea41ac011179920ce0088cbe905b004460c482780222dca412c7bd1931202e0088c928fdf4dd40d683612aa917d600885f48e47004439147e78d1e1a345fa47e58022317a2fac5f517e5156e0088d36890f) (ReplayFast.packedGroup 6 0x53c0e7845b01ea10242418481028e4e1c04e8945068e06a410287db02ce0d847c9819e81eb00ac02184bb0b2616e42bf814f039e116c51e855f0b66027429380f50fb603f49c3874f0eae03c42428027028e1c0c8c440fd8fb608145468347219a430c4218411216903d601585b9037e0a7a04ec02b008612ec2c985b9029e073c22d809d0abe05540a98347028e0744a8e80f5077e15ecb8d83cb258d03d654680f9040a1f6c86680f51e6603fc07e8e9d1f263bfa07ac0f5037e212a0e7c5b30aee289410281e2829f16cc1fe896d13b20be2021c02b151a157c021814f0d2e234c39d834720a1053e0f28043805616e42af85b310c20f6c3b483950b32073c1fe9391048a0b740218347069a0edc335844913320c140a79637235e116424288512a8509162af88cc808716e40158a8d0086411c0848e7a80870b742dc802b10c20f6c0e7826d27220ff42cc83950ed203e42af85b31332110c1829627098658dc3cc8459090a010cb3d870f076e053c39e89db1295010e2cc83950ed21e240218b83048a0c4491a42dd8b7200ac43081cf07fa0f6c2cc83950abe4e1c4e4958f2cf6299416e426d87fa0e542dc80f92b2e11144cc866b2bca589c0a995aa839f0f6c2cc85b90056218454680f90abe16cc2a88297039e1eb44219497287601dca55930b0d3e14fc525826d259e055447683471d2d073e14b855107b616641ca85b900562184546855f08a20f4c61b87890d2a1bf48248347076e5afc9c381552a86566444e8407039d0f4e14b855107b600ac54685b901f2157ca558489295e59ec2a98153108601dc1e98e968aa700ac54685b901f216cc42486d711da463474b873100ee294a244c55f0056271a228c2970aa20f6c2cc85b900562184546855f0b66525c869943b29564c2c1a3869f0a7e055422843db8b7200ac4308a8d0abe08143ed88d30e760f6c1a3834d05d605547f285530aa20a5c2444553842e1b9c279840f07fa19ac88f913900b6383c3148a99208208bc80d409d8056157c2cb8561013a154c3b587690ec20814469883a8ac3115425d8a2b08ce125c102409d8056157c04e8347151a154414b9048813b115401585b90abe4e1c0aa809d0aa20a5c50a886109121a94aa04489840a1f6c4699424813b00ac2b0809d040a119a09fc13f142d07363508489039916e653084868b6f00c4243455f835e13ee23b81a1834211a223bd229090d0f6e10287db108d0c561a3962a856704ac050429f86be29a4a578a4d03ca27dc90e83bf14124a6c8c885b309f615eca8286d10a361eb498d884b122254744e089571435035ea85891b053e262c06b8895056636440d786f506be27cc5058a4d0a72242a159d50b00621b9c2dd429f81ae22546c88c55053e160c2c28a26853f035c44a86e712361ef4159839b0dea0c54347829f06f61dec1cc88e915064524adb835f14650c561bd8031133a364454989910662170a159d1910fc90a7e0d780d7aa16464448d80310dce035c53a829f14ee262c4f6839b066e0acc1f0429faa160a7c4e086e70062035c53a8895295e29344ab8a1b056703942af429f912a1a3ca8586e70062035c53a9191295e0a7c52e83990b0616144f2817f13d50a7ea578a8707020cdc14f940b0d12161450b817f1269035e6c780d6853f0e6c128829f14b5035ea85891b00621b9c54986b701ae1f744f7909c81af246ca8580310dce2a4c35b80312536035c7b083db175e16dc23b40d7a43a035c1df85b92bd200c409482210216134c3f08a75062909de1c5827b056609da48dc91b017e0f5c07280af149e291a48dd3ab0ac602fc1eb86f501ca25922e3c5c707ad240e19f8dc2912b00c413c44cb8b4a132a3ffc04b0ffe2252326cff30c9a5b1473b48a78ed621040f14895883a12c23cdc9c5036a26ea29ec53d1a2115962b28fe88eb31d6486040cb8f3626ac4f180ca88031024200854c8bcf16944aa410fabce0e2c05f8197025a179c08747bb8f762eaa199c33b06663292444d0b1218e118477d48538a1a5c2a3e5c25f02822d6a3ddc33b06622e8a087c10f071602bc9d581970aaa0194997479b93561e6c21484111d611e6e752841d21bd1d9e2b3938c8e57159c9bb4601836a33d2296c52d0b3f06d45bc452d95ea1bd457a89250a5a33140a2833115ea0d7c9da83c127aa13cc3ae8c651a72354c60f8c550ece1d1464c83471be61802296c9250dea1cac2978cc50b3e16b49da8d5318ca0efc2c693d503ca57a460f8d5109ae09442c1852d19311cae29784b9124a1bd4662879f07c51c6625d84c302751b4e1c68e5d10ae4874374929a8cb3249467a87d31aa1171e02283da8b6f1eb401889b314e916d64f688f3142627744ce457d8fae5b2a2b7d09d2daa42521abc9ef0fba42821a8c9610f3633aa0a6c35f0b6a1bd468a87b7029a32ac1988d0d0b8e0d44b45414d908615bc2c58a47029a52f41ab456f9086542c37387d90ade15f22dad50b199915a62ea89710b9d0e66347838107320cc4a05453d8f6e3452292d6cb2ded0ca69da85690b6a0d7c1948c59187a314429286f5186514963db839f06624ee448187f110be16da194c52506be16d429e87b7276a1bd4523813d18b630e41948c55185916de9ea8bdc8b6b15a49da926518ad15be45385d48ad315a41af856f0dce511c41787d88adf)))) (q (q (ReplayFast.packedGroup 6 0x3632122c987208e411482184111955070642183c10f2214f4a148244837716a42c58769122206ec0e083bb25f61214078406d84ba0e648df969304ba46fc153830900da09fc4ca91a084ff0e6432586490c8a0ba212ec399061208d42dc825d0b6649a413f92768b730c2403682350732236c091815904fe2064048439987320c242ed918c8b1f00ac1054399a37e163c225839910864d1456b458fa37e0c2411a84450f510e668df8309081e0f7c11a87a885433a34084907e8517094414541b18b1a4d340cd8f9300be493a069c0d30f5a511c46940d38542234c9ed80d311a615743cd40d395620a8464e88d3036627140d8882301a646446428bef015230b2150c39905422ac4015852f83662712253cd6f03c50a861cc802b138a326464e8c8b0b06234ca2993d510fe327c0f582c9190a1ebc2f384a7185a1af415092a704aa039c14e823506910e664dd8399036a27121ccc8d30b1a26ec1cc8bef275606fc5584399904a26ec64c8c9d1916160c1cc8c6f295e247429781bf06be26c2297cc9d193e32643d78c8b0a5e12e41f18c6f005626ec0df86f51361158664c8d510e4234e21e8cff90ee63ff200ac4770ee206bc18f8c550396152c00a87db0e461d741029136802b0e340d7876b25360efc2a98df7175e0054457858f10d619fc1e8455f86f60e044c54553a536019c90e45498bea297225dc2790b6e12ec91441bba97a16cc0dd88cd035514fe04481f6865f0a04106832e81bb16cc06e95a4897711a444a81b3090d12660188a748147028c40242079ebe1bbc7b040df875e037c1b283c9027a081a244c2410ce50f4e6a993cb19890d76041937e81bf1e9c1d780df05323154a2a89f485f30be45eb42c1875e04f429283af079e0d9404980e70fc64a9a12fc7cb04be32b2135cb810f5e2dfa09ec3af027a09ac3d68093079e0c2c16042ff9e9205b472742f382da3932135c2ff0f5609aa168c5e512b90b061b2941e857f00247fb42b185624b92135c2ff1cea029c9dd8129075e27d4193887705a221fc393946522860afc1358d50857f21dc16883af05fe5194393887f0d6e0e1c8a196e905424ed409e874307a60b0417982bf06b90a8617f83af28ca4ed409e8743228612642448b3510fe0e1c43b82d12dd2514c15082bf05e512661d787ad2315001e3b7800685ff0bfc244c13d075e27d4185826885ff0bfc8a180310bb11146353892485ff2dbc09e879d08a20c2c17f4451827a1e743c643db905a1a3c49243cb8dfe1f5a09ec3cb006204f413c43cb875e519409e83cb0e4e35421e5c13d075e51941e5834122860f4e5eb8c9d0dce21fc1c382d12dd234bc35b879518450ec684786eb21210e5e347882c85f32f0c3908b98827b04f45b787d50f5a27c49da877107960d04193914305a239d443f85ef11721adc05380b9025209ac16082f301ce489c95382f90d7a517447d88eb05420d76b488bbd107a302217cc94109250bce35b8c9f17b2093c3998c2485832cd45878b1d02a21cca135c1eb193234a45e98c1f0d2650e41d888ef11e220e441582c106ba09aa0f5c37f07022fba01fc1eb24be00fc08b42c5920e023a09ecb6f0ee204f437392ff0fad04f649283cb0f5a1dc41a0914305e604f451d82f9072e0b442f787a711a61cec41682c513fa050c13e89d2858b04f451d82c512ea09f44c242c583a63c840b681651ce20b1453988391936477a1cbc3cb027a0be451d834122860b442f787a704fa1cec46981cb0a96068c1cb901285e70f2c3b8914300560bcc067827d07a60be43d388d30e76072c2a58fd887a70d0416891430bde0c2414e86ff022a018436187a711a61cec0e5854b140e3df44be812b12a50bce1e583c725d20d048a183d305f21dc4168887f0bde1e9c21c88d305e50be61e5914328aa037c17c42f38ee20bcc41683db13d6074c4a342f39e1e3e5406f82f30e750f6e3b88693287a23a440681a5072e3e447878f9501be0bcc1c743d3861209a21e5c3b513e90ec664c81d3183d0ea62c484551b8d0cc63488d2e86230c441988b8d177d0cc6347868d17090c466948b890d262f52182c6fd0d6d0be61da864685bb29bc17c892101ae0b7217cc1b513ed0b764fb81bf127109b63b488a6833f18c498b40f1833e0d840789231033503c6021819f06c203c40208e5c841f2bd41078aca81e303c402185b30932116c42a40f1833e0edc1df83b1008616cc07280f1034e0c142ca84c3011a32f429385410cea1524b3d8347121e09b406588a511ee50a44dd81bf136109b666681cf837e2b520cfc26d039e010c2d994af2a1a06b42ca819f2462498c1ca82dd0faa0e3439d8347121e0bbc17c81b120a10be639d8ad5136242fc20890b285df1cec17789b121950bbe39d81b121950b7601587d8853f411c0bd8f5a84db49940214245999a344c3d98d14841f1edc57e41cf80861cfc2d9950d249a06b4075858d132655620d8c1bf137506a631a82ee833f010ca9d8515245d059e3308a2c82ab48c49314153a15642dc20b8e94829f2b2c1988abe81fb15044bf831327d103d64e089f71436255c526409d813a24b41d4890a813b0e7c1cd88fe8087010c04e8a2b037a116c07a80fd029e04d40d894a71312124a0a7d477013903f6021809d072a083a07ad6cd0b7102760218593097600ac2dc80f90abe) (ReplayFast.packedGroup 6 0xf4600f8ff1083a0bb477381051fde118401785ff07da05a60b4885c85eb221403a843a85db007c7f8841d00523fbc084816d030a05e47c28fed1e9a46fc3748fe71e2e18dc387845f1ff218544104169910a12c2014c01f1fe23fbc084802882c718bc31b8ffb1e1a3f9a014c6e705e200a47fc862f02c500a6373841d08762204950401f9fe610f436a926b1f0a18f421e9373266613cc7ff802925a619cc2448ffd042e08e43868fe705da18d445a801e805349ac7c280290c2e1a7c9c740299fe63fbc032843d0052117c2308ff91dce1bec7c9810b02d100a69b9802924d63e144cf82f50916275c37f86fb1e2e162c800937507a2068c3d542f58052267c9b9850907524ccc7ff8065087a1a9c7fd81690bb6172c80087931a6105a67fd93331ffe01949358f85087a3c5c9ca824104723f9c14e82ed06424bd2014c63d24d610f47f986c700523c5c316937300ca14247f781690f760bd499c87b524e619c49798ffd09de18547a68ff909a2117c51347bb82d23fcc21e8925093a298a0b4c62d26e610f44cf81688c5b3fcc21e86d480533fcc21e86d5087a23e44cf802902d353f42a840299fde1b1c7ff843d09163fec316806b1fe618f40b492730ce24bcc7fe85ff0c2a3d343868ff909a200dc33b845f141e00a20b4cfef0d8e3ffc21e8ff324d63e1412082391fda0bb4190816914ae3d3423086131dcd1ed67fd8fff1f0a033c3da824104720bb41908fe7053a0a1c52f47b58daa3fca363cff3087a4ccc36a42f5887a0bd4288854e85eb1bfc800843d0df63fcc935863d0d8e0bd43da927307a212ea3dac43d04821b5673684291fdd0bd67ff8f851fce0bd419088328d8f10f4245899f00e245a4ace86d50d8e120452492e102ce25bc26e85508f5753445b1428b85460df414547599f2e3eac1438f108e6f1cdc3ac90b909fe43423acc4f70eb11ea601592208f3b2b74547869315f51e5620680ca8f1b017c577478980ca124a3b0c837130914ce299877a8ebf4a149d8954501951d5e0da88268e9f21b41fb473d9a7e19445e347358e6a2bd232fc65f161d1cd63288a848e6726348ed41b9937627140dc89b08e631cc439990f108264492399c419082243ea398d11721c61094887472d8836105487843a58b520e92394c2d1156d195e30392d0881f3fd47f984251fdd01ee207807a8ca7103c32944b7881e195a258c40f096112d620784b68877103c25a43eb881e0faa1f7c40f07dd0fb620783ec87f3103c1fc43f7881e0fda1fac40f07e9053621d814c885b10b40a646518ca20532217c42f029910ae215814c893f127c0a644ab89560532214c4290299109e213814c886710cc0a645358a6a0532211c42302991086210814c883f107c0a6441d883a053220dc41b0299106620c814c882f105c0a64415882a0532209c41302991046208814c886b10d40a644318862053228bc5172095000620d8000835308640d4470f883a1ffa381c39111bd170e10b889287971e741e540fd8b4e03f20e6c5af0399072621381c885e300bc178419f8b22170a02ac055033d0ca619480d68be718fc448413982721cb22cec5f30b391b5e92b80308d531264ae8465b876a196a05bc3bd016d1a9e3e486a88d4b05940bd8fb48d4316349a6803d22a51a7e1209288884b10940a64697a08e4134377904a8a7714ec0a6469580ce5242344c45112490e661cc87da8cff346427b84f51f5d13e67d08d1909f241c233ac253070a0ebc1ba45398a7202f42ab45398f3e511c43f858d27560bac015815d02821f4c3ea85390faa1f4c43f858d2756514c33a4331996e0cc229ccd51183e34a429c8d3e8ceb1adc175875d1f5e1d146098d1f0d223ea205ec1b327761e7c9dc89dd11fa1fb405e815080ef01dc0a646618b021d7a0a8cab1026e2b9a092c1510249192638283b115e9191e08a8486876348e41d892390dda1bbc84b46459e563a1407f90768beb032c24587088bb718f42ecc8710819171e56585bb866e2ac20a9c14d04b60d34048815285c7020c03e8022858b0184162415b80c256f49a7815a82d705ac2dd82e28303003c00b808e82eb0eb41a4416b8302287c0b581751c89170e3949536889b198c12642a7854e11340a6449d893a053228bc517208d16ee0b4817702e639222dcc443091116ce64c833719e915d623195888a7b088429e86eb1d0205e47ad453d9d1205e47b142cf9f1e0b3c3364537897e13ba180c6f5060207da28bc6ed209d12be005800f14b2056a24cc58b0731114637387ad2d9a121c24c84510f5a5bca228c6e70f5a5b34243803108a209e2000c4af139e220c00094f088cf119c4f5450b8d5a2bb2263cafb15fa1ecc565433386661eea0a9c15329423a4420e90a880f301e40a6444b88960f7a1f2c8891dee117c77c40cb8892032c0a643df87be05321ccc77109750ba61f2814c84ff131c41a425d88aa16a437192ff0e7e125407985168383257c3d681e30381064605f81910e6a171c13d41cfa89a00c20a6c1cf1a2a09740a68ccc83834d142d4858d0382115440e86ca84bb00ac56b41cf9086073ca298ccc839f1ed40e741c188aa142c365414d8382078c4218ad7039e0534688825d1a0a16246638537148e1154287854c84bb210c0e78ad7029a34446d18d13276a31242d681c10b1a4f546018575014e)) (q (ReplayFast.packedGroup 6 0x1a2454986b72139060e1d9916a82c70504419414992420504520410590fe02fc2ac4101a0ca41cc20b8e8e81ff01ac2ed40d98f8a1624a8c82fb286d02ae12983b522b20d5204cc26106fa2f6a04bc1d300110256a749341027501b64e281b31361015e1a583330b79015657788c0809f3aac2088eb6809743cc88884171d8500ce75a84111d8100be5d1874517b100a60148433084a39f2014ce81085a416200cc67700aa18c414388ca801300047fa8009030e39b2004c02900023fd400c8ee7001201fc0b8817d1f0a3d3400fc11b0c0d002600c8ee700123fcc0148001003e452c01d805f0136008c2ab84c313f207444a79220803f00240148487129e2bb200ccfef00123fcc014810708c200642438aed109e2b7200cc0011fea00a47f78ff302fa3d3408380a7022600647f884451b5600a40448163007a3fcc23080330012046c00980d9012a0aa47f3805d07f2219c3fd80aa8033029c089802900023fbc7f9810708823fdc0e496d7057d00267f9802900023fd4279800300120214044810b1dce3fbc0be8f4d02623e1427b8ff1088216fc2458ff71fce0afc3158148801300040048fed005e3e140368fe709e6000c00c801f1fe218c40ec401f89e6000c7f980291fde012c77380191fe21104245801f1fed00660048fed005200041f989af0031012e0178f8500123fb4279800300be00047fa86e9042a3d3410b824124fe3fda017c02900023fd427b8ff108823fdc7f7860500123fb404b93291fce18ac2798ff30006122c15f805f0292194c77388bb042a206c10b814511910026279800300be3fcc01480011fea267c0048ff10882122c7fb8fef1ff60afc0c1862502923d34773803d0136008c08f819525f5002601480011fea13d427b8fff1f0a012c10b802f063200247f3881f00ba18dc3a7402f80023fd401781fa809700047fa84f71f0a26fc0fd402f80023fd427984f729f63e1200cc0011fea13cc27b802f00023fd427a84f700323ffa017d6dd1f0900a6000840e803f0afc0a4400985d60c640044019861a3e12004d2a31fcd0006000801f01963fcc0008e6d00ae007c00482bf020a1514245817902da3d347c288dd26ad00260008e6d001204147f9801f1fee006478b80ff009609247f88fef0c0a00bc014843b110e1fe465d82171132013a014ce6d020a007c7fb8fe727ea18ac03d88c5096d006600c80291fe1006600f8ff7000200649fa82171e1a0024956909f1cda04147f9805107ee0bd443440298002007c00c93f51cda002408280570a8a026200cc0011cda002408280570a8a00a47f380191fe20266582804f82da3e12014c0011cda013c00f8ff70c5604147f98fef0c0a00bc25b88c30fee07ba00cc001003e0fcc0654001820a015c2a28ff3003e3fdc21f80031fde3fc430286290002006457584b71dce22f445d8a7322fe479c1764019820a015c2a2800300be10fc7f88fef00123fcc00f8ff7133e0afc37986ef20023fe42e485cb0132022404382350aae3f9c0148ee70136008c00c8fff09fe3e14091921280334c4424285e5003102667f98a731e1a3b9c7f3802990b60262000c01f1fee041421f8ff10c52015c2a280031fde3fcc10b8a731dce118404c885923ce000478682ac8013041402b85451fe6007c7fb8101087e000c7f78ff10052085c1a78a731e1a3b9c00489a68053007c7fb8105020210fc7f88fef00ae15140018ff3005229cc78d8ee68053007c7fb810502023fbc21f8ff100ae15140018ff32a4e22f48bf8029099d04067f681851cd9015e7f7810500ae3fc421f8e6d005e007c7fb8605020222f48bf83ef0992041421f8e6d02da3e14289854a83b3122c7fd410183b2040402b8ff1003e3fdc7f786051fe6041424580091ff6189425b41d9820a015c7f8843f1cda07647f94101820a015c7f8843f1cda3fcc00f8ff7133e085c9fa822b1fda04040eccf1701fe191a080d2db06164a141da8ff31e1a076400489250e121c141e387850af61f6a02bcfef1fe6007c1f980cb00ae000c080830514e63b9a182c101003e3fdc23083051e1a00060048000860b007c7fb809910b2479c3148105055b3f9c02e83f68203007c7fb8629020a085c044848702020ab445e917f05db0fdc014c0991dce016c02e8f851fce1ba411a80291e990ab610b801f2a4e3fda080c6290c0a219c436917f118612dc252854b09920faa02bc01f07e6032c7f78ff3020a3fdc2798057042e02240408087090e0404176886722fe0264773809b004616bc15642ed8c520fd2156c4c3020a007c7fb862907e618144cf886710da45fc46184b70dce0afc37784a52d9a3fe48ee80371e9a046c293887b29de1f5c3c182ac8203452c2434057803e0fcc0658ff71fde3fcc1768f17020203e402b800904910406080848680af007c1f980cb09e63fbc7f98ff705da3c5c02b937b1dce26844348885020a03e4018824909621144377845d20023fe405f830485db0414279801f1fee18a45398ee7013221648f383f4820b007c7fb8ff3084e3fba014c17b1fd9007e0148e6d0886007c7f88fef08223fca014cff3003e3fc401481050c6e3f9c11b81851fd907be084807a820b007c7f8841d0052085c7f7802f00a204240f7807a80530bb47738105003e3fc420e8fef08c200a41e8866f0c464a84268c8810961) (q (ReplayFast.packedGroup 6 0x42dc93581ef9f6a05b43528e951ed2019496f41c582e606a40e286690c2e007c01486190f9a07bc115818524d605bc72f422b830a3ab20f7c23920ce49ac9b9806513c24b7c172890e8353489c0b9c1c50cd21eb40f18029003e185430b866702e607bc0d487c704564b1cabb8a932d760e24891422b87661f1c8a288d320f907be0f781730456007c334829720e908ae24380290c321854333822b0b220e4a115ce2f0afd07be0148667152207141d9801f0c2a45ac83c803107b505ce014801f02e606a6546904682e7007c30b907d02e607143e38619003e3fcc33389250f5a00a430b86690aa206a417284e113721a34233854e835300a430c86150cce1394a1b8e2f152505ce30c801f1fe614a401486150c2e19a42f08217218e43b48978039256220448f38173047240ec0d484f30a9d06a61fd81a903de442a0b9cebd082e05cc11541c5838a007c30a9078838b199c0e283d90fb107161c386150c3200a4333801f0c0a185c47387d9278e0cb41278ff30bde178c2f085db079218041d781c50c4a1b041988be28c4b44cc15c90c88c0b0f643eb426384c63022300c7d91c5e0b222f7c5ef0052007c82345fd82da3ed22f7c6670c2e185430c801f00523fcc2ed8c99057241f22edc6a9279245143ec443b88763afa2dec5db20b114562de8e7680bb411c82c902120ce104c02e88a3254641d49078fa305d641fc28a954e8a37146c82c45db8072411c958907c87b70f6c13c45c1aa2e487492788e70fb10fee02e83fa884317048748ea10842436a2e0c5c1085a105c88345c19d5a104c75c41d983b243b22ded033082e40da21dc43b21dd162e0b68fd48053090400f866920b200a483a8e810a3649ac0b68fa2890312044eb85c08af7395c0b28e428aeb06d467d455d80ee3a0228dce81082e419a195c19311cd076688584171d79073e7e9816d1d79007e30a86170cce19a42f081cf03c60cac492855d1a52127c57a801f084a117c214841120da07641208ec91db2172c08a88650bb50766492849f15ea117c208906d05d207649b9893f1a7107be999909a83b310a421281e31d923b644ef85cb10ea045200fc6690656199c2ae8d29093e2bd40ec801f0482045408b8e7d083a05e40b68f6f0dd23efa00fc66903b2007c11c8e7d083a0614854401f8656199c334855d1a52127c57a86190486020c00f861502260ab40bd816f0c2a07bc2318ee50d363b820f7cf710d363f1a00fd04315ea090c03e817b02de3e7c00f8f5683b30cac3338669124a186430b81d9048208e49b9893f278615d49b9857b09e6403c81a90ad03de06a428d90fc8af713cc9358511208605bc7c48f9903523f2a2bad0b3031205bc87d926b1f910766334866706561574694849f15ea045433481d90cce0cac492866911f2073c0f1858d10e11576333832b0af62492195c6150b16528c19544918dd61572195c669093a162c531832b0aea1a3c9ea8c08865719a42c58575039e1854333849d0ee216f4a858b6110ca127453181e30c9e427482f87cd084a10a42088d31210a3a1c836832b0922172c11c86bd189e176c14e45bd893a335c84e87d906be16be0da8b608b1719a424e84ab15ba19a425584870af7185419645758cd2127425586150aea121c01894a314d515d630a832d0cd212741ec8d2e8abb4184208906e839f199c0e744458c022de20e7c79f0d11037e06f8411083a3a9a06fd0e108523aca04bd05d082241aa012c57b1a86111404b80df039e1574a85858b0b1a4eac0128c0517d22c5c60a8bdf06fe179a04bd22718aa15d42074025888a037c2c693ab0aba1b9c2c581cf0d6e489c2d4917b0172542c9c5857b2742009408580e10bfa181c2a6811f0b7a025c2d788770eba1b6c00285ef116e198a2f7ca0d0761001600294810b7f4bec0654097842e17bc04b45bd992231fc5978c290702179a2d7cb0917722e545e48b8f06fa179a012c58d27561574373858b088a073c35b950b27160454361802510ca01fc2f786730e7a000c2d78b0906223cfa2d7c6e70d6e074c164908e804b11142c6938b244e045406f93ab0aba1b9c2c581cf0d6e511c1c3950b22f61e9c303854d023a5c54221843f0bde0ec40018d9b25c221bc1ba83ad078a00945848539173d037e91380df04aa04f4073854d0df25c542078348888b1114674458b888a21fc674455d9a7e15ec2c6844519d2350c3ea9511070e0f3c5b683ad0a7232e2222c55d088915ee1af9453088a33a22bac6f90a99142621a84b0899f14242678429084e3a62284d0ab1d2a10bc86244f7a2e61ada27acba9036a2c32267ce91086a42ba25bcba5036a2c1a258c0730196144c0b684a59fa210a47e2445180f2194475d4445836a2db221dc41708524432207c58d09ad0fd63d18c7687df33d45fe869119ad00ce019910f1d82105c87843eb884e10bc76043e5a2520f462148ed086ab109c2178ebc863310a4896430b97fa1a4c66b430585d22d8217dc7471a390bd6214843321f10bce7f98a8100723a82019c03321c610747544033885200ca176c02f178d0afe3d9856c855b22242ba83e482b7046c0ad428799f61f9c1438bfa85530aa40bc81651cc90aa61798f46850f1a3c3ba8d288457448c88582d51fa507ee5eb8bd90f662eaa0f7cfc302de42b20ecc02920b641d42148e82832b) (ReplayFast.packedGroup 6 0x29c1c08693287e1f9412a81e104d208d495342058266450c0998205070e21dcb748222840b035c102820ba28604ca102c439049e121c09983ad2d0e1eb451c8043027a1f9454488270976093c24385a5275602fc414856729d2045c38192f30ab6202c3d1877913fe23a46c295ce8343093c2db86b71526435a099c20b0eae010e021813304d61d74391824f0b6e06841cc8205052e153c1c49136852f093c00a853f090d09fe80f821b1cf909ae127835f090d0036006800b0076134a066c4d300762864066424f8f5248a203ac22b01f2155c29a858d28a64eec03a802b01f2024412786730cbe078c763854d09be16fc322424f84d62de2084d13f0e5d01d63d4802f8b1a01dc6b7824f00ee01d42c6945300e608ac07c802b0aae0574084875d23b6151c150802f29f227547d680f90aae00bc1a1852e8213093c015815d021205b40c28fb4849f01d41c3802b075a0f241a081b3161d061e0c38be48457166411580f924c6211211cc98f0402008a115c02b0fa64882111c27f0011083626883f6838316240e08d6f0d9507de44f921c83b3130c84541d195420ca46324157893a00a457a413982ae04e20e2c78f08ca30220d7c1fb03c506a60c887c30cd9069e2198419084a3a7a0c8c673003e23da0c4c457003e19ca074c0e909a505fe03081a882c3435485a84152185055e0ab8425085641da0abd0590862417209fc1a3060a2d9a09cd05b2106109c83a41379f26088a099c02b0dea11da06bc0d70eae586410540ef80d6032a06ec55109161cc206bc35f2c3211da068c4b50ffa0fb2063d349003e3e3a05ec383068645140ed93c925524f1a05ac487277604dc5738487016a2b74a2680c7090e4f6c57a93bb025a00ac2c68d6f0aae29e457d8143017a168c1d587af157e055c3a182db0f2d031e24393db15ea39d405393bb025200ac29d82e9093a198447d880f14f2121c9ed8af5093a031c0a09143157d031e243944d016a4f6c57a8e75014e06940678afb0f5e132ca2e8d0315421af48cb8a8e816b121ca298afc8143015c05081b51595028600a8a7880af486c00ac0570029027633f84f880af0274050913f0b2e117401580d7018e1df472e888f033602d435986c901a2133462a895f06960da43af805726ea01ac065900d0dca0ccc0049283209a18340774057877e069c0e883330eba015c14b40d1813a165c90a80c7111e00ac050819b0efa397405a80dd01a24dd206ecedb023607442a3962d02a5031e04e924f018e0372077d047203a30048218e7b0212273206ed1a901390286060950102fe28c408b83610d7600f4359409d802a027442b80dd027e035c04e885702661ddc1c68e5d0b1a028409c9555019a25ac077924d013e0db4287413f813a1ddc11540dd835e0c0204ec09d01b9037e06f81d881bb028400a8139027e019c06e858d2aaa064c06b802b02bf0d34018413f8142005409c80d70b1a16b4015924f137a223c0cd95592cc223441a2815f2d62150407741398b1a16b43f740f5869a133a077c0ef2092061c73d40ef830a062474140dd802a4d3408d8e5d06ce16b42c689bd22e6027406b80a1005648549d080dd235203bc1a6815324b2096c71f89b120a103bea5792150b5a49ac2458e3d0c92532ca6482d524b258ca06ec15f1ade144c0a940d781ae01844df82152699035e2d69375035a017c1b095e4813b00542c687a1111e39740cd81f714e6260c9ba4047830a05bc72b4031806206140bd8e42806339ec0bc8f54802b13ec3d0858f014213ec01580d701ea011c01880ef002a12ea018c031066a234c39d8d9e808f02842c784fb2a024644018802b008e2404479895b11fe242419d82050ad9011e27d80a10b1e540401580312322035c07a8047097600ac37a8014808f0274b74833500120374023843707c103d62c9921f09a9011e0e989eb008e0afc4dc40dd928e25dc4b3897902c215b206bd5010aa611ac06e84bb0056157c00a96e9068a035c479895b26c226d206bc0090a921ecc2e285b50ec24d844e940a1838a00ac23b802b10520f5c01893ab01ae04a42bc8925063e0cd437a8895014225f44b989530e8206440b040a181ae249418f9191017e00c41eb8829005622540c88951041a0d1419a8129027203d409f823914362704450872106fe0284818868312d108e63d9832f11fd04fe52687b3146503d61a280f5027e0cbc3928a5d0e4228720e2d3d50722223c11c802b049e170c8cd80b3018a16340cd86b3077e16b40e2834b1cf6061c03c90490a8a1d7414bc50b20a5093e11c807523360e442c6819b27aa00ac2d681c5111e0d2c1998e7a847300ac11c81bf175508e69ea8a84845700ac1a541c594e626fc0d541a98b0e02345d7854109d505ce38283b11249017602e8173223210448944173884e1054885405da202438420d90ec805312ac24f8d28803f007c02e86150cce41e40148689210100a600f8029208e1854196805d0c2e1e1c30c801f1fe600a433482172102416483e85bd0ee60ae440a898111ae13242ee405d8052007c30c86170cd2085c0b981a90b963fcc0e2822b047216f44089047103605bc02e926b1f4508ae3d681e3022a03fc28d41c5803e19a40e283f30a3607141f986690c2e007c01486191fe6085c11c85bd1022206c02e41c58cd2007c01481a9038a))))) (q (q (q (ReplayFast.packedGroup 6 0x1241d989f4809304cc00d8039046e068201cc0d7049e16dc01c87d7090e006c31f80d500924ec425682128093006c31f8049049e121c09e821101ae1be406a4039803618fc06b8ad10be6012448b80d7003618fc33785ff15a203542f98689049e16dc004909d20ca2a4c01c845d07da05a484040498092035c344824f090e2a3454890548093012406b801b03ea093c2db82dd0c7e17cc56880d70d1224941278487213a128c1cb4049803618fc99d80d71b5207d412785b705ba1a24492927104224a1498e8049012641cc8528fb1214e17cc3378ad10c661c3427f80090bfe42741fc81c70d0a2d4a06ac673003e19b2049c0d70d12040203fc68b0d1e075200dc01b012607f403f824f021e121a04ac1e10511024e03f80d7049e121c2db8391017e44fc2ac407f8036035c12785b7090e024c03f801f0482022433681910bd618e431e83a101ae1a24492824f0b6e025406a87d7213a4284375908081ab035c12784870f4a24dc5484095808605742a7809480ff024c00d939d01ae010c12784870b6e19cc10c844100fe05240ae919f233a002404e80d50fae0ecc2d895d50c2e063c1a489f4831f0e0c17341498036035c339844308820864049939d049e16dc00480d50fae0524549908502e23ea20a4c09d0766035c0218a2313ce575428f8617152e558c0e58fa481ab035c3449065205a4274840861f20e5027606b8689049e121c5488a8d06964152049c01b273a035c344824f090e16dc049809d04320354548909d29462a4a06ac3d50445027606b824f090e007c12080890351024e00d80d70086093c2db8487013a1f5c54883b901aa007c12080891f1e064449b809281ab093c24380d7013a2a442db87d70036010c339825908820214221967101aa1b0c27688d3020b072c84440d5849e121c2d887550966147406d9354813b006c04e80d7049e16dc0ca80d70d12093c2438a8d20aa528c1208218813b035c06a8288812b261c04e8a8281270c7415587be8043035c127848715221a241f481cb1265006e06b8043049e121c2db801b012607b401087e510fe0e1c41a823d06820d0c0828a930d6e08144908505148226e40a4818f074e08846ed82a306fa3ea408d945724d2029c04a4205849e121c43f81eb86860d043b280d70d12010c413882d101620cc0f58a63031e09443e894388043035c12785b703ea00840ca824f1246121a010c093043e18541278487072202fc1028020843f093c2438391017e09ec102d2fd032d07d606b824f1522121a0f6c24f254e121a0f0c0d7049e16dc3eb41a1849e16dc06b95f68043035c12785b7090e008412b84748127024c121801b1069024e12784870126501c1278487012636440498619049e121c0f681f3001e1b12049c61901ae093c24385b703c2068404987d707660f241c181ed06ba07ca0d0c1e101ae093c344848715222a340d041e18266060e06b824f0b6e28a48b540c380120784600401b842e035c12784870b6e060c00481f508ba045c00d80c30432081410d83db204d081610b8219040a3a1a10cc0d7049e16dcb254205849e39cc00481c701ae1a24b0682170ce624942db860d0dd63a2496a83cb190e3a34386863504fe596c42c88b30d0a1a1c28241f5842e081412784870306002408b8219043607d48134219842e08140fa8e86840b035c12785b70cfa2b420fac0d7049e16dc24380bf1525078610c82251ce5060e10b80d70d12093c24385b70c3207848f5866f0cfa045caae81f5043e1f5c0c18a9083eb035c49292fd0a79078608b80c32ab9056603192e081bb0d3cb39902481af07843d6824f090e04cc06e80d70706175a06bc1e10f5a04cc06e80d71b2620d206bc1e1040a1eb409980dd070620cc06b821715160564b3487e527fa07d480e415983c2081425d882d0f5a093c243813301ba20cc06b86bd02b224343f2884d106223aca1e887f14c5056610b81e10f5a04cc06e815905ae53a4a76955d0e15056638e8217040a07844198043104e1eb41278487026603740a080d723162dbc81e87e527fa04b40fa826b1f2e576408a40dd840a04cc0f087ad049e121c04984bb10fe298c2c2880b06fe20cc06b834902b21c2c34180dd022a01f43d382b30ab5037612784870b6e3c6411a810b01124d04469873b01b908d66ac824682b304cc0f087ad049e121c04984bb10fe298c8c580d70df619ac120823d2a2a0454416848b0d26037a06bc1e10f5a081425d8765049e121c021870901ae04cc4138833031e2a540a08159106a08d440582a323162dbc1b580930fca090411e811508ea033c41696b5101e069421c42358f5a364a0acc20503c220cc0218827028204cc12784870f5a1c243838217046a0e0c12a8525121a0dac3f293b104d2044c08a875929da01840ac919d052e4042134c2170f5a04cc292836b046a09ac13482d9052f093c2db848710fe315423a900484d720cc11a87ad026624343f281f50086209c0a089d11f2d09a610b903d29da53a212ac13328da078211ac21702661eb4b7b41e182665864099824f090e21fc531823509760784a1c824f090e156c414882c846b081425d813303c220cc127848710fe255c4058a632872043c41641e1840a20cc21c8205026623c441588e9101a093c243887f097611a45318141034a033c9048113105a) (ReplayFast.packedGroup 6 0x51cc0ae40278022008400d834700da010c1bb8027116203348ce815d27662542013c02100360d1c487806d008601640138bcb00220ddc01080c923390166008802100360d1c487806d008600bc1c883770fb216ac2fb802700b2057418992f7233d03f642083bd0bee513c9c040d78022008400d83470086092c06b866b00da00bc40140d78022008400d83470086243c03683770092035c07e8a11053a274401340fd9d3a434c21990cc81af00442c687ad25cd0336adf89a9031605dc73540bf8e321482036c011072216340cd801127aa008400d8347121e00bc1bb80bf0a8e1cec0369050817f00442c680af00224f54010801b068e243c021802f04a60ddc3d693a103c6133c063829d053627441de80bf0a8223e43ae8244817f00442c6854d037221c401940afa4c6004204ed4470021010e00893d50722163404580430122151c4a6819a80870044045802100364f541bb809d0a8a155c1a3890f00850276008898f27aa094ca13808d053a0a64032809c81573f047e684151fa1027601780210036243c1a383bd01921b848a7884101aa0582045d22700210126008839127f500be008802106ee00bc04e80490116576408d9476809300444cc93d50a821514024808c811700441bb83910a0e027404585a713324f5405588ed284e422c2368542815700444cc8081015606f495e40ab8022265c1fe81d8811700444cc93d50122570c045854500ca0eec845409d80224f5400d8347121e0ddc04ac55700870574a7c8f9c805f00449ea802100360d1c48783910a0e0ddc017855702ba1d74021875d054206fc1a8402f8022025401793d5003615140a98011012a15142a0802100360d1c9f983910b1a092c121888b295611f40ce4095802200bc9ea802100360d1c48783910a0e0ddc2c6809d089602541c9898f048602ac057897f0c76067c3ad40af8022169c1c88edb228e09d461b967b0e2102ae00885a703b205ac9f4813a813b155c0ae875d0e6d025600893f30b1a112c1c995c1080625fc466402f8022163401791da80871ab40f38fba805f00bc010801b068e10f412580428093005cb5740438022006c01785450722141c01094f7087a0d1c487902505da414a017c0110042006c1a3890f27e600bc51b84ce805f0d1c487863d099d0086017802107ce0a32010c02f297a0084a3b802f80220e442c6802f033500a6014815715b900e68cd8010805f04240088021018a466a010c01b069a0082013c18727a1008600883910b1a06740598253076a227414d829900261214190831b06e20aac055874d00d603f49888641100a174200dc0110722094c9dd8e75075e4fac05980c50f5a006c35780212d3a38b40098485004e4c4419282ab060d0086008872707220ebca32913f04a6006c43b89291cea0314059934327aa4eec1bb86df04120c0ca28814700da368200dc011075e519473a80c501664d0c9dd93d50722094c1bb8349003600bc01080390dbe515411c8147235e27544e28d6c807300441bb802116860044a2993eb06ee4eec73a87ad1c5a12a489f8485004e1d749ea85570d7a27441d780211702006c01780b304a60de4afa8b672c220332013c0110b1a169c1dd84a70aed00860d9801b80220ebca3293d515f600449ea8ab100224f5489f8add0b0a0ddc9dd8129075e51949f587ad26860c9c53c872715ea514cb4888e9107e2afc00882f72802142c93289b08023006c099801101ae025200dc01b07720044024824f090e16dc05f8021027a21dc4fa94e905be1c0c41493d306de009c3aa8a2125c21c7c3558eda804f093c2db801111a6152c08240218036004406b8689049e16dc2438a910fbe008439d88d30a96072c89a4021849e121c41480488037004402480d7049e121c2db801b068e20a4470401b80920ecc8b580110692012400d824f090e02fc41481170112154409c4011804e0044105809c80230044024824f090e076c05f810e802300e4057810100920e2c00d80d7049e121c2db80bf07d200440ed833f04ee28142aa807d03be4634088801b0aa20f7a008c10d064e009c01c81010092035c34489250086093c2db82dd0292298c010868d0b0a1f7c84e80110c06242c49686c106ad0526013809c821b093c243802701ae2a42013c10d049e121c2db802701ae15f41b58049071602fc0cb82d708e904360c18048804f01241278487017e0524021824f090e450c9348039015e012406b85b7004e09dc009919d00c20432013c24f0092010c06b83b325ba05248a1818302ba16c493496cb071616dc0f48bed058e1674ac380270db21b7423f4149849e121c02480bf25ba093c24383b30086012441381010716450c0c1819727560b5c2b1966d02c620d47c2801b04e5043e01c80490716035c12785b704f61d241708a04815f012412780af090d04060998049049e121ca0d8100812705947bb40498126012412780d70b6e1f5c099890d051104061d785b701ae15f2049c049049e121c00d80d70b6e1b8c32e86b702e50126049804901ae093c2db848710fe2a4c35b8689213a1f5c1d989f50fca09e40f588348127012406b824f0b6e121c43f8a9300361adc416908f0d121f94492804304f2209c5318381074e516429186ed2885012606b824f090e16dc54881950073093c2f68486803704cc00d8039046e)) (q (ReplayFast.packedGroup 6 0x1bdc15a82bd050a0a0c6e98dd1054904fe014907720b210547e6813f1e6d077600b8493018e0772019c017006619cc0eec0910195071e895872d221d00ce0148017011605a499080330c3a09d40ee86b103c2509c0658e3d11ee031c06a863f047a012c190848f263e142a019c21704c2022c080803300be4b7c4e54033811600a47f981c7002e05a499080cb0c2a23dc06380d50c7e1ac4025848f0876188c72a851503c21dfc2b880330a4e1c34173861110221fac2ef881b03f24c4c35f82eb07a50b9e17991711fe509c682c841520cd053681b84152065005e00b84070cfa1e14045840b02d204043d681e3026e17ec0cd41378a9a022a00bc3f3011605a408085290d061eb40f180d5002e1adc3b881270f0a04dc523806902260454053807310f2058c28689d7089e09c40a6842705c2167c32c42e18dda41820a6c14d1f4e3cac0d18b60829b12740ef82e90b020534439846e84e31adc09382710b5e335a138d05903df0ba43c581b516cd077e5b381b519bd04de35b819b0fe65564240935c802f0674014801701aa022c0b481010f5a078c01c80b30722066c03482750902077c3ec81ef22d221e451f855d026d07be2048a2107460d1c48781ee83bf00e413a81010efe23b434e855d15ea114409b916900e2144436d89b6826f0a74500824714f901a603585d8802f067400b8091002e00a4b6380d5011601a409b87350366197a09bc4b11d7501a600b8029024e044406a808b02d245a4206806b1c5a190c24a867b0d6218743268a010aba29f200bc12727460e1406a808b02021eb40f18a39026e01a48b4840d048e092c00b8271078a2522034c87113ae0b848cb806903bd04de1c2808b0202019409b42e5833a13da170c6b12662280a16dc701019a035216cc16b02a613aa03ac2d900e9069e21081a708420b6c75184111d5d0b7e9b988f902290b7609281b5050d0b6e210841d085243720e2c27b03890b6616d843105b10b6e16d8419084a437a16dd0eb0826442216cc075083e10ac86d42d7896a1ff4b2d42c78c36461203ac07521d2437420d90f680eb01d48838415224101d620884272229004603a80108383070400841f783ee004215fc5c100210aee195801085732464008417f82fe0042012c02500210ace2078010855f1ccc00842ab912e0042151c3a50021015602a801081b3036400842a1922a004212ec25d00210a7e4278010853714e400842998d42004214bc905002106ee0dd801085274804008428d875200420d8c1b1002105560aa8010851350b4008427f8eee004207bc0f7002109e651a801084ef1d9c00842738aca0042135c72b002109a62b4801084b31b4c008425790ae004212ac8ad0021094e307801084a31654008424f89b20042122c49b0021090e2cd80108483514c00842399c52004211bc88d002108d644780108467257c00842238e7e004210fd26f002108666b78010841749e400842099b120042102d3db0021080ea14801084031acc00841ff8cf200420fed4d1002107ee313801083eb4eec00841ed89fa00420f5c943002107a6a88801083cf4d4400841e1a8f200420edcd0700210766977801083974bc400841bd9cba00420dbce7500210686a028010833f503c008419da7aa00420cbd2e3002106569a68010831f4d14008418ba4ca00420c3d2570021060e92c801082ef11c40084173a35200420b5c5a7002105a62e4801082c7150400841618a8e00420adc5450021055e2d4801082a7161c00841498f9e00420a3c7c9002104f63e28010827316b400841338faa0042093c7d3002104463e68010821f1754008410d8ba60042084c5cf002104162e680108203172c00840fd8b1a004206bc5890021033668493e70cf903260088327030a05bc14f8e811f4600f4098815a81870d3436640bf84b60d3428b40b78a621ec2052d2330021025600891a900b2042c9b1952280db460c0084059802216248d3810b24dd010e02180591d86109c76a4059885e0c62021d1051d5610d4879402f8836108c76140278aee20140db40218022078c3d685f880370044010839104a607fc00d8c83004e58743b6871706ea0a54149808b29ee124a013c011004e008410081ff131e0e441bb858d005e066c00885a7233a02fa017c011004e006c9f980210402263c1c8854100861cec36d893d0276451a013c01123360044010801b004e0ddc0ff815d04020e442c6893d005e01268ed8010805f00449f9802f0087080c16986cf046635e415d8704805f1314157871b2742049a013c0111906239200dc011004208040ff898f00364f541c8825306ee243c1a3802f004e15c42b98375052602942618094804f00441bb801b004e4f5401081ff040608044c780430eba0124a7b8545011a03540654049802200840ff83770036263c100820300860044013802103fe1d742d3801b0ad1010e00893d5068e243c1c8858d2cb2004404a85a70a42151404680d5099d00be0108201131e0e44129836906e21014024402780220e442c6819b0022009c1c885f7077a16ac283876b004208040ff8253235e513c49e88a92381009e00883910bee16ac01081ff016e1d4ca2791c080430044010801b068e01b4021802f0722035c01387ad00b205ac07e8011190607ec812874b0185016600880270f5a01b401083770b1a) (q (ReplayFast.packedGroup 6 0x5c60208eda820734fc69c8d511aa612e43d183e31932450c66240df84f638c454740ab8156037a07acafd03662e02055c0f501560d541f240f59d0e02ac2168429224649ac0e740ab9d4e43b417a80ab220249ac08140ab9d4e10d487640938126058401080f500ba02ac03281570bf502ae0e780ab020503d60b080f5039e040c2148e8682073f1c0b68ea681eb024c0b18161007a4dcc0b881031f8e05bc07a90b082e3058c9b981611fa605bc07a90c68207024c0b19373007a05842088fcf02de42f407ac5b920061e341054093855203d47a381711ef605840b1809302063e049b98f7508223dc2081c4271ee103d607a816102c60aa40b2809302fa3f7c9b9810282fb109c7e340f582fa05947eb409381263f4a04ac065012900be07a802f1d6e10d4888414d82d2082a07ad11d225a1044882404f8c7a07ac22a94dd2e61012e025804f0852107487240e1897e0a32064c63d01a902ee31c80d48157109c1e8406384b603d200fc117022a026c00f947709be139c065806b1255007e08a80cb0176153200cc0ad27ce12643b484e7021615340b58289105e1b5c121800b0192018c10b807d0566026424083b11a5216cc00f89a30156038480f905f20c2006479240e188be109c84740ab853a2804623905880c7002ca4792f325863dfc032806300ba0d3c25b84f5093a1a4479380ab03462c02064c0d50ce652ac03e82c2817712643b4887080df139c0ad873b2d621dc424c943b0f02556407c80250a5a196200fc1df05d2410a009c01300de19cc00f82ce80df002c1d88013092604540328169092a044c04f803b00464ccc15980bb27424bcc08d812f0db615342468621148a08c419089871989004e00580e5033a004c03780c900ba07d416e40c98026064405d406f82021eb40f192fb002604043d681e300c201ba05dc169020222e4b8c819a80df04043d681e301c2120c32b8852802703840b481010f5a078c0098571023e137c429848e8027067407280db01c205a4080800b0f5a078c034803d02164bcc011801325f601bc02e81b705b901be0c88489003e149c0d4854d298201bc05d825f029a03247da414d8922040e7e784111f8d02ee24e80c9055901be6948c9902060ab2034c0db01c2045c3748041004604bc97d854d019606443cc406180d2101c97d8017897e1532005c7ad03c6022c0808169002e006c005806f019a0b6c16a80cb00c2053422d8023023602ea0a6c5770a1e048c0fc406f8036005c04581010f5a078c0a6806f043a02ea0a6c00b002e479400d80290a3502660a6809720ed002e04c800b0036005c04581010f5a078c0e38041043a032c01c94d4843b144c9ab854d09be4bea0e3c01b0116040405dd47713961ada04cc03d0076065200dc017011604043d681e30e021bf400d80bb02c6143c06580610132032c249845b0216071c0078298838f032c0858013032902ee00d86fd02921c0400b808b02d204043d681e30a9a032c05d8135038e12bc93b81f9024614dc2bb861b0cf61ae4249890311c507e69b4852b0f7d071e06581c7026b1b0ca7d803d0269071e06580610a9a067432b94c90e7214da09ac3b702961a0205dc0170e02006c06580610133258c7c981948037022c080801700de052416a94cb0a2615344e5812f136d005e00d8017026605243d6808b020205a438086fd017604d404c8163033a40140e389bb293a0aca0e3c1c703f2109c208911a83f3438c20d9102826b02640658163293a04d400e80ad053107be82c905d0836415a09ac1b501e2123c5b385710a4e0b1c5bf8b61074625ec17490628133058c29481e30a1a113c22d840910e2044c0538a470d0606741d1813503de291c60481f9013208740da8cd6843b2d9c5968b450b06255c2998b3b04fa2c8a09ac13503f209c40da8b67043a2cb2138cccf18e2087609584da83f315d45b14135826a1ee467d41358b0a11bc43e88f114861dea05dc01b002e0524380808b02021eb40f1854d026a02ec06541358f5a078c045801702921bf400d854d02d204d409fc10b00be028e0ca80a309a504d60ce94cb10f2124a05dc11501c24bec03484bf0176532a00dc0170dfa05243808133011605a408087ad03c6006c09f80cb026a4db40e1806b0bf6153209ac0170e02022c3d681e3020205a409986fd0292006c09f80cb03f215348b484df026a315497d821d04ae05bc267834d048e1c4c89e96e084af397c72d84271cc5087614e816d00ee1d6455041f9802e04cc380808b0f5a078c08081690dfa052400d813f0196058c286840908b60e8c9d081b903ba14242c541dd9da60fac754413f807a4b7ca1387888037006c0b1813e83874db42038068827f066c12b819513960e3c0e196b90372014c7bc8f730852393a029c17902ca399a00dc19513965984a6596b90f29005e00d819d002e022c00d82db0196033407c816926421adc35a81e10c3a04fc249925128ee0a040a680971fe63ce47e8910902de014c86288011346207c10e939920710536138841b084e415a09fc0cb24ea0b9200dc0170052006ca6a803384e241da00dc0170066124c981808b0f5a005c01981690356124c35e80c7027e058c2ab81dd01964d5401481010d06071c27792df00c600e462a827500363fcca7790770f8205340fc81431f4507e65bc8b35164e) (ReplayFast.packedGroup 6 0xba02ec139008e058400f809102c6025c02e80c1008306b41db834b06660102060c64f02c2030497c80ca8183193c021405d82c2007c048816300ba05940bd80c10e5239a4025d26b0095030603d8e62812f011c0b0801f0122058cb63807f012e1cd402e817b00f5025e0a981e880ff05840a981e90ce501ee76a8e99061a1d7203bc01f15f901760b0801f0122058c72587291ca1011e0b0801f02c600dc02e8aed0d5a2a1457e8c55002a058c00f8aed0a5229e455881b502860ce456581f5070e0eb409484e7025e06340f6880710122bec40688eb034a033c0238c55003e2ac41bf801502c202440b186730e6a2bd473187af28b20f3410f8adc80bb007c0b1855700ee058c0b08745002a06cc0df8b4d00ba2d0a03bc01f002a03d202ec3ad070e0044023c133079d01063ae8e9a806f01e403b8a84806700dc28d401f803e0534019925b003e058401080e108f100ce0b08021003e054c191806108f1007e0a6816302c2082c005801f05be45a4191848b01ca0ec438280130486597c9f380c309e9007e00f8161008219cc019404182c201ec0b08041003e082c577810b0a35010600f81610065007e0b0820b0016058c00f81db02660104009936309165c02020c1610416007c0998673019601fc085800b00ba076c0b1815318aa06740cc82c90622000c0e980970ca2307a00fc07f02c2082c068801f0216023c032804115de19ca020c08f00ca31541a6825b008d007e0b0820b0016058c08a804105be122c00f80c08083032c62a8161069a096c02040d1817201fa060c705002501fe0b0807b822e003452a403580f600d4231826280f73ba42088eea808f01fc20884272175010602382df0c7a058c3388615008101be04a936300f601ba03fd0af083642a203dc00b0e0901ce085829280df4dcc9b1870880830104002854d00a305ac026c0fd0219011e023841108523a4a023ce91083a42a2020c0050f5a04040f1811501fe001401bc037082210a473f40379cfa107482b4035a0da104482f403180ca275c9b140058a5205840ad8135000a02140448443006200d40ed834d04b61a5a01ac73b006a424c377907c806b0ec435e807305f2034c19c80352a1609044e280370f5a0104346868f0e42346c80b8c0e8083355c6a08d3b28ba050c09587e911f900de1d886e7058215bc0ac92450de207c451f4035869a1a5a018c005088602240ad816100621c2c3d6814902661cec1a6825b006a034c8284035804a00d467081b5002a2d9a01ac7a319f606d400a8b7e806300140448c9900620ce45e9403182c2056c0028089005a076c2b0873b026a00c41a483ad231614a43d68111020500c607c90b32196011c22f900b1a52405c01f402d802a1112002c037026a056c0b08117022a001401680310082064c09880fd004a06740608015033200d4004804d0622049410d81431f2e3e8c78686eb1f5501360ed8c3701a20d3412d94ab0dde46b4825403582c20054037957f0ac204940a18fac806300140fa815e805b001401681f5069a096c73d402d800a045408b8037026a056c0b08041032604c407e8025033a030400a803100de55fc2b081250286399a002c115022e00dc09a815b02c200b40028041032604c407e819d018200c4090806f2afe1582018ce810de21bac6af8e8f02d23a22002c16102b604d401b802d000a085c0268e81022a033c37586ef0012390c2bd8d5d1ab614f474280310c1a00d48df848b1ce639fc73e845f2cb62164431881b0fd64a8c9cc81d50516075a026c15b030900161ae800500a208f4018402d82c200b41ae80050099014608a81850892122c1d84005822a04ec08f80fd033a0012026c02d026a03e40bc80311eb608f4103817c805b085c01b813502b6002402681850c1a00b408a80f90a7a122c03f805100f61fd48bf881303aa1a441f681791ead01360268115022e00dc0ad8041026204840b6816101fa056c09881351b2e3eb47d1873b0dd650ec7d5816982d212140134121818206740ad8025032604d407c852d00de55fc143941d03fe090409083d30eba3f8a0c2c0f9004a07d4a3b819d146214b4143404d842e045408b8037026a056c0b0804d006e04d40b08009030a51dc2b04185805a045407c853d091601fc028807b0fea45fc4098f151eb60adc7ab407f82f23d62026c71d042e03e402081310276047c07e819d018230dc1648561001200b403f88170fee01ec02680511f42365c97d407f8c12075403f869105f5038e013879b1b4103461a6825b01a2010409885fc81a305e40c28f68808f117c16b403782b6058401b8025022e04540208131013a0524099873b01a2395c7458047028639ec4e28237068d034604e81330dce04d407c80e30cd60d3412d904305e20342071c0e3022900de373813501f200dc7218f5b02fb0bc47ab40378dce04d40bc803681a30d3412d9046806f03e47408e7d08be182c01b80d0826b058409a811702e33a1c0b6822102e23ea209ac089026a076c1a6825b209904d60b0817d088610fc044815b02c203e4847907920da3cb412486e70de615bc0b4813482fb042c23d873b2132417c83c8ef108c2034c3a38d1a826b04d484c873b024e0d3412d944a826b1c7415f817d026a009461b89c502863ea20bed4770ac2417c847907920da081c7968d71118d)))) (q (q (ReplayFast.packedGroup 6 0xb7c03788790066004a00cc08b02c600d402887ad03c6007c01d82e30116005c146800b0202015c2bb8459001200c4999807d09ae006439d80130db6059c3824019806a014400c9476807700d402887ad03c6022c080800900ae036c22d8031092900d6004808b01fa008408b8115013602e40358061004500ce24c84d722e60e5461b80ad14cd00260048099006602ec2498035021645ca01ac08b0012026405d80470ae2124c01984990ed201a4a3b40338066022c00480990176015c9188013021900ce004802f819e026200cc08b28f645cc00c800b0575002604c803b0e02007c019823f001200bc01a847b04f60b347778c08806b00cc02e803a805f00cc01d805d0066002400f823f00761c0423d827b0069002600f823f0011007e01786730082016c028801f00bb042c577401f8116016c0c0801f0531016e020803280970acc3cd40418042022c01786730c7a0c8c943848b0c2a1c1c08080fe805f00bc02081150196122c0bb805a805f00bc020c08b00a204040108037013221c4191402f81160104017804b02da3a14045804100b65b1c02b8243005e059402e816d01960454245801f0cbe0504740842705c2391c66293d3067a15840ee405b822a017c15980628097032c08a848b022e022c01b85f50e0a01e4080800b08e600040254057811605ac0a6813680070224001802c80a3037c087803b087e015c01d805102b60214089813103290146028803b08863ec4038810b21023bd484a90650c52016c07c8461041901c6069803a80a300ec21f90728077014401d405f80be03ba02cc233005609b407e8055007a032c06380f080ab144c0e1401b80e2155c02c807b003a01c41f985350036153403a823f00aa017c7c9804924621bec0e2401b82a6016403d8071011e012404e8149001a00e4a1391e5003603ec3ce408f80e201ec0a983f302ae3e4c02f8493021a1bfc0f78415082241da02cc07b07e6055c92d805f00b101c6038807b87e600ca038c13707e601c403d809880e30fcc24981370042022c0a6813e8037058400d8092809f02540a382548077082c09b401d806e022a003c217069a0372000c00702ae035c10b91a70002019401d808f087e0422000c217003a000406893f4803b085c06b8e79000e055c31e8615250e0422003c217044639e45d9821f01ae469c53980ca8003085c081864b020e4b6c17e9285076a055c06b8e7902120004165810d003a04cc33a8127078e24bc003401d842e040c0388107099a0d32000ce790c36179410b8103020e013c03880d101620074007894100020a3408f81f50be20d32058c217003e035c8d38103009e034403884550162085400083f1051900061148000809f013c94486151cf1041e10b81070206192c73c8615250e0292083c21701a203d406b810300e2469c01d8e11014903d607a8009044a089c74240f581ea0022081c21f1e1a088a07ad6751cf5014e02982fe81cb111c0d340e18052157206fc7ad0139034e21f82770525034673c94ed02e5033e05d8222804b00942ab403d836200f44b1942726d9030626084bd0a99005e2618016812f058c16c407b8dfe082a022c713000a0a9a001d173012e01143a8825b000601ec39d879b20a1025e02280972436171a04bc0fd018601140ca9173012e155c001873b037225441778efd248e041c7dc814314f101160018139030600540de81950cd60d844a896b1035a080402280870499000e001809781fa0862001c203069a19ac1a381bd06c2000c09c80ce80070d343a88195007206f407e80c10cd60d1c04a80031c7a2a3c04b822f0612030c39d81b919363f840b68ed6812f034412381f3054e0b440b08edb08a5000e1a6866b01821c143a8809d037a0d9c1b08363032a00e407e80d3068e0254373823b23fe1b0c19282b126221c540ab80490aee060c21f8485037203ec0018a8f01be0b3404b8c9b0492423a069c0c1069a19ac99b40d1810e15aa060c34d0cd60d1c0608139076e033e0c195e9035a0c240a5819505325ac40228246818303f404e86fd0182030e0b0804881830d343a881bd06ca0d1c498819513f603ec46a40979e823cec76e81c91e6902560d081470da2244c0aa407fa9f222ac5b6407b82ae060a03cc1330e1101de07e8133051101ce43c80730cf9019e4a892de80b30164033407380ca0254033cf9302e501760b784ce808b046c022802280af09dc039404b80961432023c157091d0106020804724ee00ec25082c50a260262025c769035d011e8e280418196144c01bc01f0a9900be12b84a5085e10d47e0401f8022054c0ec8161003e00dc048802e806f00440b08153039619ca017cc5500c500460b18161005e00dc0d98c55070e00440f38133008100de02b802f808e058400f809102c600dc0178c55069a096c74d872900c500be03b802f006e058c00f8aed0b42011c2948a8514f2050c1d58c55053607d41c38ab1157e04a419c83ad031a201c8a487970f5a0f3a020c175079d00de00f816100f22a12017c01f02c200dc0b1801f008e0584048815300ba00bc020804b1dbe01fc0338d6b043a032a025c161003e02440b1804b0e5201ec542833b1595012e00f81610122012c76a404182725b1c020402f80ba137c09c804702c2007c048816302a6193c06081ad03560db41db92fb0eba) (ReplayFast.packedGroup 6 0x42017c2410027000c565800300622b9c0098c551561004e007800300722bf41e0820f00622b9c0098abf13ba062c2ab4013805e099c0094039800622fc0f280128063000c009803115fa079445f4031801e000c57a80310f6e003c001801300022b745478af5072a1a441e0802f22e6464411a81d1014e053c281403180061e4445f80030992004c0dd8aed001e000c00983c1072a2bf410782352c622afa009c02f0006004c5738c5500062ac4007800315ea000456e803b02321ef434683370072000c57e8003001e23d43f883c103ee00c490e8553151e0e6c1ad81d1014e03a201cc00f00060cdc57a800115ba046447a87f10f7a0dec1cf83c28027004c07e83c10059004e007800315ea00ec3de803906b20e740098259156216ec9ff403b80062bea01cc00f0006000456e8af50f7a046447a87f1005e00c600181f704b22a3c2dd885e805f000c45f40058006003c0024027801e00ba00dc0030a9a115406b801b0a1a199412e95c5004d007e0ab800f0006153406b810d0fb252f4a13801e8003070400188bf000600c40008aca8067055c00783b902c2062422a80d90ed6201426e93792e6202648b48073048e092c19f87128003000c0008877150900c6018803300060a5c57e4035801e000c01a8af4806300c40158032806b1ebc57d4031806a00c43c88019053e078c001800f02ae0a7c22a80a50072138ca13817329fe48fcadd848b004e1a5201cc45501ae199201ac0310f2202940198019053e078c0ab845501ae58dc48f80f30cc900c6007800302ae1e4457a87af041e090c57d40198006142c00c402d801e094a011c0d701d9006e06b8496801f055c01181570006003c1018557006a006c07e810d0f5a33ec016803b0062060c005803d01563294150830a8063329413f83f519c100b601a802d0061003e0078039049e52bc01dc031006a233a01cc035003601dc6524035837e00c6001801b00622afa019c003159500c6001800f049e2b2c00188bf000600cc101800f049e52bc02784c70aae00c40c7827f0a522b9c1488ab08067055c0018203076e46940d6814b2bd2054c0fd8183021a0084150803d01460f743ce80168063000c1018afa8037055c00d80238266013200dc00302ae0bac1018023029e2b2c0188557009e142c0a284c715fa13c4573801b03f500c60ab800300462b2c07e8109043200840da8a79007a0154065815701fa0864010810900aa043437f80f08047055c0df802319fa080c67d82eb01fa04343d6803118ee055c62a80fd021a1eb4084820319f6003c0d98b4d005a335c8c88c4301522ff44e58039018a02cc100836b0746244409689c3080213a4ade8701019500c600189dd12ae155c0c58ce0805b06cc0e08b4c8037055c001804f0eba058462a801b068e43047dd926b02fe010a011c0fd03950026011824508aa035c0ab828d00121db400f40278982007e0ad801f0445008e260822301ca056c00fc0cb0c721154b9880cb039a035200cc07f02ba1d747d74017801602aa009c00314f1003e10280030141002628c8104800f021c0408022800b056c02c400381fa00240ab80190df2043408480030e020012001c1570212001c00486f90006003c0428607022d001e0ab800901b6116cab88114800700640ab810d0212002437c8003003e004a001c007002e042c00c81570012043409986e70df20acc0014017801204542418448800f002437c80230032055c0868133030e17b40c19431005a011c38283ff0062401426b80270bc6005c108825b069a001c17c9050802f055c0848009008e10fc0c18117008a006438281870bda401400b83ff2862043409986f90066195422691a10612038c00c8157021a04cc00481570032061c0c186f9006600d2013c15702120024023843f0306006438281870bda0ffc0189005021a04cc37c80330ede15dc0138123006b012c029403185a61a8c34c80b6805b055c00c80090df20434084801f8dfa001615980048033007c00c81e10069007e004815b04f20ff412882af055609cc13580e51ea60a8c073808509664a3200cc157009a17b40ab800900761f6413493e7003e00b410b8019000a0d3401f826501e900b600f811501ce045c01d815704d217b400486f905661f649f3876902ae00240028d090f0a1c4c928822d005a00c430a843d0bd100c6126824706060d1a016c265017e2f4a00fc03b0fb24f9c0048089003e2f4c2f68033171600c45d5401f8012055c01d8269005a0c5c00f402d82ae00ec13487d9001200b43548004805b00240ab803b04d2110c21f87d927ce1da42f68d090f0a4c8435a82d1005a006600c8008805b0024042808902ae060c37c825b069a00b4003851724e2084c14a828f1e1a4cd41b9830f05264d5404f83528077049c01ac5ed00121be40ab80fd033a03dc26b86b7000900ce004853f002900c60da8261006245cc056839528ee52f40f08769001203f410c86e70066033402481570df215543039247004e047c08e867b0d6a18541688035021616fa01ac0090df20f04009971524a22c3c32d963f000d00ce07e8049003e0022018c00901fa1b9c1e086b7033e007e00280198df20aca00bc7050dae5322009c1150012226c0cb40098116007c004803500a2020c03e87ad0202078c01d82e3002e00c4146800b0032)) (q (ReplayFast.packedGroup 4 0x6cc137400b8006003c0488067017a5ae2004c219004211540e080a500461434332801b0182007c0fa81b70c260022003c0070002002c5b3802b037e3382003c157000e153408440078002009402485290016001c0e080112431001e0008049015e002c29480250022004c003813d037e33f2003c00f00021f6490c8003001e000490e929b0aa607dc12c801501d61adc15c814b000e38f40b881bf07dd004e01280490a52002c00884b90f220f8c0168395002608d465281bf0001004e90c80008023000425c822b005609045bf8b810f460f8c59a91431685002e0d9800182ae000c00980010016049c07e8219030600c2005c1570472055c009824302ae000c000820902b600c2000c1570026090c0078003002600bc3c8800115ba2bd401a802915da168401c84c915f600ac0fa8387243e1a3453c801902a20044b48837f001623a42f380ab22922a843df8763003900e6001802900632bb400780030002004c0178af515f62b9c05a8501156100a60078003002600040148add0062058c57380b505d21cec4d890f08063055c11c80030002002c01880390156025c57340398006003c0008add00722bd2018c003001e00040058add15ea00c401cc68d15f500c6001800115ba0ba429d90f8805f000c0178afc8023055c1c382392d02) (q (ReplayFast.packedGroup 2 0x30c010800111b244fc22a94fd014a07f4b10806d006e201438981f528ee1f6401383a104ba00cc064831480030004001800f000a00340468065284e026405d849280030004001800f01c100160ab8109000e001410c8009015e002c0db8010801700140058011a4360002005c00f000208ac0fa800b002e) (ReplayFast.packedGroup 0 0xdf01fa055c007800518aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33257 : (runProg 6 (evenMask 217) (s33257,get4 s33257 0) p33257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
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
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h76 h78 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R (R Z7511 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z968,(R (R Z4578 u60 60) u124 124),Z968,Z968⟩,⟨(R u103 Z1798 103),Z5464,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2523 49),(R Z6543 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z177,Z3689,(R (R (R Z7666 u24 24) u88 88) u104 104),Z177⟩,⟨Z1148,Z4789,Z1148,Z1148⟩,⟨(R u103 Z2015 103),Z5620,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2731,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z362 16),Z3885,(R Z7754 u98 98),(R u16 Z362 16)⟩,⟨Z1390,Z5193,Z1390,Z1390⟩,⟨Z2211,Z5754,Z2211,Z2211⟩,⟨Z2877,(R Z6994 u98 98),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z580 12),Z4331,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1509 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),(R (R Z6124 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3197,Z7278,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R (R (R Z7570 u24 24) u88 88) u104 104),(R u65 Z30 65)⟩,⟨Z998,Z4615,Z998,Z998⟩,⟨Z1827,Z5505,Z1827,Z1827⟩,⟨(R Z2574 u98 98),(R Z6624 u104 104),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R (R Z7684 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z4823 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2044,Z5654,Z2044,Z2044⟩,⟨Z2772,(R (R Z6840 u98 98) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z446 65),Z4036,(R Z7797 u104 104),(R u65 Z446 65)⟩,⟨Z1410,Z5221,Z1410,Z1410⟩,⟨Z2238,Z5807,Z2238,Z2238⟩,⟨Z2965,Z7092,Z2965,Z2965⟩⟩,⟨⟨Z724,Z4406,Z724,Z724⟩,⟨(R u29 Z1564 29),Z5358,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6284,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3246,(R (R Z7334 u24 24) u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7631,(R u65 Z66 65)⟩,⟨Z1035,Z4696,Z1035,Z1035⟩,⟨Z1854,Z5537,Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6748,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3797,Z7703,(R u78 Z288 78)⟩,⟨Z1328,Z4848,Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z5700,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2796,(R Z6860 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z518 12),Z4213,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1444,Z5254,Z1444,Z1444⟩,⟨Z2269,(R (R Z5860 u60 60) u124 124),Z2269,Z2269⟩,⟨(R Z2998 u124 124),Z7160,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4471,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1606,Z5398,Z1606,Z1606⟩,⟨(R u16 Z2453 16),Z6432,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3284,(R (R Z7354 u98 98) u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R (R (R Z7648 u24 24) u88 88) u98 98),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4727 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1937,Z5579,Z1937,Z1937⟩,⟨Z2661,Z6772,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z333 103),Z3857,(R Z7736 u98 98),(R u103 Z333 103)⟩,⟨Z1355,Z4875,Z1355,Z1355⟩,⟨Z2172,(R (R Z5735 u60 60) u124 124),Z2172,Z2172⟩,⟨(R u103 Z2832 103),(R Z6907 u98 98),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4251,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),(R Z5989 u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3050 u124 124),(R (R Z7233 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z923,(R (R Z4543 u60 60) u124 124),Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3316 u124 124),Z7389,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7518,(R u1 Z18 1)⟩,⟨Z979,Z4584,Z979,Z979⟩,⟨(R u103 Z1809 103),(R (R Z5478 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2527 49),(R Z6564 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z186,Z3707,(R (R Z7670 u24 24) u88 88),Z186⟩,⟨(R Z1170 u24 24),Z4804,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2021 103),Z5633,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2743,(R (R Z6825 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u16 Z371 16),Z3988,(R Z7770 u104 104),(R u16 Z371 16)⟩,⟨Z1394,Z5202,Z1394,Z1394⟩,⟨Z2217,Z5760,Z2217,Z2217⟩,⟨(R (R Z2891 u88 88) u104 104),Z7019,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R (R Z4359 u60 60) u124 124),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1530 93),Z5323,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,(R Z7310 u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z35,Z3530,(R (R Z7575 u24 24) u88 88),Z35⟩,⟨Z1005,Z4652,Z1005,Z1005⟩,⟨Z1831,Z5515,Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z6640,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z3759,(R Z7688 u98 98),Z263⟩,⟨(R u93 Z1287 93),Z4829,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,Z5667,Z2048,Z2048⟩,⟨Z2776,(R Z6845 u98 98),Z2776,Z2776⟩⟩,⟨⟨Z459,Z4043,(R Z7803 u104 104),Z459⟩,⟨Z1414,Z5234,Z1414,Z1414⟩,⟨Z2242,(R (R Z5811 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2978,(R (R Z7111 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4418,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1568 29),Z5369,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6353 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3261,(R (R Z7338 u24 24) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z88,Z3594,(R (R Z7636 u24 24) u88 88),Z88⟩,⟨Z1039,Z4703,Z1039,Z1039⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5548 u60 60) u124 124),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2616 113),Z6757,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z3823,(R Z7708 u104 104),Z292⟩,⟨Z1336,Z4855,Z1336,Z1336⟩,⟨Z2136,(R (R Z5705 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2817,Z6864,Z2817,Z2817⟩⟩,⟨⟨Z538,Z4220,Z538,Z538⟩,⟨(R (R Z1463 u76 76) u124 124),Z5262,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R Z2290 u76 76),Z5865,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3023 u60 60),Z7185,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4502 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5406,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2467,Z6448,Z2467,Z2467⟩,⟨Z3298,(R Z7359 u98 98),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R (R Z7653 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z4769,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,(R (R Z5585 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2670,Z6777,Z2670,Z2670⟩⟩,⟨⟨Z340,Z3873,(R (R Z7741 u98 98) u104 104),Z340⟩,⟨Z1359,Z4888,Z1359,Z1359⟩,⟨(R Z2183 u98 98),(R (R Z5740 u60 60) u124 124),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2841,(R (R (R Z6972 u24 24) u88 88) u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z568 12),Z4270,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1489 93),Z5298,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6004,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7240 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z927,Z4548,Z927,Z927⟩,⟨Z1730,Z5437,Z1730,Z1730⟩,⟨(R u113 Z2510 113),Z6500,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,Z7490,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7546,(R u65 Z22 65)⟩,⟨Z985,Z4603,Z985,Z985⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u49 Z2531 49),Z6580,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3713,(R (R Z7674 u24 24) u88 88),(R Z192 u76 76)⟩,⟨Z1190,Z4811,Z1190,Z1190⟩,⟨(R (R u103 Z2025 103) u104 104),Z5641,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2750,(R Z6829 u98 98),Z2750,Z2750⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4007,(R Z7774 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1401,Z5207,Z1401,Z1401⟩,⟨Z2223,(R (R Z5783 u60 60) u124 124),Z2223,Z2223⟩,⟨(R u113 Z2927 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4368,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5335,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2361 109),Z6224,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,Z7315,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,Z7585,(R u1 Z41 1)⟩,⟨Z1018,(R (R Z4664 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1835,Z5521,Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z6664,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z3763,(R Z7692 u98 98),Z277⟩,⟨Z1304,(R (R Z4835 u60 60) u124 124),Z1304,Z1304⟩,⟨(R Z2052 u39 39),(R (R Z5677 u60 60) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2781,Z6850,Z2781,Z2781⟩⟩,⟨⟨Z495,Z4048,(R Z7811 u104 104),Z495⟩,⟨(R u12 Z1419 12),Z5242,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2247,(R (R Z5815 u60 60) u124 124),Z2247,Z2247⟩,⟨Z2990,(R (R Z7117 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z776 u77 77),Z4427,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1582 93),Z5373,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z6392,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3267,(R (R Z7342 u24 24) u88 88),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R (R Z7640 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),(R (R Z4711 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z5566,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2647,Z6762,Z2647,Z2647⟩⟩,⟨⟨Z308,Z3829,Z7716,Z308⟩,⟨Z1344,Z4862,Z1344,Z1344⟩,⟨Z2156,Z5719,Z2156,Z2156⟩,⟨(R u103 Z2821 103),Z6869,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z555,Z4235,Z555,Z555⟩,⟨(R u29 Z1469 29),Z5267,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5869 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3042,Z7208,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4518,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5411,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R (R (R Z6461 u24 24) u88 88) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3305,(R Z7371 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3653,(R (R Z7658 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1128,Z4773,Z1128,Z1128⟩,⟨Z1950,Z5599,Z1950,Z1950⟩,⟨(R Z2678 u124 124),Z6803,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3877,(R (R Z7745 u98 98) u104 104),(R u103 Z344 103)⟩,⟨Z1370,(R (R Z4895 u60 60) u124 124),Z1370,Z1370⟩,⟨(R Z2188 u98 98),Z5745,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2854,(R (R Z6977 u24 24) u88 88),Z2854,Z2854⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z4302 u60 60) u124 124),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1495 93),Z5303,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6028,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R Z7252 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z933,Z4552,Z933,Z933⟩,⟨Z1737,Z5441,Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z6524,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3339,(R (R Z7503 u24 24) u88 88),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,Z7560,(R u65 Z26 65)⟩,⟨Z991,(R (R Z4610 u60 60) u124 124),Z991,Z991⟩,⟨Z1823,(R (R Z5500 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z6596,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R (R Z7679 u24 24) u88 88),(R u1 Z207 1)⟩,⟨(R Z1195 u88 88),Z4817,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z5647 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2764,Z6833,Z2764,Z2764⟩⟩,⟨⟨Z429,Z4015,Z7782,Z429⟩,⟨Z1406,Z5217,Z1406,Z1406⟩,⟨Z2230,Z5798,Z2230,Z2230⟩,⟨(R u113 Z2939 113),Z7084,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4380,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6252,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3235,(R Z7322 u98 98),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R Z7606 u104 104),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z4684 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1840,(R (R Z5529 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z6708,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3774,Z7698,(R u78 Z284 78)⟩,⟨Z1322,Z4840,Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2785,(R Z6856 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z505,Z4200,Z7841,Z505⟩,⟨(R u12 Z1427 12),Z5247,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u12 Z2255 12),(R (R Z5847 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2994 u124 124),(R Z7146 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4458 u60 60) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1592 93),Z5384,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),(R Z6412 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3274,Z7350,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R (R (R (R Z7644 u24 24) u88 88) u98 98) u104 104),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z4722 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5571,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2652 u60 60),Z6768,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z329,Z3848,Z7731,Z329⟩,⟨Z1348,Z4869,Z1348,Z1348⟩,⟨Z2160,Z5723,Z2160,Z2160⟩,⟨Z2828,Z6877,Z2828,Z2828⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4244 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1473 29),Z5278,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z5980,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3046 u124 124),(R (R Z7229 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z908,Z4534,Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5416 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6472 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3312 u124 124),Z7380,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3672,(R (R (R Z7662 u24 24) u88 88) u104 104),(R u12 Z161 12)⟩,⟨(R Z1143 u88 88),(R (R Z4781 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5606,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2708 113),Z6811,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z3881,(R Z7749 u98 98),Z353⟩,⟨Z1384,Z4900,Z1384,Z1384⟩,⟨Z2199,Z5749,Z2199,Z2199⟩,⟨(R Z2866 u24 24),(R Z6984 u104 104),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4314,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1502 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6068,Z2329,Z2329⟩,⟨Z3181,(R Z7269 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z959,Z4564,Z959,Z959⟩,⟨Z1789,Z5459,Z1789,Z1789⟩,⟨(R u113 Z2518 113),(R Z6533 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3359,(R (R Z7507 u24 24) u88 88),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3403,Z7513,(R u1 Z4 1)⟩,⟨Z969,(R (R Z4579 u60 60) u124 124),Z969,Z969⟩,⟨Z1799,(R (R Z5470 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2524 49),(R Z6544 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z179,Z3690,(R (R Z7667 u24 24) u88 88),Z179⟩,⟨Z1160,Z4794,Z1160,Z1160⟩,⟨(R u103 Z2016 103),Z5621,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,(R (R Z6822 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z364 16),Z3886,(R Z7756 u98 98),(R u16 Z364 16)⟩,⟨Z1391,Z5196,Z1391,Z1391⟩,⟨Z2212,Z5757,Z2212,Z2212⟩,⟨(R Z2887 u104 104),(R Z7009 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z581 12),Z4332,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1527 93),Z5312,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z6152,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3198,Z7307,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3508,(R (R Z7571 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z999,Z4616,Z999,Z999⟩,⟨Z1828,(R (R Z5506 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2575,(R Z6628 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R (R Z7685 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z4824,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z5658,Z2045,Z2045⟩,⟨Z2773,(R Z6841 u98 98),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4038 u60 60) u124 124),(R Z7798 u104 104),(R u65 Z447 65)⟩,⟨Z1411,Z5226,Z1411,Z1411⟩,⟨Z2239,(R (R Z5808 u60 60) u124 124),Z2239,Z2239⟩,⟨(R Z2969 u60 60),(R (R Z7107 u24 24) u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4410 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1565 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z6288,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3254,(R (R (R Z7335 u24 24) u88 88) u104 104),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R (R Z7633 u24 24) u88 88) u98 98),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),(R (R Z4698 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,(R (R Z5539 u60 60) u124 124),Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z289,Z3799,Z7704,Z289⟩,⟨Z1330,Z4850,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5701,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u39 39),(R Z6861 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z519 12),Z4215,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1450,(R (R Z5255 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2270,(R (R Z5861 u60 60) u124 124),Z2270,Z2270⟩,⟨Z2999,Z7177,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4476,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R Z1628 u24 24),(R (R Z5400 u60 60) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u16 Z2454 16),Z6436,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3292,(R Z7355 u98 98),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R (R (R Z7649 u24 24) u88 88) u98 98),(R u65 Z117 65)⟩,⟨Z1114,(R (R Z4728 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1940,Z5580,Z1940,Z1940⟩,⟨Z2664,Z6773,Z2664,Z2664⟩⟩,⟨⟨Z334,Z3861,(R Z7738 u98 98),Z334⟩,⟨Z1356,Z4884,Z1356,Z1356⟩,⟨Z2174,Z5737,Z2174,Z2174⟩,⟨(R u103 Z2833 103),Z6918,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z564,Z4252,Z564,Z564⟩,⟨(R u93 Z1485 93),Z5283,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R Z5992 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,(R (R Z7234 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨Z924,(R (R Z4544 u60 60) u124 124),Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5428 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z7395,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7519,(R u65 Z19 65)⟩,⟨Z980,Z4588,Z980,Z980⟩,⟨(R u103 Z1810 103),Z5480,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2528 49),(R Z6568 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3708,(R (R Z7671 u24 24) u88 88),(R Z188 u76 76)⟩,⟨(R Z1172 u24 24),Z4808,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2022 103),(R (R Z5635 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2745,(R (R Z6826 u24 24) u88 88),Z2745,Z2745⟩⟩,⟨⟨Z380,Z3991,(R Z7771 u104 104),Z380⟩,⟨Z1395,Z5203,Z1395,Z1395⟩,⟨Z2219,(R (R Z5771 u60 60) u124 124),Z2219,Z2219⟩,⟨(R (R Z2892 u88 88) u104 104),Z7028,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4360 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1531 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6192,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,Z7311,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R (R Z7576 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1009,Z4659,Z1009,Z1009⟩,⟨Z1832,Z5516,Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z6652,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3760,(R (R Z7689 u98 98) u104 104),(R Z269 u14 14)⟩,⟨(R u93 Z1292 93),Z4831,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,(R (R Z5669 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2777,(R Z6846 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z475 12),Z4044,(R Z7805 u104 104),(R u12 Z475 12)⟩,⟨Z1415,Z5236,Z1415,Z1415⟩,⟨Z2243,Z5812,Z2243,Z2243⟩,⟨Z2979,(R (R Z7112 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4420,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5370 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R (R Z6355 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3263,(R (R Z7339 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R (R Z7637 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),Z4706,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1869 u104 104),Z5552,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2617 113),Z6758,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3825,(R Z7709 u104 104),(R u78 Z293 78)⟩,⟨Z1337,(R (R Z4856 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2150,(R (R Z5706 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2818,Z6866,Z2818,Z2818⟩⟩,⟨⟨Z550,Z4227,Z550,Z550⟩,⟨(R (R Z1464 u76 76) u124 124),Z5264,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5866 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3037,Z7187,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4503 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),Z5408,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2473,(R (R Z6452 u24 24) u88 88),Z2473,Z2473⟩,⟨Z3299,(R Z7360 u98 98),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R (R Z7654 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1120,Z4770,Z1120,Z1120⟩,⟨Z1947,Z5586,Z1947,Z1947⟩,⟨Z2673,Z6778,Z2673,Z2673⟩⟩,⟨⟨(R u103 Z341 103),Z3874,(R (R Z7742 u98 98) u104 104),(R u103 Z341 103)⟩,⟨Z1360,Z4889,Z1360,Z1360⟩,⟨(R Z2184 u98 98),Z5742,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2843,(R (R Z6973 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z569 12),Z4276,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1490 93),Z5299,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),Z6008,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7241,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z930,Z4549,Z930,Z930⟩,⟨Z1733,Z5438,Z1733,Z1733⟩,⟨(R u113 Z2511 113),(R Z6504 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,Z7494,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7549,(R u65 Z23 65)⟩,⟨Z986,Z4606,Z986,Z986⟩,⟨Z1820,(R (R Z5496 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z6584,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3716,(R (R Z7675 u24 24) u88 88),(R Z193 u76 76)⟩,⟨Z1191,Z4812,Z1191,Z1191⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5644 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2754,Z6830,Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4008,(R Z7775 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1402,Z5209,Z1402,Z1402⟩,⟨Z2224,(R (R Z5786 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u113 Z2928 113),(R Z7060 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z714 78),Z4370,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1535 93),Z5342,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6232,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3216,Z7316,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R (R Z7589 u98 98) u104 104),(R u1 Z42 1)⟩,⟨Z1019,Z4667,Z1019,Z1019⟩,⟨Z1836,Z5525,Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z6672,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3765,(R Z7694 u98 98),(R u78 Z281 78)⟩,⟨Z1307,Z4837,Z1307,Z1307⟩,⟨(R Z2053 u39 39),Z5688,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2782,Z6851,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z502 78),Z4190,(R Z7812 u104 104),(R u78 Z502 78)⟩,⟨(R u12 Z1421 12),Z5243,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2249 12),Z5816,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2991,Z7127,Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4432,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1583 93),Z5376,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6400,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3268,Z7344,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R (R Z7641 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z4712 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1880 45),Z5567,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2649 u60 60),Z6763,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z322 u39 39),Z3830,Z7717,(R Z322 u39 39)⟩,⟨Z1345,Z4864,Z1345,Z1345⟩,⟨Z2157,Z5720,Z2157,Z2157⟩,⟨Z2822,Z6871,Z2822,Z2822⟩⟩,⟨⟨Z556,Z4239,Z556,Z556⟩,⟨(R u29 Z1470 29),Z5271,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3043,Z7209,Z3043,Z3043⟩⟩,⟨⟨Z894,Z4519,Z894,Z894⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5412 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6463 u24 24) u88 88) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3306,(R Z7372 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R (R Z7659 u24 24) u88 88),Z141⟩,⟨Z1131,Z4774,Z1131,Z1131⟩,⟨Z1960,Z5603,Z1960,Z1960⟩,⟨(R Z2679 u124 124),(R (R Z6806 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3878,(R (R Z7746 u98 98) u104 104),(R u103 Z345 103)⟩,⟨Z1375,Z4896,Z1375,Z1375⟩,⟨Z2189,Z5746,Z2189,Z2189⟩,⟨Z2857,(R (R Z6979 u24 24) u88 88),Z2857,Z2857⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4303 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1497 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3169,(R Z7254 u98 98),Z3169,Z3169⟩⟩,⟨⟨Z934,Z4555,Z934,Z934⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6525,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z7565,(R u65 Z27 65)⟩,⟨Z992,(R (R Z4611 u60 60) u124 124),Z992,Z992⟩,⟨Z1824,Z5501,Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6600,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R (R Z7680 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),Z4819,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,Z5648,Z2041,Z2041⟩,⟨Z2768,Z6837,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z4023,Z7784,(R u65 Z434 65)⟩,⟨Z1407,Z5218,Z1407,Z1407⟩,⟨Z2235,(R (R Z5799 u60 60) u124 124),Z2235,Z2235⟩,⟨Z2942,(R Z7085 u98 98),Z2942,Z2942⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4384,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),Z5352,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z6256 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,Z7323,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R Z7607 u104 104),(R u65 Z62 65)⟩,⟨Z1029,Z4688,Z1029,Z1029⟩,⟨Z1842,Z5531,Z1842,Z1842⟩,⟨(R u113 Z2603 113),Z6712,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,Z3793,Z7699,Z285⟩,⟨Z1323,Z4844,Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z5697,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,(R Z6857 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z509 u76 76),Z4210,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1430 12),Z5249,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u12 Z2257 12),(R (R Z5850 u60 60) u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2995 u124 124),(R Z7149 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4459 u60 60) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1593 93),Z5385,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6416,Z2435,Z2435⟩,⟨Z3278,Z7351,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R (R (R Z7645 u24 24) u88 88) u98 98),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5574 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2653 u60 60),(R Z6769 u98 98),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3850,(R (R Z7733 u98 98) u104 104),(R u103 Z330 103)⟩,⟨Z1349,Z4872,Z1349,Z1349⟩,⟨Z2162,Z5724,Z2162,Z2162⟩,⟨(R u103 Z2829 103),(R (R Z6889 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4247,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1474 29),Z5279,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),(R (R Z5981 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3047 u124 124),(R (R (R Z7230 u24 24) u88 88) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z920,Z4535,Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5417,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z6475 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3313 u124 124),Z7381,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨Z164,Z3674,(R (R (R Z7663 u24 24) u88 88) u104 104),Z164⟩,⟨(R Z1144 u88 88),Z4782,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5607,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3882,(R Z7751 u98 98),(R u16 Z355 16)⟩,⟨Z1385,(R (R Z4901 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2204,(R (R Z5750 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2867,Z6987,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4326,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1504 29),Z5308,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z6076,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3182,Z7273,Z3182,Z3182⟩⟩,⟨⟨Z960,Z4568,Z960,Z960⟩,⟨(R Z1791 u39 39),Z5460,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2519 113),(R Z6536 u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,(R (R Z7508 u24 24) u88 88),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3427,Z7515,(R u1 Z11 1)⟩,⟨Z970,(R (R Z4580 u60 60) u124 124),Z970,Z970⟩,⟨Z1800,Z5475,Z1800,Z1800⟩,⟨(R u49 Z2525 49),(R Z6548 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z180,Z3691,(R (R Z7668 u24 24) u88 88),Z180⟩,⟨Z1165,(R (R Z4796 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u103 Z2019 103),(R (R Z5622 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2736,(R (R Z6823 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z366,Z3983,(R Z7757 u98 98),Z366⟩,⟨Z1392,Z5198,Z1392,Z1392⟩,⟨Z2213,(R (R Z5758 u60 60) u124 124),Z2213,Z2213⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7015 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4355,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1528 93),Z5318,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z6180,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3199,(R (R Z7308 u24 24) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R (R Z7572 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1003,Z4619,Z1003,Z1003⟩,⟨Z1829,(R (R Z5507 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6632,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3756,(R (R Z7686 u24 24) u88 88),(R Z244 u77 77)⟩,⟨(R u93 Z1281 93),Z4825,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,(R (R Z5660 u60 60) u124 124),Z2046,Z2046⟩,⟨Z2774,(R Z6842 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4039 u60 60) u124 124),(R Z7800 u104 104),(R u65 Z452 65)⟩,⟨Z1412,Z5230,Z1412,Z1412⟩,⟨Z2240,Z5809,Z2240,Z2240⟩,⟨(R Z2970 u60 60),(R (R (R Z7108 u24 24) u88 88) u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z750,(R (R Z4411 u60 60) u124 124),Z750,Z750⟩,⟨(R u29 Z1566 29),Z5364,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6292,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3258,(R (R Z7336 u24 24) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R (R Z7634 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),(R (R Z4699 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5541,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2614 113),Z6753,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3800,(R Z7706 u104 104),(R u78 Z290 78)⟩,⟨Z1333,Z4852,Z1333,Z1333⟩,⟨(R u109 Z2128 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,(R Z6862 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z522 12),Z4216,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1460 u76 76),Z5259,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2273,(R (R Z5863 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3018,Z7181,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z797 16),Z4479,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1639,Z5403,Z1639,Z1639⟩,⟨(R u16 Z2455 16),Z6440,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3293,(R Z7356 u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R (R (R Z7651 u24 24) u88 88) u98 98),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z4732,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,(R (R Z5581 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2666,Z6774,Z2666,Z2666⟩⟩,⟨⟨(R u103 Z335 103),Z3866,(R Z7739 u98 98),(R u103 Z335 103)⟩,⟨Z1357,Z4885,Z1357,Z1357⟩,⟨Z2175,Z5738,Z2175,Z2175⟩,⟨Z2835,(R Z6922 u98 98),Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4254,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1486 93),Z5294,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z5996,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7235 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z925,Z4546,Z925,Z925⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R (R Z6492 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,Z7396,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7520,(R u65 Z20 65)⟩,⟨Z983,Z4595,Z983,Z983⟩,⟨Z1815,Z5489,Z1815,Z1815⟩,⟨(R u49 Z2529 49),(R Z6572 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3710,(R (R Z7672 u24 24) u88 88),(R Z189 u76 76)⟩,⟨Z1186,Z4809,Z1186,Z1186⟩,⟨(R u103 Z2023 103),Z5638,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2748,(R (R Z6827 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3999,(R Z7772 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1396,Z5204,Z1396,Z1396⟩,⟨Z2220,(R (R Z5776 u60 60) u124 124),Z2220,Z2220⟩,⟨(R u49 Z2895 49),Z7039,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z589 12),Z4362,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5325,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6196 u98 98),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3208,Z7313,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R (R Z7577 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R Z1015 u24 24),(R (R Z4662 u60 60) u124 124),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1833,(R (R Z5518 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2586 49),Z6656,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3761,(R Z7690 u98 98),(R u78 Z275 78)⟩,⟨(R u93 Z1293 93),Z4833,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,Z5674,Z2050,Z2050⟩,⟨Z2778,(R Z6848 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z491 78),Z4046,(R Z7806 u104 104),(R u78 Z491 78)⟩,⟨(R u12 Z1416 12),Z5238,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2244,Z5813,Z2244,Z2244⟩,⟨Z2982,(R (R Z7113 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4422,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z5371,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3264,(R (R Z7340 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R (R Z7638 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),Z4707,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5554,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2626,Z6759,Z2626,Z2626⟩⟩,⟨⟨Z296,Z3826,(R Z7711 u104 104),Z296⟩,⟨Z1342,Z4857,Z1342,Z1342⟩,⟨Z2151,(R (R Z5714 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u103 Z2819 103),Z6867,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z551,Z4231,Z551,Z551⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5265 u60 60) u124 124),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5867 u60 60) u124 124),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3038,(R (R Z7203 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4504 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5409 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2482 u104 104),(R (R (R Z6456 u24 24) u88 88) u98 98),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3300,(R Z7362 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R (R Z7655 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z1121 u24 24),Z4771,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1948,Z5593,Z1948,Z1948⟩,⟨(R Z2675 u124 124),(R (R Z6794 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3875,(R (R Z7743 u98 98) u104 104),(R u103 Z342 103)⟩,⟨Z1368,(R (R Z4891 u60 60) u124 124),Z1368,Z1368⟩,⟨(R Z2186 u98 98),Z5743,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2846,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4278,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1492 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6020,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7247,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z931,Z4550,Z931,Z931⟩,⟨Z1735,Z5439,Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6508,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3333,(R (R Z7501 u24 24) u88 88),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,Z7550,(R u65 Z24 65)⟩,⟨Z988,Z4607,Z988,Z988⟩,⟨Z1821,Z5497,Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,Z3718,(R (R Z7677 u24 24) u88 88),Z194⟩,⟨Z1192,Z4813,Z1192,Z1192⟩,⟨(R (R u103 Z2027 103) u104 104),Z5645,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2762,(R Z6831 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4011,Z7776,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1403,Z5213,Z1403,Z1403⟩,⟨Z2225,(R (R Z5787 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u113 Z2933 113),Z7082,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z715 78),Z4376,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5346,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2363 109),Z6244,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3232,Z7317,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R Z7590 u98 98),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4682 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1837,Z5527,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6680,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3767,(R Z7696 u98 98),(R u78 Z282 78)⟩,⟨Z1316,Z4838,Z1316,Z1316⟩,⟨(R Z2055 u39 39),Z5693,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2783,Z6853,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z503 78),Z4195,Z7831,(R u78 Z503 78)⟩,⟨Z1424,(R (R Z5244 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u12 Z2251 12),(R (R Z5840 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2992,(R Z7134 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4435,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1590 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6404 u24 24) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3272,(R Z7345 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R (R Z7642 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z4714,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5568,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2650 u60 60),Z6766,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z325 u39 39),Z3831,Z7722,(R Z325 u39 39)⟩,⟨Z1346,(R (R Z4865 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2158,Z5721,Z2158,Z2158⟩,⟨(R u103 Z2823 103),Z6872,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z557,(R (R Z4242 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1471 29),Z5273,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2299 45),Z5871,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,(R (R Z7227 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z906,Z4520,Z906,Z906⟩,⟨Z1659,Z5413,Z1659,Z1659⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z6464 u24 24) u88 88) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3310,(R Z7374 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3656,(R (R (R Z7660 u24 24) u88 88) u104 104),(R u12 Z158 12)⟩,⟨Z1140,Z4775,Z1140,Z1140⟩,⟨Z1970,Z5604,Z1970,Z1970⟩,⟨(R Z2680 u124 124),Z6809,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z3879,(R (R Z7747 u98 98) u104 104),(R u103 Z346 103)⟩,⟨Z1380,(R (R Z4898 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2197,(R (R Z5747 u60 60) u124 124),Z2197,Z2197⟩,⟨(R Z2862 u24 24),(R (R Z6981 u24 24) u88 88),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4304 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5305,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2325 109),Z6060,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3179,Z7260,Z3179,Z3179⟩⟩,⟨⟨Z941,Z4556,Z941,Z941⟩,⟨(R Z1786 u39 39),Z5455,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),Z6528,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R (R Z7505 u24 24) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R (R Z7567 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z993,(R (R Z4612 u60 60) u124 124),Z993,Z993⟩,⟨Z1825,Z5502,Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R Z6604 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R (R Z7681 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),Z4821,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2042,(R (R Z5650 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2769,Z6838,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),Z4031,Z7785,(R u65 Z440 65)⟩,⟨Z1408,(R (R Z5219 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2236,Z5800,Z2236,Z2236⟩,⟨Z2946,Z7086,Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4386,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),Z5353,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),(R Z6264 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3242,(R (R Z7332 u24 24) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,Z7612,(R u65 Z63 65)⟩,⟨Z1030,Z4694,Z1030,Z1030⟩,⟨Z1852,Z5535,Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,Z3794,Z7700,Z286⟩,⟨Z1325,Z4845,Z1325,Z1325⟩,⟨(R u109 Z2115 109),Z5698,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,(R Z6858 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z512,Z4211,Z512,Z512⟩,⟨Z1440,Z5251,Z1440,Z1440⟩,⟨(R u12 Z2260 12),(R (R Z5854 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2996 u124 124),(R Z7150 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4460 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1594 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2451 16),(R Z6420 u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3279,Z7352,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R (R (R Z7646 u24 24) u88 88) u98 98),(R u1 Z104 1)⟩,⟨(R u93 Z1088 93),(R (R Z4724 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z5577,Z1924,Z1924⟩,⟨(R Z2654 u60 60),Z6770,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z331,Z3854,(R Z7734 u98 98),Z331⟩,⟨Z1353,(R (R Z4873 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2165,Z5733,Z2165,Z2165⟩,⟨(R u103 Z2830 103),Z6898,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z561 u76 76),Z4248,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),Z5280,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),(R (R Z5983 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3048 u124 124),(R (R Z7231 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z921,Z4538,Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5424,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6476 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3314,Z7382,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z173,Z3675,(R (R (R Z7664 u24 24) u88 88) u104 104),Z173⟩,⟨(R Z1145 u88 88),Z4785,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),(R (R Z5614 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2714 113),(R (R (R Z6819 u24 24) u88 88) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z3883,(R Z7752 u98 98),Z357⟩,⟨Z1388,(R (R Z4902 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2207,(R (R Z5751 u60 60) u124 124),Z2207,Z2207⟩,⟨Z2868,Z6989,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4327,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1505 29),Z5309,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6080,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z7275,Z3183,Z3183⟩⟩,⟨⟨Z962,Z4575,Z962,Z962⟩,⟨(R u103 Z1796 103),(R (R Z5461 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2521 113),(R (R Z6540 u98 98) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,(R (R Z7509 u24 24) u88 88),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3432,Z7516,(R u1 Z12 1)⟩,⟨Z972,Z4583,Z972,Z972⟩,⟨(R u103 Z1808 103),Z5476,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2526 49),(R Z6560 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z183,Z3696,(R (R Z7669 u24 24) u88 88),Z183⟩,⟨Z1167,Z4799,Z1167,Z1167⟩,⟨(R u103 Z2020 103),Z5623,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2738,(R (R Z6824 u24 24) u88 88),Z2738,Z2738⟩⟩,⟨⟨(R u16 Z368 16),Z3984,(R Z7769 u104 104),(R u16 Z368 16)⟩,⟨Z1393,Z5199,Z1393,Z1393⟩,⟨Z2215,Z5759,Z2215,Z2215⟩,⟨(R (R Z2890 u88 88) u104 104),Z7017,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z4358 u60 60) u124 124),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5322,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2356 109),Z6184,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3205,Z7309,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R (R Z7573 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1004,Z4620,Z1004,Z1004⟩,⟨Z1830,Z5508,Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z6636,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3758,(R (R Z7687 u24 24) u88 88),Z247⟩,⟨(R u93 Z1286 93),Z4827,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z5662,Z2047,Z2047⟩,⟨Z2775,(R Z6843 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4040 u60 60) u124 124),(R Z7801 u104 104),(R Z455 u77 77)⟩,⟨Z1413,(R (R Z5232 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2241,Z5810,Z2241,Z2241⟩,⟨(R Z2972 u60 60),(R (R (R Z7110 u24 24) u88 88) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z767,Z4416,Z767,Z767⟩,⟨(R u29 Z1567 29),Z5368,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6352,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3260,(R (R Z7337 u24 24) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3591,(R (R (R Z7635 u24 24) u88 88) u104 104),(R Z87 u98 98)⟩,⟨(R Z1038 u88 88),(R (R Z4700 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5547,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2615 113),(R Z6754 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3821,(R Z7707 u104 104),(R u78 Z291 78)⟩,⟨Z1335,Z4854,Z1335,Z1335⟩,⟨Z2133,Z5704,Z2133,Z2133⟩,⟨(R u103 Z2816 103),Z6863,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z531,Z4219,Z531,Z531⟩,⟨(R (R Z1462 u76 76) u124 124),Z5261,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2279,Z5864,Z2279,Z2279⟩,⟨Z3019,Z7183,Z3019,Z3019⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4495,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,(R (R Z5405 u60 60) u124 124),Z1645,Z1645⟩,⟨Z2456,Z6444,Z2456,Z2456⟩,⟨Z3294,(R Z7357 u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R (R (R Z7652 u24 24) u88 88) u104 104),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),Z4768,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1945,Z5583,Z1945,Z1945⟩,⟨Z2667,Z6776,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z336 103),Z3868,(R Z7740 u98 98),(R u103 Z336 103)⟩,⟨Z1358,(R (R Z4886 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2178,Z5739,Z2178,Z2178⟩,⟨Z2840,(R (R Z6947 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z567 12),Z4258,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1488 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R Z6000 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7237 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z926,Z4547,Z926,Z926⟩,⟨Z1729,Z5434,Z1729,Z1729⟩,⟨(R u113 Z2509 113),(R Z6496 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,(R (R Z7489 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z7524 u98 98),(R u65 Z21 65)⟩,⟨Z984,Z4601,Z984,Z984⟩,⟨Z1818,(R (R Z5491 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z6576,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3712,(R (R Z7673 u24 24) u88 88),(R Z191 u76 76)⟩,⟨Z1187,(R (R Z4810 u60 60) u124 124),Z1187,Z1187⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5640 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2749,(R (R Z6828 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4006,(R Z7773 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1400,(R (R Z5205 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2222,(R (R Z5780 u60 60) u124 124),Z2222,Z2222⟩,⟨(R u113 Z2921 113),Z7054,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4363,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z5334,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z6200,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,Z7314,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z7581,(R u1 Z39 1)⟩,⟨Z1017,(R (R Z4663 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1834,Z5520,Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6660,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z3762,(R Z7691 u98 98),Z276⟩,⟨(R u93 Z1299 93),Z4834,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2051 u39 39),Z5675,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2779,Z6849,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z492 78),Z4047,(R Z7809 u104 104),(R u78 Z492 78)⟩,⟨Z1418,Z5241,Z1418,Z1418⟩,⟨(R u12 Z2246 12),(R (R Z5814 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2989,(R (R Z7114 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4426,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z5372,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6360,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3266,(R (R Z7341 u24 24) u88 88),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R (R Z7639 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4710 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1871,(R (R Z5556 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2628,Z6761,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3827,Z7715,Z300⟩,⟨Z1343,Z4859,Z1343,Z1343⟩,⟨Z2153,Z5718,Z2153,Z2153⟩,⟨Z2820,Z6868,Z2820,Z2820⟩⟩,⟨⟨Z554,Z4234,Z554,Z554⟩,⟨(R u29 Z1468 29),Z5266,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5868,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3041,Z7204,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4516,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5410,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6460 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3304,Z7365,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R (R Z7656 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1127,Z4772,Z1127,Z1127⟩,⟨Z1949,(R (R Z5595 u60 60) u124 124),Z1949,Z1949⟩,⟨(R Z2676 u124 124),Z6799,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z343,Z3876,(R (R Z7744 u98 98) u104 104),Z343⟩,⟨Z1369,Z4894,Z1369,Z1369⟩,⟨(R Z2187 u98 98),(R (R Z5744 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2852,(R (R Z6975 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4298,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1493 93),Z5301,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6024,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7248 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z932,Z4551,Z932,Z932⟩,⟨Z1736,(R (R Z5440 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6512,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3335,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,Z7555,(R u65 Z25 65)⟩,⟨Z989,Z4608,Z989,Z989⟩,⟨Z1822,Z5499,Z1822,Z1822⟩,⟨(R u113 Z2550 113),Z6592,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R (R Z7678 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1193,Z4814,Z1193,Z1193⟩,⟨(R (R u103 Z2028 103) u104 104),Z5646,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2763,Z6832,Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4012,Z7779,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1404,Z5216,Z1404,Z1404⟩,⟨Z2229,Z5797,Z2229,Z2229⟩,⟨(R u113 Z2934 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4378,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6248 u24 24) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3234,(R (R Z7320 u24 24) u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R Z7597 u104 104),(R u1 Z44 1)⟩,⟨Z1024,(R (R Z4683 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1838,Z5528,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6688,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z283,Z3773,(R Z7697 u104 104),Z283⟩,⟨Z1321,Z4839,Z1321,Z1321⟩,⟨Z2056,Z5694,Z2056,Z2056⟩,⟨Z2784,Z6854,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z504 78),Z4196,Z7832,(R u78 Z504 78)⟩,⟨(R u12 Z1425 12),Z5246,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2253,(R (R Z5844 u60 60) u124 124),Z2253,Z2253⟩,⟨(R Z2993 u124 124),(R Z7137 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4455,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1591 93),Z5383,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6408,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3273,Z7346,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R (R (R Z7643 u24 24) u88 88) u98 98),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4715,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R (R Z5569 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2651,(R (R Z6767 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z328,Z3847,Z7726,Z328⟩,⟨Z1347,Z4866,Z1347,Z1347⟩,⟨Z2159,(R (R Z5722 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u103 Z2827 103),Z6875,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z558,(R (R Z4243 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1472 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2301 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3045,(R (R (R Z7228 u24 24) u88 88) u98 98),Z3045,Z3045⟩⟩,⟨⟨Z907,Z4527,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5415 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6468 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨(R Z3311 u124 124),Z7378,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3671,(R (R (R Z7661 u24 24) u88 88) u104 104),(R u12 Z159 12)⟩,⟨(R Z1142 u88 88),Z4780,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5605 u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u49 Z2682 49),(R Z6810 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z347,Z3880,(R Z7748 u98 98),Z347⟩,⟨Z1383,Z4899,Z1383,Z1383⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨(R Z2864 u24 24),(R Z6982 u98 98),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u12 Z575 12),Z4310,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1501 29),Z5306,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6065,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3180,(R Z7267 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z957,Z4563,Z957,Z957⟩,⟨(R Z1788 u39 39),Z5458,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2517 113),Z6532,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R (R Z7506 u24 24) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R (R (R Z7568 u24 24) u88 88) u98 98),(R u65 Z29 65)⟩,⟨Z997,Z4614,Z997,Z997⟩,⟨Z1826,(R (R Z5503 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2557 113),(R Z6608 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R (R Z7683 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z4822,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2043,(R (R Z5651 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2771,(R Z6839 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z441 65),Z4035,Z7795,(R u65 Z441 65)⟩,⟨Z1409,Z5220,Z1409,Z1409⟩,⟨Z2237,(R (R Z5804 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2952,Z7088,Z2952,Z2952⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4402,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1557 29),Z5357,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z6268,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3245,(R (R (R Z7333 u24 24) u88 88) u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7615,(R u65 Z64 65)⟩,⟨Z1031,Z4695,Z1031,Z1031⟩,⟨Z1853,Z5536,Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z6720,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3795,Z7702,(R u78 Z287 78)⟩,⟨Z1327,(R (R Z4846 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2791,(R Z6859 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u12 Z516 12),Z4212,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1441,Z5253,Z1441,Z1441⟩,⟨(R Z2263 u60 60),(R (R Z5857 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2997,Z7158,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4470,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1595 93),Z5388,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2452,Z6424,Z2452,Z2452⟩,⟨Z3280,(R Z7353 u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R (R (R Z7647 u24 24) u88 88) u98 98),(R u65 Z115 65)⟩,⟨Z1091,(R (R Z4726 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1936,(R (R Z5578 u60 60) u124 124),Z1936,Z1936⟩,⟨Z2660,(R Z6771 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z332,Z3856,(R Z7735 u98 98),Z332⟩,⟨Z1354,Z4874,Z1354,Z1354⟩,⟨Z2166,Z5734,Z2166,Z2166⟩,⟨Z2831,Z6903,Z2831,Z2831⟩⟩,⟨⟨(R Z562 u76 76),Z4250,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),Z5281,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2308 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3049 u124 124),(R (R Z7232 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z922,(R (R Z4542 u60 60) u124 124),Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5425,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6480 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3315 u124 124),Z7383,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z174,Z3677,(R (R (R Z7665 u24 24) u88 88) u104 104),Z174⟩,⟨(R Z1147 u88 88),Z4787,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5619,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u113 Z2720 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z3884,(R Z7753 u98 98),Z360⟩,⟨Z1389,Z4903,Z1389,Z1389⟩,⟨Z2209,Z5752,Z2209,Z2209⟩,⟨Z2871,Z6991,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z579 12),Z4328,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1507 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6084,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3195,Z7277,Z3195,Z3195⟩⟩,⟨⟨Z967,Z4576,Z967,Z967⟩,⟨(R u103 Z1797 103),Z5463,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2522,(R Z6541 u98 98),Z2522,Z2522⟩,⟨Z3385,(R (R Z7510 u24 24) u88 88),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33257 ok33257)
