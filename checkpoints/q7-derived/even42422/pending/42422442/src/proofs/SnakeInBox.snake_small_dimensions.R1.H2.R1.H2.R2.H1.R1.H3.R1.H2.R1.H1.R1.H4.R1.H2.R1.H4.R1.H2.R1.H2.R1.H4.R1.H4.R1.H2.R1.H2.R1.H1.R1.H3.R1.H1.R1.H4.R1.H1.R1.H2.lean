import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 55528894341157) (lf 7084369475098456277038) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 1130512369261789222) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 1062939679261392932) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 112159850332176) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 9371846809433940754486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874309) (lf 138004279394392) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315529777) (lf 9003056044246666379320) (lf 7315529777) (lf 7315529777))) (node (node (lf 11879456911) (lf 9371657643955939688476) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 792718755963994124) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8707691946493453205524) (lf 1744981) (lf 1744981)) (lf 17114783983)) (node (node (lf 118208171548823) (lf 7822284265248361283614) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 1130512368188047382) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 129754184122416) (lf 1728667) (lf 1728667)) (lf 3391803))) (node (node (node (lf 2483200005) (lf 6346382602065745772560) (lf 2483200005) (lf 2483200005)) (node (lf 100067236438150) (lf 7896125293534955274286) (lf 100067236438150) (lf 100067236438150)) (node (lf 1441187619047702584) (lf 891809493645049904) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 1062940778773020710) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 9371648634557661675544) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524477583) (lf 7822338327135587500096) (lf 97318524477583) (lf 97318524477583)) (node (lf 128656552321162) (lf 9395961868) (lf 128656552321162) (lf 128656552321162)) (node (lf 16443662549) (lf 8781587036667273412678) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 747682759824424974) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 130851950936086) (lf 48934106587159) (lf 48934106587159)) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 9371900839435329765406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 16845668388) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832738461) (lf 129755526299716) (lf 14832738461) (lf 14832738461)) (lf 3342661))) (node (node (node (lf 4764852231) (lf 6420241635954756255760) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 7896026217641687826484) (lf 3154485291) (lf 3154485291)) (node (lf 125907840344261) (lf 1130517868027969592) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040960235) (lf 8560181059691454447664) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980976582794) (lf 7084360455804573614104) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715618958) (lf 1638472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 135249460641806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880279) (lf 8781695128555888640080) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 116558702215196) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 698140415546802196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553853078) (lf 8560181045397803286550) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3277077)) (node (node (lf 253979) (lf 7896017206044386557996) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 16846225512) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 15570108504) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342681))) (node (node (node (lf 13490135175) (lf 98965710602256) (lf 13490135175) (lf 13490135175)) (node (lf 90673421184014633310388236) (lf 116560312827956) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1468229559387742214) (lf 1130538759554515012) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 8523735087) (lf 7305793459875714990136) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 112160387203096) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416605713) (lf 123159664394326) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556937) (lf 130851816718356) (lf 123709085556937) (lf 123709085556937)) (lf 2023609)) (node (node (lf 7822230218758660702340) (lf 95668115193886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505339063) (lf 1130531059751780372) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210304249880) (lf 96768163708966) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3522847)) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 1130512369127571492) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 747687704002871332) (lf 1990887) (lf 1990887)) (lf 3482023)))) (node (node (node (node (lf 1161938600137375748) (lf 6346364587667236257808) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125906229436549) (lf 100067235512366) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 137999850078246) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 6789194543922755797030) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1490998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 1130533264412213352) (lf 13490512069) (lf 13490512069)) (node (lf 1657385142991847472) (lf 8707755023276515573828) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14026940557) (lf 94568469331996) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 936833944040112140) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 8781541973183208931348) (lf 64327135043605) (lf 64327135043605)) (lf 2089185)) (node (node (lf 100615985488019) (lf 7527172388865490616350) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 1044920335768289302) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 108863999754296) (lf 1810525) (lf 1810525)) (lf 3375425))) (node (node (node (lf 1220741) (lf 85771570872336) (lf 1220741) (lf 1220741)) (node (lf 1035927981531652230) (lf 123156980039726) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12953575601) (lf 96767425839152) (lf 12953575601) (lf 12953575601)) (node (lf 16040911047) (lf 828759094365454384) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 86871619387416) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403519221903) (lf 117660629778496) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 8560081960708442816524) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443416757) (lf 1071965570348023878) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 9371765730346996776988) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 1130504671069667342) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 8560027923010472411158) (lf 65426780905495) (lf 65426780905495)) (lf 3514795)) (node (node (lf 48932092846103) (lf 139648580960286) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495992472) (lf 16845766704) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338079) (lf 114362497499206) (lf 6510338079) (lf 6510338079)) (lf 3260743))) (node (node (node (lf 1171591) (lf 94567664025616) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 105565196386356) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 1130534360702631992) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943787) (lf 936845485422542896) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 7896017195049270280216) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416622125) (lf 117661166649416) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 8560081961807954444302) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783927) (lf 1071986461069115480) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516339658901) (lf 7896161312436369653788) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 1130493676355878932) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 91270471270436) (lf 48934106603545) (lf 48934106603545)) (lf 3375385)) (node (node (lf 1269899) (lf 100067101294636) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 16846274670) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 16509747288) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375457))) (node (node (node (lf 13490135185) (lf 100065222246416) (lf 13490135185) (lf 13490135185)) (node (lf 97318390292621) (lf 7896161325630509187124) (lf 97318390292621) (lf 97318390292621)) (node (lf 117661167575174) (lf 1044943975603830854) (lf 117661167575174) (lf 117661167575174)) (node (lf 1144045712696983726) (lf 7674737348549831868472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1187857) (lf 1245208) (lf 1187857) (lf 1187857)) (node (lf 532529) (lf 2080894) (lf 532529) (lf 532529)) (node (lf 123159329734856) (lf 8707601874500905631764) (lf 123159329734856) (lf 123159329734856)) (lf 16443580601)) (node (node (lf 30238650343447) (lf 98966650126366) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 10403102742) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 114360350015526) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326245)) (node (node (lf 10551960982613777399822) (lf 112161729380396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 1130531060825522212) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 8560081973902582349860) (lf 7852597349) (lf 7852597349)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 7379382255796850196496) (lf 1138823) (lf 1138823)) (node (lf 125356406513796) (lf 7896071250339426730030) (lf 125356406513796) (lf 125356406513796)) (node (lf 17114325175) (lf 1071947981182058534) (lf 17114325175) (lf 17114325175)) (node (lf 7047274567) (lf 9076590809066900946982) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888517) (lf 9371900831738748370960) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026184060943) (lf 117659958689846) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 1130537662861443182) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662515) (lf 8781587035567761784900) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 7895990175650529263644) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 1130533258238197772) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 96767089967126) (lf 134704470204565) (lf 134704470204565)) (lf 17047486656)) (node (node (lf 118208171532423) (lf 112160789856286) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 1130534358420930582) (lf 3825639449) (lf 3825639449)) (node (lf 6241820749) (lf 129754720993336) (lf 6241820749) (lf 6241820749)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 6346391609265000529936) (lf 11074117765) (lf 11074117765)) (node (lf 3825606695) (lf 9371900848231422787630) (lf 3825606695) (lf 3825606695)) (node (lf 1613893) (lf 1130533260654116912) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 7305793455477668479024) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 7084324427007554584600) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105872015) (lf 116561118134336) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 1062926485121859596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826975260759) (lf 9003056051943247773766) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 46731190509573) (lf 105563585773596) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 1130517865209397262) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 6789194535126662774806) (lf 135804116164759) (lf 135804116164759)) (lf 3244301)) (node (node (lf 1261056277933662230) (lf 7895990184446622285868) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 516139) (lf 16845930564) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 130855172161606) (lf 15101321431) (lf 15101321431)) (lf 3391829))) (node (node (node (lf 10134610055) (lf 6641611572038928285712) (lf 10134610055) (lf 10134610055)) (node (lf 1053937981860438154) (lf 105565196386356) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1026932878649892996) (lf 936856485035114564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307900154029) (lf 9076734929752535203888) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387275) (lf 7379562404179991855128) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 139651667968076) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 96766955749396) (lf 5436448841) (lf 5436448841)) (lf 140204310421687)) (node (node (lf 117110136316053) (lf 139648446742556) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258007) (lf 1130500273425743892) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 108862657576996) (lf 53332287332425) (lf 53332287332425)) (lf 3391773)) (node (node (lf 10478164998020038606860) (lf 9371765739143089799212) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 16846340214) (lf 2056347) (lf 2056347)) (node (lf 123709958095056) (lf 130857722298476) (lf 123709958095056) (lf 123709958095056)) (lf 3490145))) (node (node (node (lf 109961364422788) (lf 7527136352371890192400) (lf 109961364422788) (lf 109961364422788)) (node (lf 97318390243469) (lf 7527136373262611120182) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 1130534361642156102) (lf 1646665) (lf 1646665)) (node (lf 7449976937) (lf 936849883469054008) (lf 7449976937) (lf 7449976937))) (node (node (lf 44533509398541) (lf 116558433779736) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524526737) (lf 139652339056726) (lf 97318524526737) (lf 97318524526737)) (node (lf 1008921229187940496) (lf 7305703368091958116372) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2089211)) (node (node (lf 47830836371475) (lf 7084369466302363254814) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 747682760361295894) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 130853024677926) (lf 2056413) (lf 2056413)) (lf 3457325)) (node (node (lf 855771350710796430) (lf 139649520484396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 1130537657895387172) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637)) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 7895891089861657165840) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 8265042160611307880494) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9371810785588483047582) (lf 1130538757541249062) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986798663) (lf 8560118003799113007142) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000834017446539126980612) (lf 7084252369413516525592) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 7822320312737077985344) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747652) (lf 90169349013516) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224480056519836713138) (lf 8781695121958818873412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 7379508363183486566428) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 698140415144149006) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 114359276273686) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 117658348077086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 1130538756467507222) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 108864805060676) (lf 15101305037) (lf 15101305037)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 7526983229984559317008) (lf 13221798021) (lf 13221798021)) (node (lf 7046832165) (lf 139649654702126) (lf 7046832165) (lf 7046832165)) (node (lf 11953940561512800755716) (lf 1107982275759226928) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257865) (lf 8707746005082144538672) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552966797) (lf 95667712540696) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 139650862661696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 96766553096206) (lf 114912724033677) (lf 114912724033677)) (node (lf 13798732086116386258998) (lf 1062963868517204048) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 83418980840614172431630340) (lf 7896107269240841109532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 1071941932995690510) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951430) (lf 9076590800270807924758) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457297)) (node (node (lf 12416393367) (lf 7379508371979579588652) (lf 12416393367) (lf 12416393367)) (node (lf 1548459) (lf 16846028880) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 129756331606096) (lf 14967038111) (lf 14967038111)) (lf 3178841))) (node (node (node (lf 13355901063) (lf 9371729694952907980816) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 7896107282434980642868) (lf 59926672416781) (lf 59926672416781)) (node (lf 1468229559387750471) (lf 1130531062973005892) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1067481769849749676) (lf 1107982273275953200) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96217938911371) (lf 109961363914776) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719377) (lf 123158993305676) (lf 3288719377) (lf 3288719377)) (node (lf 6510223433) (lf 114359142055956) (lf 6510223433) (lf 6510223433)) (lf 2023669)) (node (node (lf 117110136283269) (lf 94568603549726) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 1130512368053829652) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565960) (lf 129753378816036) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3408159)) (node (node (lf 990878240020267148) (lf 8265006130714777223212) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 1130504672546062372) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 135256305746036) (lf 1892581) (lf 1892581)) (lf 3342691))) (node (node (node (lf 1006739467) (lf 9371810759746200797200) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852103) (lf 1044949473161969744) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944113) (lf 1062950674377670712) (lf 7449944113) (lf 7449944113))) (node (node (lf 1225023082331250702) (lf 7084261378811794538524) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 97318457409680) (lf 738675560435449868) (lf 97318457409680) (lf 97318457409680)) (node (lf 16309215443) (lf 7305739396888977145876) (lf 16309215443) (lf 16309215443)) (lf 14093884496544902529118)) (node (node (lf 100615582834835) (lf 9371765731446508404766) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1130504671606538262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 108863462883376) (lf 2056415) (lf 2056415)) (lf 3391797)) (node (node (lf 8191210140077751713934) (lf 123156845821996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 1130504672680280102) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 8560172045895129923620) (lf 15906709733) (lf 15906709733)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 10773348927599370608644) (lf 100067235512366) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8523341871) (lf 936839992360697894) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 8707908128071660404772) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 112159850332176) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 112162400469046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 138004547862616) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047094321) (lf 9003074058645175894072) (lf 7047094321) (lf 7047094321))) (node (node (lf 14026940559) (lf 6641602571436743295004) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 1130500272888872972) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 8707745989688981749780) (lf 64327403610181) (lf 64327403610181)) (lf 17114718431)) (node (node (lf 100615582834823) (lf 7896071241543333707806) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 1130517865746268182) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 130853695766576) (lf 2056395) (lf 2056395)) (lf 3473723))) (node (node (node (lf 4630683653) (lf 6641530507245635469328) (lf 4630683653) (lf 4630683653)) (node (lf 126456052433063) (lf 112161863598126) (lf 126456052433063) (lf 126456052433063)) (node (lf 1441187619047702576) (lf 1130512369932877872) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 9003056034351061729318) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093899) (lf 6641539518842936737816) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403519221927) (lf 112163071557696) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 129751768203276) (lf 1679437) (lf 1679437)) (node (lf 16443662517) (lf 9076734941847163109446) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 7084369465202851627036) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 1130494775464869902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 135249997512726) (lf 65426915254343) (lf 65426915254343)) (lf 3350935)) (node (node (lf 1253401) (lf 117658348077086) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 11141341222) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 130855037943876) (lf 1826911) (lf 1826911)) (lf 3162439))) (node (node (node (lf 2617434119) (lf 6641602564839673528336) (lf 2617434119) (lf 2617434119)) (node (lf 3020251147) (lf 8264961099116549947444) (lf 3020251147) (lf 3020251147)) (node (lf 112713432342661) (lf 138001058037816) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726091) (lf 8707755012281399296048) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980976582788) (lf 7379508360984463310872) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959233624260750) (lf 139651399532616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 6125057700878335901710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880247) (lf 8781713142954398154832) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670547) (lf 117658213859356) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 10403086356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 936831191771381782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 1286299) (lf 98967589650476) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 15838961772) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 15838576728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359067))) (node (node (node (lf 10268844165) (lf 9371756716550672252944) (lf 10268844165) (lf 10268844165)) (node (lf 90673421238059478307651596) (lf 117659824472116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 1130517868967493702) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203773485231) (lf 7674728341350577111096) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783713206245908618) (lf 116558433779736) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362477613) (lf 1753174) (lf 4362477613) (lf 4362477613)) (node (lf 114912724066449) (lf 134150351650836) (lf 114912724066449) (lf 114912724066449)) (lf 16577798329)) (node (node (lf 7822230220957683957892) (lf 95668115193886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 1130533258775068692) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 101166210285606) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 10551816850382935736334) (lf 112161729380396) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 90170356072484) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891)) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 6420151563962208682000) (lf 1106053) (lf 1106053)) (node (lf 98967590576260) (lf 9371765740242601426990) (lf 98967590576260) (lf 98967590576260)) (node (lf 12953575583) (lf 1044926383417786406) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 7231916401692590342182) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 1179664) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 139650191573046) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 1130534363923857512) (lf 128107132035271) (lf 128107132035271)) (node (lf 1657384043480219696) (lf 9002902928456405270596) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 114910844559501) (lf 9371720694350722990108) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308936883) (lf 1044920335097200652) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 1062930883168370708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089153)) (node (node (lf 118208171532435) (lf 109961766567966) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 1130531059885998102) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 114361557975096) (lf 6510321749) (lf 6510321749)) (lf 3408193))) (node (node (node (lf 1351813) (lf 7822122127965194256400) (lf 1351813) (lf 1351813)) (node (lf 3288653861) (lf 1425454) (lf 3288653861) (lf 3288653861)) (node (lf 12953559217) (lf 138000521166896) (lf 12953559217) (lf 12953559217)) (node (lf 16040911015) (lf 8560118009296671146032) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 86871619387416) (lf 112709673787525) (lf 112709673787525)) (node (lf 96218744414351) (lf 123158187999296) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 882782498684698636) (lf 59928820162573) (lf 59928820162573)) (node (lf 134705544077493) (lf 1098987168514900038) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 882790748645785614) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 6494001593950499291158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567)) (node (node (lf 48932092846101) (lf 6641611587432091074604) (lf 48932092846101) (lf 48932092846101)) (node (lf 516157) (lf 12349300792) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 13288276038) (lf 8523604055) (lf 8523604055)) (lf 3293511))) (node (node (node (lf 1237127) (lf 7822194185559232315408) (lf 1237127) (lf 1237127)) (node (lf 15772000427) (lf 7822284277342989189172) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 1130537659237564472) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234301610) (lf 8560226095687728234544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961376916589078724614) (lf 7084369463003828371480) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189365777) (lf 139651399532616) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898083468) (lf 936826793724870670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781975) (lf 8781713156148537688168) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525703317) (lf 116558702215196) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772698647) (lf 747682760227078164) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 96768029491236) (lf 53332287348809) (lf 53332287348809)) (lf 3408153)) (node (node (lf 1286173) (lf 7822239236948668891180) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 16375832692) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 129757942218856) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408225))) (node (node (node (lf 83572548485252) (lf 7822239221555506102288) (lf 83572548485252) (lf 83572548485252)) (node (lf 130304007577771) (lf 116560312827956) (lf 130304007577771) (lf 130304007577771)) (node (lf 126457260597382) (lf 1130531063107223622) (lf 126457260597382) (lf 126457260597382)) (node (lf 131407344877742) (lf 891813887195267128) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175854093) (lf 139648178307096) (lf 26939175854093) (lf 26939175854093)) (node (lf 401425) (lf 117661971955796) (lf 401425) (lf 401425)) (node (lf 114912656949392) (lf 6494001592850987663380) (lf 114912656949392) (lf 114912656949392)) (lf 1908921)) (node (node (lf 47830836387863) (lf 7822230222052832739358) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418983) (lf 16845553686) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 11140792358) (lf 1827037) (lf 1827037)) (lf 3309863)) (node (node (lf 86441664369572064459407374) (lf 116559775957036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 1062939682415673380) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 8781442902787499622436) (lf 7047258181) (lf 7047258181)) (lf 3277175)))) (node (node (node (node (lf 1204359) (lf 7526956208386795044880) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049348) (lf 105564793733166) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819226783) (lf 1130534359494672422) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 7305739406784581795878) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932933) (lf 123154966773776) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 9371909859828724056118) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399365) (lf 78074720927756) (lf 14027399365) (lf 14027399365)) (node (lf 16577880275) (lf 1044942872669519940) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 95667980976156) (lf 1543675923) (lf 1543675923)) (node (lf 1089971177462849682) (lf 1071941932861472780) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1098999269653364932) (lf 101165136543766) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3162371)) (node (node (lf 118209782210711) (lf 7822338308443889827870) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543129) (lf 1098963531296833558) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 130854232637496) (lf 6241820701) (lf 6241820701)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 6420178585559972954128) (lf 13221601413) (lf 13221601413)) (node (lf 7046832167) (lf 117659421818926) (lf 7046832167) (lf 7046832167)) (node (lf 46734412161093) (lf 1071953478740197424) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 7674728336952530599984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458746023) (lf 9371900858127027437632) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 82472901722126) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826975260727) (lf 9076843028238220197958) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46732801187861) (lf 9371810766343270563868) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 85221681332238) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 7305703369191469744150) (lf 135804653068487) (lf 135804653068487)) (lf 3162383)) (node (node (lf 1261056277933662228) (lf 95669054717996) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 94905178124558540946620442) (lf 13288824902) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 135253218738246) (lf 17114603743) (lf 17114603743)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 7084333429808762830864) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 9371810779537410097204) (lf 1417261) (lf 1417261)) (node (lf 1026937276696404100) (lf 1130517868833275972) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 130307497500845) (lf 1044931877553242160) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365063) (lf 105563317338136) (lf 87420906365063) (lf 87420906365063)) (node (lf 401455) (lf 7896161338824648720460) (lf 401455) (lf 401455)) (node (lf 6510223437) (lf 101165002326036) (lf 6510223437) (lf 6510223437)) (lf 140204310192311)) (node (node (lf 99516339626117) (lf 7084324430306089467934) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 1130504671472320532) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 114360215797796) (lf 53332287332377) (lf 53332287332377)) (lf 3473693)) (node (node (lf 85837127663780156267462668) (lf 105564659515436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 747687708499165220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 135255768875116) (lf 942181) (lf 942181)) (lf 3514795))) (node (node (node (lf 109961364504710) (lf 105562780467216) (lf 109961364504710) (lf 109961364504710)) (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 1107994370387132486) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976913) (lf 8560226100085774745656) (lf 7449976913) (lf 7449976913))) (node (node (lf 1225005488064806924) (lf 117657945423896) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 106114751783057) (lf 698139315498287116) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 7674638249566820237332) (lf 5839167571) (lf 5839167571)) (lf 2056435)) (node (node (lf 47832447049751) (lf 100066161770526) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1130494776001740822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 135251071254566) (lf 1810587) (lf 1810587)) (lf 3359023)) (node (node (lf 999886538786652302) (lf 116559775957036) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 1130538757407031332) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 9076626836764408348708) (lf 7852564549) (lf 7852564549)) (lf 3187075)))) (node (node (node (node (lf 1409392645) (lf 83572547584016) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 109962840309806) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 1130504673351368752) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 8560181054193896308774) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720907) (lf 7379400274593406222360) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318524510375) (lf 7896107289032050409536) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 96766418878476) (lf 15772262603) (lf 15772262603)) (node (lf 2007157) (lf 8781713136357328388164) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 10403037198) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 10067050518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 7896026205551489900690) (lf 1294366) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719513) (lf 11006148635) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101304989) (lf 114362363281476) (lf 15101304989) (lf 15101304989)) (lf 3227973))) (node (node (node (lf 1105927) (lf 86871082516496) (lf 1105927) (lf 1105927)) (node (lf 7046897701) (lf 7084369478396991160372) (lf 7046897701) (lf 7046897701)) (node (lf 11953940565910847266820) (lf 1130538758212337712) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638241481) (lf 8781532981377116962864) (lf 15638241481) (lf 15638241481))) (node (node (lf 6346382602072256233604) (lf 7822203197156533583896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 112163608428616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 114358739402766) (lf 130306155323533) (lf 130306155323533)) (node (lf 13798700558169410289718) (lf 1071971067906162768) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 86321931657363) (lf 109961632350236) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 1130534357884059662) (lf 134702322458773) (lf 134702322458773)) (node (lf 999917328870719638) (lf 828744800714293270) (lf 999917328870719638) (lf 999917328870719638)) (lf 3490065)) (node (node (lf 12416393365) (lf 7527082324569524437036) (lf 12416393365) (lf 12416393365)) (node (lf 1548443) (lf 1269848) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 130855843250256) (lf 17114587295) (lf 17114587295)) (lf 3211609))) (node (node (node (lf 13356032135) (lf 6715425569931664982032) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 109963242962996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468220762355195910) (lf 1130533261996294212) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 130307833036972) (lf 8707908134668730171440) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 96217938911367) (lf 7822320290746845429784) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477613) (lf 139651667968076) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 9932832788) (lf 53331750363153) (lf 53331750363153)) (lf 16577896681)) (node (node (lf 6641530511650192507012) (lf 9371720695450234617886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 936833944576983060) (lf 101717107957911) (lf 101717107957911)) (node (lf 103971162662587912732344344) (lf 130852890460196) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3440927)) (node (node (lf 990895282651873428) (lf 105564659515436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 882795697320525860) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 6494001601647080685604) (lf 1925349) (lf 1925349)) (lf 3285391))) (node (node (node (lf 5033287691) (lf 7527172381168909221904) (lf 5033287691) (lf 5033287691)) (node (lf 130304812884133) (lf 9371810780636921724982) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874311) (lf 1130531063778312272) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449747505) (lf 1098979471933505592) (lf 7449747505) (lf 7449747505))) (node (node (lf 1225023082331250700) (lf 7526983236581629083676) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 864788446912544912) (lf 1130493675819008012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 7674674278363839266836) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902398014)) (node (node (lf 118207768879251) (lf 7379562407478526738462) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 882790749182656534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 114361021104176) (lf 1826971) (lf 1826971)) (lf 3359031)) (node (node (lf 1351717) (lf 139649520484396) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 882796796832153638) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 891802892078989348) (lf 16443580645) (lf 16443580645)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 7822239238048180518958) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 1130517866820010022) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 8781695104366632828964) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 116557896908816) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 116560447045686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333810761) (lf 138004682096728) (lf 57730333810761) (lf 57730333810761)) (node (lf 1657385143260479536) (lf 891820484265033796) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 114910844559503) (lf 7527046286976412385308) (lf 114910844559503) (lf 114910844559503)) (node (lf 11289920813158069854226) (lf 882790748511567884) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48933972254741) (lf 891794095985967124) (lf 48933972254741) (lf 48933972254741)) (lf 17114718399)) (node (node (lf 118207768879239) (lf 105563719991326) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 85222218203158) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 135251742343216) (lf 1663131) (lf 1663131)) (lf 3522875))) (node (node (node (lf 4630814725) (lf 6715317483540607893520) (lf 4630814725) (lf 4630814725)) (node (lf 126455515504774) (lf 116559910174766) (lf 126455515504774) (lf 126455515504774)) (node (lf 1441187619047669808) (lf 936845489918836784) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257831) (lf 7231952435987167510576) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552835723) (lf 6715326495137909162008) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155279) (lf 9371864829330008408128) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551710733) (lf 130851279847436) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547861) (lf 1044943972181147718) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004465171) (lf 100066027552796) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 792718756098211854) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 6125057705276382412822) (lf 48934106488855) (lf 48934106488855)) (lf 3449251)) (node (node (lf 31337759301653) (lf 9371909846634584522782) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 16845684774) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 134153572876356) (lf 6510338135) (lf 6510338135)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 7084324422609508073488) (lf 4764917767) (lf 4764917767)) (node (lf 7181017131) (lf 9371765743541136310324) (lf 7181017131) (lf 7181017131)) (node (lf 125908377215173) (lf 1130531062167699512) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726059) (lf 8781541988576371720240) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 98966247473176) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 7896161336625625464904) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 7231916388498450808846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783975) (lf 1062977062656868440) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 1277980) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 16845537300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 9076734915458884042774) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 1302683) (lf 9371756731943835041836) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 16846258284) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 15972810840) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391835))) (node (node (node (lf 13490069637) (lf 7084369458605781860368) (lf 13490069637) (lf 13490069637)) (node (lf 90673421238059478307602444) (lf 1474612) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118210990497927) (lf 108862053744710) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203773452463) (lf 882806687940509752) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206245908614) (lf 117657945423896) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3288702993) (lf 139652339056726) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556881) (lf 135249863294996) (lf 123709085556881) (lf 123709085556881)) (lf 2007273)) (node (node (lf 7822230220957885309060) (lf 9371729702649489375262) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669479) (lf 1130534358286712852) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 107763280150566) (lf 761939) (lf 761939)) (lf 3260709)) (node (node (lf 10551960965571011592206) (lf 7822338316140471222316) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 137999715860516) (lf 12953559213) (lf 12953559213)) (node (lf 133056612319460) (lf 6789194542823244169252) (lf 133056612319460) (lf 133056612319460)) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 6641512492847125954576) (lf 1138821) (lf 1138821)) (node (lf 125356406571173) (lf 105564793733166) (lf 125356406571173) (lf 125356406571173)) (node (lf 12819292335) (lf 1130531060959739942) (lf 12819292335) (lf 12819292335)) (node (lf 9003074085041038983332) (lf 792724799788285990) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 139647641436176) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 116560447045686) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399367) (lf 1130538761970434152) (lf 14027399367) (lf 14027399367)) (node (lf 7986913395) (lf 936856480538820676) (lf 7986913395) (lf 7986913395))) (node (node (lf 14027202705) (lf 6715398554930970476572) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1130531059214909452) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 9003074038853966594068) (lf 117112149942421) (lf 117112149942421)) (lf 17114603713)) (node (node (lf 118209782145171) (lf 109961766567966) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 1130533258909286422) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 12348751928) (lf 6510321741) (lf 6510321741)) (lf 3440961))) (node (node (node (lf 1613957) (lf 85771570872336) (lf 1613957) (lf 1613957)) (node (lf 3825524773) (lf 139649654702126) (lf 3825524773) (lf 3825524773)) (node (lf 12953526449) (lf 1044931880975925296) (lf 12953526449) (lf 12953526449)) (node (lf 16577781959) (lf 8781478938181588418608) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 9371657641756916432920) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971431) (lf 1572928) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 936825694213242892) (lf 59928551661581) (lf 59928551661581)) (node (lf 1103514964915290292) (lf 8707908146763358076998) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801155093) (lf 7822284264148849655836) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 891797947900542990) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164807) (lf 6789149499130388987926) (lf 135804116164807) (lf 135804116164807)) (lf 3178765)) (node (node (lf 1261038683667218452) (lf 7084333445201925619756) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 499763) (lf 16845832248) (lf 499763) (lf 499763)) (node (lf 6376054815) (lf 127556637229126) (lf 6376054815) (lf 6376054815)) (lf 3342663))) (node (node (node (lf 1368199) (lf 94567664025616) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 7896071253637961613364) (lf 11745452171) (lf 11745452171)) (node (lf 1026937276964864197) (lf 1130538758749208632) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1941613) (lf 8707800048277673082928) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 100065759117336) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288719405) (lf 116561923440716) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 82473304375316) (lf 1712209) (lf 1712209)) (lf 16577781943)) (node (node (lf 99516071190661) (lf 117658213859356) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 1130494775867523092) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 101166076067876) (lf 53332287348761) (lf 53332287348761)) (lf 3424537)) (node (node (lf 10478164980977407000588) (lf 7896026213243641315372) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1400987) (lf 16846323828) (lf 1400987) (lf 1400987)) (node (lf 15101321425) (lf 130857453863016) (lf 15101321425) (lf 15101321425)) (lf 3440993))) (node (node (node (lf 900803498022584452) (lf 7896026197850478526480) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 130303739125925) (lf 9371909858729212428340) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575462789254) (lf 1130533262130511942) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139654017663150) (lf 8560181064089500958776) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 44531361898509) (lf 7896161310237346398232) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477585) (lf 123159530176596) (lf 4362477585) (lf 4362477585)) (node (lf 123159329734800) (lf 7305658332095684329492) (lf 123159329734800) (lf 123159329734800)) (lf 135256306679992)) (node (node (lf 47832447000599) (lf 98966650126366) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 738675561106538518) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 127554489745446) (lf 1810643) (lf 1810643)) (lf 3326247)) (node (node (lf 105014031999119) (lf 117659287601196) (lf 105014031999119) (lf 105014031999119)) (node (lf 12684992669) (lf 1130533259848810532) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 7305739405685070168100) (lf 7047258149) (lf 7047258149)) (lf 3309943)))) (node (node (node (node (lf 1204363) (lf 83572547584016) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 9371810776238875213870) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 1130537658029604902) (lf 17114325167) (lf 17114325167)) (node (lf 7986864231) (lf 7674674288259443916838) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 139647641436176) (lf 42334217805837) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 139650191573046) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638012101) (lf 7231790286609372577804) (lf 15638012101) (lf 15638012101)) (node (lf 16577880243) (lf 1062957271447437380) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 6715425576528734748700) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1098963530625744908) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 107762206408726) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195139)) (node (node (lf 118209782145159) (lf 112160789856286) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 1130537656955863062) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 134152767569976) (lf 6241755165) (lf 6241755165)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 6641539514444890226704) (lf 11074183301) (lf 11074183301)) (node (lf 7046897703) (lf 9371909855430677545006) (lf 7046897703) (lf 7046897703)) (node (lf 11953940565911115726917) (lf 1130534360165761072) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1908841) (lf 882802289893998640) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 94568200896536) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 117660629778496) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 90169483231246) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826975031351) (lf 8781713137456840015942) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801122309) (lf 109961632350236) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702591025301) (lf 137998239465486) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 7674638250666331865110) (lf 122609976533143) (lf 122609976533143)) (lf 3244303)) (node (node (lf 10268893333) (lf 6715425585324827770924) (lf 10268893333) (lf 10268893333)) (node (lf 1564861) (lf 16845946950) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 13959364688) (lf 15101321375) (lf 15101321375)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 95667175669776) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 109963242962996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964839556) (lf 138001863344196) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130307833233612) (lf 1062946276331159600) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 96216999387271) (lf 7822284261949826400280) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416622097) (lf 116561923440716) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 107762072190996) (lf 53331750395921) (lf 53331750395921)) (lf 135805189939383)) (node (node (lf 117108525670533) (lf 7527046288075924013086) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 1130511268542185492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972287513) (lf 11006574628) (lf 48933972287513) (lf 48933972287513)) (lf 3490077)) (node (node (lf 103914386137229) (lf 7822284272944942678060) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 792723704772952100) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 134156391448686) (lf 942183) (lf 942183)) (lf 3539297))) (node (node (node (lf 109961364504708) (lf 7822284257551779889168) (lf 109961364504708) (lf 109961364504708)) (node (lf 103915728511117) (lf 7822284278442500816950) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964805) (lf 1130538759688732742) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976881) (lf 8781587028970692018232) (lf 7449976881) (lf 7449976881))) (node (node (lf 10035389090457605750796) (lf 139648178307096) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766673) (lf 10403020812) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 8560081965106489327636) (lf 14430150867) (lf 14430150867)) (lf 2056427)) (node (node (lf 84023517546404981246148614) (lf 7822239229252087496734) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 792718756635082774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 101166881374256) (lf 1827027) (lf 1827027)) (lf 3457327)) (node (node (lf 999903581552459926) (lf 117659287601196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 792724804284579878) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 7305793448880598712356) (lf 7852564517) (lf 7852564517)) (lf 3219847)))) (node (node (node (node (lf 2483134469) (lf 9371630615761105649680) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 112161863598126) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 882802294390292528) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 8560226090190170095654) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 85772107743256) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510351) (lf 109964048269376) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 107761535320076) (lf 13758980235) (lf 13758980235)) (node (lf 64328208916533) (lf 936857580050448454) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 14161207443) (lf 7822230220953321111580) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 16845488142) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653250196) (lf 127553416003606) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3285391)) (node (node (lf 7896026202252887867526) (lf 139648580960286) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 11007123492) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 13154058308) (lf 14832804045) (lf 14832804045)) (lf 3260741))) (node (node (node (lf 1543626759) (lf 7822131135164449013776) (lf 1543626759) (lf 1543626759)) (node (lf 7046897713) (lf 7379517383576880857140) (lf 7046897713) (lf 7046897713)) (node (lf 11953940565911115702276) (lf 1130511270958104632) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 128108541542600) (lf 7674737344151785357360) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7526974222789667537028) (lf 95667712540696) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781442908838841073806) (lf 112163608428616) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 9530179598) (lf 130306960629957) (lf 130306960629957)) (node (lf 13798732086115580952630) (lf 1107999865461997648) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 99516071190675) (lf 112160655638556) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 1107970730014720014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 8560117995003019984918) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522833)) (node (node (lf 101165338640532) (lf 98967589650476) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056381) (lf 2056280) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 134154378182736) (lf 1843297) (lf 1843297)) (lf 3277145))) (node (node (node (lf 10268844167) (lf 7084360451406527102992) (lf 10268844167) (lf 10268844167)) (node (lf 90671650296583557193433100) (lf 7822338320538517733428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1468229558448218118) (lf 1130534361507938372) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 130307430383788) (lf 8781695110963702595632) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6420178585566483398790) (lf 109961363914776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288702993) (lf 1736788) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 127553281785876) (lf 5436416017) (lf 5436416017)) (lf 16577896633)) (node (node (lf 7822122132367603810436) (lf 7084333437505344225310) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669491) (lf 85222083985428) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691760790363645214744) (lf 134151425392676) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3473695)) (node (node (lf 990895282651873420) (lf 7527172396562072010796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 1130511269615927332) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 6789149506826970382372) (lf 1990885) (lf 1990885)) (lf 3375473))) (node (node (node (lf 9597722763) (lf 109960827043856) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745223) (lf 1130534362313244752) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726417) (lf 1107986671322464312) (lf 7315726417) (lf 7315726417))) (node (node (lf 9731956877) (lf 86871887822876) (lf 9731956877) (lf 9731956877)) (node (lf 105564995960976) (lf 747682759690207244) (lf 105564995960976) (lf 105564995960976)) (node (lf 16309182611) (lf 828743701202665492) (lf 16309182611) (lf 16309182611)) (lf 14093884496544365527102)) (node (node (lf 87421443301511) (lf 7527136360068471586846) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 1130511268676403222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 11811881008) (lf 1728715) (lf 1728715)) (lf 3424567)) (node (node (lf 3557138469) (lf 7822230230848925761582) (lf 3557138469) (lf 3557138469)) (node (lf 4228309023) (lf 1130511269750145062) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 8560181053094384680996) (lf 15638241477) (lf 15638241477)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 5829855753602429288464) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 7896026214343152943150) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 91269867700262) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 9003056033251550101540) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 117657408552976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 117659958689846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 138005219033176) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657385143260282928) (lf 8560181070686570725444) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 1130512367516958732) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 8707754996888236507156) (lf 64327403610133) (lf 64327403610133)) (lf 9408965512754617893054)) (node (node (lf 118209782161559) (lf 9371810767442782191646) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 137998776336406) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956932425629850) (lf 107764488110136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935))) (node (node (node (lf 1155205) (lf 7084252365015470014480) (lf 1155205) (lf 1155205)) (node (lf 126456052375686) (lf 117659421818926) (lf 126456052375686) (lf 126456052375686)) (node (lf 1441187618913452080) (lf 1130517867491098672) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577847527) (lf 7674674293757002055728) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 7084261376612771282968) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458762415) (lf 116561118134336) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 135249326424076) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547829) (lf 1062958370959065158) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509587) (lf 100066027552796) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740181) (lf 1130500273023090702) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 6789140491931134230550) (lf 65426915254295) (lf 65426915254295)) (lf 3482023)) (node (node (lf 48929945346069) (lf 123155906297886) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 11812429872) (lf 12953526425) (lf 12953526425)) (node (lf 8523620447) (lf 135253084520516) (lf 8523620447) (lf 8523620447)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 7527046280379342618640) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 7379562419573154644020) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 1130533261190987832) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 9076689893756261417008) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 7822230218754297856024) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719405) (lf 116561655005256) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 7674638246268285353998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783959) (lf 1071984262045827160) (lf 17114783959) (lf 17114783959))) (node (node (lf 86321931657349) (lf 139648446742556) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 738675560972320788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 9076843001849941131286) (lf 48934106603593) (lf 48934106603593)) (lf 3326231)) (node (node (lf 1269907) (lf 7527091331768779194412) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 15973179502) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 16375513176) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163))) (node (node (node (lf 13490135173) (lf 7527091316375616405520) (lf 13490135173) (lf 13490135173)) (node (lf 97318390292645) (lf 139650057355316) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044231) (lf 138001997561926) (lf 127008023044231) (lf 127008023044231)) (node (lf 139654017663206) (lf 9002893914660080746552) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 783713206178758790) (lf 123155503644696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477585) (lf 1835104) (lf 4362477585) (lf 4362477585)) (node (lf 123709085524113) (lf 7305649324896429572116) (lf 123709085524113) (lf 123709085524113)) (lf 2007225)) (node (node (lf 1237015) (lf 7084360459103108497438) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 1130537656821645332) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 108862791794726) (lf 761931) (lf 761931)) (lf 3309861)) (node (node (lf 10551960982613777399830) (lf 7896125292435443646508) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 1044925283906158628) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 792723700276658212) (lf 1876069) (lf 1876069)) (lf 3211639)))) (node (node (node (node (lf 1204357) (lf 7084234350616960499728) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 7822284274044454305838) (lf 125355869642884) (lf 125355869642884)) (node (lf 12819292319) (lf 1130533259983028262) (lf 12819292319) (lf 12819292319)) (node (lf 7986815079) (lf 8560081975002093977638) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 116557896908816) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060967) (lf 9371900852629469298742) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012103) (lf 1130537662727225452) (lf 15638012103) (lf 15638012103)) (node (lf 16577896691) (lf 8707800059272789360708) (lf 16577896691) (lf 16577896691))) (node (node (lf 936845489248256140) (lf 95667980976156) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308953267) (lf 1062934733606715404) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 90170020102166) (lf 121510330671253) (lf 121510330671253)) (lf 1843393)) (node (node (lf 100615985488007) (lf 9371846796239801221150) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 1071941933532561430) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 127555697705016) (lf 6510321693) (lf 6510321693)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 9371648630159615164432) (lf 10000375941) (lf 10000375941)) (node (lf 7046750245) (lf 116559910174766) (lf 7046750245) (lf 7046750245)) (node (lf 869299194305118384) (lf 1130531061630828592) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781927) (lf 9076626843361478115376) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479126669) (lf 6641602569237720039448) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384971407) (lf 139650862661696) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 8707800028486463782924) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023543) (lf 8781695123058330501190) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 7896071240443822080028) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 1130512367651176462) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 8560036930209727168534) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 10330573028832560988180) (lf 95669054717996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499755) (lf 13154607172) (lf 499755) (lf 499755)) (node (lf 8523603999) (lf 129755660517446) (lf 8523603999) (lf 8523603999)) (lf 3391821))) (node (node (node (lf 1630343) (lf 9371720687753653223440) (lf 1630343) (lf 1630343)) (node (lf 15772016811) (lf 8265006135112823734324) (lf 15772016811) (lf 15772016811)) (node (lf 954875284611965060) (lf 1130512371275055172) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315497005) (lf 8781587024572645507120) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365067) (lf 100065759117336) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477615) (lf 1671244) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 90169885884436) (lf 53331750395977) (lf 53331750395977)) (lf 16577650871)) (node (node (lf 117108257235077) (lf 9371909845535072895004) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508503) (lf 792718756500865044) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 107763145932836) (lf 48934106505241) (lf 48934106505241)) (lf 3375389)) (node (node (lf 10478164998020038606868) (lf 100067101294636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 16510050422) (lf 2056363) (lf 2056363)) (node (lf 15101305041) (lf 135255500439656) (lf 15101305041) (lf 15101305041)) (lf 3473761))) (node (node (node (lf 109960827551876) (lf 100065222246416) (lf 109960827551876) (lf 109960827551876)) (node (lf 103915728511141) (lf 139650057355316) (lf 103915728511141) (lf 103915728511141)) (node (lf 126458200121478) (lf 1071965573368102982) (lf 126458200121478) (lf 126458200121478)) (node (lf 139654017630382) (lf 9002902921859335503928) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 44533509398543) (lf 8265096191712208519192) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329702032) (lf 6789194534027151147028) (lf 123159329702032) (lf 123159329702032)) (lf 1040507)) (node (node (lf 30238650327059) (lf 9371756724247253647390) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642742935) (lf 1130493676490096662) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 129753513033766) (lf 1810635) (lf 1810635)) (lf 3391789)) (node (node (lf 122606218043535) (lf 1409068) (lf 122606218043535) (lf 122606218043535)) (node (lf 864795044384964764) (lf 1071946881670430756) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852630117) (lf 828752497295687716) (lf 7852630117) (lf 7852630117)) (lf 3342711)))) (node (node (node (node (lf 80273610948740) (lf 7822104113566684741648) (lf 80273610948740) (lf 80273610948740)) (node (lf 3691372583) (lf 109962840309806) (lf 3691372583) (lf 3691372583)) (node (lf 17114325151) (lf 1107976778201088038) (lf 17114325151) (lf 17114325151)) (node (lf 7449927751) (lf 828753596807315494) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000833945388945089052676) (lf 5829873772398985314328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169894) (lf 109964048269376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638077641) (lf 82472767504396) (lf 15638077641) (lf 15638077641)) (node (lf 16309182643) (lf 1107993268392230980) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 7084360458003596869660) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 698139315632504846) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 108861718052886) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3219847)) (node (node (lf 6715326495144419672198) (lf 116558836432926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974297) (lf 1107970730551590934) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305045) (lf 135252279214136) (lf 15101305045) (lf 15101305045)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 7084261372214724771856) (lf 13221666949) (lf 13221666949)) (node (lf 3825606693) (lf 123156980039726) (lf 3825606693) (lf 3825606693)) (node (lf 11953868503918762827780) (lf 1130537658700693552) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 860233) (lf 8560172052492199690288) (lf 860233) (lf 860233))) (node (node (lf 112711552835717) (lf 7084333434206809341976) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458745999) (lf 9371909865326282195008) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 91268994875406) (lf 130306155323589) (lf 130306155323589)) (node (lf 13798732086116386390102) (lf 1044949469739286608) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 83418980732527781374738436) (lf 7822320292945868685340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 1130531059349127182) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 792716003695263766) (lf 135804116066455) (lf 135804116066455)) (lf 3408145)) (node (node (lf 101715094462613) (lf 7084360466799689891884) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548467) (lf 13959913552) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 127557308317776) (lf 17114587351) (lf 17114587351)) (lf 3490135))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 7822320306140008218676) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 1044942876092203076) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 1071953475720118320) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96217938927759) (lf 105563317338136) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362477615) (lf 117661435084876) (lf 4362477615) (lf 4362477615)) (node (lf 5436448785) (lf 108861583835156) (lf 5436448785) (lf 5436448785)) (lf 9372058511608756486326)) (node (node (lf 117110136348821) (lf 94568603549726) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 891797948303196180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287234073) (lf 127554355527716) (lf 53332287234073) (lf 53332287234073)) (lf 3359007)) (node (node (lf 846763051944411276) (lf 7896071249239915102252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 1130500274499485732) (lf 4362575925) (lf 4362575925)) (node (lf 1594336947366314084) (lf 135255903092846) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3309923))) (node (node (node (lf 1138699) (lf 105562780467216) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 7896071254737473241142) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259987013) (lf 138002668650576) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944145) (lf 1044936275599753272) (lf 7449944145) (lf 7449944145))) (node (node (lf 10035389090457605750796) (lf 6346391615862070296604) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105564995961004) (lf 16845471756) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 7231952420594004721684) (lf 14295916691) (lf 14295916691)) (lf 2089087)) (node (node (lf 87421443301523) (lf 100066161770526) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 1130500273559961622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 107763951239216) (lf 1827019) (lf 1827019)) (lf 3277107)) (node (node (lf 999903581552459918) (lf 9371909854331165917228) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 1130500274633703462) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 882795692824231972) (lf 6778560549) (lf 6778560549)) (lf 3416479)))) (node (node (node (node (lf 4630618117) (lf 5829873768000938803216) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427527) (lf 7822338317239982850094) (lf 127005338427527) (lf 127005338427527)) (node (lf 11806208975238779568176) (lf 1130511270421233712) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 1044926379995103270) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 85772107743256) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015240155303) (lf 112163071557696) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772246155) (lf 114358605185036) (lf 15772246155) (lf 15772246155)) (node (lf 13724904574675183108148) (lf 8707800060372300988486) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161436819) (lf 7896017197248293535772) (lf 14161436819) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 738675560569667598) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 129752439291926) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 7896026205551489900678) (lf 116558836432926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 11006861348) (lf 12416639129) (lf 12416639129)) (node (lf 14832803997) (lf 127556503011396) (lf 14832803997) (lf 14832803997)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 86871082516496) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 7822239241346715402292) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 1130512370469748792) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 891809489148756016) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 6715425574329711493144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 117661166649416) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 130851414065166) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783987) (lf 8707908152260916215888) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108257235091) (lf 112160655638556) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 1130538755930636302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 7674737329858134196246) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195157)) (node (node (lf 237595) (lf 7822230229749414133804) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 15570526312) (lf 1564851) (lf 1564851)) (node (lf 53332690018385) (lf 135253889826896) (lf 53332690018385) (lf 53332690018385)) (lf 3293529))) (node (node (node (lf 13490069639) (lf 98965710602256) (lf 13490069639) (lf 13490069639)) (node (lf 90673421238059478307651620) (lf 112162266251316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504451858438) (lf 1130537660042870852) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1957999) (lf 8781713125362212110384) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 112160387203096) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 401453) (lf 139652204838996) (lf 401453) (lf 401453)) (node (lf 6510223377) (lf 129752305074196) (lf 6510223377) (lf 6510223377)) (lf 2023657)) (node (node (lf 7822230220957885309074) (lf 7379481342685233922078) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091751) (lf 1044920335634071572) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792317210438467608) (lf 135250937036836) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3490079)) (node (node (lf 8117414155484147122316) (lf 7896107278036934131756) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 891802896575283236) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 7305658340891777351716) (lf 1925351) (lf 1925351)) (lf 3457393))) (node (node (node (lf 11476770955) (lf 7822320286348798918672) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 109963377180726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852101) (lf 127553751547992) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315726385) (lf 8781695115361749106744) (lf 7315726385) (lf 7315726385))) (node (node (lf 97316511015053) (lf 86871887822876) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995944592) (lf 1130494775330652172) (lf 105564995944592) (lf 105564995944592)) (node (lf 1089988771796639890) (lf 8560117993903508357140) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 115457101795695841518534718)) (node (node (lf 100615985504407) (lf 105563719991326) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 891797948437413910) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 127555160834096) (lf 2056403) (lf 2056403)) (lf 3359035)) (node (node (lf 29140078338053) (lf 7896017207143898185774) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341879) (lf 891803996086911014) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 1044925280483475492) (lf 15638241445) (lf 15638241445)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p32422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aea193c32f064e0f4a81ac7990a0a1fd43dd8560a0670a847c0503186b60f4a80bd0170f5540be25f84508a5b14b42c3502d8c2e1172815c4870c7940a63e387ec8cb3190432c436586ca089a7bac6410cd506de0db8f74a04f187c33550258e02039235ec73b0eb11ae612783d28bab1af42ea86b8a04718947c150218c32148c22f501f882e40762dd81f4a0371a3435d501984ea09a41e950178f8e1daa80ac5770981404e2f98503087515062448fb08a7f14fc2ba85409eb7016c7ad501189ea14f2807c5050875403630c852908bd402e0258070a01318b41bdc04f08d90de61bc83bf06f51fa601380fd1fbd1cd63f48734a00f002c0cc50058bc20a84801c05304491d163ed8744868f01542354343868e0edc1a1500183821bbc2d384050df63b840f34fff8b2e3ff62d885d09e77016c79d4ffb830216e429e4ff994a23fde1eb83d91385067e013806b002202fa0cdc19f0026066a7fac03104153fce1fb85a91f2d334e1c88383071a232a666cccd19b636340d28d1a999b3fcc66981a919993fce0d581a71a253fc608a815a9fdf165c2e8465d802a028c77a465b8cba176c32d4fed89c2166426547718fc21dc27f5c60b04251436286858686c301f405d41f787760ed42da81f686bb0d841ae83d29fd310341b94fe7822a06627f2c5d90bb619a2778c2990dde3bc27f1c6031e4d3f8608a81609fbf01f405f4fdd8af20f4a7edce4d1c9e19c47254fd782863f5a258c40909613f662cb859908a91e1640283b30f2a1e123f8c3570ffe1df63f8877c9faf167c21341dd838607727eac5b50ba13f4e03e80bc8fc71e943fa87e29fa301f406f4fcf864e056a7e6c7010ccd3f2e12480169f9310242174fc78c3a1172382c2a70e0a19a27e2c04708bd1f963ed87e49f870c1c1e94fc1806e05727dfc62b0bc93ef63158fbb809a08927dcc70301c93ede009801501bd3ed612382b89f67312c18b8b669f6300b42294f359e6a080a7d7c3f5083d3eb61ed8420992b00740128c948f471fcc3d14fab9f563eb46b6822b1aad3eb611c82331a913eae6a58d7f045e35827d4c5730b0a130a7d3c04b00d93e962f5848108713e8e335824707a5324e64980f101d632ea649cc9301de327a7d0c11502b93e7e0fa841708260392061c1810b7207e2060c0c1001a030a337c40f0cdd3e5e7cb85c49f3b167421f84c29f3707041fe816903cd3e662e38f978846159e3e887d30f2107d60e281f48963091c17782be895f12bc2b384b09f2b162c2a885c082cb14ac392875a82bf057c0078164866700ac304807586660842039c075001601ca7c9c04b00e51c5e01b844e8e2b002438b87148943191c2504f918b8e1bf47c7cedf0f913c6e1778f1a9f1b1f343a6c7f10e993e2e0008f669f1310543834f878bfe18f27c2c63104493e0e1b182269f0318941124f7f861e0f4a7bec59d098d3dee35486ec9ef3188c2364f77860e0dd23dec01503311c7638e87bd0ab93d460e18f509eeb04540ce47078de21c1a7b9c2730cb13dc601c80169edf13d42c3473f8c0612f422a4007800e000439f4b3996762ce42c34f6d8c1600e4228479f8f8e1e7a39fc1390e7e15723b1c7f50ec5122e2458f6b8c4611aa3b4c11707a51c8e3918768810f07240434f69853e0a6c1e94f678aba3cbc21d4f658fb61ef27b1c08501bd3d462c383bd03bd1d8619586090d221ab2395c7610b8e1cac3ea47579ea21d5a7b0c65f057d3d7e32086669ebb1bc4114862b0c5e1c1a7adc63108d53d6631782269eaf04540cb4f5589c21742769c59b1da53d4e1f681da9ea31fec3e44f4f82aa050c00b4f4d827e053c00b41db8b3e076a7a5c59d0a293d26316846e9e8f18c42374f3983863ce27a2c63104513d0e2cc84e109853d0627a851a9e7f1e6c398c7e90e613cde0e18f368e831f6c3a04f2d8b32130a39fcf2d0e7d3cf63fa87989e7718c411347b38ff61eca3dbc73b0f951dbe3fb876e8f6b1f4c3db47258e4a1ed279cc5a11e6f0f9c0ee4f358f3e1f1c3b34f3387ca3c4a798c55d1e5f1e64796c7f50f753b562d08ed49e5707140e480de9e531fe4793c6410cad3c963ee86869e47189c3334f219b9619d46e64f1f848e0aea78ec5e10bc6199a3fcc5d90bb6199a3eec7f90ff61f723efc15908961472393c7270fbd3c6e1f2842e9e330e8476e4f17878e0b0a78ac0b503b93c4e12382849e2312742c34f0f80923c36037800d01bd3c2e393873901ed1d463c5873b8fee1d42394c7290e753c2606d81f69e0f1e2c3bcc7f70ef13c16279852a9e0702dc10282869e030bb42114eff860e3bf612383e907a53bee09181ae9df30fac0a484269def0fa417e82849deb07740ec83eb02c119be0e2817f03e919b6303845281cb19b42ef866e81c7038c00880e49de7201420f87938e561e4a778c6fd10021dd63f087748ee71fec3b94eef822a005a776c1c503ed3bae27a85169dd3012406f4ee783820bb41fb842303d23b963c48ee38ff61d5a770c8030ebf1f4c3af4edf8ff61fe276ec3e3085d3b6e1f482809db3108c76bc7f90ff61e2276ac1c301723b4e1f681dc8eab1ca43aa4ed181ee1cde3a887f70e6d076e0e1814b03b5109e0e181da884b109c1d584249d9f06fc2c783db039d172e0e085a907ee079a2e4c49b0981158e2e585630b913b361c483f30849) (ReplayFast.packedGroup 6 0x1f7c2388d51211a343c7e387a90f061d023a2c73b1d9d1d0637086e71abe406c6ae40cb80961f6483a8d511f8e1e943d38735007e326403c80cb03c206647f381111e2a333a399c3b903b916fe3ef81b9037600fc2388d51199e42346878fc70f521d1482383530dc2357a03dcd49196a15a46aa804f1aa616fc03d87d920ea355c01f8c9900f23e9400f84a90f2e1e6c3998731019a02641458253085a0bda290c3350a2504de035800f033206742078eed110e20542da854d111101ee3ef81b90376355c01f81a308e2354c29080891a1e2e7c5cd8ccf00461e5428281130f2e1e7438987411eca01ec09b452188e2354c6878c990a42333a2dfc7df0912353a2b4d0c11aad14860118079095242fa09bd051026e15842ae83df0b1e07442df85210ad21d3a860c2351a9940d681a8794a17f044c28287130f2e10da85ec62908dd42ee2cb8514a1731e5c3d18fc6a16f105c85ac5bb1dd942ce2cc84c0a163333c6a681ab1aa942be0a281209f4b007c7d2501b86a6406a856c5f308751c6638c80cca15700b4854c5fd08a1429e0778d4aa14b184c30e8dfca1470f9c21350a1881607c284fc7a91eca157a84ec3090241426e513817314054266026806e9be318ac11380171bbb0c3409047f78fee37c46ee82331bc91c6639a8718a12f167484ac5150afa130a849c5770ba1424602687f4a11f0e7c1bc47eb8b6a07ca3efcf790fbe1fac55f908d9aa235542928d0ea11714443364f79809e11a2784c04f1ef11f7e3ef804f1e1142262dd81f88fbf1f7c7bc8f099e12354a3efcd532112013c3ef50899aa611a43ef5087893a021a83bcbdf17c2161a6fac4a908711fae6fa804b20ee003c0ce8199081e1fac013802d211142162fc863c9beb1fac83b8027210a354a3f5c04b1bea3de483b802d0fd6354a6fad087009641dc007819d0332103c6a9802d004e37d4844cd531dda15ac2bb84c31576353c2548c98a10f354c83b802d004e37d4842c06310fa41d665a80ed193137d6025846920ea37f42408df4a0ef012c83b807103723532702c6830cf6381283bcd5320ee012c2348d55196a3c246a88041157e148c6af862100de3d640748d491f8e08c43d38d4b0e6a041c64c8079019a0a2c1498d5b207a1f4a83bc04b08d21f7c6aa8d511aae2afc29182351abe3d646a44fa589523e9283ac47b08e637e219cc3390a25419600d8505095210da7e7c60308a13c5600d87149e13355423c8d509deb187c31e87090ff137ee04d80169bef04547f3819d1bc7103c6edc5b51dd91fee2cd81d88fbf1f7c6fd847b1bfd1fde3fb8de90462378a3fbc235047a376a3fac2a30fe718ac11247eb8fd637ec2398df68fd711fc23c8df48fc31d0400447df890a11e46fe446d8c6211b23a1c1a70e851f6e0e18ef48fb3009c83b47d7809241d23e9c61f0c791f4608b8fce8f8f16743ef41cf837e073a0f1c1c103c507a60e081e88f8b168478a41d1837e07420e9c1bf03a507360df81cc83d707040f541e78382079a0f2c1c103c91f0e2098f088dff1bbc37f46fb8dde1bea37cc6ef0df11bf637786fc8f2b120c832473d8f2a1cf23c3c7d30fa11c863c387208e3f1f1c38f47ab8f8e1eaa39cc7e10e711dde3fb87768e371fdc38d47af8fee1eba2b4c7fb0ad11dee3fd877a860b1f6c18247838fb61faa397c7f50e5d1c4e3f987128baf1f642eb47818fae175a2b4c7c30ad11dde3e2856887671e0c1d9471b8f020eca182c7770609002638d80088e331c6400447138e26002238fc71f00111c863908008a07f070c81f502d808240b2841c59b1fa93f1e0238fc6992b008464a40c3838a030a78dc4091e353e0e02b8f82a10318947c34ed383863b4a090c1c702411a66379869883af070c0eb41d9838607620efc1c303bd192e37a864a83e707140f941f9838a07e20f8c1c503e13d6602b8f58a0b318b482c502380ae408a819c05320653d1602d8f44998701040238cc2a0ff12e4228507d878e0f041ba507b89ea14e283cc177002d41de083806a9f27033c00b428983723e4a141c28307720a2283ac10100d541ce027846ea0cb008c832506f809e40a6314846a9f7b180c8144eff881a3bfa159c04d1f7a18ac15682b320dd41c602683648edb1e1c3b6506f844e0d641e9506d8b6e3e22835c04d00e141a6035800d01c13d661b88f58a0cf1c543d247c18f8205d2111c62f044519762d0865c8f631f2c3fb87b0a0cb17ac80750638ea210727a3c27905fd143e02d8f468a1b143c28650618a4a117a82fc3631e754176040858686cb18bc1b24fcd8c823f32321c6430b0d416e3208654a08f044c0d381748a6706ec823452d8a6614b282cc0590a6e11b282bc59d0a2d41563119053809e11aa7c8c5a71f211cce3f987328eff1fec3bf83b2a0a3044c0d38505004604e2827c0b902b94136820902c8e8f1e1c3a346598bf21962825c5e30cd54126311848f08d51fb636783788f7f06d4038451d805201aa28cc5190ada14723ccc505004615743dd87bf0fea1f1c3cc87ed0876174c35d47c18e8e1e1c3e05047805201c2822c6cf0a7d410e149845d88ba410606687350f4d40fe2cf81d8a07b176c335503b8afa15dc29c5039878e0ae281bc3b9057140be2038373076e10ba3a1c0230a0a044c21d81750f2e1fcc3a15029806640ba197c7ab2052)) (q (ReplayFast.packedGroup 6 0x1d5c2b140f78ac603dc39ec73d0fa946be05a81dea35b15f42bb853ca35707a4132c7570b89098613283af04c146a61f0808b03a1469e2f186ac8583182410942bd85820f0415e51a5829640fa8c7c3eb231d46563699194a34741f415d51a18b363be28cfc0af03b1467627d8120a337014c11051998482085c14b51978cc2464a8cac18706ed464e20285af0df9464620482f3085d463e0a481d6a31b134c792518b8c0a083a8c3c409230d1a4e08c869309fd452e166914a9ec303147b05189815e3ce28c3c2f31e31461612082cd04c5460e370853ea303086c7f4517f87f21bea8bec38d1f5d333e2038cce8a571ed4295515987da02b40eb813b028e44ac2b7805d002e3f2c8ac8101010d45ee27285990ba145d60549174a2f30e34174841ea2ef198437e5175813a005a8b9c49d098e45c6261916f8c06114a8b6c1510a2d45ae2cd8ed3084e00bc050813b002d45a63be875aa2cf166c213515f87da457a8b2cedf0df9458e2d985d0a2c313dc090515f8b3644aa8aec3a7085d456605681d722b20a128add15704fd456613f814722af1814108515589ea14ea8a9c0ad03ad454684984c6a29f05441a0514d80a6005a8a5c6611e49449e2ee9126a2930cc401a8210a25f043c13f8049225d3c9679286fc8197189c0655147880e0e7421751458b6a19ba1d9c303042e0ecc3ba8296a27b1bbc35a8303227944ce2099132a287101437d8ee103d1450609481cea27f055c2134e978866151c74b513d8f0a1bfa89dc409057d44e635a86faa26f15d428951358266074a899c0d71bb544c63fc87d2a25f00ac03847b58f6a200a896c62d20a544ae05681dca25309fc1258654a24f178c32a4edd880e0e5476e5125806a082a0f5c40503d61bec891c1670d5e0dda890c5ff0419447e2cd81dca23b0164234511b8a0a15847b280230f3a403a88cc1b51fcd3d9e0d5850500463d9a88bc5ff222b00ac10751139e12123c0c380709e13123c784511180a23bba887c117062537ae0298deaa21b015481450ad8a1242b23f9c0530fe5412e2f0904aa21700c410751098c120832883c42907a540ae2fe902aa1f3182c87c50f7806a43da882c5b91dd9440e3488312a203089477f8226a1ff00d4304833b042143f6019844e8a6b14d423744a18c1600e422a408181021282324c64904a143ee08a833102c143e601c8452a0ff17f4248907ea19700e4865508b806e422a83fc03320fd43de2ff8331042143d602c8f6aa1e717dc21c4df58bee37d2878c49b0c9543be311863ca1db0c1c1bb50eb84ce0f4a7e3c4731f8d43a63048210a1cf0c1c2068376a1cb15ac29e50e38bb211aa870c3e91e25437e05884c4a1bb05ec09050db809606e403850d98056013486550d78bfe083a86ac5750ba1434e025806aa1a31aa428c50cf836a01aa866c04b00dd432e31285ff2193089c11282111dfe083a863c60b042143161f2842f21870f0414250c1892e18f285fc02d092601ba858c60b041d429e138820ea14b32d4292871d8e3a1ea2833c11300f2006c833509f809606e40355067a0ce32d283ac02b0415419639087ad08c14186026806aa0a3013c247806ea08f013c824501b805a12540374f15809201aa6fbc14909970fac2d08426898b13142b784ca9bd70ad4114c62b0451343e08a8f931fcd1fce15a87f2996b01148304003800632d2667c39b085d2e7e2928d2695c30104816829120811fd634186771bd51f7e183833c8e2b18bc11245d3849e1792288c121002d000e0018d5480f7144422a40038e2a01046a9845700f601343ef84711e2a10c424c8625044a089c14583490fea174c83890231abe423481080030f523d942ac8503173d1fd638a84570fbe3c5403d8d53009a11c485390750fea1f646ad81a3205a1ea48328f65199e06d484684df0abd174e3ef807b0e2a115c6a9804d1e2a10c424c804108e237dc2e98d4d0a4615a40d181a921622b846874df7809a18941138349044a0a2c23880030ba71b7c6af40038082186481085230f4a1e9c3d48f3d0e6a1e0c06686bb0006174c269843895c337dc5704f159e2a1f7c6a784951aad3c5603d804d1aa61a0c33b8f149e7f177c32a4f159ab61fd46a548198c9201fc12847159aa2143c03dccb51a92354c03d90a70e2a1f7c2388819092a352c6a78d5500823f1c14687a70e6a033400187a51e7a404c1188d4d173f1ba46ae4819903208cc6ab481980f6352a3a0c5f100f2007c12c80991e7e10e238ac7df173e01ec6a98d4b0d06355a09bc5251a49025e027806a80f732d46a4807b1e2a35546a987df007e11c47e387a91eca406c82887a50e5e3cf42478741026e01940838c99208e01e400f84a9012e1c5421b81cb022214040ae4741a0ea009c3ec80130096343c84684df0abe15640d481a70a02140c6a68ccf02c20cd46ae41378fbe406c828861d091e04dc3a08d0f211a35340d48818a0a311c46aa8fc70f523d943d28f3d20a141963d48f650f4a3cf401185050ac2135421b5051834641940da8d0f0a4a15742819050a0cb333c011901320a31b946ae5047999e419464c501b892a353a09bc04b026d3c563ef807b173f123c6a84b9b88220f4a03dc07b1aa916fe21682fe80f701ec65a4569a042148c84f40cb9e3a1b5a03dcd4900f642942b48d530fbe11c42df80cb0e83) (ReplayFast.packedGroup 6 0x13457c83cd07862d5c58782c305f209e45db804f009a2fbc57a80ed16352c86027804d0a421f5c57c8b4f020e2c845abcb9d164b2e8c1178bbe964303a45878bbb176e2ecc23c8bee8a432be45a78b2123a60124026804f16ae2c940b3857b0b0214ec2908b4b0456000a592cb0f009e013402486e316492c8657c8b4f23aa059c1e6857b07861604024804d009e0ae45ab8b0f0dc6150c0018b2504562c845ff8b5f182d2c962bd81670b02150c1e183cd05722c946108bf5186630e41498b5f8a52289a5abcc0b185a2d5c5fa4af9969e1814199821117f6083c198827d08ba013457c8b0116252c7e2b985810a2e1282580c5730b02125428b916e95f309f422e804907860f3402682b915f22c0458f8b0f16be2c8402f8854963f2c7c22e4b018b0a15cc261845d009e2be46128b01183a3e146104b5f879a0eec8978072969f2d3c084810d08ba01343758b1291db2d0c4768bae969f27940b3857b0ae61604039806b08e2125c246803b0092013429d85210a2a2d2c5a3860517f6083c13e8b4f18ae2d7c63488ed18fd2d3e3098233164a2c046148c2120ce2d3a5a3c5810ae614542bd81670a762d1c5ed8bdf11da2f8c1178c7e97bf31a41178bde97b72f6c1178c56968f2d7c1178b4697f709cc8c54b4b8b0215cc28a857b02ce14ec6038bff17f62d2c476c5250a0a069c47651d785860be283bc109004e01ba821c2a901c5409e2c281c30ae6072406080bb006613027c2c4a908e6220402f8aba80eb01d41088cc38662145a63cc5af03d1300e772842097df2c6c57a8bb3178e2e8c03c86170082410a5f5c05b1f092f9e3c5841c97a71dc43c748499052212404a8880965704ac5124b1f809a2c4e5d38bbf04662e8a587c61f23b52c162fc87d28fc30d4c50341398fc204e257cc45d174e2bd4075804916352796301802d09262c3a22ed1d308ba2e9c11c802b173924165828bae88bb2efc22e8ba713ca0f341dd83c30bf2125c31e861f0c4a474c15d802b17d609fc59083cd07860aec16f89ae88bb27942c2857323aa130c22e890515f22c2c63c4af9838e07248f08905174e277611c8d52920b2e9c34189e50b0a15cc8ea84c308ba2c2c5d38af9079a071c1dd81c918ae12a400f8017005600a413f8be716be09542fb890513ba11fc63f4b0b8c822c2257cc45d13ca19042c2857323aa130c57c8b0b161317e432a4af98d062e9a22ecbb7038e07248f08ba708ba2c248ea83cd077609fc2c285730986278c58984a915f208e45854b1398ae08e45ed4b09a3be2c2458f8b0b0cee2c4a58fc2550cf62fba584cb0904aa354a57ec625210911761e683c308ba189411282bf038e07240e280df15fa019400b4afd88ba18948eb4af3973a08dc5d548478c82409a22ecba708ba477c8ea884708e2302c2c2857b0ae616047b58af2908f2e9c42383cd08ba0eec8ef827f0b0a15ec2b985810986302c57e848f15e72bcc5ff4afd981616142bd85730b023dac6018af3845641da423d1df108e2e9a22ed1df174e1174423cafd04562be222ec3c3079a2bcc15c85850776477c13f8bb7174e15cc8f191d509862cac25491d308ba09544ee8065108d11760788bd319862c7c30e8079051a11728eac1c7039247528f1c1c7039211cc59591d5805a005a595cbdb16562fec12a828d135d2bce8ef8ba723aa302c4f283bb079a477c13f85f915e619647d484950c7947561e683c323a947860158016a3bf00ac8e9472f8e5e02628eec27f0cb5476e2fc83c90b0219042f286e90dc61a628ebd08513c9300e6018bfb17a612a412a89dca057188c81551d58576476a8d5c5050e393f361cc83409e5717e432b4c518c3e199a570c07901d62b825eac6271f992d7601b8ff096b719047df4b57845e2f52290c1c7038615cc2c0815d0a42056a59cc603161d2c5e102827e961f12dc2284af3879a0f0c0e481c50c3e189415d80e68f57189431e476b8ed61eac23049e593ca2e9a482c43108e2241479a8438908f03c4254884693cb2f0c8e983bb079a0a142c285730b022ce45798259005a00a42648515161e01944f28b1718a2475c0788846962f125c8ea49e584b212b44f2884723ba03ac0788b171e562d6a587c5810ae600b401485150b0a13245798259235612b44f291dd16ba2c3c8148b56a3bb14145dd51ab805a2eba58ac07901d60262587c5850ae610c423a84c913b92c165d98477177d2bce016802b00522c3c33f8b0b0dca2bcc57c8b05077615cc1e48581162a0d1428d91aaa3ab19fc62b4905838624142b98581026614544f251d18bfa18f23a0c4ad0e8146ae284831d137d30462d491aa97d707240e291d4967319d45e34b0f967247445874b3984aa09645f54b2196420a441468c10964316142bd85730b022c841478b38a3b707240e280e6a3b30fdc21051d7a3ae12ac2538b04a3af2c242568c509817302c11c823317a5302e5f3822b18153cae0818f2aa3ab040c06e51d3838e072400b51d184ae2be238ec5230e3a40828e7c09503a1473630186010a25472e37a86470b0d47262c79140a1a3056486841918316064400b51c789ea14528e2c2dd01f5470e20785b9032607d28e0c58f235146fe207817f03e146f62dc818103e546ee2dc818103e946e6207818f03e146de2c791a90f6e17128dac58f235246ce3db85c6a363))) (q (q (ReplayFast.packedGroup 6 0x463c90bceed00fa45b290ac5bb0cdd484e1e98eed010645b2908c14102a6005a907c751084548367728422a4173b940f45209832207d285ac49d22d93d767ae8053216940f62ec903ca09f00bc82752078c56481602b8224a407194c81a5201878e0ee419f51ff81b2005a8fec13d002d47ee1858698a3f347c432b51f7867e0d0401a820ea0db1b1c83651f58612005a8f9c653040e18ec3539034a3e318042fc86eca3df1a9c37651ed9dfa0c2c2f251eb8b42077a8f4c151201d479e0a080168e531ca43c842518936127412851e59b6e354c1178d68a3bf109c8ef81dca3c7174c1e950d78062435a8f0c053044d477e01780bea3b70774213802f1fbd474e3a884249927324c64d8d7b01da32e28e7c30b07a546ae06381e8a32b3f341a2518b87a6092c2f2517798063e6a8b6c1f51dda0144070516b9dca1072875c3e9064a43aa8acc03308a9453600a819ca0e741cc24c514b809a08828a1c32507a545062dd84170e0d44fe0ab81dea27319942f2512f8d52403a895c325050d2e8e2cf8ba2a1e3092c87851198f261082879c5ad03d143be1fb81e8a163103c1e950ad8496192a853c031214d301e1f58c06a15705cc2d681e6a13715f4260508982a21462826c157201d40d6220860ca01f10fc28c500d872610927f5c5e50d8608741ba4fcd878e0a1a361c6c30d9a17927c8c3eb084d3e1604791c49beb100c8a54c7f96f64562639c6ef1f211eae24b87aa98df01048264c69890640d232ec00d0cb92e763548b9c98cb100c8bb4b418b4a2d0262bc41123291d060758740987316bc8a14c3387be4502616c01d1be930a6011900e984b0f845df4b978b5e2e5a5c9c3ff17252c660278b18984300948794c1d804642b229ac6290a69305e025911898170fb48954c078b3e44fa5ffc04520192fd62058dda8f8b070c3e247c3838a1f0a5f7c3e703b501ee303807a97c700e48584bdf892a42aa236c05b08d92f6e01c8fea978f10147718edf178d2f2e20591ba978f16bc5cb81e70d5e059c29e4bc38b1a134c2e34bbf8b2a473a5d5c59508421d448e74ba79eda3ef413f4ba3884e077403e8f4e82ab05540ef4b9d860e055c7e64b97880a1bea5c9c5ab22712e3e2c991a8971316bc7718edf03ce0d3c37d4b1b8b2a2c6a5c2c5a70b892dfe1f6916a96f702b48c74b75815e46925b8c6c906ed2db62d2858f0b8905960b281e696d30e1c2124b5f87d6076a09cc079003604e25abc5ad02d6079a5a7c54d0ac52d2e2d486ef0b8e3e443e4865f1dc612c406281e8968f17145a1cf8f0df52d062a28f04967b15ac2ba8b398d5245b2599c17f081e0dca596c2bb057e01f48a64b25806e14348b74b218b42077258dc08d03a112f620b9088896b12d425e85869633123483b4b138c0a09ec107407b806e01ea587c04b022a06d40ce4799838e07243cc4b018b7a1c4257cc05101cd2bd6312847121092bce1a98a0291db124459c47998062005a3b3c5eb08711b6e1cc83a5033509f6018827c8b0b177c32b43c980722fea1e1c01917850d960c381bc84fb181413e820e80332bcc3b380190096071c0e283651eb2189484891d5179e089c8428bc7175e18541a48471091e16145dd8bb30332446429181a30f322d0a00cc76715e623b400c83c306cb0d945d143c38f3e00a40e383bb03860f0c2b983c90b02013431291d5044e0ddc36d833f0a26058a476c0190ece2da41b28ba3009a18948ea9085091e06f44764af386ca2e8c0268019174e477c579436580322eac118822d06c9241624c806e8ecf00645d58bbf047608f41b2cb9d0f3e2e9a00cc57b0b0200640d181bb03721d9c57a836523aa14f457c8b0108da24145b48bb317762d0c5d78bcf008a46aa580c1c70392019c00b4af98c4a0e7c11346dd8dba14f257ac6eb15e91d9e00c81b900920134027876715eb2c4c592879f17391d9e2bd85810a760f341e183c9161e1b8c161837d0ece2e8c57a8b2d18e631bc632829306a6149c5034af5978e07144778b33167a14941a98a8691df0a4c3ebd09b12c11d9e2bd83cd07860b0c2c0853b170a2c645b88b7f171e2e5c2918293144d00661e683c30ae6160400c87670fae002c024804d00960ae45b88b75163208cc115828d17122db487b833316022d045c9851b16f6142451247d78ece117401391d28ecf1e7c00c81c7038a2da40258199032e0d9c1b18b9d0ece2c923cfc02b17f51d9e2bd85810b0a231c29c45858af61604290c48f0a710066290800b003200b40158027005211743eb85e30bb6177c2c2825315ea2e745d785f711de2edc2548af904061d9c3cf90f31f4a11c431e8bbe95f32d0c2b98581062a0c745e585150d5916162c285208faf14843eb85858b0a00b42b980270052002c22e88ef0986196a477c10d15f201ca463c5f921dd1f5e29087d700e6009c014802b005a231c5a18baf0ae6160428a88ed1776123428281a7176e205c26f88ee918f2d0c5d78b9d0b0a0eec2b983c90b023d0c32a8601068a146c5e5831d0a12231c0d38bba95f31234476c57b0b02059c29d85730a2a2ecc4768bba8faf1484005802708ba00b42c28573021a019417a82f109861f5c2ec86548faf1484014802b005a002c0b383bb07860f2411290850caa18041a283a906fa1b3c8048b47169514868e98b2100e611c429087d7169e) (ReplayFast.packedGroup 6 0x130206ec0dd254944d6059814703ad0db61b69134a573012495c80dea577003495d5365837207d29b1c00d0016037a9b0d30124c94d7e015806a81bb005400980dca26b046c34ac69506253c1e18183fd1e0d164e1ef859322694d7630086aca69b16840a3934c9de73bcc5c9514f8d52453a89ec24122794d6e0b987f0a41316e490440b987da02e20f1c16903c5493e927831282ab167c1f680b302a94d66046929316351bfe1ff86fea6af16e48085317881a4c5a956d2ad03cd4d560fe8d4aa6a708741bc535189da354a599cb33054246fa1d9c66104820eca9a7c78925654d3605a81d8a6970f5c21153498d8213e429c50b58aee42d29a3c24107ba1c6a9a2c12306454d0e3fc905aa3a70e3c8e98c32a6830e048b553358b3a132499a84c6a67f181432a533d9b02360c3388d7ea677005400980e0a6731b1c80853378d921c1a99ac43f09dd4cce3699010a66300bc0ad532f8d2e13ec189532d861e0dd291dc3f924754cae246806c89fb13f434c53298a2a145c35284509d2f1ad474b40bd802a003c05e53279dc63b7c7b046ff8b561bfa921c3db24850c86181838106414c961c7929518654576205915ca647009c05e529d861a0dda927cf1d05854616208924e977f188c2f2477b881e4a723a9d1850ea62efa1aacee52155078e1fe877b1dc60d540f18215018a0ae2324c3d3055f0abc324513d87f619842d5913c852f085414b502f82fe40ba3f8c3ff0d6a1fc45c95003a37e05fc8018b32a64309fc98fc60526314c7610d82b8a63717fc10853198056084298bcee31dbe448c1e38f60a62b1b3c0c393138fda2fac29f53118bfe0a0a987d1810afa3e72986c4ef1aa54c2e35286a122714c261ef85930266073a983c3f308413d862028f60a60b00a40ad50ab87fa42aa8b4c1770625431e01c90c69e0f05cc2d6835722d2079a190c41d1e0e0c82981c04901c14c06007801300d54bfe35285e4a5fb123429d528da51a363a97dc57709854be6018802f06794aa6954878884bf0f6412f51398cc644e297bc00b02b94bd61a08035067d4bce15f82bb00a63f42978c011001602fa977c5af080a079a5c4c40517114bb6013909898f3101463c52eb87461c42973c41325cd4ba61f592e2a5cf49e406d804b03e14b9696a802b06794b8e0a4910b231d4b86027806ea5bf09340519086a5bb17fc2fd8342a5b7197c06282bca5b313d48c0c43f1e95063e0c79180a5af180432b420982a608241a1523ba4761bf2342c7270d094b5619e92b1041d4b4e0248fd0a5a3181432b46ff8d6a1bfa967c3070d4e1a8c7f546b98dea1ae2966c4f52597167421f8512a593063c0c48016a58f4b0402b82b8a58b1674775435187fe16bc5cb835103cd473e37991cea58700bc0188342a5830afc15c92bf8c56089a7b7c59d1edd4af620b9216a577002c07052b9801a01aa324c0830c914ade9398027002202ea8d7c5a107d646ba95ac4fb0b0d4ace1ec84228eb71d6c3a681aea3cf301c1f581c30b4237dc3e2865d23ce3e42929c40f24a5055e354859f02ad442e958910b0679448e2d784051dc63b7c89152b1867a18241a050b1860e42c20abc1571dd54abe19f860523ed4ab63ad874d0359094612883d2a55700a40ae52a99dbe2e5a131c75304c54a9e1fc8422a54b01440cb425d84820972951c4030cc20a62950c40b1dd94a7e26e80faa53b16e40c981f88eab1d54401529b8476383a801d00306ed4a66940871506ed4a5e2bf85710a294a563a8842082cb16b40b252938e6e03ea947c593251d4966939802724b14a462c983db251f04ac0e7528d845e358a945c049009a0ae2944c18323014a1e1f4820524c54a163158668839b02340e652838aee028404351fb89f21b0435191faa46b10142d7923523253b862028ee0a5030c1c1b9527f88663a3293ec1f500a23bb293dc3e902a602cc0eb527980d649cc01481d6a4ef15d40fa52759ac232e41498d82a4e7009c03552718096065a801c62f200549be3af8803172d49b62d68405172605cc91a51ab880246aa935c32907a549a602490689a9308ec6a45267860e1b241ba526580960672931c02704fd3b8612382b91e3e031432f8ee118f149860268714a42716ec909525f857e0ae4315925d809a089a92dce571ca619c472a5259802202f2114c04d0451495e0148342a35719848d58ee19dc2464a8f6c41523d949562d58c649e0b152478252538d9e064c1bb513f8b3e44fa111c2231e8a088402b853ea4970c1c9138eff0de6492a928c309022a0cf2927c6d30e0d49363578b96a4970c1c77f840d0dea3faa924c1810379491e35481510685491631386d69f9b0fa47e6833ca3db199433191eca487483c58d52418c5e45027aec4170b763d72768c08d1da148fe1e08286a47b0f6c58d523ba232201291ccf3b0a7d48de0c284650a7d48d677081e6a2472e5c89181e6a46715b42be84c8a4631cec170922f8f16108a7b0d1931ec231e2916c16706ed48ae2c48ef8a4531bd412583d2a44f0fa410386a7067d46ae2d791aa8e531ca407c507982fa41e28f5c04900dd02e605c91eaa44b081c35383429e173c2c3ae522382ee4582866d0cd0379488620081e8a43f071c1848efca43b18ec8f751ff81b647fa90dc205029a0d0a8d7c153235d1dc6063840121e51d4e3b88752a433)) (q (ReplayFast.packedGroup 6 0x1e7c0868107098e3db462acc552892319c2398c76a89311fc23a8c6298ab313c629847918a9321623885830ae24e345b08c850f3e043408384c71eda5122642c4710056013c038938d079e160c6428b190206021c00b945f21ba3de2a2fc3cf077a082c1088605050932166428bb116c25104314945318f951762c1857107925074263545ba5a2307a642cb6128b611c424184810de61bd42f28629271a31dc642810d0cf230aaa2dc47121c7013c87154598d1a0d4c2eb94578eda08625b0cbbf17812c3618a807103460f3c2c1810302122cdc5868087007e005c9c9811116c204e42828c80977f17fc5df54558526280a9edc6f50de64f6a22cc52308b1514e34186771869514637986f10c5e0dc436b50fb806a43ea5dfc6f50de62efaa27c6711ba510e62568438a5a31bd413992d0a88f0d4c2949446a89b0d4c5bc5449a89231542408c76a897310c23e8c3ea893120c2428c52a88f0a3c5034c7d984e19e463e5445a88a11dc23e8c54a88b319c2418c4ea88730d433b8c26a8831bd4379860b0bc950fe2f78503094e10d2a1ec5eb0bd2317aa1dd0f909c21282a1cc04d271550de303940aa86b193c441543387ce075aa18c5030be61a7a35dc5230c321aeaa17c329221d50b65c28567260d0a661fa82d708460ebc14c542b8cc231caa14c3f70b523e628f6c6f123d9509e2da840b03e950960b48f9b070a1d6a21ec5f70879008601085f50405508e1f48efd245219aa3dfc04b00521efaa10c0af0989507e24d84c6a83b09c45f150d784e2435a7e2c61d1f8933ee18e8cfaa8370094101441f871a107aa0cd20f1d9d0b762d382dd22fd505e086806ea82b0f9c5ed54138afa15bc28954118b6245525a1c5a716853cd62ce8512887b3cd421e487b89b2137c43d52f780264bdaa07c40b241150360b483fd04c9502e2cb8eeaa2570fa41e3912a8c87473432a86f50c85502617192b2a80f104c2dd90b7280b07d40bb91fea8073e3c2b154018c7212629ffc58f10511e1637782410f0a31929fec3df039d4fee2018b46841b082c106800b0bb2089a817c39b205d499e1cc9266839b16540e6504d8d52413232ec1c30cb94fae1ed93eaa7f3041c9765223827e488a5cec3eb173947261ef91c889fb0c4427e453580b214d29fbc3cd078619341dd8284969710145a541eb8b5e07aa833c04120cd343e0288d0e95330fac90891f5068923469fb8a990aa623429fbc5570aa223529fac3ff14014f961ed93e4a2cb169c8b285c4a73f1aa4223939f0a2d4fce1fc83f507e6282a9f8c3e103a14fbe0c39044a7db1b5c37653eb87c2276a9f4c9711726261a9f3d3e71592151456353e78a9615445755247874a491a9f2d29503a1437609e90dca7c7169c2d485a513494df6063937ca7c30fdc5ab53df80ae3f9a7d6c3f71f5948860639220a7bb10641e94a9b8a8a2a6a3abc7570b8d4f6e31885e4a7b32ac42a28ab4a2b315144cf48178b521d3c39d8ee30f9607a407785c6897f12fc8ac4811902e20429ebcf590a712b4e2938ad2a32b465422753d58afa15bc28b53d387c2073a16ec2dd10052d0e5a185c6a2cb45943e453d1877e0ed419f53cf8b4e0fe47cc53cd8ac6159c21240bf802a003c05f53cb895a327a9e4c11902b94b0e9618fd29f930f8c7e453c781060f4a9e2c58f12754f0e0078309028a4b5289fc3eb227d42be27b90aea16313dc0d04bab838a42c243fc3e11755204643f8810a783484421353a387b60742550c58d0b162a829bfd37f05ce4e8a40bc5570aa2205a86ec4fb21b94efe2fd85ff067d4ef62fe8452a777162c55853b99dca4aca9dbd3b711e2153457553b78aa6151447953b58aa62bba9d9c4a1067d21664278859059221e28cac03923292d1e2d38b46a7631b9c1a253af87d647d4908834091ef023447b53ad8b521cac0f240ab8156005a857c309215d4eae3029114a1bb0c2486e53a987ee108a9d3cbe30a350cee7b6833aa74b163c2c6893ea74720c416d937ea7431634441528da51a353219dc5150676144a9cfc145002d41668a0841720b207d28c5c3e923154e762c7858b12954e6e1da8706a73337046b582351b1947f601791fca72f1cec61253958c0611328acc60322b14e4e01491fd00e11b4620886d126594e461ed83d912114e3e9288120a71b013c9c5c02b00dd1d5e3ab81e684cb16a413281e691f7023c04588faa28700ac8f5432d865a450a5cdc6f1060e2e6a8cac3e9006600dc8ca5389878e0ee41a2405380a2014c94048418b1a2652163c841058d4e1e2c68aa2a70b0fac0e189ada3ea0f4a4aec291051a35c216ec7870b8d0b1e16389ad05ba214a420c2e7108120ce41982e712b920ce41982cf106d2576168895c964302bc59053838b520fdc9c0c5c70eae07a29bfc95305ba20da9bec40118214dee1fa92b312b14de62c6858b15a94dde2b68120a6eb1e1c2b14841859e0b6c420487f8aa621fa8a6c01122990b1e16882c710893d8676f8ee3048e0bc42068f60a6e7167c60553718026002c0b152ff8d424bfa9b7cc250ea24aca3a9c0950c9e1d4a342c68510010ece1ff82df07ba1bbc1d9536d850a00d48ab519985be19848cc53458d364d128d3d1a70ca94dae1819346a6d3060c10d8378a6cf3fd489281d686d70dac7b452a58296077a5edc59f03b9084e5ed82130c0a) (q (ReplayFast.packedGroup 6 0x307c848867118b9001e01f803b177a00041998bc10c221e543cb87a3000e1b6422c8c4c800f00fc01d8bbd0056000430490e9062a2f04282820f0b0615c411e81ab000e31a42de86d918764b440868271099213b2003c1ab0a46001c38e400180762f045de857f0ae2144c015803f079e0f14308943d0002317c21a8cb5172a1aec59d909f182a04341198c368d77000435d4435807e1e9479e8c2916ce10d435dcc4b046a08f460a8c3725a242446478671192110d68a48331163a1814477912480032cd400084350dc22ef401f86110afe115c2bc81670a761bcc1e286f107960dcc36b86270d7608d41198c49183619c49688c468d772fe45fe8503164d10d60008b35086a15765d28235175910d637a86f1086a2dcc1198b310ce23c8c5c84435805600fc1e783c50de2427c0818109021a0ae4072843515fe2c8c5fb8ae1182510d61198ba880032cd45de857f0ae2144c21a80010a06141c5be8b5515e606e487d4001966a10d42bc8457177a15fc29c85710a2600ac01d803f0dda1e0c2918ac500022df45ac909e8003148c01f855d0f761ee479e87a320260004810455d8af2115c2bf8539007e1aec2ae47839732306484f8233021a30ea2aec02b007e2b145c1855c8d771bc40258b9916e608cc2918b770ab216f42168710886b15e422b8bbd0afe14e4a1e86110ae2144c01d803f0a4a32d43d287a91e7a3d943c186bb0a0610d45628559170e128c2de805f09d91aee6308bfd0d1a0d4c35d4b35977a18442bf85710a2600ec01f804d166a2cdc65a87a90f062e1c281850718c22d5434686bb06920d3c92e8c3d0bb245225c3c5250af2115c2bf8539005600fc8528ac517061bb259bc57908ae2ef42bf85710a2650f459a8539009a00ac01f83cf078a2cdc59d8b9916fa148c2818ac517022e0e0d1806b16b304345ac4b818a463e2c38e4b5980561bc427381090e220e8ca2f4b3b809a427c1b18103021a4b048a54b378afe15c42898b3500761bb259ac57f08ae15e45de8f590a7641c401f8b3716762cfc2818b34967f30f462d823d28b52cee30886710cfe2cec2818c5d2122307a59dcb2717592cde7ac907116f208f45988b770ce242445c84b358a4a2baa598cb7725a22e32593c1a921492c76015833103762bde980816095e72ff411a8c3c940f1bd437882a3250915a69688bc48a87043403944c18cc22b0a01dc5ff007e130413e92d1092e1f4c01d810317922c745d48ae115ed00ee015931b092e00ea260c02b092e445c98d88ef0077450c039806f0076012c0d1857908ae17fc3e9803f079e0f142bf86df21020b0c1d284eb09de150c26085bd140e30ac2b48c3a91df0f3c1de88ee8983160c2b892d121ae132209cc5830ae2130c13e84c0807f3214015803f2636431c09c944518d523be084810d050904e6642803f218e00ac98d813908ee2f0209cd44518b100fe6428471027200fc62a87d7a8ba3db201fcc850272315409c8af3007e309c23c8c2a807f00fc026813915e62c9c02487d711dd2c9e6028479181123be598847916691f5e2388c85007e04e4a2087d700e60f141e78049009a0ae414688ef10aa0b9c1188a0d07423102579cc85007e04e4a2087d7078a0f3c024804d0572318c5978c0118460a34477c0ef10a91f5e1e283cf0092013415c804b0de2017407287d718c6308c33d8c708faf0f141e782b90de2039457986e316ee2e0c33d8b908dc715e41e283cf05721bc407281f9079615fc3718c2f164e2fdc61a862106fa150c47746e38de203943718c050cf6304a371c5790de203941e281f90dc62cc433d8b3a8dc71bc40728579078a0f2c2bf828d0dc6322c310837d0a861f5a371c28d0af215fc4b088b9046205ac33d8c41144e31ec371854295e711ec63e4139990a11c41e783bd027201cc084810d176a2bcc23b8bb117c627941424af3990a00fc024804d009604e42388073021204345da83cf077a2bcc5c59117050a27945be8475170d2bce5d28bb5078a0f3c15c86f50de615e41e5857f15e62cdc59385ff0bca188430f837d0a862cfca238b3a95e70f141e782b9078a15e40fc86f50de60f2c2bf8bc10bfe1794310861f06fa150c4778bc882730f1401f80490096013464286f5079e1bcc1e58139165e30045c08c6718d617fc5ac85e50572308c310828d06fa2bcc63a4c67807e32140268c01046a319a09cc03f009a04e423e8c67046a3022633cc8508e215c42bf9445289643e41998cc2827304e45e08b59807e0174026804908e20f3c1e285ff0fa60b0c277870f05f904e601f83c5009215e402581f9009a32141e783cb0afe0ae409c8bc10c42187c1be8543074a281c61a8b2717ee23bc5bb4a07878a0f2c1be857903f2281c5b9823116f1281e5038b2304622ca2503cb5917f230646098529069e0a445034b5991de08c46244139878a0f3c01f8049009a0ae402e86f50de617942ff8207185e3c64163403f88e200ac03783cf0b0600fca2490770206021a01fc02b08e201c40d1806f190a0f3c1de83c5079615fc00b811118ce512483b810328be0c549c98121037205e497292c1050a452c4f2803f1856310c1188c08807f51846008b07165e313c5ac803f0a0a04e2a30c47517fa307c1188c3ca89311c40158071190a15c42bf8c55218e31de59c90f898cf321423885830ae2) (ReplayFast.packedGroup 6 0x4086201942aa02735cc6eb8293198125764ae92749f6b02b413f4bc98b4e2f227c5c123039d3cce1f0928e9c330e5487647f78fee3ccc11b823904563862799cf33045a4a6a3c2c4030f093dce1f38cce9beb193c6fa4bdd80022f945ee850317e132261e78c889ee302c42614f339c1208bc7154f0187363c6a72cd16b27c134ee1ff8c729a6f307c8e44b4d81ae2d32671c4a9094e328a661c3f7281132461fa84229917366c9e58db8991300041404c85880a459263ec3b923211d4e1f0875296c70bbc5b14c7b9b5236d42928d1898ef0f9c2174c7580d213a2638c3f707b63c02636c0d7216d319e9f08ee523b1318e2c783db285121ee269887a98c315340b582648acf159c2104c5fa72e1f2a371c56b0a351166371845898bb04b4a124c598002432262ac40f02fe43b2629c6a9211131460fe82db1bc919261898648989f2c1c66d4c498b4202bc0ef4c2787c6309a623c417237531062d0919e96e30c1c2088b70986b105c8b647518ea2073a613c307072a0d02611c307072a101c1b94c1f8f6e158a609c40322c9303e26f85c6980b371c6c683191aa92fde2089266979313542e34bbf8d5e2e662d3917e972b3e3c2e04b918dbe45025c6c5291a752e1e1778f32970716c429c4b35966a38fa5bec5b10a752d9e205910496cb0e847e44b6388123ed25b0c41323752d662b5842696ab08c46c64b518b6e161a21ec02508791d5e2d483fd0ead2d362098eec967f104c0fa4b3b87f2108259bc4ab1b412cd672c85291a6d2cc63208645057d2cbe31291d0964701342994b1d83724992003c5f1000d23be4778dc11b6a11ec6d54b0d961a345c2938db2961b14942918d22960f141c66a850319c5141e28385051b492bfe6e08d7d047a363255fc4d315751b8e11c86e294fb0e7c0de4a179eda02c45f148ef91de36dc23e8da891df121423c8dac8fc71f5c6bf823b1ae91f5e11c82371b1d1b8e22c823b1c4d116673982371c9504e624a85fd0fa500ee33b8dc4800300ec0008bb880eb01d486340018002431c5f185710afe124c4f288ef18ee01ca03ac6a921f100fe24990f8807704e401d8001288201d401f862f0fae0f24371403f80ea00fc09c863508b200023ebcc0f046a311a03ac075007d1e0e2448f788d770e647bd403f82721334000860b0dea1bcc250945d007e3efca29469f8ba21c4221acc231876148c615403f899a0004250945d0272514c26680010942517409c803f0d0630aa01fc0010c16510431384cd0942517409c8635007e1a7c35d90ff22921bb201fc0010c161504a208627099a1284a2e8139218e0c5401f843506661b8e37187828d3f000426684a128ba04e4283869f06661a0c3c1cc1b046a2fda371c233047a2fe235dc68316a110d621a869f8d0630da21ac5e90d06308c5fb8c3b008e1a3481087e30d3d04e60008139092a2f0209ccb61099a0004a2090c7007243e43eb8139099a10d40a887bf00e2012402686e316e62de41188b76886b0ef41e586a9068104e600090f91eda182c2bf8333027100ee0008be30c9a0f3c1de86bb050a00ec50b8782807710d401d4a178002431c01c83cb0afe012407e807d1fa201ac7b890790f7347f4090443580021aeca20863508691d9e55f8ac314fa49b44c546bb899a00043eb849500021334a2e84a1283a1f5c86383cf0b0615c42bf86bb0202017c043939e8d77000486384cd28ba128401c83bd079601d48a790610ad32eb45e08235174911667bd90c6886b1a043398c2f0c3e30d209cd14920ad01d6000860b007215c42bf8074807719f43398c8a800300042b48bbf08b2308c01d84cd02721a0421a8c6c88b315a40008bbf0076133409c86f50de2116463686730d7515a62b48bc50076133409c84348ad32f0433e803b80022ee401d864d0f721d9c63585690cea285a3b3c5ff177e125c88b87d311de1d9c6384ae18dea1bcc2f247b98f722b845dc4af38096433a570c001176a285e246906f17911ee65dc867100751d9e015865f007e0f3c1e2943923d6300459782c30526285a2b4c4c1175100ee000803b189e31b49688c230ad231ac3b3867918e11d9e9d5825304fa2c1c00f856918d64b44611803f086a128c3b3879b0e622c5459787f3046630022b4d2d10c0a15a235dcc5118e115a661187ab180208c43758c3e80772efc01d8c59191218149ed8c0d0056013c246938d161a084201dc56900751306246810d271900ee01d848d1eb500ee5d4823317490006000803a80631bd430f86f10ccd000637a86f10d76314435d84c10f72129c254800102721bc421a8c89162200c43fc90a6806300c43c147b9800204e422b803f09322aea3c1c6f5079e0f14378866701ca18ac15c40318002115c3f987830062012407e89048f072c0c1198afe8d772f2400084c102721aec33984350cee322238ec0fd24e51aee37a86f30bfe17942ff803f0dea195433986bb214e2c44254863915751aee33d8c308983000409c86f5098231642ff86bb0caa316a35dc4c118b2000462986f50de219cc6288c5c8983000462981390d06307c22c867d18b5116637a86051ee510e62608a16886b1bd499f403b80022ee2003c01f0871000601d800121fe0ccc5e08435000e2d4c11a823d169a2d44968909116c619c45b24435807600041998bc1187a2cfc11a823d17fa))))) (q (q (q (ReplayFast.packedGroup 6 0x14f25a4c54d16d92ca62c78b849613509c0178bf48f630f6c045923127e1142e2a284f30b861ec42854b05848e441417882b91e2632c413f4b03874a06f23a8c3db0ea22cea57dc51716ba144a53bc16714d73b8c2e544bb80022ea46448ba1097608e45e04a478b6a376c88881f491470fdc3adc75b03cd1c16811905f093109ee1b1914a84db09b413d83d28e0716cc07246d1869e0d2c70843119a720d3469542038c3e1904333861f0bf24304320865502723cac13c8fa904ee09ac38286eb0dca1b7c582848f08e21e7c84886f10e161c0c1e982fd0bca1b4415491ed06221a5c9a48a47114615bc2ce80870405228e37884710a26161c24e820394ba4d8412984a3216e3b540af8ccd192a228c2fb8c210f421c8c1018cd3180a36246cb8b071701228e66a8d151b0e0c5c4514a5d80ce018400b4a478c3e17e48608003160a123c30f85f90c82211c33385b7269244e2521c01f087500be03e802f222129067768a3d876a0772503c3e3232127762ef8399060e17842ec8fea8e6f015423440f381e61cdc0e849bb8b1617124dcc5b120f526ae0bc818301550cbe5ff8529065d247608191ea91db00b422748c9800230fc11d8be088db000428f85230a4a2fcca288b6e806300c423693cd04762eb2428c381260d1f86896853a86370bc4037403188da2f043728031279a2bec5d6403188da2f0401886e50dbe0c6c00083cb077a0cfc2c185790ae215fc3f085fd005a2f7c81584530a72145c3df88ed1192131c428810723d6000a464c02d027200041e783bd078a043483f91eb050e475a428c8510af20f142bf853907960dd42b885d1119123b62bc83c50ae21b942bf85fd005a114c28b87bf0dbe40ac29c83cb06360dd400083bd067e1bd4378865711da174438882f523d6000c42888c99192290c51e854b148123264648bf9289a3132464c22d18320d3c5b947e1978200c436f846d0dca0c6c3f0857f0ae2144c00083cb077a0cfc53547e197ba1f844288503189608b460a4851988608b460447e1987a08b45fe431b80020f2c1de833f079e160c2bc83c50ae215fc31293f924ba2bf431e828706ee17f43df851309920c6c7a8843518b62c443f08c830a06323a3f0c9bf123a025452e443594be193c4e14031978211b400083bd079600c4372833e806311b45e0803100961b941de85710afe10d42fe802d17be114c28b81b500da2c847f8443580961b943f0857f0ae2144c5d88bcd177a140c52b84751ed62ed2018c6e508da1f841e283bd085e15e42b886f1079615fc0fa86df06ee14f438885d11192144c428803114a628ec5238a4d14961ad42a38c8680633c2421a803090a315fc2bc853d07960f141bb8c1b16ee30ac4ee8c3a806300041e783bd00620b8c25d8281138110d62bf86e50ae2144c00083cf077a1bc421a803109760a0417189b5137227144df8e97137512ee37a8b088063000437a83cf077a139401888510bf212ec13f865690a300041e78583077a0f142b8828109920b5c979885105c226aa464cf0920fe4f6c5ef89e5119213944e089b710860bb421a486d8052012c08a819d1ffe05823f0c3150dca0c6c01483bd0ae215fc36f87e1009606d408a8ff100da05845908bdf0a251f8637283c5077a10bc2bc85710de20f2c1bb87110ba222fc1e28a07077a10bc00087e115f62e823f0c57f0af214f41e583c506ee310c5bc8bf9189a1f841a98527020629dc176886c95f70c645e64a078002306c5eb8319186d27761a7852714810c6e00089dd17b22fc418d8b4893bb3ecc18c831d16a523260008afb17ae2c0c12d8c30917f189492e47e1879e0f1415c8c4d1652310c60d8bf90a4e0a343f048a3834a22fc451817311911a7e08091ea88db2774236800104722e822f6c21d0ccd11b65d493cd045e10b4378869f0e2216f42f6846d174a2ef40268b230a8604345a281a3217e446c5d8446d940e11b46044a0788fa120c503846d809a150c08681b9217e11b4a224a0798022ff4027802d282d17b637385ec8d3f277434f8001174a08bc5d0428982020a224eec6eb178117b600085ed0bd22fc234fc9dd0d3e281c5d4469f93ba1bac34f9443185d1a7e2bc85710de210b434f446d8af215fc838853d08d92bee000941d15f62fb2a0ec25704aa2c429edc001079e0ef413f8fbd191127763758bc100021a0c4ee51dd80020f3c2c183bd0ae2130c8ee53cd80022e8257dc25915f54f2e5728661144d48be014804b036a01b240bc3f707b6163c0e8873b102e48ba9d5c38f18cd4c7617684df1f314be62068247060e3bfc90f81c927ee4be400b805326394e7e1e383b9067931be03c8c6e84c307f413040ab813e02aa6fdc0a71bf5401e01480170136056a658c60516b51e663cc845c995b003c803468f8d1e4cb255fc4d9157d1b463689138995732c49cf8cad094e32aa9cfc4ab095a3a32658ceb9196212a474a533f871a0b6c21252d1872e439a94dc2e916d14a162948daaa4cf0f5c8bc51fd85c24aca8e8c0d7237d467e1fc85a705da3e62345c2ed0d1545b626f82ed279945ae3309164a287137c2b147458e8a1f2a882c24705e20afa210c3d7071e108287dc39922452e5626c8b9518c9435e2dc8b4c96770f6c59d495d818a2572867c2ef04fd432617580f89c33101c70c5089872a3dda840c5a718c9) (ReplayFast.packedGroup 6 0x3360268f810516189492e840d179e43646af8dc90052365c69190e706ee06a4186801700ee04e42388497091e36fc6d98045019a330481982371b0903360778da708b61e943d387a91e7a1cd47b28c21019a13542af413980520134312925d061a005c7c08bcf21b2357c6e480ef1b4e4264068830f096e115c23a853f14b207f44ef40ef979e03bc01b902b1b66185c6e785fd092a37248458dd9027235cc31290d90f562c8c026822524ba357c6df8d9700e21efc96893ef063211e45868a58827303bc30b8dcf1b9212548158db3042a011c30e87bf1a462c341158d85278204e459790130a8606ec2308d970f5a0d2ca2b422b81de185c6e7822b1abe43dc9fc46178c2e124c6df86831b0a432c9a08d72a197432c1178d5ea197185c2498dbf0cfa1a0c6e983c91b0940ae81584890c2e373a83fc6831b09185e07786171b2e419c6af822f164635ca833c60b2291185e0778037047608d46af8d732666182c87c8151042112466eb810d0cee36fa077c6171abe03bc6e784911b0a08bc6b990911bae19dc3388dbf13ca374a62ccf5b1ae5185e6e484911b0a03bc6e7861708fa12146d984c11b7d185e6e484911b0a185c6d984c10912316230bc4911b0a1e7c6e980ef1b9e185c832c67d1b7d31662488d850f3e00b43058211214e43e47b6859d098e1aa49ea461781de373c308860b092236148538ca7005a3394249810d123a01bc660804b20ce348a0f6c0e103da4f1a248c4911abe03bc11c8dce896f3d6c6d944918c1600e40778dcf179e12440268c590c564eaa248c0ef1b9e08cc6b940ef8c2e36140778dbf17be12442fe84b71ba61f4c50bc6751bad03be2fe80ef092a1f4a077c4952196185c2668d85198203bc50b802d17be42640879099009a189492e8071073e26ac0de4a17998236146eb82911ae60af411588551abe043c24a8a168c2f432c66085fd19ca3724815802d092a1f4c6d98dd70082185c597907f021a329c037801b00f2012c6918b0d02264192597ccc1205636cc2fe84950fa6375c6df847927b6329c0768c6f165e404a9edcdd71f7a19cc6e950cb80924f6c6af8bcf219635cc01c8495278201c49058d85074a4fe61188d96a7b74f6c6b98495165d4f6e1158d8527830124080901aa14b00b485253ab8cf2375a9a4c4751b914296027848900dd427e6e4863508e2369c9a48db3093204341988d732122375c84f8d970476357c3cf944ea13f42446eb8611213e00a467287950f2e1e8c65a902d1a463304150827aa13f418484f81a30376348c852850519c90cc6308822f046a357c6cb802b0f3e0ccc84f8dd31bb2348c2818cb5214a1e940d38f3d19ca001c1988ca704e241d29a4c48d1b7e4d046b9822f1abe1e7c33e8dd2a683424433b8dd6947b07cc0f8856b14794ce6007800b03394cce015906a86b30d8c1ac8120a64b071c8ba93f69be305e46f84b058ff23efa22cc4591aa50c3e20683b7061a0c3c8ba8b04a62b0f6c7cb524b8b6e492a96dc3db0f121e2c771873b0b96069c0e752cf881a0f1c1878c0086430f5c19051d78732475a136c00104d94a561eb93aaa4eb11fca1f524b830e4cca865c00121952f9e1cf8be695e700a45794b538b722d4a844c40721112dc61cc8b70a46317dca0d4021863a008286cc00121b1482e2ff931899130ef464450f18ca243c28f6c48d20dd2fa60008be897cb00045f24bd780022f5a7f5c40d1fd544f61ee913c86430fcc19051d7881a4b3a8cad395232946661f593c0a2a30fec8cc50eb800243aa8a7c399249541662dd9058865b00041965137874a453a88dc14b017140761fb91fc96e740745b990b6a223485c8d2507ba48e2f8c62945678ace17127f4c30d02f23fa27f8c41507a53ed61f68fb49f6731e41489192996f0c0c9ad428f92ba49d465f828f196d3ebe1fb934121553ea61ed83f70b52318c21180ed24153d462d48c8309be1caa3d8c58f0f613c1e1ed94189da30f5c98e4e978f962f0a717c3df16353846768923c9c13137ca154d3189be318a68ac1b90a7934361cf93149a030f6c2ca81ce99d3151413246858d0a464a66ac3e9067932c639d87cb1691328e8a082a90979326e27286dc993316d48bd4c319fde165c89b42598e76472212bcc311946096464c8257193532562d48f9a991f0f6c94a9290990f31e496d91929377169c37e46d18aa626ea188cc870da20c4469846d186a61b447044c879c5e1b4469c4c838b52488262dc5572819312e2738fee987b3404686831919d11b762cc91508d37165c27a86dd1dd50c8e34d8322914716b40b588a298772c346d58dc90a52346a5f3c1870fd91c6e38d8be6986f0f7c9924c358b6e4ce2618c2591ab209546c0425984b609646a54c2b9a9a358c1158d7498330e047834c15a3fe42da604c4d910f9242e047808d12153016a1a884c9807137c40a48df89a6237a600c2bf16b60ae25ffc0f90e7a171a5fecc0303cd2fe66298f6d248d2e16008800b17092fd6183839706812fce2ca808d27c92fc61fa82c926dd2fb61fb82d5241a48825f0c4131bb52f762a58bd989b6158a5e0c41301ae07c25dac115084d2eb62dd8c34974b104c5234ba185923eba5c2c5b520f2034c0f94b778a9a17125b9c0cf22212c261f3859b223e2c242134b6f9dda49f45d14b5d8b4a26ea5a9c4fb0316)) (q (ReplayFast.packedGroup 6 0x4bbc35781671c313bc61a48f5d06213bae0b38c349c131aa49664dd98d52309a6ebc6cb0d8217926e9ccb51dd9373e27a85bb0a7937260c08c34805f102c2dc802f16cd060e0c180b49b7f138c98741f98b7206440fc4db38d5247a205ac0a3016a005a6d3c43f09c6504c2614d9783b60ed48dd4c1f983e14e2671c1db234a0edc1da80a70136338a614cc41015e16849a6813b1851361686e918f00ba37ea2a1c543237a051c09d8cb49ae716e427a859f038607cc7768a4103220f1482e4491848212426afc3ed22a5150e0c091bb237a150c1df83b501a6109c9bb8dfa9a470c5c6c6402f805e07d2672c4fb0316050484e4ce3a44632d4660d07903e128f665a8a3c985307741da8cb503e229040be8c2920f132d60698f92994f46fc62c8f92993b076c9a691a5076e028c9119079002e0ed402481f0991f104c8ff81f098df3164207859f03e23bb40c485771bf60c3c6164c5981a646e262bcc1d216d30b67a7903e985315dc1874c1d81a630725b7c3e708162dba260c40b0982428a610c2f51db9307e85b910d20b130760678f4f18812f6e2d8901097a33d3400b844b0a29184e9a68612979f149c5cb4bc98062161a5d2c3ed1da6028421380b317492eae2759082868f3fec29d86cb068d2d66016804f00d92cde1c48c8e965f1ad40034b2d860e494a593c307072e315a591c79319852c6e2cd85d0963316647aa4b138b663d520d9c39103652bf61f18fc295eb47fc0fc473d8ac61cf48e2471b87f21bbc12083d90e352b167718edf1f6529660469221018e0b647854a5791b61edc71747dd8d121f748c9434f9b1a0d3c68d4733a7a24a02187cdfb0e66021a159c2b3061d290e09d8dfa942f16d496481f493bf169c2d489a0926f483c0e849198aa6307a46dc58d1791230e15d81010585226e31080068f7f041c3d6c24d010d1eae00b815b02c202845ed47a787da07723cbc24705851d0e1df8f168e8336c42918dc48e6b035c15e471989be46d230bc6170e32226c09988da8e3304a409689368c2f2464461812b14ad184e2cc85d10aee2dd405791711935150e0eb81d9076a13062b581f4896f1b1c8a0449188063bc2230c59b1ff90dbe1f58b2086733e6c7728ecc86670904951433187ae3eba187cce319390ace6458ce3166d0a262018e0883db4bfc0f6425b97c600d428c42559e9a3d5a115cadb163625420f6c59f1e9e3baa0eacf3b27ad04e61b7836907a503be089803d0e25010601e80790e31001e0208dcf01de369c00384831b9103765ac81f4800f001c0208dcf01de03746e981391bae19e484f8d84827301046e781391b0a07546b9822f0f3e357a0eac1392122361209cc0411b9e2f3c5e88233047208f46b98d5f1b2e00ac58982b281bb01046e780dd0cfe361206ec00701de010484f8dce800f37240038d730082373c09c8d5f0476365c5918ce5047236148488dd701ba36cc30880ef1b4e1e543cb87a3196a40b46918289198104e606e80071ae601046e780ef005604e46c2823d1b2e372419990db16462c3428c8b070a7e2b1209cd4390082373c848849081bb3164003c0411b9e03746af82331b0a1e7c6e980071b661304832400781de369c06e8d5f0082373c1198d850f3e374c09c8ca7000e1e5c3d1802b046a365c86d8d230c2632d46e4413981ba357c0208dcf046636140778da70272041c6d983311b9104e60208dcf271a2c64083907f1b7d0376020822f1b9d01060208d7301ba357c375822d1b2d03766e490471b66445c06e80411ae603bc6d381d519ca43dc87f81391bb2147c29f85f30a063f14025811515e61e948ba8f3d0455075637280dd01de369c0ea8d971bb217cc7b3851f03d907568238db301ba01046b980ef1b4e0ccc0ea422b9486329a0f6c0411ae6411c6d980dd01de369c09c8ce50dca07566ec90b9183904e66cb80411ae6411c6d9861d222e482c1f480dd01de369c5e890ff1bb2140c5938d23161e305c83e8baa81bb03bc6d384711b9211d482a8db2819b0c7421e407780a207b406e404181de369c0208ce5004618945e790d9009a49746af8f81051601dc65380cd198201e409c8dbf095203b40ea8d852122375c115809904b6374c57e8471091e31bc6d9422b8e621e6c3398c2d15ea374a0eaccc1194e36fc0778da70952095458a87310f3630b423f8dc8827303bc6d38497210a374c256825b03aa361409c8db323da285a0eac49701de369c2a190c1073e17ec6cb8dd9062e142421e413981de369c9a48740819b189481987f31b0a375c33d8dbf092e421433a8dd280ef03bc6d38bcf21b2357c2fb804d1f02189492e840d069201046728027027201dc81987f3055603f45969051213201ac6d9847102f237246918045019904e624b907680ef33040268dbf00ee04e48248db28273348c01e80ef1b4e2f3c86c8d5f0bee189492e83490082339422b84731b920336586874280ef009c0778da7179e43646af85f70c4a4974026804119ca408c6cb91131b6611cc6e48c290f2e08dc3d18d85205a42446eb40418c4a03bc5e78bd10082147c026925d00523c246e48f81081a2c3408a81b515e6305c1b480171a1e3bb412685750ad615dc1e9808703aa401c19c8fa080831bac02680291f020a2c06687bf022a2bcc238848f002e03a40688db300ee3304020904108b5) (q (ReplayFast.packedGroup 6 0x9522f3c58f126112d62c7894484ab13d401884ef176e1c442db86c7186a14e487a80591b6e40a4235906d230a36ec38385d90bbe038c1e086710cf236e46bd865504f2167484384b504aa4252297c2ed1a610c6e18d84db158113e60638a0c86370c6c2de806d288e13bc38886c70b6e1bdc2f386171f121994a25852f0ada15f427c84fb030a505c2638fd1016e4c3a30bc5bd09de038c596817b030a4c3c05b944e8bcf16f427786171b690c6e2de806d288e13bc38886c70b6e25ec48684151f12185ca2584f922720c6c297d06f0a7d0c6e2f3851f030a14bc6d48f0d048e0c6c64992ed05710c6e0da831b037233640168d8b1b3611d47b3544b8a7a14e40c290288c2f16f4277815f0c2e3362486c5bd09de1c4436386f7273a512c4868b2d8b7a13bc1a98b2d0a7d24360b3818712194d5e24e819126674d5c529c6cb266524ce5598a53261224caa2fca6f15de4c244a8545389de36d21a3c1810b720d1aa23c5bd0b72514ca23545d988e23446da545b8ce236eaa23c5bd09de01b43888c4709be057ca23545789aa1caaa26c02d1f9d2436a2685a9275a1d5c2e380c70faa2804486879318e15136419944ca8a713d43888c1f8d8e307a4bdc5bd12f55146413930910b9513e17e8c92a56b071c95a4f458d8e1c423b6c633282d0d4e68c851f000e0b4629f8f451ad2010c30d83530baa1fbc3b6821905a2513617e8d7aa21b1b1c886530fa61e029400b544b82be16f443d84f1288f33646da8617a88e185aa24d0f922de0a1aa23c5510aae23c2a22c4d31101510e2d4883a9fe31bc41238ff0a7030fb400b81ff028e077a93fc26507ee10044294fa38d5a1bb22edc5d90bba176c1898fa292f713c443d8db480db2c041f6806d0b3e055461a897b02963e3c05081de92f730d436385b709ea14e402c859f02ae05541f6897b02861eaa4bdc3ed084d1e9e2d493808d3b21ec4bd898080db0fb403687a7030a1a723d3c7a716011a760bd81ff036a075a036cb010d8e16dc1f6869d0f4e48bc0eb8427016615b429c805900d91e9e36385b721ca14f429f87a709f6013c0ff469d96021b1c2db83ed0d3a49fc0eb84270ada14e402c930103fd51066c58d53045a35a293fc5b70d8e2bcc34ec53d0d3a49fa886d10d0a7d4dde82593770cd544368a0910d097950fe6418a0ca87b06540c68016a8731fcca0d543586261784113542b8cc22152a13d3ef165b3d6c5f3489187322cb240ec81d0aa62242a12c81b283b154c447469d8a7e4394232869d0f4d43962b690e4a8370c1c1be54178ca619442f2530fa61e005aa09c58b111d432e8ab90caa80b0fe421053f9893a3d3a592c4ef09862c9426346d5860e1b548c553f58db21b841a0526b800249aa9edc2fd04fd4f5e1fc840327e94b7e05092de8c1b18346eb53c78c7218ec2f24af588262bd29d5c4f90a794dde1899228a693162c56e5341a39643c2999c4f525fe375c995c4491e694c3e7e59086a5bf02cc0c84b698ade021a173c2e716d14b460c392d090a30f5c4284f8f830a3e3a0ffc0a103fd4a8e0c29283809e14ea940c58d159d49fe1f6856d09f61e9c21380b302c1494e027932aa49b0f0493e8fcaa447135454f49938b1616344c94af789ea167459c497b92fa16f44bd84f115ed4886027853e9f1f05ec00b4f8d814209fa5c4c17b027606f249bd27b126d2c0e7e583d295ef154493f4937829243748c780a1002e06145814721979616e420581f503162d9c205927d07da038490b800d0f5650ca38fcedf21011ace05080870ade1e9a34ec0a12331185689591bd030214fc5a98ffb00aa15b400b807d0f4d175e7c7908086a3004c0058160864300a457b431f9f1a06ca100c3db126d04d61eb83f908461e2476f8b971dc64bbc3c58779026a1a74100832083ff02cc00b41359dbe464c30a86b302de07fc2eb81350e4107fe1ee8edf2326185477186b317120d440b7831f03fe080438f47b187f21ec27aac4f71ea9439e1cc90e6a41f0e440d851e980ae4162395c5a90e56320a8e2c413048e0fb489580dd191e47fc83c92831dd903760bb813b01b9466e1ef81d0a2ef16642e684e11791452602581a09f270bbc12383e5170e09fc30291491f2545c60a781bca2a7323c2ba813b1bb928d61fc8a34a26b110c262512b87da44d2889c3a71e352d961f382f922b91e061778b648e3f1c7c3c04c0f8f96303a884c5a91331432e86384c88d7b1af48e050c184ce09bc1e950b98dca0d0a84fc66b228142760a481bca117051c0599432a0ff3ccc5754f7f8de63dfa5d2c59b174941ce8959422a0cb0e2454350318aea415a645c40907ca091c8188f1a85670acc6454a69825204ac5344b138b322c4a316c4990c5a41ca38bd0fd0e2e1fea51ac3f5146941768ff92dea0b3487c77f819c8f8b3ce43e28fd701464b2464750498cbe34ea7d4d021144d205e2c7894c81e30e248bb40eb902e3ea407580f127052cce1838b32a0830c1c8014221a336088402b90a0a07f1abc70c93df211140ce76f924ca057104ca028be0a027103c50b807d1bb5401e1d292249f8b0fe416b8ed99db231927d9c2d707ea3e627d7c0570339096e20286ef03823b8c76f83510efd082e105910904b53e4e86385189ebb1f245e14f558286460262fcc5f17853c5e17783a31f913c2e3ac87fd172e) (ReplayFast.packedGroup 6 0xc965f58625240a411218fc9df0b8e1f247718c832042268218dc02107ca16e42058bcb03ea49f496f818b28661eac01a831b048e433a18dc721004109561ef8930816f04b42a9831f0b8501de2a88aca80db134c8104021816e21dc010806d063616f438884470889008605b8873160201b420a86f10dee091c18d82530a3e47ec83686c72272081c35380770c76487400392030b7a137c2768d53176e36f46db83270d1a183c66c86b700421c8c3f74077863601b483691fb22721a9c10386c70de2105437b8247016e0fa4129851f0b7a01dc2778d5304aa194c14082a3000e2edc6de8d690d1a186c35b87e70ec600841168cd9064e362a12ac6c7062a094c52b80071b7a366c34692310eca1f94a188db480ef136c54b406d80da02dc439406d8b7a0c6c12a87111e8a01dc036832b09be0c92195cc4721ba48dc0718442864b16f412a807700da1c4462386f71e8a185a03bc31b1b923e22036c4df0b7a01b418d832504aa1c449ce85b70de23d148fd80b700ee038c195816706a632f49d689810aa6229a1a9c4f912fd01de2de831b0e2216dc3788f4500ed0c9626f85bd0e220c9405b88d10ac61f24771943f12fd0c9605b85bd09be13bca2e4255816e21cc2de82550e210b46016849884ab02dc26f806d274a095462389850b52171c3e48ee3287d095612a86c70b6e1bc426f831b23f60fa42de84ed183e2edc1688399230a2e6c90e832485a316f427686c7000e1bdc28f835305a234621a9c04b2602065a12ac06d274a1b1c37b80b709be0c6c2de84f104aa311c6868bf906a6295c0b3869d0eae16a44918a7114b2280212ac0b709be0c6c2de897b11a225e412a418587d23c0a05bc0b71601030e18386cf081a0e6496890ed06824bd47d040b78de2061418d8415243e16dc061806d23f641b4363913908ca02dc1838399244d02de35380070b7a02dc1d2921d0dda512c36a84ef0bfa17e4408c56d213502de3538207000e091c1f486d50ca60a1c76d80b7058a0aa49878059209e48941bf86eb084a40d43c8881118124dd236ad443040e4ffc2de84ed288a171c6a987cb0faa1cec3c986d50bf236dc416883f0472318a36ac24707d20a1c76d8089058a0a8c9d184251ad20d34412446586363d9c0c2432587820f3412586d51f7e41f20c2cb0120d20c6c363832521ba311c0718443030a4882221c3a507d24c3c10280b7029a4e7c9ed432586361b1c2db86f120d20fa419284f51b921aa461a805920ae1f1c0a28ef6864b1b1c2db86f120d20c6c8fd806d01864ffc84a832501c60bf41958167284a49fc4198d7c865743948d6853f0a7a4ad42328463261e505c05b844324650c9618d86c70b6e1bc403bc3e9038a470c85b8417203e450403b921705fa0f1c1f4827f050a0c9419588470dd9425606185bd10223024a295069a0d2343418d9069074a030c2de84ed288a362c17e82231af608c46b45069a12a41a403680c327fe16f43888c3502ce5114a2185c70f923b8c2e5883aa12b030c2de84ed288a50946da5069863616f44bc80c30b7a13b4a228db5183e039440e942b1b75307e85b901f00a241a252bc44d0c0e4652355c6ab2655016627a853900b24042061c5bd183e030c7c48a570e2211162de831b1f1247ec35484f50b6e30d4363906d0a72137c276913900b209545db8207088a453c9238f570a313e2618d86a909ea0fa42de8af7259a415c3e38031028a3d1438885b7186a14e402c8ef79f96005c7ab81c902722fda52bcb0100da307c0618c35274a059c52b93a509be23fc9d680c7122537262dc81c50d5213d496690570b3a3cd43e380310a1a4d049ab4c1f8636030c2de8dc90e22111e20985b909ea1bc485b921f23fe307c22390d09b930c6c06185bd12f31c4444885b9038a13d41f486f11b9230d436390b7082e450429c862900ee485c7ba83c71ded0c461fc83f312f103ae1f9897281870c442c780eb0186266a698c3f51459030e698831107b6163c18d8f8915ba42548a187cb0f9e1cec39c929109be0bb406193cf11d542564488add07b6163c84a84df05da108c9e783f3151542562a9878f0e7223a426f80c29f130c6c7b3c413048e1bc485b906d243e0aa494391fe9e1b0fcc1fa8a029bd7064480f4d3196020c6c18890b71bd634c43e5873b1d9e2b7409588e89a630c6c85b8deb1a622b726f5d2bb26761b1c8a08181221a14fc91b862901c23f2c7ba807d1ded34c647485532285030e209824721ba030c8ff80c5250e0b1407c431186221f543c987c91dc60c6c0368deb1e1a243c47e8d310b960c1c367840d073248b2786c7c91dc6320c47f4deb86361f543c9806d112234c6173892499474204489493d89aa24f2188c06d273a0c4426f806d0b8e16a447e431189be0c6c03685c70ac6169c4a08553128e224436390b722820bb46f58925113a0e940c0831119460bf218dc31b1115303e39d8c0e8c33048c96c431b86362ab2197c619065d324616a8c908637137c036831b128a163c52bc0eb13350c6e532831b1a62163c78685a714ae171c3e5873b1d9e4c240918add25b22b3a786c58f1e1a2ba46e482ed23a623a2786cae90b1e0f5c56e813305da50648e983f311d248545444d3180da2512596d21512491c4e389872c86370c6c445490d9302259c98488f88637137c18d85bd288e)))) (q (q (ReplayFast.packedGroup 6 0x654a0d418b8b5225fa054cdbb045235a201ad3a526e64de2010cacf155a008401a8a2b0b1a2ba460989ee806b28ac0108aad13de2fac3c784b70e4e197c5474021955a02a40109373006a470c52c858d11d22ba45328add15120e3c1eb8553285900d60108c0b0ae20fb405681d7238629640e28417203e42dc5b984b7031600d401b85db26ee11142ef81050caa0aca054c0a914561a1c4a283f50b1a0f6c61b8ae914ca169c44885c715121f541c491188d0f16345d340a9815228ac4f78bf1128902a65158021015223a44a283f50b1a0f6c61b8c530f161e3c39d87272522299425b865f0d8e105c37885b9038a0b5c343868915ba193431a84f51ef614e4314907298a70fd4627c2d70845307e167900c97d70fd45f54c1387b20b249e74beb85924aca5dbc6d10f6e4a425d3c89d11d60f6c16793ce974340844754b6387b64c1a054c0a9013a37aa5aac12b14952a3e3278a8e919b23341c088c496a30f645d04b038b3e16e46b980a7148129662dc8ce514b2029c04d8cb5032207ca52cc5b919ca2bfc51e8191196a296257fc3eb02a6075a547c2cd0d0d215642a866111192a0617289d294e34e942e34a599dda0f045b48a4094af47ec35385e484ab4e4412a8ff894a74fac0e848338dc214f230bc6171065078e0f1888a844734341114a23805a1152119cdb71ad208cc6bd406d8b1a01b2500c6611825277e34a8b02930320fc8cb889492f73db45d3828092f30c6467d49379f362a02491cd6b16aa35f2468c32d04fd22ee9af8faa90671bc45a847e78bf24c423f2c56b20291f4e2db91848d9719e46dd469d9fae07fa325c249010d183601680290a29141e025804f22a913f614285c30ca912c60638a2a885b26740638a2c86d30054007933b03f10d467148e53046a3832195cdc11ad608cc6be4325a51a0c9411a8d48864b355c1168d6c863f354c18f823b045a387218fce73045e38520f1c0210e160f940f182471e2e0bbc204831f09624d8c19292f31fa21fe402a8051042214fc5ea8280864b0bbc12383e522b62e1a18fc32b03c6008412382ef01b603645e583e5281e009c9af827e83c7078c07181e300422f2c93441e38d3a00840f1870b064a03941b490f1063e0e9c686806100ce088c98784fb21ba05ec1a886e50dbe13f49e343518fee455c87492cd273a137c1a8848d0a7615ac2bb85a32196171c04487cf0e720bac07d435181ca1ada18fc0210e1603941b490f1064a1a740f183e5228e4c04111832b24e218349af804f0a7e1b6436f86e11bae294c57f91f308824e741a88b0709be333418f88ba86d30c9434e802103c61c2c2de84ed09be0da45e5842d0dca1b7c24a848f0a7e2bcc66c85191b6a141c3f3442d89da1c2c07287d286d34964649432b96ce0082192c69d00421c2c1f2842d08520c94686822300c2019c0728369261e071c0bd81bd0c1a045c19543698b7a13b426f8cbb1b6a362c5db8d691b7608b411a82931aa636dc139826704e2482c3728495056649ac6298b07143d0c96010842d0d3a0f942de864b0d9e1b2c8308beb064a01340168029005641143768499044a0da427685e10bb20cf43f246cb80421c2c5b383e50d3a10b432580e50d9e10a40f185bd0fda41f4996804b15e649cc9af806b10660a1c01686cb0dca18e424b8519282e137c6da8b070fcd1b2e3198499282e13b2325c02116ce1a7438585bd04464c0407292710c1a09cc133827126be013c29f86df0c96126427692330a7615ac2bb84c88c9714fc3058dd721e2192c250857722a91836010870b01ca1a742de88330a7e1b6436f86cb0d82137c8f284ed092643c4a0b860c9067123c24684df23c91f9e9d2831f145d1f9696c86ac8fa736ec6bd86791b6d1da62ec8f3e8ec7160430b469d80421a741f282ef08121b52390c5dd0bc218f236ac247251601bc0159262896312c45b1862b1e360e743708f8324711a7601086d50d3a01ca36ac0731a1a088c01083a70e1616f439086df0daa001c27787628ecb313c6e385091b391d8e26f8cbb1b1635a46dd834d28a91c862de84ef004201cc1d38d0d0446137c6c58d69046a36da36acfe50fa51ade7ed86b31d7e19e476146b38cea19fc760469d9796038a307c1c70ed11116894828286a7163447042699172031c45441e39daa16f427684df03c6055c9bc80211e2e1c2c072826907460f9449b9147085e102c071844506a509a676a85bd09da137c01081e31e2e1c2c0728dbb177249ec49b842902ae4de40e1860f014209a4a078afd01c6088c65d8d6905260d4e45c835312c1183e0108f1707ca0774a19856d0ad61a7430780e28d3b110c908804b2505183e010943307ca07742b58af303e9170e142860504fd078e76a81e286373dfca0b41e38386008438583e50b7a0c6c2e1824705de102478d914706fe1b9c37583a709be13b46db8bb91b6a35ec1e983010c1e078c7eb8f9306263c7497941e38b524de42e387c9264e23ac2a981e3151d183e33c860e8ca7086c0ca87ec8c1f2674420860e8c2f15fc99783d28c1f34ec4bb45c38636008438585bd09be13b407280e3197636ec51580c7088d13e600b81ff010d11962c68a2286a716a42e387c91dc60d4a222c4df088a0b6472784478cc22672222c0c705b2331a221c2490d650d4e7cd8a02865700041f28267220d) (ReplayFast.packedGroup 6 0x4f8c2a685c50f961cec4d2895b09a60bd476e88ac934b16342a685c50f961cec5b789510b1a317c6198a6f14722a2c4fd494fa7c6163455b894f134a2f0c62f87c90f9627dc771873b05ea3e6c6198a931dba29b2680c7470b1a34046e4874727c6163426990210a9a16342e087c91dbe2e4c663897712c60bcc76e8d369bd70bcc8a34dc98e8e2b8a6b9c40f1dda07c42b58d729b8f035c9638bc09ae7316463781891bf61f6c01481d89a932e4c5394d01955225fc663c40518c1321e2d28ae496df100463047afa29e0f443d745db89b2158a104c6cf081a070c1f5839913ba0c1c8fd90e70ca61ae42f2818d23ae4ac41048017067e093464941a587b6163c2d483f70bb617142b381a504c92bf612c87fc91670fdc1ec80f08fdf0e2c0d8474780422b3a1d8c2df26a9098e32782e304c500860108cbd076110c657e82ab18450ec601081e30b7a196c1d884ed0c9e36e21d8c021198d05d62d38aae804305d42dc8b4d0041098e1ec936f0762098a0bac175086222a22eac4331d2905d6218817509a635220bac43111661c2c46f81750b1a16a42e387d50f26235c66188b482eb10c4459802111be1c2c178906d0cc62dbc363800702ea1994123858d082a235c9c180c524ba0ae20bac58d0b52171c3e5873b0f923b8c37b851f0692175446b87ef2706172c3a3803d02ea044c680889e916710c42c68c871ae6134c2d485c70faa1e4c0f18815116640744694d73886223d42188d730faa1e4c2028c871b8e22cca0488d29b8f10c46b987c91dbe2e5c357802105e23d8460f4c8789a610c46438d4983c616f4276865b1a9236e2643c8eb11be35cc3e480211dbe2e5c357840905e64c9c12385a9190e31dc1ce8c1e990f321c45a4d738b52163446f85c6990f16342e387cb272e227a218c43103c616f46b98c8709aa13b432d8d3b1b71321e2188cbd190d369e1fc94089ae710c465e8431190e16342d485c70f9e1ce47c28cc783c627ba643c5bd086213b40f1865b18bb30146dc4c1f9dbe3b8c9778c8702ce48e2418c40d1f85207e40f809510612dbe1f680ad05e23c4c32a83ed048e02b42e144318862266a535c0d101aa005a218c5a917862e9c2188aac8f5f0e645b145db87b6176c66391d90e9e06a453545db9d9e0f6c66381ab23b112be1f994088863008420482f316de0f9c63b914707461b8437586e718ba4d9c32d8d730862176c69d8e011d8a08e472a443189ea167ca0a8c1f00b2144c04485a30862134c69d84af0f5e3a5a6b9cd730b522f0c3e48ee31f3631cc6e18553151931761798c5c9ae716a427a859f26e6505428980890862134c5e187c90f963b8c3d78f9b18e612ba62ec2471141307e1f394151fae37ea49bc5a9126d2e866198c2513852dbe385802105e62dbc4ce82f316de23fc2d38c5d17863c5c3e5825912d92dbe3858b6f12a216a42c68c5f178627ec3e58f170e7630cc5374b6f8812307c5d083c70b522f0c3e48ee316de3e6c4934c1f8b5210246b98ee3264e3e6c1e3824716de307a6b9c5a91eb933ee3e487cb1dc61cec7cd8cfa98bb317c4ac4c1f98be273a5d0c5a9264e3d725b7c39d224529163e487cb1dc61cec7cd8c3314892a2e1ca8c1e91a30224468496f984a27ea131cc25012a098a49bc55318b92406063899a91430f9c0568fb526da50ca3dbc4030dde4daa3a9c6d10f6e3cca148c3e505ea451a010cacf09a6008207bc9370b89008651582910b1a008445089010e561c2c4b788f513521d4c2dc895101ee2dbc9da496f8e16078c4fd40f7811e0b2c2c6872b01ee03145b3899a9203228447bc70b11291a2604788f685231a241488901004225bc4b0468980421c2c14889010d1225be20585b916ce033c0fa8065032124a62e387458b4e2672344c58d0d110a46515858d0b52171c3e48ee3004210040f381670e161d147cd829120422a2a148c6cf073a4c4a054cd7b052202a2480c0210b7a1c2c494890109d203946dd84390aae22e2494c0210e1624042c6896f125124de2d48557126d24a64758557158524062de8ba0915b240445648a18b1a4082146c929281a2282054cd7b051a02a269bc96d1a6e23fa6a4c64f116934ee327895898e7193c4e74ba189d236d24b7c40318e610e42ab8ba09203240469b896e99f724a461289d092b7256c61289009217242c4178095109d1d162c6874499973aec724829119952596505940d12c91d165d088b8834b06943a2442d885a223227ccfcb09f133962ce8da6998f163c96d469b8b621a6a285c5a50a15186e021861a95030bb454046b38d021aca34ec3ed0d39302626f8c08997b137ca224c93866e49aa629c3a121390cce166833296bb15145ae4afd880e2bf250bc40f142d0c461fb8310986f078c5714b5989122d6238ec0490e39307e1778fc893bb10344ee48d19e36091c20482ef27ee0f94468450b8b16142a5fec3f717f921b60da886c8c37186ca2c4b8188ea2e02609c3f704c92d8e1f492f8951f0fd41fc83f712c9008656784d300411a1e1c48b6288cb154c56e4021951e1a1c0108465117216a42e38ba78faa1e4c5b9c2e920192a3e3438a0c8d1340844ce4687959e2ab401088e90b5216342e387d50f26307a010c0211335176e2a989968453059c5b841958386104436985b7230a1bc41838b9b02a60504a118fcb0c56)) (q (ReplayFast.packedGroup 6 0xf64164825c9e4709248434f058d523bc627b814520ad3b6e0db88e89d7f155c2a6855315963afc57847b99df2463c053809b0f7133ee0318cfa90434ffc76b8f9707b220825d6d2bb1fbd1ed676d89ee8d7f1ad45c987b51681178e16783870b2912d680f8177216e311c2dd86f1038a168464e8bad010a161c27f85e10bc61afc84f423f847e299425a8c371de6222c62a85a51de2244c5048f0387e63b72778c5a507ea251476ec58f07b64c7225ac41b05f60b1c4ad8edd096a215c4d9891309be3bc48da44b59116106c17d82c712b63b7425a8ef19de23bee2d28ae2896b137c9c884b51f653bc61d28b2703021b1c7788a889def25444fd91c1112931561f483a5038a103c1838c55244e48a43614ef38292463c7c880b3014215ac83c930303e53b766fb918f0fd242da76dd1c112893b369c8939d1f2d08fe11f88e897370f6445a47738aa62892383c3990e0d08fe532823f111514ae35492c4847f28ac4ad823f186e14ac2a6916d07122a2211fc95b0b760fd417684df038a3b6c1f58edd0f921f543b9879328123b3421289cf06fe2e6c36484110cbe08fa76ecb4f0ac62b8c2a9815715b93b6e26f9391216e3244062878f0e72432276bc58f26293b0e4938a7f209a2a3275fce0915dd3a5e56e8e0915811c1e364870697b3155c5ec4e598da22982727c3f71cb1371e20591d11b8e45725e8c59d17a1371e1dc8dc6935726ac65180aa9c3b0f9c9b3429787ee0a5a288c0630376144270acf750bb23c9a706c179253937ae33e8d8e960730745814d7383fa356257cc3b702411ef6007800b03411a361f783d280a301443de8af8865f1a341974d49a0a623ba69bd0911ba1343e032805f002d2a2e08a8fc08dff2a2c3da86fe9a030f6c7e248d5a72a2352667c2f5199d33ee8de90dd19691ee683c856d0ad607d40f983bf01a61ee465a4a8b8b562a2a651c30d027e458259dd2a91675324e17b810e8d9b1b349a94c8b849e3c8a63ed1f5029a0d0212fc24117d62f4c12f4c6f872e103c8204347868e46f2600c3c70616300251ec0ad196a28f40be84f898bf051c0ec4c1f9dae499a1d6d35b075a16561fc8ef2840316541004ba1a066307a14bc3db1741024e2d783db0b2a0fe459d93e517fa1d443c4809302263b8c02081e8847f08fc14b907c8823104499b4c3380ba005a610c30725d12fe60348bf88e0f10447bb90ed240e1c1a0a6c13d029a005a1aac35519850c16102801680130c1400448b185ae0b344584c198b2e145a5ffcb9315c52e9e1dc824d23bd2e8e6fd81dc97434c241c6906296ef1ad460c471b85920e04181871a90130b8c1768808968f19ec6e648d589420a1a44cc89911aa04cc46048b78c523d6c15e480b968e22dc176880a968f0b5c16c880e95ff17e432a85df210927fe1f586f1082e16ec4ff901f24fa42dc8a6933923ea4e1490882af27ea45024e3d01f18b242dc0c48dfb15fe32d2295c6c922822fdc3158307038a1044378942282db15342d383ff0d6a05b42b28b46836f06dc567416d972605b4295486790ce022c4e34a9399262a3e126801692df25bc4a34a8b82da1ad47824a8798b231bc0678ba3185a3d3c1db80a71bf64b248b04a6d8b4a2dda534c4d3148b0b8ca1449ff87da02b44ff4a0b974e2d224a4c417038a1bc4123921f05e2035c77f84bd1f5e0ae20dbc1b70e8e2b8c2c685a50a9a2e9c2e2491f94d2247c096894893ff407c85b93391a1e075a133c267273d27de5b78984836f2ab438581b693a3093441849c18a9a45b24d8c38f22d910865478420934b27445f58a0a92cb0f644fd495b88362c024a7c3c707720d020dbc5bd036e106c388492f9fc24a740b047ef8c1e058239ec16d0fdd0eae2a6873c836f06dc1d5452b8d6a14aa39ace19211232b402b8fe725a90eae445874715c6153426a85bd09da36d2148c0c517fd06de0db8ae8851b1f2476f8d48836f06dc556426185be09820dbc28d07ce169c2c6874705220eac2698bc320421f243e68edf0e9a06dc2a68b9314062d345e091910ad6059c1bf8efb214506de269858d20420f9c51382f3169a2f048c8856b214606dc02b873520922a1a1d5c58d0756134c8108a2a8757035c6b942918b4e16341488bc30f923b8c76f83ab198e2e4c4bb43ab8e8e268c2d38f9b15210a461f387471bd6134c2c690210522331c4b1429189a616347d4428d851a0eac1488aaf128e16342d2854d0b8a1f2c39d8c3318be27ec20583e505ea10bc1d18a6685230eac1468aad081615342d2858d0b8a1f343a68291125e0bcc5e081670362371c1bf8c7c925f16342d285c50f923b7c84088d19726280a148c291128922b676f8ca2852316342d2854d0b8a1f2c39d81c505220bcc5a68bc11dba15e46458ba0852316342d285c518be1f2476f9081052226ca1d5c74715ca0a340e2858d0e8e169c1d5892f09a6317c2e3902113ae1f2c50882f10e76104c06b8b4d1782091c6198579057247a452643ab851a1d1c2d3858d0756134c5e190210f961cec51388ad13da30944a148ad85e6102c1238dc68757169c2c684d32042250c5e187cb0e7607142c68c5f18660eac1798b4d17823b742bc8c8b13810eae4ff8c2113610a363a38d01129e2ae49f188ad135216342a685c50f961cec6308b6f051a33ec52283ab12ca23440e848ad8b1a) (q (ReplayFast.packedGroup 6 0x100c10b487d821e017405547b981721ee4515887d0e162b3c57b8c6e80ef01dc5774cbb89b22b02637cd85273a2ba4810819589b20652595c7cb0e761f2477183e127e2073c0448b2a90fb1ee46378a2b10fa32ec9d28f51110132ee5158c6f0f7221f457b939d1ea2222a62ecf51105121f60f18ef91bee1624395c65b0b7a32f4276872b18b92076577887d12a11ee605c8c6f103a1ee4515489d8b524e742e287cb0e76503454689cf1e66249a3dcc70b0e8e46243a387b911d2154c2ab8e968f732ba43dc8944903b02e451580350e161d1c2de80e301ca227440e8e09181213bc6dd8cfb1976031c9ff4cfb8e56215244ec157103b4d2467d8f51103a507444e4cfb88024df4608842d10aa3212637c035133531560318c32983b28044d44ac596be216603493e6904310042d485c510421f245628858980722d40d2890897f3031c4454b278b1e23fa05cc0b915c5176e6318069157d02e65158035155a02e44cd85db05ae2c9c6318944964f134c56745db8e8e36140ab899b197a4d24395888a8263134c4c840b9933616a416b83f501722bdc9a48f5102622b745db8c371b0a2ba4680894482632bdc2518b2715ba222c5db8d8504a62a244a281310bb606525dbc5a91116361476683398aa206560348ac08173266c2de87110d760b5c5fc85a901722edc4a240b987d216a416b80b9032a23a419c8a8897f34d2456e89ef07b23fcc2a988e897e3162c4cf4b49829a0d0a3a9c9db11ae2ac43a9893092a7198434246bb8b6e1b1c61a8e0909ea14ac02c85391eae3dac35d44918cc21242397c72f0f490b3616b82cd12a52cf626f883a907b137c41e4b3787b22fb2595c12316552ca62d4871882df137c543413187b6163c1fb85a90f921f2c3ea8ee30e761e4c2e581e91d9e4e8c211803d02de04c45944b2b87420f8c0f480c525ca017403183c7210e47d2594cb1500f21c4a543c1730ead28f68d88c94806b00d45154a2785a6360a0a1ca87183a050c93281f0938f071489583ed01ba19bc93e92bd249a277c0eb83d32282412c88746978d2e0c4a48cd1b7137900d601a8a6491731f8c6a54725a0ea1fda148c70b1559014e26c8a96806b00d4385805283271cf45444035806a2ab2029c05303262c0457484030b4e24640b3840b1e3231bc17a8bcb20f60a4437d8ae30ffe20043928775168222e4546491988163c6408090a0917345444f5429198de08fc35a8a88847f2f2c5714217859a08fa0c9c03500a6064c48c89c7111a271c2058bcb15c6169478c82c50b1e22e462a822109be0a4410b8ade85232cf41488eec842f15146b582171529271e434888a92b715148db491980a600d4557819310e621a62c782888327064c4348944917b102c0a886a9167a403c3e3927d00dd22e620582f91e3121a677c8df7231e3bcc37fc56b0fd24a820c9c92b02923e442b583eb074a3bcc90c83bf25c5014e01a819300a6251437f91891db51bfe46981b706de24aa029c193006a2ab447483e3036e2ba445c8c07005e479c5718053117a215443486ff110922f60b68a850b160a2245ccae9117a20a40db88b90aae2464704893492334e7414448bd90522ba4571854d1173175c8a14395805e1d1a029c40b072a014c8dc402f8b42428c01781dc84a3160c128487d9e6627ea0c9cedb11d221f401a8ae9155a100c2c788b915ba19840c948b98806163c45c8ae30a9a45aa45cc3a307c6102c21782f527861aa45b387c7196921f643e81b70b1e2274475487d8b1e2ba444e8403117222f42a9854d0aae2b8c43e8289110921f62c782891c1221f245ec5a70b1e45948db88549173163c574889d0f72153461b89ee913b300c81047b98806163c8b54773912a23d477b8aef09be246226dc4db23691c1e6af8c0b225604ec2b78a3c8d0f06dc462423f8b4e1984327918c806b00d453241938aa6459201ac035047e064c34387070f7222444878bf918de4fcc5128a270a8a16941748ed68e0f06dc45e468799f61d1a0c9c23f032622444ad4193847e00d40c9836f121d064e01a819312b616ec38387730d0e2db45134773917a15345194193806a1dcc0c986f10b72071436384b71ec2271c39d8ecf165622e23b9d1c30ee62274343c7d50f261a1a3b9cb291d9e048c45c852b0ee52ca639d89c78f161a1e45c8687140522765948a2c806b08fc4ad8035112342dc80f80cf00c641e201ac891113a1d1c01a89c7159306dc3a388e1113e23cc26983db1e7d227644e88908bb715442ed49ff8aae176a44eced5128a02c444e83f5159223cc16b85a513fe4edc76b4ac987b60fd416b8f0708461e444ff812b0f0e2d2457549ff87ea3c1c0918dbf159122762dd86f1038a1b1c25b8f6111d20fd416b8f0702562b72448c8910e8e271c0db8b371139271e4e389fe966f23845f888b491230dbc4488b3707ea0b5c44f894d0b4a15347668c5712892cde4488a591289224644883f505ae3c1c0918b370d52403c564cefb07ea0f6c21187910f0e163c4748f971692155c5644b3787b6108c3c5873b276e3b5c2d289f520fe23ca069c4e301a632d405591349123071437885bb0d8e12dc7b0889107ea2a2456e8b3711d12ede56e8bb711d13d867b78e0900b21f4e814903a8ef7169447246d3831242ba0c9c4170ef61f4c369819328713cfe2d28fb284bb) (ReplayFast.packedGroup 6 0x205c0b6892681ef101407b451b8246073a10ec405273a03de6308ae28187252407b89fb0b520c540b2840907460f8c10e83070186448c8fb87c90d521b444f9421d935a1aa49668909139e27842c78c5a81ef47ec4a4831502ca0e8c1f1851b01ee0c1c4ee86cf0186179437a91f7043a1aa43b940f78b52227435492cd0a562544091858f039e1d3c39d8ee30f9603da44ecebf1139146e8fd85a9062a059420483a307c6146c18389dd0d9e030c78591230bca47dc39d87c90dea1aa4368821d12964704447451b935a1aa4966852b0246146c2c793c5124e155c26c8a3c8a37281c3a7851b039e155c49d4a079dc6273664a8a88935b119444e40c38d9e0c1c1d183e30d4e4efc7bd80c2929300cc4cd484587ee16a42c586d118c21f5459189cc8f8f4f843e1cee519851cd618894088dc70934068849d013e021a369c4e31f391aae06a8c008c8b1694884451ba7a6227ca06892688633cec92e862f0a7d0cb618383e30e69087618382f308120f8c8448e19043a086c0c691e301561172127c5c90ccd063e2de84ef18dd056617482df108902ee183883100020cfa019c5bd062a059420984310d5202ec0e2818f0e8e06dc01982f11026056406d84ed1a0230dc5dc8db520b21b8468c8527000d056605d831502ca10c40c7803305e21d1c0e2914f08264d840f840338e8e16f401989491e2e1c42019c747038a453c1f482470d52104c28d80d901b6093c196827f0066055454c40339fa6056499c803303ea15d4371424f81b603641278155275d093e1f4824725862c5c127451b838a453c5ab418f862a059405d81c5229e10c43548413031e146c3228f0523fd19162de90b71b7d146e18a8165017610c420986a9038a453c0c782470f863bc48ff424f87d2091c20981c516ae036406d91ff135a42bc0009250831f167422581591e82146c99c9276817702ec18a816518da063a0fcc43f09c612620c7c31502ca02ec2de8a06828b169c64340bb9db610c4603814505fe10c418a816507c60e8c9e18a9323fe42dc18a8165086216f41d18a9303f21aa41f193c323fe063c20992a1191e15dc8a6819d0176015c99a92af078e357a0a2c4310d520c540b284130b7a304c0a283991de21f1c64791ff03f2453477687c3017615d42bb824f0d56195c99a414588620c540b285bd152605143698c14828b10c4549859d0d520c540b28d4307721f0c8ff84f7028a19126a1c31502ca10c42de8a932786305660a871083f31aa420981c50b723824778803123fe07e47b74a938d521f1a0c7c3e308260714183818f184e0cfc97a8a9298270c540b283a318252d9e6be86831b812d5e12387c2886310c476d46a38d46478a45dc6b923ad1f0e20992c703e110c618a81650b7a1f0c1838399031e479c21887110b7642dc5fb82b5082110c61cc8307082607141f186b923ae309c97a833f1f42000421881f08f870c540b28b670de216ec3858c6d216e407c3e18d431d2e1bac5ab82ff11753a5e18a816516ce2e6c18a816518da16ec3e18d019a0201aa6a1c413038a078c82c4b9b8d4e1a8c36c8b9a96cf0c540b285bd16ce281e9758a070e212d9e18a81650b7a350c6df82ff07462d9a6dfc2ef0e212d9e6a1831502ca0bfc1f18b670dca4b9c980911725560d0a5b3c31502ca104c6a1930116ce07c464782a100560c925b3c2ff26c2012c5b3935f05420c926afcf290585350e2de92eb062a05942de8fc90e2134069af9256951f2a3c9604cfb9a8614a474e43e19af608e46db41cf87c2163c0e74ac98a1e2b2415e481389a6137c4094ce5a4b6339433a86791d893396764867f1d8d31be6048db498270f8c209842e973744e48a04b57856a49048f041f9893a07e2564c2b91e3a1fe431485d293ef0bc412383e9162d25be126908691eb137c44648dd8bba176436b416582ca23a2458c06d11c11d7e89188f484d309a440a475b8b1e227a322d3a706851596322865682cb02e42a68565145600d43ad8b6f0b161d7c20381651bb22b723afc40116de2d5c3af88030b16163c38587b9180e42044a847b995de49b4546475b8aca00d451580b90eb61c2c2a687b9173a2c9c60e47b98e1615345f88c1c8eb7159401a80b90e1625dc0b689a88e57137c4374565817228ac01a85650e56234c3ad88ab07ea169416b87b90a9622c444f88dd0b1e14bc3548ac9103602c467248b18a3e4eda3dcced7113d1d6e4698c0711561d6c2a288e28eb723c42c58c131402059c0b988f516e2233a395c75b0e561ee40d289448f7315342d283f505ae3b5c47f475b8e56179c4fb472b9daa06da2b2c0b9145600d4474872b0aca163c59385e712120b5c20093b927c115965b785648e571cac3ad88b10e56100446b87b9180e23c23dcc5a50b1615145cd8f968eb7301c2008b571dc61f243c48b6f16ba4eec5f589f28e5722ac2b28c0717e115961668a6d0faa1e4c9bd898482cb048c20085a50a3e2dbc0b585650eb605941bf86af21da4f7c7bb430187c2163c2d481c121021e143fe83010e763e2c97240b995c600865158c6f01721ee4251802107c633ec39581e3199e0bd4251802103c610042c685bd09a61e9c63a80a88e57128c010872b1b0a25ba395c4a30b1a1caa4b7c5a900da2f0c3e5873b12dd33ee38580b898df02e43dc8a2b006a1c2c03689a895ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9940b989ce8ea715143dc472b82920fac0e18307081a22ec5fa42098d46106c0198127074a3614104873d26f21caa39ed0dd02920fac8d785a125aa077c17f873c8e570f6465e8a4484131a8c20d8033024e05243328d85041243741fb83a50b520fac34482ff0e562e843e485c70ea632f2395c965263a213a351c033024e0e941f586a3231e026c05392e30dff01748fa46a38066049c91581490e561c2c3328ae30d464f6437f46a3882a1bc41d2814907d6070c18389dd17ea4ac4351472b8066049c05d922b074a16a43958ae30eae0bfc3ad87c91dc642ac55c931714f11d6e5ae85c709be21d23abc3a5029250cc6fb92f1017e30840d08c528e571cac5564753a35e168496a81df0e7b0efc1e3928b01691cae019812704120e940a483eb0b7a3be4a198df70812314c2b6856b221607541e387e9004e0b0c3fc8cbd09da083ca2046ff8b521714362c7c91dc642ac53946bb872e3082355c3d905c63fca344c58b13e514ae5e189e6899727542a289d687472f0c4f1412793de049c1d140098b5217143e481c104ca30443bf803d0011049e295939d0b5217143ea8793099600cc093882d230e330c49841278a564e742d485c50faa1e4c3e5873b0f923b8c265828b27e24f4c0488689111e049c661887706a623da344c5a90b8a1f543c98cc30066461c5564665874a47ec363906d0cca198c89c8a5725ba1bb2295c52b07450e864cb8033074a15142a889990742262a295c4cb0a5600cc56e8545155a0fdc1718bb715c514ae2658033230e222a28dd12313f5132e4f7894516520e8e05d899a874347ec363906d243a44e21a9d2ef008231e2196c68911f62552151c17317f90a7618392890396053210ec5a90e89072e0e489d0817702ec63681ca840b2f040be8177169a15dc8e880d70826018c83c87bf151d02ee05d84130066072c1d29215173642dc06c80db029a0d0c4a791170dda1b14380925d05fe0aea0f8c2ff2581072e05d8b0082db3bb41268fdc82af2a345c98aee8177104c01983a11e322ccc385803301763be46fb86ff231d02ee01991871796104c1f183a1038a16f405d91cf02da4e9465e84ed0182196c64f8db9180a072c0ab8927011a219a0e5c90b15b505b620983e3038a00cc8c38bcb0176473c1d088bd273a05b40ab89250066461c5e58ae30b4a0696437872b236a273a0b6c033230e22f49ce8bcb15c6169447a85c70f961cec77b415795c61ad41ff8b43000e133460486df0dae18bc3168be3064902ee2098f1907420f8c1e3824d053a07c40be814d25c900ce05d831502ca069417887af01760c540b281a5032600cc0ab816d0e8e0d4c46f877b0b8e1f247718747039623ca0d2c0bb062a05942de8f17034a453c3d7857b0e222fdc1518410834b02ec61b85a5032600cc0d2881306a6171c3e48ee3039722ac85588ce834b0c540b280bb1e2e30dc2d2819300663b543ad81a50396232c0b7880e8397206c297889e834b229c40388a51e06225a0c9c0bb062a05940db815702da30dc2a686f103262eec77f4193862a059405d81b702ae05b476a819282db1bc420a921f07d20bc4058816d27ee3fc20c9c033062a059405d8f17186e078c2a6819b03260b140e5854d164e29b43e687d50e9a1e4c806873d12e1064e01980bb03c6066c61b854d062a059478b8157032602240d281cb82d6346a0d2cb2714da1f2c39d8985274623fa0c9c41507d2091c9fb82850b8609fc7f88c01040a3c520b6c3e9048e0bc405886e313ee0a142e186ab002d055e05d831502ca3c5c58040f18b1623c205dc033017603c407bc1b71b9216941a988ab116a235c47083d905c60fdc2698f9881e302ec0198dc901e2169418a8165081206dc47080f71eb903c60db88aa8187137c44540bb91d2055c06180f1099605046038949235e0fac0e193b702da0c540b285bd081a0c1c1cc86b923ae02ec126801704362fdc388416d82da503453c88451519055e18a8165018625240788c07041205b40ab8a79151a273c17183d90aa63fca0b6c5a90b164eec4f988b31519055e232940c81ef0e8c77190ab119e0c1c385875e81e323a406180f115c615348c48949039603dc280913f173a41340448c090ac61f243e78ee30e72325476189cf10de0b9494f40f782d6153407b858b2826137c2b187c91dc64bbc3858aee81ef05ac18a816508120fac0e18033198e29b43e487cd0f661d3407b83070e161ae457791d7168240fc61340f78a9a064a078c0c32312252418a816502ae08249a48a8902d250343ab84df2849030e47480f701e2030c0b681a5126225343e38908834b00cc06186450b1e06943a98ab515721aa42a6940d14f22fdc5b880571de206620b6c40502da087449887c7129908762c781a5198e2ad207bc0c301e200cc4d188ff14162612078c9490b5203dc10e8c03272206941fb80f119862544493878914ee2dc210ec0c300661d4c35d8ab881ef25242d480c3062a059420280f7126224249c880f11986249c3c4840d060e43ea07bc9490186069455640c38e1623a44a480c301ee27ec202816d93ea24242c78c6081ef030c4a480f702da25445788ebf0b1e29b4a0687cb152a1cec28d8dd882db25445788cb1103903de0618949074600cc10e80f71e163764196873b02461abc0e7900102d6253207bc0f70b1e) (ReplayFast.packedGroup 6 0x1e4c0fd8851165a04ca0fdcae316ba1f543c981450266002448191fd07e6485448a41458266049c004888716ba1f2c39d81450e1651420a2c127110e2d743ea87930f961cec0998009105a4c2442184af242a216a099c145179607ec099830115be0d54553414583f604cc18081450e3227aa1aac7b113d50c060998127110907ee4a08133824e162c4a2813303f6169c18093090e761f2c5ae85c715c62f2c199c4df10e50c060fd830100122f2c52443018012217c53185a70012151448c42cd80122b8c42e895b136d07ee0fd824197962aba0fdc009059a0c02099c9450b16049c12081fb02660e343a841fb801207ec3d889bc8483002418082410e761e2c99f89f086034c244318b8f1389049e4488126859b1cec3e58b5d15c505ce2078172824f049c56e4171a3760efc0c091bd0b1e1d44091919d0601049e102894502e200d4984873b0f161d3c76f858b059a049c8de91c3006a21444d285a722fe1abc5a9830180c632d2166c03526121cec3e58b5d0f160f7c2c58127146a45e2165c00912350a363858aa684cb0e042ca425f94662bdc4fa425d8012298a120c00914dd07ee004885e82eb137c4164173a006018c1868ca682e305c410280351796102c0b991bf0736400c031830d196905ce57481bf15c627bc89e8a8882e308145154151a0961922093c175024e46fc0628a0d155e100c0a8412782ea00d45068127237a46ec06283f1155e054633086fd10021dd40b94127955e28340ba81bf02a21ff440088030e761dd43c381710b26022409380c502e70ccc4e9412780d2324c266812682e327543db8a7482a305d463241278b823e5454d40d58b823e542a2893881931b8c43e80d50177018c00b40b982e61afa004c0b900120c5405d8035006621046fb8b268173002418a80bb017200d40b88545133e0c5405d80b9024e28ac06480090b4a00d401981510d52491c9ea81fb059a26141fa83d91f32097c12e84cd0c9a02242558f7d132905c60938315017628ac06480090172169401a85c50faa1e4c5f5897e824f002418a80bb017200d451580330e1641ec8ac8c1c8193002418a80bb006a2562004c033001248ac18a8033001202ec05c851f024e2b14093817101920c5400480bb0172147c12083150172151451584010b4a1dcc2a28f5110e9049e13281710192049a132c17101920c540198009017602e428f8a2b04ca41ec56285450a3e223c3b88ee30f122fac9ec426582e2032418a8033001202ec51580b90b4a147c2e287d50f262fac5af86bb051905c60648171062a02ec05c85450012147c4f98241973a0d520b8c033001205241f580bb14560e949be884d231e4b9404d80a70dfd032618a8033001202ec51583a501722fbc3858c210ea61004132817314022a52004c033001241ec9ce40098012032418a80bb017200cc28f907b10b1032618a80bb017200242a280c907fa1694515803302e241ec496882b27222fb20b8c033074241ec4474009819200241fe8127862a02ec51584010172169413285c502ce05cc3ea8b7106010326385800987fa0c5405d8a2b0172049c1f183490596002418a80bb0172152c5158401006616945568beb0f123b8c76f81e70a4e2e640348aca801316942e287d50f262fac49885a50b8a1f543c98beb0f961cec12093eb14a6024455c840104ca05c460880c90dde00249fd42cb824e0ff418a80bb145600cc05c84cb20f61514200888f0ee20e841658ee3269e24b2265d37d104221da1f1c315017602e451583fd024e132c20085a504ca17140b987d506031e4c5f58a78824f0ff418a80bb0172049c28d854507c600cc1839137129600cc1f18307226e00cc1d280bb14560c04577451b880e0c1c18a8a2b080200cc1d280b90b4a4df413285c502ce1f2470c8c232246225402e8714824f0c5405d80b9024e132e2a2803320f61ee2093c315017602e42d285c50f961cec515840104ca05cc1fe8033024e249c6128b2b14022b6a1fec315017628ac20080330172169428f83fd0a362dc40b3826503ce3b8c3c4870b09964e44627451b87fa146c58044cba0f6132a28dc307062a00cc1d280bb01720f8c89b851b16ba27ca28dc407060e146c3e443fd862a02ec51580b900660ff483d875e87fb10043ab425d97d62f4c12e40098d6200221d0c6bd0ee10d565718aad13de330c3c48ee321562a22104c0010fbd049e0d28926817700cc83d80ba81f725dc4d48b93134502ee05d82090066049c39580fb1b0a0d544ac8bf107fa19941d086450b8919965f8803327c62b142e24355806603ec8c380bb0412261207dc0fb01760824019812717e21cac4ac835515c616941fe8b5d107a171a1fec7d50f2603aca044355817600cc093814904121cac07d895908362fc41d286650e7a32f439a87910f0e24a207dc0bb041200cc0938bf102922614385943308123c6404482c501f61d1459e85c681f71f3c39c883f09be03ea146cab5051a29ec1fe926d02e633a4559428da4da0a345ae8a74841300cc09386a304121cac1aa86ab07b200cc77c858905c62b147f946ab93ea273c0198ef90b120fdc0b98ac504c90d5601981270e5608243518ae30eb61aac2c5835515191aae1fb85a90d5615143b9c3d9263a223a3adc12700661a8c395820915c61a243ad875f8a8a27ca3adc3f70eaf)) (q (ReplayFast.packedGroup 6 0x105c2dd86f1024e16f480f81c502fa05dc1b6816d0d720f4c2be824d1e9a41e4225851925ae009c99a41a58176030409380090b7a06948a083ef082e1bc40e28e152096074c0f784bd2676485418941ef82fe45a20e9c3d304a2206499a41a581824504093930b01ae501a0b6c59d0b0e12745e840c1818208fc09380c115c616e40c090111b2e05b457481a503a61354911893d0f62278a0e9d3a50d5e1b3c16e8b4307fe29ca0d2c0bb111505b609380c115c616740e285b9030213d429d901126661bd424d852c82670c0c1c087f08183049c2de80c117de1c42060c133017632f42de84ed018216944a2816d236a327c04689e882db02ec0998cbd0b7a13b432d80c1180a21246574133824e3274099414f89be163c1ed919e82672c04099866f0aee15d41cd814f237d04ce4a281330b4a02ec0d2414f82fe049c2ce80bb0b7a053c09f836100924cd48e686570bbe05b20b8c2e5092105b617c8225205d04ce1a480bb024e00242de8b01074e053c099816d05820be411086e50fed05b64a28133006a02ec580840b024e0e9c2c7816d03ea06f42ba81231e6a10fc604817082db04cc01a80bb1602102c85a85bd024e0e9c0a7894520f2074c8ae83bd02da06d4807417182e24ff20b6c3df0b1e16740e280090b7a13bc60482131aa605c40b681ef00fa2c944bc8dbc83a702ec09982f882db3bb42ba90571e6a048c22481d3011205b20b8c58f0b4a46ca099c5bd024e02ec58083a7029e102c1a48009027e05f40bb907923fe09344b78eed011215d42bc8171026610ac54741718816049c4a2858f0692169405d81c50012415c79a8123087e30240b8915d07aa46cc0e94171885605c20dfcd451d7a1494751417187a650d4927416da66a1594843413f991e04fc0de414f829e112c03384ef004e425a099c413038a05dc83c91ff220605b206bc14f0896146205dc89102e605c44e480bb02e2035c0df817303f604cc5418af7141104ce0b9813314e507ee0b98263150506fe093817319c6249a0b9d1d102e5035e0b880d7051605cc54a41718176090457481bf059a07ec2d3825d070221440b887910f0e14aa0fdc12719c6241a0dfc0bb04822ba42d3825d0606049c1ee8265037e0814154878503f628ca154d0d702662aa2102c1bf07fe0e040b8871b10fe081451042658482049c67182c904822ba412e812719c60e0413282a916a222b43c4426599c60992154cce303f62442132d0d71285097601a90d704b907ee03481fa848327bc0938ce304820fec145803506062ba45c987fd0dde4d1c0df89448483035c515824106062e4c3ff877d0d6a0ffc5e0816707060d5a120cb93100a1e4c1ff8009006a04cc4de9409149105ce1cf817281af28e405d89f101ae251c0998aaf04c62b42099c2f31b8d02ee0938133237e31640bf80cf194602ea099c12704ca04cc01a8c2905520abc12085a718ca1ff416481bf059a1edc5488bcb14f10b364fa8bcb13b50b264988bcb129909061208ae4855f00247fb93f305ae2ba42d38ed88553049c0998265006a30a45748a8917261ff44a281bf0f6e27ba132c133145507ee27a8346828b0f5c1324133969a2f04371857502fa05dc5e8412795ba049c0999215188e1c2c57181450a8a16942c5800914562ab47fb82d51e1a3e5a0a2c88b112204ca093c1270266311c6368ae30a8a16942c58145203e059c85b92150e1632f42e087c90f662d043579141055207ec14689ef15122ab41ee8300851b002453241fb997a16f4276865b10e6301472682e31099051661480dd096904ce56e8133024e2ba40fd8145051a2b8c09391bd23760ed48ed856d23862f2c9eb85a71ff61abc37d8803100a1e1c3c9800911162ab47fb88db19222872146c88b051a1354567428d8a8a169c2c585c10f923b7c5c98a890cde05fc20791bf073e15ac5d691db1e6e0edc5568bbf06ed05160fd8ae90266049c5b08ae30a8a169c2c58145197a17043e4825f9dbe2e4c54441458cde05142b58147004e07620fdc133024e168406e81fb237a46ec99d83b5016a07720fdc12715d204cc57180dd03f62d9455641fb8a8a03742d3858b00120fe47fb888b1f2e0b8416a89b281bb4d3406e817720ba41e206ec413191e07d409d80dd0aea2be205ac04901690516337817f22a504ce09989eb024e04cc0a28c2915be100c10b8ad4828b035c5124133824e035c2a18c2902662b9412f8ad68267049c0a28133151215142c58ae90d6a4fea099c127028a035c5018133024e035c50683e70816037451686bf02ce13048508147196904ce0938543026627b406b89af028a272406b803507ae178c4f84133824e150c571814501ae00d40998a8905920f5c1328ae88267051406b81330069051606b866f18b2103c1cf856b20060edc1868ba282670f5c1718a2d04ca280a06bcb4d1782035c2b5857702fa05dc6fd830f18be005a093c133028a0a340998009024e07ec85b412795c616940a28133024e4854157894b0e323c0c4e542afa7fe212c43583f30ee505160a28133216e00240fdcbcb082e1b1c25b83ef1ff60abc90a8762828b04cc093814503f62b8c2d28b5d0f961cec984870b059907ee099870b125605160a2858b02662b8c2d2854516ba1f2c39d81fb26120f6c8db8009242a26d4180c3f3263907ee5718b5d0faa) (ReplayFast.packedGroup 6 0x314162823e8483251402a8707133508fe63a810e842f0e5c14e420da1fa2352105c40d234507f617a88a0836f0f9c1ca41938002430205dc3f70175008628f8020805f0f9c017418f87ca333a020c253008105d60d1819282cb0c540b2411f823e1a5a0abc0a51e45044e0d181b6816f162c05b40c189ca184a048c3bd097501de30c93fc80ab27bc020c175018201042d48719111501060348ac1018216a40ab84db00821c2c06081570b1e16a40898c090b8e1f2c39d87c91dbe010403b8bef00aa3bdc4c0809082eb010403b8bef1289055e089804100ee0024105815717de16f40ba81fd2619055e020807717de0b2a089c18f001201dc0898a5b0082082c0fe83a71a9a0e0c1d88101021a000ca138a7e8227044c06080e900ee0024105815703fa13641d8810d1aa5055e2c785a909b2171c1288a6e8227010403b8bef126a01dc004820b008201dc5f780c1001224841d381c105be136431b895102ae1f741068661129a244c2a582f303fa0b7c6f340d589aa46ca03bc9ef00ee2b72047c64f011e098203bc11301aa01dc146888b00820e9c1f3800909be08fc5718b89042e137c004936703fa16f49a8423f8a8a363411f8319062e142a10bcf3901462972089c113042e16a438c8944847f41d46aa421780ee222a089c113031f1c2c020411380aa01dc41f88ff022626a206ac23f01a9044e2d3871881ab01dc0c740b99cca39ec2848cfc80ef01a402a804101aa1c2c05c918907ce0e9c8c88241022601dc2028ad5042e28ba120c551048201dc2028a1b042e2af2120c989131e01b44af40d58482035402080e90e164e744a08069158e16a426c8aef0b8e0946810809084830ce405c4157924e07f416f815707060bcc6f2423f8aa22b0206ac055132e015405c855100d2263205cc0410e1602e402083a701aa462412080091c3a3434111823f0cb607f47008def070631cc541423f8cb610d473c8e01045a3882089c9951352169c08940d581720354106cbe727de01a47ad4157924e0ecc48940d5847e02e402083a700120354179822303fa4e648908d5481ab08fc02083a7001207f4491820d1aa902e606a864f008202e40ab84a30cb6002470e8d7282af0104385800900aa03544b680b9008209040ab8a2a84830f9c0f5c3a72321055e200821714dd044e25189a9026237d44b140d5817201048c48ace8173010400480c1048202e438585a9273a03a406a85c50f961cec089945e81ab0e9c9ce8951129601a420284070b5224ec26c8b9501aa244c3e482f323223b8c76f83b7077207ac4dd80c50cbe44ea05cc0410e1616a49ce80b90b8a1f243e58edf0e764c240ab8aea8173253449389510172252a120c0410e1608fe06080e9001224840898a6e80832ab402089ee83f7169c0fd40db81b62182020c0410b1a0f6453480c080830104567422196ba2b32020caad008227ba0c5c2ed2695010606083d90082062c80e87891dc62c042e58167044230d457190ab029629f454442218b520fdc9a4931c8317062c44540db81b621ba0fdc3f90acd073e25c851483172ab40208b210772310409d934d015e2dd42d0805501820fdc0c58689039e031453587a7099a01a402e917301cd062e59083b9188204ec9a680af07ee16a40c581cfa10e30ca079c44712c102ee2028401142901060208aac81171634a2b40418082031404585a907ee07a47718789198602ec04585a9008203141fb81e91dc61e247d6852f039e00241c68842811701544ab81cf0176163c02a808b0f161cec8d4883a811701540e780bb00820314004933f07b6163c41a808b05c203ca0e7c0bb0082031406081cf0b520fdc0f48ee30f921e2466183a2839f073c1fb83db0b5203140f48ee30f12108c3ae87750b1e4e0c515867b0531073e2d480c507ee07a43ac858f1dc61e24024938301a2073c2c7873b274602247678123099a00244de930910a227ac84b844b002e05b44e741cf87ee16a40c5c0c50f8607a20b6c179194502ee02080bb018a16a41fb81e91dc61e240048907267e246a020c04102da07ec4e980550316073a0fdc92b02db01040b680c10a5e222a0b6c16d0175073e38c887282db241c414901d0f161cec3da41138b52163c2e28a0101231f2477192ef0f961cec2c781cf27e202440898ee306a504be1ed812e82a31b24041412f97fa149c59d412787ee1f543c99266824b3b8c76f8bcf25dd01060208aac81c30e3462840db87020a8a020c9ef0182251414683db0b1e0fdc2d48cc305c61e243c58c631e0e3b8c39d84cd025e04942e581e903a2022464980e90516010206cc3f512c1030602a899a8177015447f4083873e4da42068e0d002d0156060870b0182105c2dd80bb024e036488880d90182105c2dd86f10176049c0e2800901b642dc0c0924b09ea14ec1b48dcf00aa1a5407080830d19036e05d816d197a2b8c00483ef02da02ec06c80c1082e1bc40e285bd09da196c17d82c71c9242dc99d80db0e020544728817f0a4e34d206dcb910d6d03660fd80db024e03647a680c1280e00b428c82058db24c2c8a041fba16e03020b6c0c10e16049c05d80c10b76105c0b691a501ba485a0d2d2331e9505b60b680c1034a00241f780bb203e105c37881c506da484a0b6c16d0349074e2ce85170a3213dc2258af482db00241f780bb0182))) (q (q (ReplayFast.packedGroup 6 0x6c10a81eb040a299c0ce80a9003610843c88787042e27fc5614217815e0c3a10ac19d0042059400d81ed040a299c2d4801b08421e443c386d115bd0816010801b11d507b616081eb80362aba0efc12f1b1906760ce899a83a7006c4d441cb87ae32420d7c01b16010676515888b235605f600d8ae882ef006c4a34151a2360152098c01b1119049e00d8ada80db215c00d889500da220a045c01b10f221c4036885280b30fb40ff8f128037022c02c8009006604c402c80090e1600cc00d8c370b4a05dc093815102fa137c5ee85c7278a36cc9ce417da7fe030c2e34151997a29c2093c08b00b200cc09386f10012105490f80f70e16006c0a841778116016401981270de2002420a921f01ee1c2c00d8c370b4a091c1f481c31daa05248e78cbd200e44e40a885c70b124de40ef924704e24bca0a8c7d50f2605441738a8882a31f543c9929b10dd049e0458059001200cc0938131874a2e6c15741278de2022c02c8009082a487c01980f70e16006c61b85a505ba04c4093897e82630ccc2e3412780361b1461b40f787d20e5c0e58217060e1f7c9448304815b25b48e286868117022c010816500b30164532408b80b200d4045817512d21c2c02c808b02ea28ac05685a9024e3fe45f688608117016401a899b00b228ac05683f5006a16a407b812702622fb416a8c83018e022c1d7875d1dc61dd43c48295042a2fdc0a88ed5059105461738a828263016451580ad01ee049c0a88ed527fe30dc1fa813105ae4ffc2d483f518ba302476b8f070a8a048c897888e82a3049c61b8a2b015a4e841fa9445026316a42e387c91dc642ac0f3822910dd049e05680591456217c297808b12423b5452f40f78b52002402a88af166e2032056c0590e1602b40108165149102b602c870b015a05d452840ad8e16016401a81eb01ee02b44bf40f785ba235a056ca2b1ea20d1a02cc059024e472439d878b16e60a4202cc8e9015a0a440988127242a163c385801b00aa30dc2d285bb00b2030c2e387cb0faa1cec3c9930927fa2144091886f151a03dc1654131824e163c02a870b00360f5c61b85a501863ecc42b8edd07e64854504412780b2251207bc20503a6035c0be817723fe4c3a075c83f1202258a069c4b1055102b6130870b00b20a44056805501a6169461b40d39336034c297894481a74ffc09340ad859e227a02cc05901520a4407580ad18ae0d4c18040ad852203ac1c780590152008418a80f7203e31047f08037015a2b8c620901f022a16ec20b927d216e3b545a685a1015e1b1c25b8e1501a61f4c26440ad81523104091901f022a059c2dd841724fa3b545a680210a3e15340ce81af015a1d3470a87cd284213345a740f7852203ac1c783d72692266c2d483f708ca159a075c26100b303ac2dd829103861bc444580f702260e3c09889c100b104c6232916c80b32b8c3638f6f096e016424d849d207618a40f640f781d60ce447440f19ea60152075c70b052203c407580f700aa070c3788131115620fc1c7916d0a9a155c571898d0b6e1b1c7b792d900b24fe2098c2910b5223a41eb838f252a2ff47758ae281ef015407b40eb81e20fb40f18ae30b4a3b54089815505220f5c1aa8841115620fc098931d0546258c07580a102a10d56940812681e303c40f18291133601542d489ef19861e443c388e90da22b72078c0f115c5049e061812681e30a441aa8055276e03c445589b1107d03c602a85a507ae4a541fb880901e23e5a1aacae31daa0a4465e85a526f2266c093c1270b8d036e06d883e86a71b1c2db81c30de213d47b785390936127402c81ed1e9e18a49cd8c48868f1c2c4394339882e16ec18a86f100aa47144e3431b9daa015218cc2ed05c6212a187c6d3093a0c3a189c74703c60152075c3f701d50c3e7aa8d0e81b30fdc06c430193364a5457142dda70e4eec88d85e6859f235c40d852f115507ae02a81ea859b091c17783e5170e4fdc18d42cb924e38bc54142c9911625142c78f5113350b068c480a8855f486ca0342a997f2215a151c59f25490a76025819883b33fd489281d883af0fb40e18271032608440eb85dd285d0a666aa8d2319b50a3644c8b55025b04a4096892c84c705e46ee414396420ed40a18c4084c3008447442518042234a0f5c009118906561eb8fc4831f008445440ad8b761042054cedb00430154056858f00360bd41f283a703d610bc1df83c107e202a4058806904fe0a140ca931f062a098c010818f099a043c06293e71821063e02a801b05ea0f9438581eb074e10bc515818f229602b40ca83f10b1e1e9c072895c832b015400d82f507ca45744cd40ef837a01747a640a980d203bc00d805505ea0f941d3842f07e216f40f5818f015a163c2748abf015228aa077c05500360bd438583e503d603948ae80f300d216f412884e91b75006e00d8aac808309048c9401b808202b4130828d094606542d4858f2706318c2e387c90f963b8c39d85cb27463b3c00d8079162a03bc396428d815a0ba42ed42658cc22aba131c3e9226d09865808891133504c60988fb284bb0f6c3ea879322f109464c884cf131509063308a0c815302a43d3423f872e2d8a0fec3d7059e45f2056c0ad00aa251417a8b7b074e31dc1e081fc815b2ab44a28055015a302c2c48ed516f6090453283d70b7a2b3c26993832852) (ReplayFast.packedGroup 6 0x171c65d91c90e761e2c0be94050e9e02a401784e3087e2b8c9668aad08120bcc86b80210d4a1a842e993271335008623194008037014c00d817d016e169c4458021186e163c01a8c0f239100d638c88b48043222c2a6858f0b4e00bc38c814f09be22d446b85c705de0f943e48edf1726451c467401b80aa006c1d380da8037014c05b801b00aa078c445814f0b1e00842d2802f27b2137c2e387c91dbe04945c9898500da29e200dc035016e0f7c2c780530042152c2a285a5005e0154123801b15de2b2c44a843f09be171c3e487cb1dc61cec8cd93fd0112048c8c092970b0206bc20483a705de0f948ae83d30186047a01ac0b707be163c01085a5006a006c56d889501aa08aa036c39f0159014e029806d00a600bc00d808b0b1e01dc8e4873b0f9617142d18b4d043901de130805280db169c05b858f0b8a1f2c39d91c904c1014e029806d02fa169c05b858f0b8a1f2c39d91c90b4e163c2e287c91dbe206c46791b7172630dc45a406d805e006c02a802103c6091c05b8b6d0f923b7c03680f1081201da078c021016e2db43e48edf00da2e4c53c83f904b901b605b802116da1f2476f8ee300aa078c017801b01e20bbc1f28a95215601b2078c0b700422db43ea879300362ae44288a9480a706bc02980b702fa163c2d385c50f961cec8e4839d005e206c8db8f1b1169036e78d802e80a7014c0d740c3805e2e1c17783e5048e170c206827f27ee09b496780c5006a006c4d488950456079416681670d9902de01a8944815b05fc8b8813e811700d40bb407787ca0bbc993806da2ba03ea029c02f1e02015201ac053006a05d4532405380a6106c0d7405380a600d40d7806d0a9a2b8c04582c1186e155c03b899b0226273454489ef15821d641c2830307ba1de40564077806a06bc036854d15c60b041f381a3005e0e7403b406d80da137c2b187cd0e9a06bc01a81130b42428c09181b280a701b4029803509be169c05b8adc815b4b649a292cc80db06bc160888a80a701b40f584df003600d40898053152a02b44d4808b1daa3ce457189fb01120eaa056c303006a0e14074801b0226168464a89370eb23b8c57787790f922f642b18acb0a9a10fc61b8ae3238e27ec966812307ba0c8a029c3e701d200d40d1802f073a014c57180778ca649e2029c02f006a006c089854d0ac61f343a6807715de014c4d4816b241d01de01a85a5016d01b60f6813080a70f9c3e2403591d2014c03b80c3063601b40178055238a008401a884107f2137c5a186b512ed00d601a802f00aa091c1f680ad0386036a01ac06d004216940178055238a210401a40db82920e5c3ef8001106101b618d802f00aa471407884df00da036a078c58d13262fbc4be40db804216940178055238a006c2e387c91dbe444c9f4406d805e01548e2806d12fd030e00d8077005e01548e2899c80ef0c6c02980db0042030c93680770b1a2a0a06dc05301b601dc0618055005e10142c680210386137c078818b229e297a078c7890f2204949ba40db805e01540368053270e01da061c0770b1a049a03bc07700aa00bc00d85bd09be2d2c3884077804201dc0b7801b152901de03b802f00aa0fb40e1801b018629bc0a48eff072e0822061c3f700421694768407780aa00bc00d807700da2aba03bc02100aa00bc889801b154a29ec26a8a8680db0bbc7b9405384c220540178055238a20fc010813124da00bc0e180552226014c430914f10dd014e0178055238a008443b83d70b4a0c5409883f900a605449d080db00aa0fb415180a102aa05442cf802f02da020c9c086af1686018443d40538042504c1eb888f0a8a0e340fd402180aa008461b402f805e28aa01ac3f91da100be0be80350186006c0728053035e01b4089817d005e2b8c2a680f0806b01b40be8053006a01dc102894481e319846e2407780a606bc00d80e500da044c0179189110e21542a68dc480db05f403b806d018721a44a2407791d200840be806d27fe030c810406d80da0c6c474406d80da01dc0be88b100a6022c571817d17de175c0c7407782fa169c0298035062a03c418d807681e301b447480e906262b8c0be8053006a03c40c787d50f26072c0b2418f91b608820b2caa10511050e581814281172f2c0db406d81160b04036831b103501b604582c100d9022e130817d0b4e014c01a816502fa169c0298035032a022a0b2c31b032a203a029ca2b00a60674010816512d208540c781d30806014c00d80f313761ff412c88fc842b014c0ce802102ca25a40c781d30b4e014c0ce801b042a0b044bf421587ae0e3c079923a840b472438f874e831f0674029818e83a7074c029c053145501de14888d280a70674029817d0b5200840b2820500ee319457e8a6480ef08542c7802102ca02a44729081118a408426c87fd11b21cec03b42158b1e00845b788e8840b00840b2858f040a08541288a60842b47243a78edf232d081684088c511c61d549844053928a08a410285a9033a00840b280a900a60a5410b819514aa42042ab84d92805014e16080a9042a085c3308053152e464c2ab9402845308140ce85a9004205941148295055200840b2908110061e1c72c42a98b52065214ac5a900420a460ca88c484530b04114821484a3154c5004229954e19842c58553190908561608250840b0674160802102ca)) (q (ReplayFast.packedGroup 6 0x3565869285000d02fe2cc8f70816f103488240b5891a4fba047c02115c646f48dd8b6126760ed405a911e81030204556407780422b8c8de8077237502060108ae300a6166c0548081237a46ec5b0933b076a447c05a91da8103008457180530b363ff40478081016e266a040c4f5010102de05489ef00a61c240108ae30b62023c58c942701523fdc80e87891dc60b845328add15122ba412d92ef18f2090c122803d0269023e054899b13de0fdc17092b30f161dbc567808f14c902b625c90fc81530164387802115c601648898d0d074e2e2484583ed038602b421481d7015200c405b8f370ada15ac9518fcb13be0f4c14385392206231c37640b79712070c05090190d2a020a054c02115c6016488983a717122f2c0548a5c815b002402c911300422b8c11183a717121c2c8458ed507da31dc1e080b709e202b405081ff0092039404186df009e23bc1478a18816f0e9c5c4908b14ba02dc0509157218902de1f68b8918ee29741e08f8c815b456c86240a981c6110a02cc02115c63b540548058814735d46b082351afd01660108ae31e8a016438840839f1e005c52e853f08ce414a02cc02115c6028c04191c5048e44ac1f685b7082a41b43b1944b0a7a48dc7c780590885020e89583ed0d9e061c04190e501420772051c02115c6028c3638ed50e2202a62cd8ffd16fe00440098a5d09d5028e0108ae30c2a038c0108ae322560fb42218f8f0a7e46b48728427009e028a02cc24707da008457181c3082a41b47db8fd11ec6198c82182b500b2170c5f386550b42185a051c147027613e2010c00900424684573402194ca014c38780208103166c0a581cf234901564778766805f415c28c857509721742010c05300423b5401780dd00aa1c240788aad015a02a4544402180a600842cd8081017e076402a8709014602da05fc02f0b6a104c9b2408180a60154384802f174a0204051caad0622038412f87888103014c0178ba500aa1c24557889505da0352010c05300aa147c0108081175602fc38b81130146196c05680a914fe273c5418a8d0c9e10cc6d040a38cb62a7406d8aa31562028c2ea40bf8296469497880be8227014c0408bab0042015438480f181e22ae205fc7fb037a02fc0d040f1912a27ec17080d48103014c2cd802f00422e9c02a8081155a0bfc03683f900ce018406180f10cbe044c15e80770575044e11388bf0bc217643178fa280db01b402940c38b6a40aa040c1db234a019c1da92f11fbe07c2010c05300aa1c240178ba516fe3d4c040804d0092008418880c301e2197c15e82c5028a29fc546838d0a8e3632078c5ab0dfa20143c980e1831602b2061c0c3058a035654a83311351030e5658aef0a8e248a010c053005e2e9402a8709155e29e40108984815b21bc5bb883e81472a74045c54715610206045805280ab00bc02980ad0b5602048d2839f029606f40b381db07aa01542cd8f53174e10348a282ff25e6197c05183f90dfa20143c9923526fe107a051d23512fd020601780811daa4d3405182ff23d60e7c06380d48147014c040934d1daa02b42d5839f005e10348a2859b1632138406185770426093405190870ff6447c06283b705fe044c1fc80e1036a0ddc35780f081c303844264113836a0ddc3578c3912fd020602991450e12166c017808102262e9c17f8f0f073e103406382b9057e3c743fc91310d5a1bb41b881bd028e01ba089c08109d602b42d58053073e00bc206851f07da091c5bf821b26d21abc36f90090daa012416282c30cbe1be4402879301ea0f5c95340f591de2a72040c0ad0b56014c01791450e12166c0458ba701021fec88f813b07aa297417f80d9018a03d444540f181e245fa07acaad1dce266a06cc40d010e0ae415f86470bd90206029859b005e0e7c0458ba7015a16ac20691450e12147c0e180bf25e23f440ec82ff25e60ae4564865f1e3a02043fc8fbf09fe1ab437a85870b9a222c06c83f90dfa03c640287930315036632d80db01b2051c22a84990c6a26144ed82e50d09036e4ed864f1545036661e8003063a0c5c741408b96fe3b4c050808a81ab4d3403740c7881a086c81c928881872c6452e85750276098a056c053015a166c38481d9016f0bfc1d889fa815b0e7c017840d07da2dfc76980a10026086c9b48a5d0dbe1b54138832481530bb40a2402f80a646840178a64811328c40a28a0480ef0ed48ed402f805e01dc054914516121c240448a09142628e4163814481530024514807780ee00bc029914516121c2455682d515d205145444089a1062dfc76980a10112022e0098a5c81133b54275407790ae01dc01a802f228a1c2443782d7028a225203bc02f006a2c2443b405582961fec1cf816d030606f2029c00915cd00be515802f01b2014c2d5866100aa1bf2029c02f07ae014c036c70915d10156402879303f9014e0048893134e16b45f6402f955a1c3c00480531daa00bc2d58893134e28dc4fc80c702e1014e556870f00122ab45f7802f0b561bbc56c8893134e28dc57685910cc20b6426b81c1080a031c27991931e4a1ff440087770e72129407a403580122222019caaf0e120024555402f80122ab4573870d15d100861c18cb680370ed40fa400980360024019802f0f0206ba00dca65016e006c029858f04c215342a991c90e761f2c56e817d0b4e) (q (ReplayFast.packedGroup 6 0x104085906700061b841bf8bdf0f0603fc60b82f10e0616cc2d1812304460bd41cc914b02ba035607993cb01760354956415d9b9a08bc6b8410b821a010403d8bdf020e0854080864b0b6203fc60b82f10b6615ac01b810522be0154376926102160fa40d8815d1a1e0cec228873311b906c603d8117215e4eca085cbdf218e0c92082c56d21a9010608580410bfa2f7c0bf903122f5010608582f1021a1c2408290c7020e0854080864b005a03fc111915f00aa0bd416281db06fe0ea4370820d21b609eca1e84891a1e047402041ada82e326a020c16701ca001c8f281b115f606b43a4874b0e9a3b7c39d878d084a24cc020890c836303942cb81ad0e9a1e342128aac835b06b40d8891f0a461d0433b8dac841b00b4106856d0b2e16646ee8d0f089d083601685d10aea145c6ee8d0f089e07e68b78c9a83b71bb49308324821704343848105218e00b4080822305e20bd430386e70dca3f647fe80030216114402f8325044a1da407281db03f208ec1c980f51b9907e610e8d8e8217043401686071fb23ff43c186e50db20bc438480e5020e015464d90f1021607e497f906b0c65042e13b826b0202043408290c7005a181c7ec85d10aea1b9437382f1020e085432594490d5a343c2f08691024248141924105820e043410a81010c9600b41f4810504ce48947ec85d10aea042c3548a232892326c687827306124e3a085c02d1fb217442ba83430a2e09cc36e8a22820b041c08682150202192c07f82f105ea1b9c38486eb0dc20e6407284192296041413990eb0dba2c7a082c3e9005a4e241a2828706120c2c8fa86031a1e013c3b6845081ff01540e285b501fe042c08284e509ce376c0f981f71eda0f04110840f041a3f3c2cb933909ea190a07fc5b522be01541188fef0ba2090401b8a8b0e7e1fac07f81f4848309043738231048a0fa41a283bf048500ee6e0803b1b690916120805505ea0ea420782438202376a120cc99046216d47f78a230c06090404e80cf0442376a120c241005a285a120c02d0c0e17f430182310e121bb446e819124121fac07fc0ff044108c630580391fb23f52115cb0d1cfa2e347354229919a334c46042279b82089c75985271a81089e29185251a8d088e02a88e884430ed491f421d8cfa516a10dc21b1aba17cc6a7421b8bee17d46d24209956e254c4c142058cc22ba208ccad10cc2287207ac24104ca285206eccb50fd5022e2cb805280ab07f40298101020e0434034806300ba08543258c5500aa3d342cb84f70a2e145437386a5037a11441028c9a80ab041c086805300d2018c02e82f101ba06ec02a916f0f3e07fc3b48aff044a0c9202ac069020e014c080810d042a192c62a80dd022a046409e81fd18fe094c04580f500a9022e0838101021a014c10a864b18aa037408a82f500c601a464d844f0232022c07ac5b10fc214f2045cc9b153e2a5c554808b195503760838101021a014c10a864b18aa071c0fe8c7f00c60bc417a820901ea06f406e8179023610640c98fcd0202014c08682f518fe041c07a81bd00c608543258f8f042f036455642158ade424a06ec0dd1faa2da483c40f580d20e9437086eb0372084c06c8f7901e9084e8728ffc8413014c08681fd020e01a463f806300ba0bd48b781ff0ed22bfc2358205037a460c07a83a501b1081613b826b00d200c4080810700c60bc417a82090ade15cc3258c5520f20812104c27704d601a401880530202041c08682f105ea3f542e885770af6192c62a820582f2046c9ee41ff8b324bec8bd41fd8e12014a0fdc249013a021c24f84fc83e31b9c28c416189ea13ec0b0413185d20b7c09841ed9d6a19fc7574147970a16d42cd8a43028e32d452041eb8c6e2b020f2c5b51895078e8998a2a83bf0fdc90690f283b735646c8823b1b95075e36f852083a719dc69041cf838e3fa41b58e0c8397135c9ac41c18bb216120dbcf5f049d06ce4fd864f15b506be69d8994834311743cc83cd07760f0c3268281204d06761e58001067906565848052831f03641d4418b8d661adc33d86831d95060e0dc851082ff12547d8417d835600220bbc6df000d05d65d7823d046208dc6cf8d6521b2353a0b9c4831e621e520b8c5b31fb217420b7cdc10a4a36b2004c00918d10596004855a82ab00242af4151801215620a7c0090ac105260048a4e826300244ec41278012239a017c59719363d340174125824a049c098822f1a7a149473641459c46381c1168e80827f11b4292823b16f104d65c58c810a4a31aa098ce130a4a34b2093ce77045e385a092cdef173e37b208fc07d01fa4c8a040c59b1df20202089c5b1163103c62e982be81c30ed486140dd8782092466040db8b363e4206cc00915ce03263848ae900aa2b8c06482e314ca05144cd817315110326661926d0f123b8c76f812525de2e5c0b385290d5e36ac544850f211d015602a8ae2818f49bc977405580aa2ba2049c2e91ae901564a2805514ca0fe40b99133183e495446840559336024c2d5926d00aa26f41c680d9073e272202ac59909ca17442bb80b1017e326c86380db048e0bc4064827f00d23de40078013076a45bc77080c7044e189402a40db87b63f145154093933616ac5328acf07b63f14074838d0125031e1cf816d00c6031a06cc5ab03bd031e178824714d6031c8ba80d9002d) (ReplayFast.packedGroup 6 0xc44076894724da0e7c49240ed86360f6c1fb8053025a01a4187831106262b8c2d681b906fe3eb45fe8bf30f123b8c87782ed025e03b42708ad081db2b8c17886af0a4e30ec6be8db5091e0bfc0768315194219f410e412f87b616b459d812f24761abc61d848d091e36d433b831486370c3c571831b24da0e7c539431b86222ae218acdc10a4e3472189cae306fe0c541898879073e0e944328cb710b90c561bf8827105e0ba41d6839f10490c46034830f15c604b4188882d10e60c4e1ed83f706fe0ba420e87891dc642ac1cf886e86232ab41bf8053025a25142d98b1905da0f6c1fb841d0f161cec91e8ace861f014c0dc830b8b62460c419848d02090c16016844f0b2e4ca2181cdff1bfa0a8c6fc428587d20a120c7c5b1020a1f84109412180a645ec2d885b30aea017403180690b3204b40dc81bb073e0e9437586e7031e145c09081f983f207fa090c0ab01fa041c09083bf078e497c07280f503d63732180ce371c820a8c72942fd9c6a0b24718412d80a606e40dd87fb004e04b401082fd15c6044c9709182825b06ec2cd8427076e1fec084809b020a04b217ec05303761fec0138059037200849788ae300de460c246846085ef0bac169885285eb06ec0dc805305e616d40fa841325761faa179c5b503ea0efc3f58063020632d4082812082df05bc68e42f18dc2001a172ce7b1cce0a8c737416588e205920aac47102a90b8e238843a85c311c421b415188e205420a7c471029d0b7e238845e85bb11c422d42d989062b0216ac4dd15810b3e2408ac0859b153c56042cb8a8e2b02164c47d15810b0623d8ac0855f11e456042a988ee2b02151c47515810a5e2398ac08483121456042318462090208bce05022d07fe27281fe8513187414441478276051a0a1cb75028502060748080833b0ef40ce417f8bfa05fa0f1c1e300a50a5600e9324825f16ac097429183064b9a146cae123150a26023876b043103ae2cd87fb00521f6a069c0d301d509ee23f8ac084ef362c6f58d9084d70bdc00e82fc84cf155456042658d824eaa130cb350a4a148c69c425f9a662cd42938e4684b71664141943b098d065e0e385990b0e16d47db40c78366031c0d7418b822a065c3678fe681ab062c35b825b01a909767ec8ffc84b71adc33b867d1cbd016e318805b0b6211ba12cc04b24ca378c0cc4013801e004c038424f803a45d4535810e848339fc739867b1c55088e120824f044503ce079816b27950266174809884a31344560423184a208c471342518d0619e473a424f8d061b2a124c2431b0236e43418dca8487090c122c67d0cfe35ea121cd7f0d0236da120cd7f168e36da118c6771c5907ee015804f1ef216c411883e900de01c48bd90dd03f6005a118d0530bb24c6204cc1a3013104ae094812b137d089646e91ee81ef487c07b42239af619dc6c140bd817a4cc210ecd7d04f2370a106d2bb23d5076e196881f107106c61c58a3a835b21cc414883b10be0a5c442414987260e440a44059a2be468402c419188a250dc2274057835a0d8c02b81d5023b16c4029405786c6015c0d6827b037204740cb81b103720d8c02b811d032e06b427a8f830bb209ec82f902305a21c140c890610dc611520d8d0d700e506b61b181b9163a09ec0cd9301030744cc029417380d601cc027849882bb22dc829412d80ba060a08bc7f51bd1042e15c8c8b057903fe57091e281ab396c3398e5c817f1c3c0294099851a04b448b407b85b20bb450740798356362202ac50502e5007e32384c6803b014c384801d003e2ba433081e2803b007c11182f105ea0b1438480f501e60e4c21287891dc64f849e585b1003a139c0828bc715d100761788223003e1c2407982f501ea0e4c16284250f123b8c9f093cb0b6245ec21c810d020e00743b48aff1a91007600f801d05e2437c1598118808337348238db0803f1c2400f403d84ee0f4a01bc4e5017d007e02a80370aee0bc40728253020e0404325807b1a1e04440808107021a03a46dd8ca5197e010400f84a900f2348404c803d0e2501ee00e80370aee043405f810700aa16c417880e51ef236ec6528db1095211cc55d405585e2039400e8da2806f0bc4072801d1b4600dc02a810d1b7501561788253008303a408381010096329465f801f095201e404c872d0e621e8c3cd8fa51b9a411c7c08040806f0bc407282231a42015401b8d9280ab06a46e240419ae23f1c6d84037821a0bc4072801d1b4636ec690810522f63fbc6e281070dce1b844198ca51baa001c254850315a50076111915f00aa0bc417a80ff021a01040918037003a17448bd8fef1fb201ec54584a11f824bdc0af85d9207a17f408b83e9067e089438480d502ba356a06ac37f020a03d407986e1106611bc9e58b0d1145007617887030b6216cc020810d01fe088c12980e9020e040460b878301aa128c64d82730006042c00e815b9a4237140d48d92803b03cc9e5816b1a3632cc68b8c970a9e40b400e80790e5d042e370810701aa326c13b826b0b621e0c17887030b6615ec2bc8041006e043408280ff22be015417a86e70dd61f441e9869908320d7c31981ac81ab16c43c180ff0082305c17887030b66168c01b81230446457c02a82f500f6042c1bf86e10362056c1d48013069214cc238800701aa34846d8832f1ba906c6080810d0b62))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc1f68247038605241a383d30c1e0d741ad8bdb15c61eac0278c3a8293014c0a4915f00ee166c2bf83210dce144a0a4c053081a457c03b83ed038605241a38fe107961b841be4149881a052437080530796457c579837c8293091c1f681c306ba10341e9835b00a6457c03b805317b62b8c5ac8c3a816702cc7694147809e012c8c14143a02e0b7a0a0c6eb1ae903a600e8d7c81bb0adc08740db8e3a09fa067c00d0016009c6164085836a4bf203ec08500fa3d0a054c6031445029e27d8b7c813739b40bf8e60811f0abc6c44077a34202a202cd227051900d6130825e8037014c00d8035011e006c1c780359642050c6148c41076a19741cb401b832a00d402980590b6a166c03b81470ff6109c053809b20f2006a01ac053006a036c0a08153071e296465a825901b900d601a80cf01d20e3a067c195006a0bac07480cf11d205240fb83a91aea067c1f6829104d507de01a80e9019e1c748dc9272806b033c01a8053014e166c80981f6806b0e3c01a41b1872606c2067c0cf071e014a067c0530b6a166c88f87fb14820ed406783978052291a0fbc71d021207dc3f5886d084d0e3e1c7804b15e649cc3fd438f8b6a1fac0fa8049076a49e217bc2e905ed0bce16482a31afe2f7c6bb41d183a20bcc13d82af1d11074675c8e95052e3a9a098c38f003a042424b861f1f0e0a0c1cb91ed03a202fc0984397871e125c77a438fa3da0dbc1b8c4e700a50dbe6d08dcb055236ba1b6cf7920a6176412e41fba0a6176400e81fb22290d366d082a31b5d074671c8e4305463952086c34d000d04067228e3b0546395a064c5cf179102566be8d7b055e35e2043cfe3044500760648ae3020202fc5568053010e0db400e82c51336166c9c885970b3216249d4878b0e7625149478094820f2b3c32789ee8203014c2d8810d0ba102560e889f3012a2b52064c36f003a041c32d8dc302020074083865b010e03240b5851f06da347c36d8c171b2206ac66f436f820e07f40648087003a0d840d993e113de3b8c3c48da6820f04041b780c9010e0074162836127c24e44083407999ae01e46d543078a4636d433b8dc0839f1b7c61d4101858a021c0648053003a02fc08041079dc61e249d44101955a3fdc9f08e4f1dc60e3c3c489c30e12369c53740c986da266a043c8e9010e0324080805309ca08542cc810700d2018c261916f0db9040600e907a8193021c03480530b3213947fe80c10275021e47480c9060e04340298215010e02fc00e839f04d60fbc0838101081a1eb40348c550062073a09dc0d906c1021e0298101020e0434031805d223e04ec10a80170772021a183c0c911d2017408681070202014c00e8105042a0c1c62a814d04c50c1e1cb8307010e1eb41e083b925ca06d494c40c9819203ec47441d58b623cec0ea8b7c819323a406480bf04d604341b8439589160e1636f85388193041c4748053017e09ac080810d042a1eb462a813b0191085e9c983ef0c1d04ee09d87fa81930074029810d0e120e0c034805d020a02fc1358101042a1eb41bf8f79042e0d8406483430dca0d521c1d075222e089488a421780d202fc135810100a6043410a87ad00ba4e4c10b43818ff20b0a1bfc8ed1e9a0c121b8c053042a0404083806900c61eb47c7818e86db060c05f826a86d7094454f4369920e193c49f4361817e2ab2178c399217106b62e782f103590d7e0c383578d9e43921aac35506ae367c14b8dac86af0b3c1608d9886ab36a46cd82a91b6d049e387812686a714946da4347848e103477f87ee868b12cc286433b91d61c24093430186020bf617e82a905b238fa19cc3b5206d0cce6be85231af108a62068247251506fe0df8cfb0a4e148c69f41b18452334c0d84331804e47aa197c0fb004e4332196d40b21623062010c02115c50cae016830e86471f040aa42e1829e3cbc170431b805a438c228430b9ffe36d46e08f79058236aa0d6cd9f035a370217acbe3216609f479640f7881a03da179ce9f05463a3a0f8c53f091a084a0e5ce4b055e3902090c3c12642038207dc3a701db014c0dc81bb01f603b43f582f305ea47aa076c0fb00a606e41cf80ed005a048422985dd0bb21c2482991830dae0c42090c053037206ec34d812081db06ec0f880ed03761b9c4cb8133960e1d92096c3db05da072a07dc1b900a60c2c571806100ce1bac3708c3b091a03ec7ea80c30b3211bc1358769049103ee02981bb0dd61b9c0dc806906162b8c3708c3b091214641cf8f3b000e1c2409680ed00ce0c6c1d280fb058a0cac583852712ea25ac09989a081f706e4029812d01da0e7c185806915c6019c18d837f084a1e2476f80fa86370e941cf831b106e23e44b3897105d60f7c0e5897d16261b845978986863716d480f80c31f3e09ac17b80f51b050c560e481c714b904867bc831481db03b40908f7903720c5657183138dc230ea188cc3b15c50c3e0978dad1b820a8c6cf42f185e20b3c16c8db485e336741208d9a835b09ec6db4121873e06e402991831e76013c0dd869b074a16c407681e1025a0dfc0c7912d20a6411c26690771a2a17642a082f1024248cc787938d0c9a0c3c0ae82c5035a2ab4212878f0e4e07ac345430f84d63eaa178c5d909d6018c08682111f5506460168190825f04bc16482d91b3104be6d582a91b3903b6096830f15c6) (ReplayFast.packedGroup 6 0x196c1a181d10dca090a09dc12f023a04ea1dcc25f025d058616c8160876f332416c8cc4876739ac73882971cc90c0e71f8e49052e38d2154c2a91d1a3a141608e9285530c0c74e82a91d6d0c0e14b82cf1d4901f611b823d0605014e03e805286db0db4029407780ee014a0eac1d500a50dfe1bf8052835b06b402941918322014a1d8d41100a507c60f8805285eb0bd40294305860a014a1d7d0bb00a50c2e1858052865b0cb4029405b80b6014a089c11300a503ae075805284b309640294197832e014a12dc25b00a5063e0c78052875b3cb402943aba166014a1d4cc1900a507e60fc8052874f118402942138426014a1d2cb1b00a507fe0ff805284bb09740294105820a014a0b8c17100a5085610a805283cb0794029402f805e014a1d1d17b00a50e8664c80528187030c02940818102014a01bc03700a50e7e38b8052873b458c029439b9632014a060c0c100a50e6636e8052872f326c029438f9862014a1c0c9b900a50df65f0805286e7468402943699ffa014a1aed14500a50d6e8af8052868f1fac029433fa106014a19acfff00a50c867f6805286373f5402942c59fde014a159cf4300a50a462d98052851b16d4029428789ca014a140c4e100a509fe2e8805284c3173c029425f8b9a014a0fdc59b00a507762cc805282eb09ec730412f80a645ec07d806900c607ec0978d8903ba3632097c05303f645ec034812f1b5605d47f78db511da0a5c6ce4175803a35f40ba89e517be370c33f8dc082eb014c00e8d7d061e3bd46e2867515fe370a097c05303f645ec034801d04be05d46bc8261061e04bc77a804115fe19d41a642619af227945ef8daf0cfe36b20bac069003a0bcc16482a302ea2f7c7b682371aad097e0298fef04a323b4122c2451b520a8c6cd4245855e09ec6cc421f80a63bd457f870903a20acc08c86811b7507ee823805322f601a403181fb1fde174447681ac83f7014c00e891d1eb607ec7d541dd85920a8c6c390a91b1d023e02985cd08d2023c6c541db81f606f20dbc053061606c60ce819f9b5209046d6419d855e0b246db416180a6139400e91ed063638e43388e3a828f36b46bc86831b51007e029862b0b322d6c00f85e4827f36041228d7e826b3bd402940c980a6166430f88470b9219aa050c01d01420af205ec0530b32187c0db40a18dbe007445f86eb081a2cc48fc409180a612540ff40599706014a00ac0530af215c42c183d10afe45dc06484e70122005402c91db01421c3c17d82c71751028602983c50b060f442bf85790192139c37a83cf0de61bc42df82b9160a0afa048c0590ae2005421381dd01420244059921100a615e41e885830afe032427386e1091a2bcc0a383108123014c2c183d10afe45dc05f826b01210166029870f00a6016400a857907a2160c2bf85710192139c09a8077084e45dc00083cf04d602f41408643064101660298135002a15e41e885830afe032427386f50de602cc78d80bd278e016209ac0530ae200540ee857907a2160c2bf80c909ce45dc37a83cf0de60f1437883cb23b64bc409a80bf05fe4b0415f87f91fd504d637a86f3078a0be421782c7278e306c5eb823b185d02f602985790ae20f442c1857f019200540ee84e722ee000437a83cb23420cfc35386551912067a02cc57103ba1bcc1e883c507960bfc13580a10166466402c821f0ad1029e6218c3f0a46313200ac01501f6014c2bc83d10b0615fc06486f30dea4f1c00a84e70002123424980bd0dda029c57193ef03aa0c92053c135027e029c621413f919215747ac813e826b2fa462281351eb208b460640bd8af215fc36c853915c602f4094cc8118d6148c64640bd8af215fc29c8ae3034630ec5798bbd168a00245d840a79192157411d846d17c90056029857907a2160c2bf80c900020f2c00a848d014e067419f8029017a3e8429d81b0817b00041e586a9067d029e029857907a2160c2bf85710192124c00a84e700020f2c98093b1066a144c955401580a6160c1e8857f0af245dc47480c909ce1bcc2468493002a4a5c05380bd26ba2ef49e68b45179a2c1c18e8a60817b014c2bc83d10b0615fc064917709ce00041e79259050d029e32d8bc5086a0da40948b44802b014c47485790ae200041e783d1078a15fc05e815f260a00a43218015022a029c1438a4715c605840ed81af162106c636c831082c305ac5b540b380a6457c03b80b307da49e2059c04d0165054e8b380528167014c059915f00ee0fb40a9816124f2013c029915f00ee02fc05983a915c623a40d882299b1a344c2928d88843b013c85e41f78d0606fa0b0c0530166054c8af80770b3616c40fb802902c214ec9298ffc83ef014c1f6916682a7014c8af807707da2e942cd8bb524e102ce02983ed0b3602cc213414985aa094444040b380a602cc0a4805322be2bca0a4c0530292070c20683ed22be01dc1bc87ed06e61b7c57183cb068e140447481f704be1a740398229058a013c1388253043a36740a98d54843b124c10e8dc10cfa36d20fbc0530292457c03b81f711d1097e769805283ef014c8af83790dbe1c242068077048e07dc78a8381042107de029915f0fda2b8c03b83ed24f2013c0fb81951a4e34a411a8d2483ef06a40924195824a08ec1168d2e82a700942fb82e30f421c8c918839102490526029840d22be)) (q (ReplayFast.packedGroup 6 0x18d411a86770d0619f409f8d371add021602180b5000a01a401f8d9b0cfa3682021c03f0086367c823811d016a001408283848087047405a8005007e041406881d701ce12642318067023a09fc2b98571042a01a41d5808501f604bc0219249037a3e3c29b809d021a0bac376860921d21d8488a8efd14ae42b41538d7e813b0854071809d01aa07f4072409d85f209c4325404380d206d40f88043204a02fc13580d4808706d4073810501de075424c846300ce0e9c04280fb0a3e068c04e8163022234746b68d8f1b82010c1a58322813b06d408e827f0ae615c410a8069075604bc0a68337065209341e9840904ca040410385e5215a0a9c04e810d910204346db409d820a075407d809c82030bfc12440ef823a0d7c13f40e7823a09fc1af806901ce041407d851f03460754080831f022e03bc28181650f763cf41719275004a380a077c10503aa03ba08bc6d9028904362538dca820304140ea806901ce047413f80fb0a3e068c87281b501de3374282802305c61e747b2816501df39dc6ff822d1c3d039e2fb85f11c05034605a8005007e047413f80d1208e06b2068c105023a14e436f830e816b00fc025804f00c20046008830e800b00fc07d81a3000a019c01480b501a233e467b8cfd208e0b6467f40d18a3e03446c380551b1903466c790471b1102d607d800500ce509c01580b51e76411c19240c1821a359205ac02b1aa2019ca1380b5117e08b46b340b580ce0caa002c11d025e01bc2468497000a36b401f8d990346147c07d803f036a02d40c38dab00aa08d467692bf1a1219c411e823b1a0e33c45fd8ce6816b39847358e6d00aa33e2002c03f023a04bc0378497091a03ec0d181bd018243fc06880b5000a362205ac11d025e02d403740d181a23a1c2f98eb081a317ac2f48e8a800b147c6b382351d0e3a946a08eb100860d2c281815506461eec0028f3d05c5030608e812f00de123424b80fb01820344736822d016a386a068c48d01f602d411d822f1c250306246849701f637f46f682351bbe02d605a8430810b0474097808b066a13d4283860d075e0214037403f823a04bc01f83350a0e42fa01fc02d0182182c01f825c8183047409790a51aa2030408e812f214a03ec6c440c182fe047409790a5047636b2054c6830d023b12008c6df0a7d0036006801100dd028e73982d91ce102569c892a680fb07740e48f1080eb0f6c9d4406986d201a4082807d037606d41ab809506d201f40ee860500e9027617580a280fb01a436f81b5042501a603486e500fa03ec1b28105012b0754192407d80d218041b481dd00eb1e7c82d822280d301a407d81bd06d2077419a80a9023a04bc08292a3068601d401586ed0a6e241203ac11d00e901a608e810500d201d636f90470a7101a619a836903ba02a40d680fb037a0da40ee83350152126429b86ed23e2469a02ec01d05fd00be02e8069025e15d408e8469005e0304031830f073e052c182406380ba00bc03480c1077204bc08e846900c642a406c806900ba04bc08e8469077200bc060806321520912017c3b900d203ec03a805d025e0474234802f012a197c00e809d05520c04080807d04fa035204ec069003a3ef406a402f80ea01a4031805d013a2f7c7de93bd013e1b94017409d803a01a407d809500ea03f41dc805d025e0474234809d01ce03440778003046e040608082af02e9040673182a31cd103be097807501fa025404e801d017e197c148857b21b20af407a40e7803a02fc32f857b06060ecc0738ccb141a0af411b90d91aa5039e00e867b060502761dc805d00d204bc08e8469013a03666ce8dab052e36d204ec12f023a01d41dc805d00d211a407d8063003a0274068c0d1055e09ec71840d19c7a0a8c719409d8dca027204ac075077204bc08e8577012a02fc034813500ba11a407d8063003a1b9406890a9020202741b58ebb1d420a8c748409d81b2039c04e83e918f9039e16d89ee81a303ec02e80b1013e0bd45568b4901b1025607d83b900ba01a4097811d08d20a4400e80ef0ff2025495f80d1222a1fda068c01d00ea03f40978fb900ba025495f833900d2047423480b1048e25ec1874095825e0a443fc8fb9077202fc07d8075023a15e40348063003a0344058823f01b2084404a40d1825e0a443fc83b900ea0174034811d08d215dc0318f2701a226ac22983aa81a311441aa409586d6116203ac095003a0ee4087807501a20174034812f023a11a4148856b0aea3ee407380ef017e2ce406c80f481df03bc08b8ebb05923a8208bc24105823aa2077cec71d5e0abc76040e7812a00741dc810f00ea034402e8069025e0474234828d052215ac2ba8635017e1b7c3728b39071e0ea406c8bdf036a0e5c3268a0d05a600d41044095803a0ee4087807501a20174034812f023a11a403181f911da0c3c10f809480eb04bc02e828d003a0ee408780e718aa01a408e846901f6018c09d81ff03f205b40778f4d065a1b9403a87f7056a08c40f58459022e08dc0e58e5282770174034812f0aea0dfc146801d0772043c0738c55023a11a42bd857901f604ec05f840d1fd20c340bc8e0d056a0aac0ed86df042e0c0406a823104da01f209dc05d00d204bc2ba837f051a00741dc810f01ce315408e8469052215e407d813b029a074490f90e1056e2bfc11141d18706) (q (ReplayFast.packedGroup 6 0x2fc0fe8215020a021c0da817902123d2c00b82b307561264029807f014a040c13e8f471e561b94178825507de04cc09c8997010a0af455380d303bd021e1cd80fb00c2147c2668c3b04521b7c316816f088210fc0888c3b0dbe06f428f813d010d032e24a848909262b8c086810b02de1b840de8229073615e40ee831b062a01840fe802d019608ec84690c707060ca419b813d1f964c3c1e980e3054a088a086cae309261b8436c810509121254086816f0452045c0458b390223431c088411784521284088c23b211904362498105092a06d47ac83a909420c92085c1b501f6012c8ea8ae3042a04140fe8489092a0774220843f07360c6c2bc81092292046c0cb810d218e0e0c085800702221d040728efd054e051c2918b66821b02fc57181fd021a001c37681110e823c7407292bf0d5a0cf466a82ff0671044633b83071b5904367ac8324821707f4863838307d24fd2084c39b087e110407d804b092a05e4043c579042a02fc08481dd063607f405f80e31fa210341cc808701ee194436186ed0d5a1a3c78e90050445021e17f8086821300b498782f505fe1f8c0014107805a041c0ee836915c60db40848da91b6a0674291817682032b8c61d86df020204241a98da882130b5401f888a820f00b447684510bb20cd41bd8ae3007e04141828149245e31ea081c61f1ebd040668b8d1d05823462037c4f501160474306850700dd036617f879704d502a61a0834307d2445a041c073007f004c01f808300923de405481b711d902a60418f790092004c0d880831ef2012401f8013003a03647de81011d3a02a471f41018092004c077cdc1058236d206cc049002600fc016830b03f1023e206810a809304d401f8bdf0742020c06c8c171e1200bc016906b003a23a40778049057a02fc36f86eb06f228cc1158a0d0712280a024c02f11d200fc0418f09005a41ac0bf801300920b1436f86eb0202001c081808f035234641578d16820736ac6b5834f051104060418f09187503be01788e9002600fc5ef81dd073a0e8404180d9182e3c2414586df00831bac02040d9807e05fc5ef80d90aea1b9482b40d9807e0e8c5ef40d585d22842056c4f52791020e01f811d01060e8c476408380260cd201fc0130106415418781ad007d01560ee8f4b0c1a3bba01fc01304fe04747bc40138026022c1b8803f08ae3de48968005023a13d4808860d201500fe143803f17be00744f28371015a339499e805505923c82056c03f06e20a1c016810d08a100fe1b8830f06e202b409a803e815b00bc0098371009a1b9403880290a3100fe009803f0dd600bc474825f0206007415e81fd0dbe1b9428c80d50083056c61d93ca807f097c27a85070729004e1b8803f026a004c143837115fe00fa009c03f208e00fc31a8371050e004c22680ad01b2010433a8dae81b3036433a8da30546371206cc34d1b8502b61b88287003a35e417980e8807f0dc40568f5b08ae03bc01f828700261134084801d0202396c6548e3701b2383c72984ad0c52040c7bc8005076e39740ae88e90526099c50f4101815a03bc01f81011e4102b61b8828700261134187403f86e20a1c009844d015a00fc098867f06e2007408082fc807f0dc400e803f0ce219fc71d82d919c900fe1b8801d06de339401f8160802707f43fc85d902120a1c1b8801d015a036447681110bfe1f9c3758107005e004c47480eb04ae4aac48392dd0256341c68182a31a15041e1438106822333941b783010cea19fc02a82a31d3104360fe87f882030dc483740ef850e0dc405640e797760b245d940d986e2414a021c043128d035e12c8cb50539035660b8b0f0052103c0c48dd281a332b47d340cd86b6196a060c31d062e0b92056c76920a6513405640b5876a0482056caff061d027636f805880fb007404e84eb00fa0044571407d815a1bac3728621003a189403e8c3b1ace36241168d5100964e2a03ec51f003a02fc17f889b0c4a18842918c3b1ad6363400e822d1aaa09bc03e81b517ea482a056c6eb0dca027412f801d017e0bfc129826b03fa13ac44d85e10c6a0714337841301862d840fa80d724362b8c0bf81ef032602b429181b5016a04cc54240b58d6a2abc56f8387017102b65b08ae30186035c25181b501360b2c7428d050a123aaa04dcaa701460b9404d8ded019a33e2051c38d070e28fa04ec6e50c42041402c8ae3013a041461d808302fe06d428b409d8bb2022c0ee844d0107091406c407d80961ef4037406991fe261409689948023001422b811d03ba0e6c00684f50c1a0ec41c0803100f90036006800508ae01a4008400d80d20474097800d036a001422b830f0dca04cc36f8007284e22fc0dc817b0346020c015834304362a145308299170203046c34085a1e20c64558406981f602fc47681dd023a0da42598031256a02b4016866d08a645bc0bf812f00d201f40de8085002e012402681fd0ff202749b8807705fe1c9204ed0f927a24804161826b04b60b1c99e4085823a04bc006407d823a3e3c298807c80d300b4336817f0dd901560f686790cea3ab2021c661121d00fe16c86791d35001608e812f01f600fc05a8005008618d4042805500de0b3c01580a30476354a02ac63500d203ec13b86350932118c08e827f0a3e068c04e8db500aa33640da82351ad20d5c92e409d80d2) (ReplayFast.packedGroup 6 0xc317803d047608ac0538022807b004457182270252008e08d803d07310036002806901f602a4187400b85d221ca002c00b001a001414082150565001600690470046001405f805d0736016c7d54005801a002c0028623282e02d2002c00b0162008c006828108ae013c93980fb000a143c3fb82790fca0e6a037c1dd0bca505ca0f4023801a01bc01140b58502021201bc1dd006d01be14081dd0c46121c2ff85e5006f126c2e4827d0759008e011802f001a0a0410a8036804702fc006828108ae0774027848900564d7c002831b0a1e087423785d9041e01bc01182f7057a014c06f406f84e609c4190403785020bd40278489006e4d7a006cf79007e01cc037800c810f429c1cc407783ba0da2005c04f001501c60e3845d01560682005d0a5091200b40178070801302d403b80090016019c0438469060101de016800981f602d4034811501f600bc03490cd00ee00bc0088009099a042c00b4077805e01ec004c0b500d201dc08680fb016a01a403b81a3001238a203bc077092635ea03bc0771afa02d40088f79021101de07d80b500d203840738e491c9601dc164802d08a238f42ec837a81cf00bc27540e1816a01a4002819108ae0c0205ac02f016a2b8c00880e11af6125c27540e1802200bc03d40b58a3e3c2436f808d8666001a03fc495020d008e05f849901da115c034800500fe008c6778cf5046a143c675407f817e115c00280ed0a1e0d42011c0bf01da01a40d18009017e03b403480770932068c03f8e3700461414170814f094e12a43dd8e5b19523cf413e82e30bee352a03fc457000a05f411a850f1c1501de7248e331c96389c0be8cf280d306d400b40099c4a38ac0048cee806304740828832802f00c4033802f002e414436f81f10621005e018806100fe01a40088f49005e2b8c140801718f501a603f86af01f600bc05f806903f600841b980770d9e076417f84310fed01a60fe803101f606f40918315005e02d405f888b05d6023449582eb01c20b9c212838d12a202540348927124246ac8a7891281c31e2476f8951172e01a2046c08d132a2a8c56d92a918e1023626b808d2526073203fc02f006207c407d81bd0dda43fc5718c3b00fe1234287807b063d01fe246807e806300c422b80051ef100c601780e109d6004457181cf005e0384275801115c630ec07d81bd005e0384275801115c6098412f8031061e05bc07384b30b0e0d1434940e181c21b7c05240e1831e0c4205ac02f016a0a341cd8347167e083205ac347051a07d41da80b503f601dc8ed40b5816a03ec0de802923d60d1a05ac0bf203e03ec0de8347023e0a3459f81f506ba09ac8a5812b01c2147c09080b481c303ec0d18ae303e2001436f80e0825702fc17b40e181c20b743d48f6502aa0d42070c047008a34aa05ad14b017e09ac07d80b5044a04ac1da80e1088a449c3b490ff27d904ae1c187f6816b452c05f826b01f602d4392412195c63c240e7411780f6077413f410d9afa043466841159afa33446ba810d9afe05f46bb41099af20b246bf40ef822e035c0d18ccd005203bc086851f0452494c084410d9a26043424b848d1b1e36240228611022904360828ae3023a14ec027851c81df333408b80ef01ae068c0868029092e124c6c385031b2a418487f8324822f004c0828121023a14ec823811682432b8c009810901ad045e0098d8b003a35d43418d8e822b0b7c3d48f6502a1042668982290a4e411c3c18108821b01ec6c540ef81ae044c14080ef087e2b8c68982290a4e411c084c62d000d03be06b839b02260a345718549132e05ac68940d78346020a065c01309d5024e567808d128900561de8014810b08541d54049810a196400980930dbe01240fd83a5067e0da40d780071b862b8c29380ca8093021404981fd009206bc031c18301c9012604286590dbe018c47480491b861bac6c881a90356347c66f8115091e019406b80ad815a0162049c1fd017e021403188e90cb2197c36f8aad01de024c574923502ce411c29f4093a722024c572839318cd03be009865f074a04740038ae302d648d40d98dc30197148c68f85351b5d024e2d7839324750216084861f161601240fe8013003a019436f86e50dd6032c33380e50c7e04140098049091e00bc38e88e9017e007402c80852416000c0748093155903a611b8391072603a45268549149502160c1828b0092123c017805f11d20a5431d8ae1017e0074042910116c6305c61d800701de36546b18d911a2617bc30d40efa0ca2ab2065c61f050603bc90580cb0cd10426024808b0212125408641119bde37cc2918dec821b1b94289410980260412081c32702bd03be14190e12635032e1258284815300fc01690cc814b02940ce80ee814b067c6d540898fca09fa043c30f08ae0012042c3430152445c184917480f72b3c26b888a802f147c266801700fe01ec08580cb187501ee28f807f03ba0c6c07d80bf03fa085408282b307561264969810304fa3d1c36f86e5117e0af41478c3b000e3cd40da8741068604cc553885500f602244fe407f80c20854247848908de087415983ab0bb2177c32b82790445005e26681dd06360e6c03380fb00c2147c10a8017091e122402d846f0c5a0acc1d585d90bbe0de4969865702f24c3a00bc39b0af213340ee831b00ce0c54030851f0042)))) (q (q (ReplayFast.packedGroup 6 0x17c009865b00ca093c0c6925d023600bc08e83a5066a3e841238105003a230c00683b522ae4fd402c848f04450066009801106d243945ea801d0dbe088a008c03f00260074008800b091e0922008c01303fa00fc00c801d0492004424a80bd009100660098215007e00746bd8d81003235fc24a83ab0ce601246c14019803a3604009867d1af5004633d86811ba1003e0fe800f03c6060c00e801105ae08146c1401183fa02fc00e80f5144d003e0fe80628017003c01f8013003a00440b3800b093200640d480ef034e336483383e11aa500660098db48017004c6da800b002201140b3800f007e004c0d4852501de069c66c82dd092a43dc3d28d9b1aa63cf42fb802505c6140c3748dbc8023004400c80131a3100660098057003a1bac1194011802634646c580131b6a004c00781ab19b200fc032802f002600440f2833f1f41004601f806500be00bc0098fe7023a0e940c580ac801f00bc474400b802636a2002c0fb00e5000e007802701d50006008800b003200040028003003e4c0414e92690106013424c843f03ba09fc7dc8ae3005a008c01d402d824e09a4405826b1971008e2a4899702d605bc0e98d18803f002c02680030002077400e827f1f72088a001c00b0106002c01b804d015200040058037009a006400281dd0e3a09fc08287e50dbe09f4001801f00be23a404f80ab1f02008c0cd8c1700aa046c37286eb003a0d0c1ba840701d230aa011c00b000a000400c8037009a03240ee827f05221b7c02088e8803f4c04571829d1875006608e800b00710006005804d03ba0da40008011801601340ee831a8003000400e800b2572002c000801d00e6013400880370032007c262807d00b9007e00e81dd1e8e022200cc00b006e000400e8073009a0bbc204821505660eac01392b70bf20064101906107ce1d0c0e080fe80230014000801100160074980829d009a01cc24c82d120c2110457180230f3e021a008c00b009a077418d800b0022013403b40118016000400e9301053a2b8c0028312800300b401f800b00220134111800b009a00b402f80710dc6343c030844111d2001400881dd227200f401a8067081a0c34000801f0c4e17947af80ff0936131c38e833900063d648388239046e03bc73b401f80c200b43718d0f081a00040ee80050882002c026805f00e200f421f80111f5618ac3f9801f15c2000c057804b06c61f5a033c061005a1b8c687800b009a017c95f80111f562f8c00080b101b900f608e84fb2396375c02c4035805a1b8c68780610016060c0088035033610340008d4b007a0d8c3f1403d80c200b43718d0f0016060c01a819b081a00040088faa80030004863921f17c500d600280350079012e02692bf055a0c341bb810502060d6201ac061088244e4005804d005a017c03886e31a1e00440ee8627248a17947af840d061a126c26386b90e3a02c419c8be320e222e2016c061005a00140058011009a01cc830806b1e2a110415e804b227201dc571806700d200d2033c2bd15c6019c034c08f2489019e0fb822680c300140058011009a126400580828023013401b8010809b004c1408072806f12540414011806e004402682bd117e189420680f0809b1c741d6857700730e6c04140378bf21f94262871d006e013415e863b026900de01383a300d5004689c80bc801b091c78f82bd076a036a005c005001a014c140800b093200dc9e3400b80a60a0400680050c1600e48638be307d2019c0ab808500de01fc0348061062a47d49fa8be3218e0fa400880011dfa02fc017800b054e3da43194085801a182c853802f017e002a03fc49500a501f631c941680cf00bc0ee805305020c6c00680bf00c24b4c7b184c70792002e00482eb0015014e006802f005603ec03490cc802300bc05f826b05ee0022006c02f000a003400880fb00d22b8c03e804d0c4a406c02990990c7a421401385fb25ba1b7c0d2806702660a645304067817e0b2c003852314c22a9c1c68d8880a7003403e88bf06ba00bc026901b0c4a01a405f828100ce014c03f805d282e4c3c408826280ff00bc006807d117e0d74026901b00a6019c14086251f7610340348009014e091ca0b8157261e0afc4088df080fb003401780bf03ba01f400482f7014e091c03f8281062a125418d8053057a0ce415c80bd077e3fc2029c0531dd101fe0178135057a0aec2098f0e80fb0034002807f0502021403e9084810b0a0409a8085017e09ac36f805d048e094c017801115c601a407d8635094602d4787869f066206140d286e50146044405c809b1b0d02e605c8cfd1cca030421e40a382660d7405f80a3154d026e1ae806901f602fc15182cb013502d61408135017e0174017806901b20cbc1104085817e017401784b913ca4f0411080d880ff01fc05f805d010a09e4054c2150759029e01780bf1502056201ec03515c50036006802f017e0774013801101f601a400b804b065e0a0418a839b063615e496980030fae0024135805d04ea4c3c08d8f690649008e092803d0045003607d800d064900f611d82351bc204dc6ef4023804606541168e1f0a4a386a011cdff1bfa1494694400d801a00141408499088203ec00f80230012116411882371c09008e006800505021264220831500c20b4405f801115c603ec135805d05360a7c150930f00de) (ReplayFast.packedGroup 5 0x2ee2005c0bf0101001e05f8007051a266a003c0010022002c006811d000e008414685a32356283448783db01a63b9a008c00100160a44006800710aa003c91a400b80020a44446800105220a34006842d023a001c01080e501c6002c0218cbe80170004006800b051a0a4405d85a3085a07a4771878918e1002e0008291051a10b407280e300150036006829115d10036000811d000e00845718579080a0034439926d00221e246d38013120e209407b92671045004e000800d10e600443c482e900e9004600384050b460042006c405000e168c556800d002631c2006c001155a0bb408e8ae324da101400380210b46249400680138f12004677181e7001f059c00b400d800204740108579275202541eb80f71235002e07a8cbe800f002c474811d051a00346568029000d00360008096800f04742bb8ccd1ef2411c10e8783091a013c00383ad0fb2088a005c25f001a002c474811d15c6003c61d86e10dbe333424c82d1000204745718c7b00f615ac035930125ee1f6c76a84bf00ba0922007c00b023a0402006c00b023a2b8c12f80010aea30ec63d86d90dbe01ec96580a480170474146800126020a72003c00100f603ec018800b16b2001c571400b800203ec002849902e6016c01591e4800f1b840df4005800a0006009801d0002088c01f806500be000400c8007001a0074008864d0786003c0178013092a123c00588e90dbe008c07e809123ba033405f87690dd61b9432d838f003e082c0cd80268047007415e80a1016e22fa00fc8bf0562440449780990cf63382000c1fd0002004200cc00d007e004c00e805f0032123c85e82228033007401780191a2235f400f8d7f11d206a40a0401f807e019400980110c6a12643018171003e000632080010ccd007e00e86350026088a00cc00f001a00bc0cd8349003a35e4003828b007e35f400c8d7506c60d9c6b0808d008e18740a1821880330074007800d005e305c66881ab11d1001e006800f007e00bc00e80190046123c47480071aea35f401281ab182e3342003c011007e008c36f8007005e23a4009810500be3e042478495003e0064006800f003a00b460b80510336066403c83af021e0a3c186827d06ea0ed4203925102a6035404c852319b500b60178011007e008c474848f0016007c00c80278cf6056a012c00d005e00746ba8d7d1af234440d4852511c9008e009801d0022088c00fc03f1eea3ee41cd87688033004c00e81fd0dd6039411140018bc200043b4400d807e004c082800d091e0272006c03f001a004408987691eea004c00e8222801b004401f8113001a07f49a1400d807e004400c81130ed2)) (q (ReplayFast.packedGroup 4 0x1c0fd827f001212340654011891a196c8228ae318761abc00880c702d606ba008cdaf1b86149468f400380020064005800321a5003e0e1801480130064003800b0071001605f80050066001401180070032003c002800907360074175801103fa004c1be80c51c222b6a009c0e5003e04646c14011817e09ac003801905d60e6c1be80c51c2207f456d400987b6007401280d706760044009800903ba022c01080cb04a100260038001003200240088013002e0d7400e80bf03fa09fc0658027061e0cac25c84b3018641e417d93f30c96108c0628728804f1c84029402585d60062002c01905d6251400780bf155a006400383db254e1e3c39c87891dbe0fe492186f7003a2b3c1cd8005004e23a407c80c51dda0df42078a2b01ca2a241028024804f0d740088bff151100961c48d92803b000400384cd022d003e4a2806d003a266c00792ef00323b8c3c48c7106c1008e0fe8946803b23a40038023073601b44a2899b017e00745568007003231c41ed87890f162f1c39d84f5251e2b72011c06d128a006405f899b155a024c567840505da080200ecae3059a0072009c007002500861308db4803f34c400c924312a1007600081e102d6034468d40198002222a00aceff0165004e39b911d03e500460c080168007033c001400d802a) (q (ReplayFast.packedGroup 2 0x4001800b11d2006c05f800d12fe25cc1c480ef1b19003600c8005001623a40018001017e003c689800d071629ca007c0190002002c4748169151100361c98d128003001c00080190006002c00488e903f609fc065801b03fa00740068011001e038c0728013208a2b8c61d86e102b603cc0698cb28027) (ReplayFast.packedGroup 0 0x1c00281fb04fe0024065848d000a000c00086e123060c42000c019000a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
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
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h68 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u20 := (R (R (R (R (R Z5395 u39 39) u62 62) u84 84) u103 103) u126 126)
  have good : Claims4 f s32422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z901,Z5521,Z901,Z901⟩,⟨(R u29 Z1567 29),Z6416,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),(R Z7547 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4868 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1143,Z5671,Z1143,Z1143⟩,⟨Z1830,(R Z6632 u108 108),Z1830,Z1830⟩,⟨(R u56 Z2856 56),Z7720,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u68 Z385 68),Z5072,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1254,Z6054,Z1254,Z1254⟩,⟨Z2136,Z7243,Z2136,Z2136⟩,(R u128 Z3242 128)⟩,⟨⟨Z545,Z5261,Z545,Z545⟩,⟨Z1414,Z6260,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R (R Z7429 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4753,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5553,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6458,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7613 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,Z4920,Z281,Z281⟩,⟨Z1180,Z5718,Z1180,Z1180⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R (R Z6939 u16 16) u80 80) u108 108),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u124 Z2975 124),Z7772,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z455,(R (R Z5125 u62 62) u126 126),Z455,Z455⟩,⟨Z1329,Z6118,Z1329,Z1329⟩,⟨Z2193,(R (R Z7303 u16 16) u80 80),Z2193,Z2193⟩,Z3327⟩,⟨⟨Z564,Z5297,Z564,Z564⟩,⟨Z1451,(R (R Z6296 u16 16) u80 80),Z1451,Z1451⟩,⟨(R u109 Z2364 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4799,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z5592,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1750,Z6504,Z1750,Z1750⟩,⟨(R u113 Z2708 113),Z7654,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z297,Z4980,Z297,Z297⟩,⟨Z1199,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),Z1199,Z1199⟩,⟨Z1971,(R (R Z7080 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u124 Z3028 124),Z7804,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z491,(R (R Z5165 u39 39) u103 103),Z491,Z491⟩,⟨Z1356,Z6170,Z1356,Z1356⟩,⟨(R Z2240 u108 108),Z7364,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3417⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5437,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4836 u62 62) u126 126),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1118,(R (R Z5625 u39 39) u103 103),Z1118,Z1118⟩,⟨(R (R Z1791 u33 33) u39 39),Z6564,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u56 Z2796 56),Z7688,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z5027 u62 62) u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1215,(R (R Z5823 u39 39) u103 103),Z1215,Z1215⟩,⟨Z2067,(R (R Z7198 u16 16) u80 80),Z2067,Z2067⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z509,(R (R Z5227 u39 39) u103 103),Z509,Z509⟩,⟨Z1393,Z6212,Z1393,Z1393⟩,⟨(R Z2268 u60 60),(R (R Z7411 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3467⟩,⟨⟨Z724,(R (R Z5471 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1508 29),Z6368,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R Z7494 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4736,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z929,(R (R Z5530 u62 62) u126 126),Z929,Z929⟩,⟨(R u93 Z1581 93),(R Z6424 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),Z7567,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,(R (R Z4878 u39 39) u103 103),Z247,Z247⟩,⟨Z1147,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z1147,Z1147⟩,⟨(R u68 Z1848 68),Z6656,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7736,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u68 Z392 68),(R (R Z5100 u62 62) u126 126),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u93 Z1286 93),Z6070,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z7261,Z2156,Z2156⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z550,Z5268,Z550,Z550⟩,⟨Z1419,Z6270,Z1419,Z1419⟩,⟨Z2329,(R (R Z7435 u16 16) u80 80),Z2329,Z2329⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4760 u39 39) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z988 u81 81),(R (R Z5561 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u128 Z1641 128),(R Z6466 u108 108),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2613 113),(R Z7636 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,(R (R Z4929 u39 39) u103 103),Z285,Z285⟩,⟨Z1184,(R (R Z5726 u39 39) u103 103),Z1184,Z1184⟩,⟨Z1937,Z6976,Z1937,Z1937⟩,⟨(R u124 Z2988 124),(R Z7778 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z471,Z5137,Z471,Z471⟩,⟨Z1341,Z6128,Z1341,Z1341⟩,⟨Z2209,Z7314,Z2209,Z2209⟩,Z3337⟩,⟨⟨Z575,(R (R Z5312 u62 62) u126 126),Z575,Z575⟩,⟨(R Z1460 u84 84),(R (R Z6304 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2386 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4805 u39 39) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u93 Z1076 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z6520,Z1755,Z1755⟩,⟨(R u113 Z2720 113),(R Z7660 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,Z4985,Z314,Z314⟩,⟨Z1203,(R (R Z5777 u62 62) u126 126),Z1203,Z1203⟩,⟨Z1975,Z7112,Z1975,Z1975⟩,⟨(R u124 Z3032 124),(R Z7823 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z497,Z5172,Z497,Z497⟩,⟨Z1360,Z6180,Z1360,Z1360⟩,⟨Z2246,(R (R Z7398 u16 16) u80 80),Z2246,Z2246⟩,Z3432⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5446 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z185 68),(R (R Z4841 u39 39) u103 103),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1124,Z5632,Z1124,Z1124⟩,⟨(R (R Z1813 u97 97) u103 103),Z6578,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2835 u120 120),Z7697,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z353,(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),Z353,Z353⟩,⟨(R u56 (R u20 Z1219 20) 56),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7210,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3093 124)⟩,⟨⟨Z518,(R (R Z5239 u39 39) u103 103),Z518,Z518⟩,⟨Z1400,(R (R Z6234 u16 16) u80 80),Z1400,Z1400⟩,⟨(R u45 Z2312 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3496⟩,⟨⟨(R Z748 u16 16),(R (R Z5479 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z6380,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z7506,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5536,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1592 93),Z6434,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2578 49),Z7576,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z264,Z4888,Z264,Z264⟩,⟨Z1158,(R (R Z5696 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1856,Z6692,Z1856,Z1856⟩,⟨(R u113 Z2928 113),Z7744,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,Z5109,Z406,Z406⟩,⟨(R u93 Z1299 93),Z6084,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,(R (R Z7295 u16 16) u80 80),Z2182,Z2182⟩,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z556,(R (R Z5277 u39 39) u103 103),Z556,Z556⟩,⟨(R u20 Z1427 20),Z6280,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2334 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4769,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z994 20),Z5571,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1712,Z6476,Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z7643,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z289,Z4955,Z289,Z289⟩,⟨Z1191,(R (R Z5736 u62 62) u126 126),Z1191,Z1191⟩,⟨Z1950,(R Z7017 u108 108),Z1950,Z1950⟩,⟨Z3011,Z7784,Z3011,Z3011⟩⟩,⟨⟨Z477,(R (R Z5146 u62 62) u126 126),Z477,Z477⟩,⟨Z1347,Z6140,Z1347,Z1347⟩,⟨Z2231,Z7332,Z2231,Z2231⟩,Z3375⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z5425,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u81 81),(R (R Z5606 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1761 u97 97),Z6538,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2770,Z7665,Z2770,Z2770⟩⟩,⟨⟨Z329,Z5002,Z329,Z329⟩,⟨(R u20 Z1207 20),(R (R Z5795 u39 39) u103 103),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u56 Z2042 56),(R (R Z7190 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3038⟩,⟨⟨Z501,(R (R Z5192 u62 62) u126 126),Z501,Z501⟩,⟨Z1376,Z6188,Z1376,Z1376⟩,⟨Z2253,(R (R Z7402 u16 16) u80 80),Z2253,Z2253⟩,Z3452⟩,⟨⟨(R Z695 u16 16),Z5453,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7479 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3762⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z4850,(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1133,Z5654,Z1133,Z1133⟩,⟨Z1818,Z6588,Z1818,Z1818⟩,⟨(R u56 Z2841 56),(R Z7705 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z369,(R (R Z5040 u62 62) u126 126),Z369,Z369⟩,⟨Z1230,(R (R Z5862 u62 62) u126 126),Z1230,Z1230⟩,⟨(R Z2082 u120 120),Z7229,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z525,Z5247,Z525,Z525⟩,⟨Z1406,Z6242,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3531⟩,⟨⟨(R Z771 u80 80),(R (R Z5487 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z6392,Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z7516,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,Z4745,Z35,Z35⟩,⟨(R Z962 u17 17),Z5546,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1604,Z6444,Z1604,Z1604⟩,⟨(R u49 Z2589 49),Z7582,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z270,Z4910,Z270,Z270⟩,⟨Z1172,Z5710,Z1172,Z1172⟩,⟨(R Z1865 u108 108),(R (R Z6932 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2942,Z7755,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),Z5117,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z6106,Z1322,Z1322⟩,⟨(R Z2186 u108 108),(R (R Z7299 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3321⟩,⟨⟨Z560,(R (R Z5286 u39 39) u103 103),Z560,Z560⟩,⟨(R u124 Z1443 124),Z6288,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2357 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1002 20),(R (R Z5586 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1735 u33 33),Z6486,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u124 Z2662 124),Z7647,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z293,(R (R Z4971 u39 39) u103 103),Z293,Z293⟩,⟨Z1195,(R (R Z5752 u62 62) u126 126),Z1195,Z1195⟩,⟨Z1963,(R (R Z7070 u16 16) u80 80),Z1963,Z1963⟩,⟨(R Z3022 u60 60),(R Z7798 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z483,Z5151,Z483,Z483⟩,⟨Z1352,Z6154,Z1352,Z1352⟩,⟨(R Z2236 u108 108),Z7341,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3395⟩,⟨⟨(R u68 Z599 68),Z5433,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1486 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4825,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z5611,Z1111,Z1111⟩,⟨(R (R Z1786 u33 33) u39 39),Z6548,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2783 u120 120),(R Z7671 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z340,(R (R Z5013 u39 39) u103 103),Z340,Z340⟩,⟨(R u56 Z1211 56),(R (R Z5809 u62 62) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2047 56),(R (R Z7194 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z505,(R (R Z5220 u62 62) u126 126),Z505,Z505⟩,⟨Z1388,Z6200,Z1388,Z1388⟩,⟨(R Z2263 u60 60),(R (R Z7406 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3462⟩,⟨⟨(R Z719 u80 80),Z5459,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z6360,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,(R (R Z5661 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1823,Z6606,Z1823,Z1823⟩,⟨(R u56 Z2847 56),(R Z7713 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z5062,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨(R (R Z1250 u84 84) u120 120),Z6046,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),Z7239,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z541,Z5257,Z541,Z541⟩,⟨Z1410,Z6252,Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R (R Z7425 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3564⟩,⟨⟨Z776,(R (R Z5501 u62 62) u126 126),Z776,Z776⟩,⟨(R u29 Z1557 29),Z6408,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),Z7525,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z908 u17 17),(R (R Z5524 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1568 29),Z6418,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),Z7552,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4874 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,(R (R Z5678 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1832,(R Z6636 u108 108),Z1832,Z1832⟩,⟨(R u56 Z2859 56),Z7724,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u68 Z386 68),Z5089,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u29 Z1255 29),Z6056,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,Z7252,Z2150,Z2150⟩,(R u128 Z3245 128)⟩,⟨⟨Z546,Z5262,Z546,Z546⟩,⟨(R u20 Z1415 20),Z6264,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2325 109),(R (R Z7430 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4755,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5557 u62 62) u126 126),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6460,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),Z7620,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z282,Z4924,Z282,Z282⟩,⟨Z1181,(R (R Z5723 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1924,(R (R Z6941 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u124 Z2976 124),Z7774,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z459,Z5127,Z459,Z459⟩,⟨Z1330,Z6120,Z1330,Z1330⟩,⟨Z2197,(R (R Z7305 u16 16) u80 80),Z2197,Z2197⟩,Z3328⟩,⟨⟨Z565,(R (R Z5301 u62 62) u126 126),Z565,Z565⟩,⟨(R u124 Z1452 124),(R (R Z6298 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2382,(R (R Z7449 u16 16) u80 80),Z2382,Z2382⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4800,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1050 29),Z5593,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1751,(R Z6508 u108 108),Z1751,Z1751⟩,⟨(R u113 Z2713 113),Z7655,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z299,Z4981,Z299,Z299⟩,⟨Z1200,(R (R Z5767 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1972,Z7082,Z1972,Z1972⟩,⟨(R u124 Z3029 124),Z7808,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z492,(R (R Z5166 u39 39) u103 103),Z492,Z492⟩,⟨Z1357,(R (R Z6174 u16 16) u80 80),Z1357,Z1357⟩,⟨Z2241,(R Z7370 u108 108),Z2241,Z2241⟩,Z3422⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5441 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z7469 u16 16) u80 80) u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4837,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1119,(R (R Z5626 u39 39) u103 103),Z1119,Z1119⟩,⟨Z1799,Z6572,Z1799,Z1799⟩,⟨Z2828,Z7689,Z2828,Z2828⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5029 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 Z1216 56),(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2069,(R (R Z7199 u16 16) u80 80),Z2069,Z2069⟩,(R u124 Z3087 124)⟩,⟨⟨Z510,(R (R Z5233 u62 62) u126 126),Z510,Z510⟩,⟨Z1394,Z6216,Z1394,Z1394⟩,⟨(R u45 Z2297 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩,⟨⟨(R Z745 u16 16),(R (R Z5473 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),(R Z6374 u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z7495,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5531,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1582 93),Z6426,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2558 113),Z7568,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z261,Z261⟩,⟨Z1148,(R (R Z5686 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1850,Z6660,Z1850,Z1850⟩,⟨(R (R u56 Z2866 56) u64 64),Z7738,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z395,Z5101,Z395,Z395⟩,⟨(R u93 Z1287 93),Z6078,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,(R Z7273 u108 108),Z2159,Z2159⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z551,(R (R Z5269 u39 39) u103 103),Z551,Z551⟩,⟨(R u20 Z1421 20),Z6272,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2330 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4761,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u20 Z990 20),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u128 Z1647 128),(R Z6468 u108 108),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u113 Z2614 113),Z7637,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,(R (R Z4935 u62 62) u126 126),Z286,Z286⟩,⟨Z1186,(R (R Z5727 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1940,(R Z6994 u108 108),Z1940,Z1940⟩,⟨Z2992,(R Z7779 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z472,(R (R Z5140 u39 39) u103 103),Z472,Z472⟩,⟨Z1342,Z6130,Z1342,Z1342⟩,⟨Z2212,Z7320,Z2212,Z2212⟩,Z3339⟩,⟨⟨Z581,Z5418,Z581,Z581⟩,⟨(R u29 Z1468 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4806,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1077 93),Z5601,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,Z6524,Z1756,Z1756⟩,⟨Z2731,Z7661,Z2731,Z2731⟩⟩,⟨⟨(R Z322 u39 39),Z4991,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1204,(R (R Z5788 u62 62) u126 126),Z1204,Z1204⟩,⟨Z1976,(R Z7145 u108 108),Z1976,Z1976⟩,⟨(R u124 Z3033 124),Z7833,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z498,(R (R Z5176 u62 62) u126 126),Z498,Z498⟩,⟨Z1368,Z6182,Z1368,Z1368⟩,⟨Z2247,(R (R Z7399 u16 16) u80 80),Z2247,Z2247⟩,Z3433⟩,⟨⟨Z671,Z5447,Z671,Z671⟩,⟨(R u93 Z1495 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7474 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3759⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),Z4842,(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨Z1125,(R (R Z5636 u62 62) u126 126),Z1125,Z1125⟩,⟨(R (R Z1814 u97 97) u103 103),Z6580,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7698 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z356,(R (R Z5035 u39 39) u103 103),Z356,Z356⟩,⟨(R u56 (R u20 Z1220 20) 56),(R (R Z5841 u62 62) u126 126),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7215,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z519,Z5240,Z519,Z519⟩,⟨Z1401,(R (R Z6236 u16 16) u80 80),Z1401,Z1401⟩,⟨(R u109 Z2313 109),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3505⟩,⟨⟨Z750,(R (R Z5481 u39 39) u103 103),Z750,Z750⟩,⟨(R u93 Z1532 93),Z6382,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),Z7508,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u81 81),(R (R Z5540 u62 62) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1593 93),Z6436,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),Z7579,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z265,(R (R Z4896 u62 62) u126 126),Z265,Z265⟩,⟨Z1167,Z5697,Z1167,Z1167⟩,⟨(R u68 Z1857 68),(R (R Z6886 u16 16) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2933 113),(R Z7748 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5113 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1304 u81 81),Z6086,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2183 u108 108),(R (R Z7296 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3317⟩,⟨⟨Z557,Z5278,Z557,Z557⟩,⟨(R u20 Z1430 20),Z6282,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2336 45),(R (R Z7440 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4770,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z996 20),(R (R Z5575 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1723,Z6478,Z1723,Z1723⟩,⟨Z2626,Z7644,Z2626,Z2626⟩⟩,⟨⟨Z290,(R (R Z4958 u39 39) u103 103),Z290,Z290⟩,⟨Z1192,Z5737,Z1192,Z1192⟩,⟨Z1951,(R (R Z7053 u16 16) u80 80),Z1951,Z1951⟩,⟨Z3012,Z7785,Z3012,Z3012⟩⟩,⟨⟨Z478,Z5147,Z478,Z478⟩,⟨Z1348,(R Z6142 u108 108),Z1348,Z1348⟩,⟨Z2232,Z7334,Z2232,Z2232⟩,Z3382⟩,⟨⟨(R (R Z591 u4 4) u16 16),(R (R Z5429 u62 62) u126 126),(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4815,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5607,Z1095,Z1095⟩,⟨(R Z1762 u97 97),Z6540,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2779,(R Z7667 u108 108),Z2779,Z2779⟩⟩,⟨⟨Z331,(R (R Z5004 u39 39) u103 103),Z331,Z331⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5796,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u56 Z2044 56),(R (R Z7191 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3044⟩,⟨⟨Z502,Z5211,Z502,Z502⟩,⟨Z1380,Z6192,Z1380,Z1380⟩,⟨Z2255,(R (R Z7403 u16 16) u80 80),Z2255,Z2255⟩,Z3455⟩,⟨⟨Z696,(R (R Z5456 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1499 93),Z6350,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3763⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u84 84),(R (R Z4851 u39 39) u103 103),(R (R u68 Z192 68) u84 84),(R (R u68 Z192 68) u84 84)⟩,⟨Z1134,(R (R Z5655 u39 39) u103 103),Z1134,Z1134⟩,⟨Z1819,Z6594,Z1819,Z1819⟩,⟨(R u56 Z2843 56),Z7706,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R (R Z5045 u62 62) u126 126),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1235,Z6034,Z1235,Z1235⟩,⟨(R u45 Z2084 45),Z7230,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z531,(R (R Z5250 u39 39) u103 103),Z531,Z531⟩,⟨Z1407,Z6244,Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3536⟩,⟨⟨(R Z772 u80 80),(R (R Z5492 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z6396,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),Z7520,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4749 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R (R Z5549 u62 62) u126 126),Z979,Z979⟩,⟨Z1606,Z6452,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z7599,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z275,Z4911,Z275,Z275⟩,⟨Z1175,Z5711,Z1175,Z1175⟩,⟨(R u109 Z1905 109),(R (R Z6934 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2946,Z7759,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5119 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,(R (R Z6110 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2187,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2187,Z2187⟩,Z3323⟩,⟨⟨Z561,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z561,Z561⟩,⟨Z1445,(R (R Z6293 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u109 Z2359 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3635⟩⟩,⟨⟨⟨Z88,(R (R Z4776 u39 39) u103 103),Z88,Z88⟩,⟨(R u20 Z1004 20),Z5587,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1736 u33 33),Z6488,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u124 Z2668 124),Z7648,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z294,Z4972,Z294,Z294⟩,⟨Z1196,(R (R Z5753 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1966,(R (R Z7074 u16 16) u80 80),Z1966,Z1966⟩,⟨(R Z3023 u60 60),(R Z7799 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z486,(R (R Z5155 u62 62) u126 126),Z486,Z486⟩,⟨Z1353,Z6156,Z1353,Z1353⟩,⟨(R Z2237 u108 108),(R Z7346 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3397⟩,⟨⟨(R u68 Z605 68),Z5434,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1487 93),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4826,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R (R Z5615 u62 62) u126 126),Z1114,Z1114⟩,⟨(R (R Z1787 u33 33) u39 39),Z6552,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7673,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z343,Z5014,Z343,Z343⟩,⟨(R u20 Z1212 20),(R (R Z5816 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2048,(R (R (R Z7195 u16 16) u80 80) u108 108),Z2048,Z2048⟩,(R u124 Z3080 124)⟩,⟨⟨Z506,Z5221,Z506,Z506⟩,⟨Z1389,Z6202,Z1389,Z1389⟩,⟨Z2264,(R (R Z7407 u16 16) u80 80),Z2264,Z2264⟩,Z3463⟩,⟨⟨(R Z720 u80 80),(R (R Z5462 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z6362,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),Z7489,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4859,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1139,Z5662,Z1139,Z1139⟩,⟨Z1824,Z6608,Z1824,Z1824⟩,⟨(R u56 Z2850 56),(R Z7715 u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z5064,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨(R Z1251 u120 120),Z6048,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2122 109),Z7240,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z542,Z5258,Z542,Z542⟩,⟨Z1411,Z6254,Z1411,Z1411⟩,⟨(R u109 Z2321 109),(R (R Z7426 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3572⟩,⟨⟨Z883,(R (R Z5508 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 Z1564 29),Z6410,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R Z7532 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5525,Z926,Z926⟩,⟨(R u29 Z1569 29),Z6420,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),Z7553,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4876 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1145,(R (R Z5680 u39 39) u103 103),Z1145,Z1145⟩,⟨Z1835,(R Z6640 u108 108),Z1835,Z1835⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7734 u108 108),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z389,Z5093,Z389,Z389⟩,⟨(R Z1278 u17 17),Z6062,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2151,(R Z7258 u108 108),Z2151,Z2151⟩,(R u128 Z3246 128)⟩,⟨⟨Z547,(R (R Z5266 u62 62) u126 126),Z547,Z547⟩,⟨Z1416,(R Z6266 u108 108),Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R (R Z7432 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5559 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6462,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z7633,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z283,Z4925,Z283,Z283⟩,⟨Z1182,Z5724,Z1182,Z1182⟩,⟨Z1934,(R (R Z6942 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u124 Z2986 124),(R Z7776 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z465,(R (R Z5130 u39 39) u103 103),Z465,Z465⟩,⟨Z1335,Z6122,Z1335,Z1335⟩,⟨Z2198,Z7307,Z2198,Z2198⟩,Z3333⟩,⟨⟨Z568,Z5302,Z568,Z568⟩,⟨(R u124 Z1455 124),(R (R Z6300 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2383 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4802,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1051 29),Z5597,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1752,Z6512,Z1752,Z1752⟩,⟨(R u113 Z2714 113),Z7656,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R (R Z4983 u39 39) u103 103),Z300,Z300⟩,⟨Z1201,Z5768,Z1201,Z1201⟩,⟨Z1973,Z7108,Z1973,Z1973⟩,⟨(R u124 Z3030 124),(R Z7818 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z495,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z495,Z495⟩,⟨Z1358,(R (R Z6176 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2243,Z7375,Z2243,Z2243⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5442,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4838,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1121,(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),Z1121,Z1121⟩,⟨Z1800,(R Z6574 u108 108),Z1800,Z1800⟩,⟨Z2831,(R Z7690 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z5030 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u56 Z1217 56),(R (R Z5827 u39 39) u103 103),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2071,(R (R Z7200 u16 16) u80 80),Z2071,Z2071⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z511,Z5234,Z511,Z511⟩,⟨Z1395,Z6220,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3493⟩,⟨⟨(R Z746 u16 16),Z5474,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6376 u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7501,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5534 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z6428,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2574,(R Z7571 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z262,(R (R Z4882 u39 39) u103 103),Z262,Z262⟩,⟨Z1154,(R (R Z5691 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u68 Z1851 68),Z6668,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2895 49),(R Z7741 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u68 Z398 68),Z5103,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u93 Z1292 93),Z6080,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,Z7284,Z2171,Z2171⟩,(R u128 Z3300 128)⟩,⟨⟨Z554,(R (R Z5275 u62 62) u126 126),Z554,Z554⟩,⟨(R u20 Z1424 20),Z6276,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2331 45),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4766 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u20 Z991 20),(R (R Z5565 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u128 Z1650 128),Z6470,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2615 113),Z7639,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,Z4936,Z287,Z287⟩,⟨Z1187,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1187,Z1187⟩,⟨Z1943,(R Z7009 u108 108),Z1943,Z1943⟩,⟨(R Z2997 u126 126),Z7782,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z475,Z5141,Z475,Z475⟩,⟨Z1344,Z6134,Z1344,Z1344⟩,⟨Z2229,Z7321,Z2229,Z2229⟩,Z3372⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z5420,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2395 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4811 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1082 93),Z5602,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u97 97),Z6528,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2734,Z7662,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4994 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u56 Z1205 56),(R (R Z5789 u39 39) u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2030,(R (R Z7173 u16 16) u80 80),Z2030,Z2030⟩,(R u124 Z3034 124)⟩,⟨⟨Z499,(R (R Z5181 u62 62) u126 126),Z499,Z499⟩,⟨Z1369,Z6184,Z1369,Z1369⟩,⟨Z2249,(R (R Z7400 u16 16) u80 80),Z2249,Z2249⟩,Z3434⟩,⟨⟨(R Z693 u16 16),Z5448,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u128 Z2469 128),(R (R Z7475 u16 16) u80 80),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4843,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1128,Z5642,Z1128,Z1128⟩,⟨(R Z1815 u97 97),Z6584,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7699,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z357,Z5036,Z357,Z357⟩,⟨(R u56 Z1221 56),(R (R Z5845 u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R (R Z2080 u103 103) u120 120),Z7218,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z522,(R (R Z5245 u62 62) u126 126),Z522,Z522⟩,⟨Z1402,Z6238,Z1402,Z1402⟩,⟨(R u109 Z2314 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3506⟩,⟨⟨Z767,(R (R Z5482 u39 39) u103 103),Z767,Z767⟩,⟨(R u93 Z1534 93),Z6384,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z7513,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4743 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,Z5541,Z936,Z936⟩,⟨(R u93 Z1594 93),Z6440,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2586 49),Z7580,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,(R (R Z4903 u62 62) u126 126),Z267,Z267⟩,⟨Z1169,(R (R Z5707 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u68 Z1860 68),Z6907,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2934 113),(R Z7749 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z5115,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z6090,Z1307,Z1307⟩,⟨(R Z2184 u108 108),(R (R Z7297 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3319⟩,⟨⟨Z558,(R (R Z5283 u62 62) u126 126),Z558,Z558⟩,⟨Z1440,Z6284,Z1440,Z1440⟩,⟨(R u45 Z2338 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z998 20),Z5576,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1733 u33 33),Z6480,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2628,(R Z7645 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z291,(R (R Z4964 u62 62) u126 126),Z291,Z291⟩,⟨Z1193,(R (R Z5741 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1956,(R (R Z7068 u16 16) u80 80),Z1956,Z1956⟩,⟨Z3018,Z7787,Z3018,Z3018⟩⟩,⟨⟨Z479,(R (R Z5149 u39 39) u103 103),Z479,Z479⟩,⟨Z1349,(R Z6144 u108 108),Z1349,Z1349⟩,⟨Z2233,Z7335,Z2233,Z2233⟩,Z3385⟩,⟨⟨(R u68 Z593 68),Z5431,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1484 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4818 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R (R Z5609 u39 39) u103 103),Z1107,Z1107⟩,⟨(R Z1763 u97 97),(R Z6544 u108 108),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7668 u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z332,Z5005,Z332,Z332⟩,⟨Z1209,(R (R Z5800 u62 62) u126 126),Z1209,Z1209⟩,⟨Z2045,(R (R Z7192 u16 16) u80 80),Z2045,Z2045⟩,Z3045⟩,⟨⟨Z503,Z5213,Z503,Z503⟩,⟨Z1381,Z6196,Z1381,Z1381⟩,⟨Z2257,(R (R (R Z7404 u16 16) u80 80) u108 108),Z2257,Z2257⟩,Z3456⟩,⟨⟨Z714,Z5457,Z714,Z714⟩,⟨Z1500,Z6354,Z1500,Z1500⟩,⟨(R u49 Z2496 49),(R (R Z7483 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3764⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u84 84),Z4852,(R (R u68 Z193 68) u84 84),(R (R u68 Z193 68) u84 84)⟩,⟨Z1135,Z5656,Z1135,Z1135⟩,⟨Z1820,Z6596,Z1820,Z1820⟩,⟨(R u56 Z2844 56),Z7708,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z376 u4 4),(R (R Z5056 u62 62) u126 126),(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1241,(R (R Z6042 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u109 Z2110 109),Z7232,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z536,Z5251,Z536,Z536⟩,⟨Z1408,Z6246,Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R (R Z7423 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3540⟩,⟨⟨(R Z773 u80 80),(R (R Z5497 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z6402,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z7522,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4750,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R (R Z5551 u39 39) u103 103),Z980,Z980⟩,⟨(R Z1627 u16 16),Z6454,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2591 49),Z7606,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,(R (R Z4913 u39 39) u103 103),Z276,Z276⟩,⟨Z1177,(R (R Z5715 u62 62) u126 126),Z1177,Z1177⟩,⟨(R u109 Z1906 109),(R (R Z6936 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2966,(R Z7769 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z5120,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,(R (R Z6112 u16 16) u80 80),Z1327,Z1327⟩,⟨(R Z2188 u108 108),(R (R Z7301 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3324⟩,⟨⟨Z562,(R (R Z5291 u39 39) u103 103),Z562,Z562⟩,⟨(R u124 Z1446 124),(R (R Z6294 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2360 109),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4777,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1007 20),Z5588,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1737 u33 33),Z6496,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7652,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z295,(R (R Z4977 u62 62) u126 126),Z295,Z295⟩,⟨Z1197,(R (R Z5759 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1967,(R (R (R Z7075 u16 16) u80 80) u108 108),Z1967,Z1967⟩,⟨(R Z3024 u60 60),(R Z7801 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z488,(R (R Z5157 u39 39) u103 103),Z488,Z488⟩,⟨Z1354,Z6162,Z1354,Z1354⟩,⟨(R Z2238 u108 108),Z7347,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3399⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5435 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R (R Z7465 u16 16) u80 80),Z2435,Z2435⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4827,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,Z5618,Z1116,Z1116⟩,⟨(R (R Z1788 u33 33) u39 39),Z6556,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7674,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z347,(R (R Z5019 u62 62) u126 126),Z347,Z347⟩,⟨(R u20 Z1213 20),(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u56 Z2049 56),(R (R Z7196 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u124 Z3082 124)⟩,⟨⟨Z507,Z5224,Z507,Z507⟩,⟨Z1390,(R Z6206 u108 108),Z1390,Z1390⟩,⟨(R Z2266 u60 60),(R (R Z7408 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3464⟩,⟨⟨(R Z721 u80 80),Z5464,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z6364,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z7490,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4860 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R (R Z5664 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1826,Z6616,Z1826,Z1826⟩,⟨(R u56 Z2852 56),(R Z7716 u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z5065 u39 39) u103 103),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R Z1252 u84 84) u120 120),Z6050,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u109 Z2128 109),(R Z7241 u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z543,Z5259,Z543,Z543⟩,⟨Z1412,Z6256,Z1412,Z1412⟩,⟨(R u109 Z2322 109),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3575⟩,⟨⟨(R u20 Z894 20),Z5514,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),Z6412,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z7533,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4734,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,Z5526,Z927,Z927⟩,⟨(R u93 Z1580 93),(R Z6422 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),Z7554,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,(R (R Z4877 u39 39) u103 103),Z244,Z244⟩,⟨Z1146,(R (R Z5681 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1847,(R Z6648 u108 108),Z1847,Z1847⟩,⟨(R (R u56 Z2864 56) u64 64),Z7735,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u68 Z391 68),(R (R Z5094 u39 39) u103 103),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u93 Z1281 93),Z6068,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z7260,Z2152,Z2152⟩,Z3263⟩,⟨⟨Z548,Z5267,Z548,Z548⟩,⟨(R u20 Z1418 20),(R Z6268 u108 108),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2328 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4757,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5560 u39 39) u103 103),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6464,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z7635,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,Z4926,Z284,Z284⟩,⟨Z1183,(R (R Z5725 u39 39) u103 103),Z1183,Z1183⟩,⟨Z1936,(R (R Z6944 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u124 Z2987 124),(R Z7777 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z466,(R (R Z5136 u62 62) u126 126),Z466,Z466⟩,⟨Z1336,Z6124,Z1336,Z1336⟩,⟨Z2199,Z7309,Z2199,Z2199⟩,Z3335⟩,⟨⟨Z569,(R (R Z5305 u62 62) u126 126),Z569,Z569⟩,⟨(R u124 Z1458 124),(R (R Z6302 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2385 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4804,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z5598,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z6516,Z1753,Z1753⟩,⟨(R u113 Z2719 113),Z7658,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z4984,Z308,Z308⟩,⟨(R u20 Z1202 20),(R (R Z5772 u62 62) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1974,Z7110,Z1974,Z1974⟩,⟨(R u124 Z3031 124),(R Z7819 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z496,(R (R Z5171 u39 39) u103 103),Z496,Z496⟩,⟨Z1359,Z6178,Z1359,Z1359⟩,⟨Z2244,Z7386,Z2244,Z2244⟩,Z3430⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5445,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7471 u16 16) u80 80) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4840,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1122,(R (R Z5631 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1811,(R Z6576 u108 108),Z1811,Z1811⟩,⟨(R (R Z2834 u103 103) u120 120),Z7694,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5031 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1218 20),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2074,Z7206,Z2074,Z2074⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z512,Z5236,Z512,Z512⟩,⟨Z1396,Z6224,Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3495⟩,⟨⟨(R Z747 u16 16),Z5475,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),Z6378,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,(R Z7505 u108 108),Z2522,Z2522⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4740,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z5535,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),Z6432,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2577 49),Z7572,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,(R (R Z4887 u62 62) u126 126),Z263,Z263⟩,⟨Z1155,Z5692,Z1155,Z1155⟩,⟨(R u68 Z1854 68),Z6680,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2921 113),Z7743,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z5107 u39 39) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1293 93),Z6082,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,(R (R Z7293 u16 16) u80 80),Z2180,Z2180⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z555,Z5276,Z555,Z555⟩,⟨Z1425,Z6278,Z1425,Z1425⟩,⟨(R u45 Z2333 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z993 20),(R (R Z5570 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1653 u80 80),Z6472,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2616 113),Z7641,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z288,Z4953,Z288,Z288⟩,⟨Z1190,(R (R Z5731 u39 39) u103 103),Z1190,Z1190⟩,⟨Z1947,Z7011,Z1947,Z1947⟩,⟨Z2999,Z7783,Z2999,Z2999⟩⟩,⟨⟨Z476,Z5142,Z476,Z476⟩,⟨Z1345,Z6136,Z1345,Z1345⟩,⟨Z2230,Z7326,Z2230,Z2230⟩,Z3373⟩,⟨⟨(R Z588 u16 16),(R (R Z5423 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2398 45),(R (R Z7456 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4812,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1083 93),Z5603,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u97 97),Z6536,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u56 Z2750 56),Z7663,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z328,(R (R Z5000 u62 62) u126 126),Z328,Z328⟩,⟨(R u20 Z1206 20),(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2041,(R (R Z7188 u16 16) u80 80),Z2041,Z2041⟩,(R u124 Z3035 124)⟩,⟨⟨Z500,Z5182,Z500,Z500⟩,⟨Z1370,Z6186,Z1370,Z1370⟩,⟨Z2251,(R (R Z7401 u16 16) u80 80),Z2251,Z2251⟩,Z3451⟩,⟨⟨(R Z694 u16 16),(R (R Z5452 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u128 Z2475 128),(R (R Z7477 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3761⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),(R (R Z4847 u62 62) u126 126),(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1132,(R (R Z5652 u62 62) u126 126),Z1132,Z1132⟩,⟨(R (R Z1817 u97 97) u103 103),Z6586,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7702,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z363,Z5037,Z363,Z363⟩,⟨Z1229,(R (R Z5852 u62 62) u126 126),Z1229,Z1229⟩,⟨(R (R Z2081 u103 103) u120 120),Z7227,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z524,Z5246,Z524,Z524⟩,⟨Z1403,Z6240,Z1403,Z1403⟩,⟨(R u109 Z2315 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3528⟩,⟨⟨Z768,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z768,Z768⟩,⟨(R Z1552 u126 126),Z6386,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2527 49),(R Z7515 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4744,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z941 20),(R (R Z5543 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1595 93),Z6442,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2587 49),(R Z7581 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z269,Z4904,Z269,Z269⟩,⟨Z1170,(R (R Z5709 u39 39) u103 103),Z1170,Z1170⟩,⟨(R u68 Z1863 68),(R (R Z6917 u16 16) u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2939 113),(R Z7752 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z440 65),Z5116,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z6102,Z1321,Z1321⟩,⟨(R Z2185 u108 108),(R (R Z7298 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3320⟩,⟨⟨Z559,(R (R Z5285 u39 39) u103 103),Z559,Z559⟩,⟨Z1442,Z6286,Z1442,Z1442⟩,⟨(R u109 Z2356 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),(R (R Z5579 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1734 u33 33),Z6484,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7646,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z292,Z4968,Z292,Z292⟩,⟨Z1194,Z5742,Z1194,Z1194⟩,⟨Z1962,(R (R Z7069 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z3020 u60 60),(R Z7797 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z481,Z5150,Z481,Z481⟩,⟨Z1350,Z6148,Z1350,Z1350⟩,⟨Z2235,(R Z7336 u108 108),Z2235,Z2235⟩,Z3393⟩,⟨⟨Z594,Z5432,Z594,Z594⟩,⟨(R u93 Z1485 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4824 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5610,Z1108,Z1108⟩,⟨Z1765,Z6546,Z1765,Z1765⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7669 u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z334,(R (R Z5010 u62 62) u126 126),Z334,Z334⟩,⟨(R u56 Z1210 56),(R (R Z5805 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2046 56),(R (R Z7193 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3051⟩,⟨⟨Z504,(R (R Z5214 u39 39) u103 103),Z504,Z504⟩,⟨Z1383,Z6198,Z1383,Z1383⟩,⟨Z2260,(R (R Z7405 u16 16) u80 80),Z2260,Z2260⟩,Z3460⟩,⟨⟨(R Z718 u80 80),Z5458,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),Z6356,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7484 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3773⟩⟩,⟨⟨⟨Z194,(R (R Z4857 u62 62) u126 126),Z194,Z194⟩,⟨Z1136,Z5657,Z1136,Z1136⟩,⟨Z1821,(R Z6604 u108 108),Z1821,Z1821⟩,⟨(R u56 Z2846 56),(R Z7712 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z377 u16 16),Z5058,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z6044 u16 16) u80 80),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2116 109),Z7238,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3211⟩,⟨⟨Z539,(R (R Z5256 u62 62) u126 126),Z539,Z539⟩,⟨Z1409,Z6248,Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R (R Z7424 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3559⟩,⟨⟨(R Z774 u80 80),Z5498,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z6404,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),(R Z7524 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4751,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z981,Z5552,Z981,Z981⟩,⟨(R Z1628 u64 64),Z6456,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2602 113),(R Z7612 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,(R (R Z4919 u62 62) u126 126),Z277,Z277⟩,⟨Z1179,(R (R Z5717 u39 39) u103 103),Z1179,Z1179⟩,⟨(R u109 Z1917 109),(R (R Z6938 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2970 u60 60),Z7771,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z5121,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1328,Z6114,Z1328,Z1328⟩,⟨Z2189,(R (R Z7302 u16 16) u80 80),Z2189,Z2189⟩,Z3325⟩,⟨⟨Z563,(R (R Z5296 u62 62) u126 126),Z563,Z563⟩,⟨(R u124 Z1449 124),(R (R Z6295 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2362 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4782 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,Z5591,Z1042,Z1042⟩,⟨Z1749,Z6500,Z1749,Z1749⟩,⟨Z2681,(R Z7653 u108 108),Z2681,Z2681⟩⟩,⟨⟨Z296,Z4979,Z296,Z296⟩,⟨Z1198,(R (R Z5762 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1969,(R (R Z7078 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u124 Z3026 124),Z7803,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z489,(R (R Z5163 u62 62) u126 126),Z489,Z489⟩,⟨Z1355,Z6164,Z1355,Z1355⟩,⟨(R Z2239 u108 108),Z7362,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3413⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5436,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2440,(R (R Z7466 u16 16) u80 80),Z2440,Z2440⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4830 u39 39) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,(R (R Z5623 u62 62) u126 126),Z1117,Z1117⟩,⟨(R Z1789 u33 33),Z6560,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2787,Z7678,Z2787,Z2787⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5021 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R (R Z5822 u39 39) u103 103),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u56 Z2050 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z508,Z5225,Z508,Z508⟩,⟨Z1391,Z6210,Z1391,Z1391⟩,⟨(R Z2267 u60 60),(R (R Z7409 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3465⟩,⟨⟨Z722,Z5467,Z722,Z722⟩,⟨(R u29 Z1506 29),Z6366,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),Z7492,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R (R Z5670 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1829,(R Z6630 u108 108),Z1829,Z1829⟩,⟨(R u56 Z2853 56),Z7719,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z382,(R (R Z5071 u62 62) u126 126),Z382,Z382⟩,⟨(R (R Z1253 u84 84) u120 120),Z6052,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z2133 u97 97),Z7242,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3237⟩,⟨⟨Z544,(R (R Z5260 u39 39) u103 103),Z544,Z544⟩,⟨Z1413,Z6258,Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R (R Z7428 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3589⟩,⟨⟨Z900,Z5515,Z900,Z900⟩,⟨(R u29 Z1566 29),Z6414,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),(R Z7546 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32422 ok32422)
