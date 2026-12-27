import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s29145 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 711654505045000208) (lf 90119) (lf 90119)) (node (lf 135801968418983) (lf 954863187164561438) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627905638600) (lf 1080981570393604182) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310192311) (lf 1130512369127571492) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10035244958226898321416) (lf 963865983540641808) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1581247) (lf 109963243749448) (lf 1581247) (lf 1581247)) (node (lf 1843417) (lf 139650862661710) (lf 1843417) (lf 1843417)) (node (lf 3514795) (lf 1130531063107223622) (lf 3514795) (lf 3514795))) (node (node (lf 352291) (lf 1080987063388209168) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 1144013272942362668) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388457) (lf 9371909876321398472788) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457359) (lf 8560262102494514708488) (lf 3457359) (lf 3457359))) (node (node (lf 6936768500368374268044) (lf 7527172387765978988572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 1080969475363045422) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 1130531059214909452) (lf 140203773485231) (lf 140203773485231)) (node (lf 123151745310736) (lf 7969786155846221561878) (lf 123151745310736) (lf 123151745310736)))) (node (node (node (lf 4764803079) (lf 92369580179472) (lf 4764803079) (lf 4764803079)) (node (lf 1007679) (lf 7822320294045380313118) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 138551351492732) (lf 1827019) (lf 1827019)) (node (lf 860249) (lf 1130511269750145062) (lf 860249) (lf 860249))) (node (node (lf 12215107735) (lf 12886392848) (lf 12215107735) (lf 12215107735)) (node (lf 14295834821) (lf 131954281611376) (lf 14295834821) (lf 14295834821)) (node (lf 7852597349) (lf 7822338331533634011208) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 1130533264412213352) (lf 3473693) (lf 3473693))) (node (node (lf 1324083581831888902) (lf 774711505353801756) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 130305886871749) (lf 900814488709169196) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 698134917183275016) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440987) (lf 7305703363693911605260) (lf 3440987) (lf 3440987))) (node (node (lf 97318524477583) (lf 8265096193911231774748) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002018649834406084) (lf 1135002771931119662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 891797947900542990) (lf 62129722695729) (lf 62129722695729)) (node (lf 783713201077731358) (lf 9076590807967389319204) (lf 783713201077731358) (lf 783713201077731358)))) (node (node (node (lf 24740957888523) (lf 95668786282512) (lf 24740957888523) (lf 24740957888523)) (node (lf 2056363) (lf 1134993975838097438) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 123157516910670) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 891809493645049904) (lf 2089087) (lf 2089087))) (node (node (lf 237595) (lf 131954281152528) (lf 237595) (lf 237595)) (node (lf 4899528773) (lf 1135019267558703180) (lf 4899528773) (lf 4899528773)) (node (lf 16443547845) (lf 963882476215320652) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 7969624018563054534664) (lf 3227943) (lf 3227943))) (node (node (lf 128104447402121) (lf 819750800162406428) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 8265096202707324796972) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639757) (lf 891797947497889800) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178861) (lf 7969669057857863204878) (lf 3178861) (lf 3178861))) (node (node (lf 62125695672337) (lf 1008898686111711262) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 109964049154120) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896947) (lf 1130512368053829652) (lf 7986896947) (lf 7986896947)) (node (lf 963865983540641827) (lf 8781695110963702595632) (lf 963865983540641827) (lf 963865983540641827)))) (node (node (node (lf 81605370723237347941498886) (lf 900814488306286608) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16980091037) (lf 105564660367404) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 1008916280579457096) (lf 6510338079) (lf 6510338079)) (node (lf 16980385985) (lf 1130512371275055172) (lf 16980385985) (lf 16980385985))) (node (node (lf 10551960965571011592206) (lf 1144026463994478608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7047159881) (lf 810743601981407276) (lf 7047159881) (lf 7047159881)) (node (lf 15638257863) (lf 1008922871206674510) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 7305649318299359805448) (lf 3391803) (lf 3391803))) (node (node (lf 128654538801323) (lf 900819991501799452) (lf 128654538801323) (lf 128654538801323)) (node (lf 5167980561) (lf 1008905284255219758) (lf 5167980561) (lf 5167980561)) (node (lf 9298226494919463764140) (lf 1130481581190922252) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3441021) (lf 7969669061156398088212) (lf 3441021) (lf 3441021))) (node (node (lf 1080969475564863656) (lf 8264925058224903012382) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5973401685) (lf 112162266267724) (lf 5973401685) (lf 5973401685)) (node (lf 134705544077493) (lf 1130511268676403222) (lf 134705544077493) (lf 134705544077493)) (node (lf 138551351017539) (lf 8781695132953935151192) (lf 138551351017539) (lf 138551351017539))))) (node (node (node (node (lf 1351817) (lf 98966515712016) (lf 1351817) (lf 1351817)) (node (lf 1107989974220161190) (lf 1135007172259708958) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778333) (lf 1135030263480287328) (lf 778333) (lf 778333)) (node (lf 1144050111280234678) (lf 1130531060825522212) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1946329107) (lf 1144009971319816208) (lf 1946329107) (lf 1946329107)) (node (lf 581699) (lf 131953476305008) (lf 581699) (lf 581699)) (node (lf 876647) (lf 1135023667215827028) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 1130534361642156102) (lf 3293449) (lf 3293449))) (node (node (lf 1315106069726666786) (lf 1144046255204073488) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 5302231115) (lf 100067101491244) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461608) (lf 9298239993616737894484) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277139) (lf 9076861008551869251592) (lf 3277139) (lf 3277139))) (node (node (lf 8707709974640019669132) (lf 9371846795140289593372) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 7822320302841473335342) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796782) (lf 1130534357749841932) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 711654507528044572) (lf 8707908120375079010326) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 2617434119) (lf 100066161573904) (lf 2617434119) (lf 2617434119)) (node (lf 1548467) (lf 9371846796239801221150) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 963880283634581576) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 1130522264866586662) (lf 2072827) (lf 2072827))) (node (node (lf 117659959279767) (lf 116560447045648) (lf 117659959279767) (lf 117659959279767)) (node (lf 47834058006599) (lf 109962437705800) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 963880277192065096) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 1130538761970434152) (lf 3408159) (lf 3408159))) (node (node (lf 127005338443943) (lf 918826693429919772) (lf 127005338443943) (lf 127005338443943)) (node (lf 130305886822541) (lf 918828887218683948) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478765) (lf 1130484879457419272) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408225) (lf 7969876222341210996748) (lf 3408225) (lf 3408225))) (node (node (lf 131403384971431) (lf 9371909845535072895004) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 8855401021365870575662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 1062934733740933134) (lf 16175194349) (lf 16175194349)) (node (lf 918821190502998046) (lf 9076770951952484466724) (lf 918821190502998046) (lf 918821190502998046)))) (node (node (node (lf 42334217805837) (lf 109962437656592) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009373) (lf 8855392005370522796062) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 1080981570527821910) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 1044931880975925296) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1302683) (lf 109956397858832) (lf 1302683) (lf 1302683)) (node (lf 5973286983) (lf 123156577386574) (lf 5973286983) (lf 5973286983)) (node (lf 7449944167) (lf 1144026463994495052) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 5534689829625983565832) (lf 3391789) (lf 3391789))) (node (node (lf 128104984289417) (lf 7822203199355556839452) (lf 128104984289417) (lf 128104984289417)) (node (lf 5302231113) (lf 9298122878036193493036) (lf 5302231113) (lf 5302231113)) (node (lf 132507057823917) (lf 1130522262853320712) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244399) (lf 7305703364793423233038) (lf 3244399) (lf 3244399))) (node (node (lf 97318524526761) (lf 864785697058684958) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 123158188687456) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 1130531059751780372) (lf 16577880275) (lf 16577880275)) (node (lf 123157382692931) (lf 8707755023276515573828) (lf 123157382692931) (lf 123157382692931)))) (node (node (node (lf 11678236815) (lf 963864884028997648) (lf 11678236815) (lf 11678236815)) (node (lf 8523341871) (lf 954857690277511212) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 112163071574092) (lf 8523604047) (lf 8523604047)) (node (lf 139654889996480) (lf 1130522266879852612) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 8191210140077751713934) (lf 131948912164880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119310502125765) (lf 7527055302971760164908) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1008923970718318670) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 7305703361494888349704) (lf 3178821) (lf 3178821))) (node (node (lf 59926672416805) (lf 1008906382558887964) (lf 59926672416805) (lf 59926672416805)) (node (lf 7584096329) (lf 918834391219273774) (lf 7584096329) (lf 7584096329)) (node (lf 69826572574767) (lf 738675560435449868) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359103) (lf 8560027921910960783380) (lf 3359103) (lf 3359103))) (node (node (lf 16308936883) (lf 105565197156382) (lf 16308936883) (lf 16308936883)) (node (lf 5973401673) (lf 1080976072835465292) (lf 5973401673) (lf 5973401673)) (node (lf 1103514964915290292) (lf 1130531059885998102) (lf 1103514964915290292) (lf 1103514964915290292)) (node (lf 1144024264971190339) (lf 9076861052532334362712) (lf 1144024264971190339) (lf 1144024264971190339))))) (node (node (node (node (lf 1613965) (lf 918820090991050768) (lf 1613965) (lf 1613965)) (node (lf 9076653868811560468630) (lf 105563720106014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1144052855897833596) (lf 680011) (lf 680011)) (node (lf 7986913385) (lf 1130534359360454692) (lf 7986913385) (lf 7986913385))) (node (node (lf 14295474325) (lf 112162266251280) (lf 14295474325) (lf 14295474325)) (node (lf 11953868503918762827842) (lf 123157517500512) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1925349) (lf 1135024766727454806) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 1130531064315183192) (lf 3244301) (lf 3244301))) (node (node (lf 125905692598437) (lf 810734804814512156) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 918839888643194924) (lf 1679437) (lf 1679437)) (node (lf 1080992018976014504) (lf 9298167937122211463254) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3539285) (lf 7969633027961332547596) (lf 3539285) (lf 3539285))) (node (node (lf 61026184060967) (lf 8855355975473992138780) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632900) (lf 7896125293534955274286) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 698139315632504846) (lf 1974385) (lf 1974385)) (node (lf 85767142006812) (lf 6494001601647080685604) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 1140924423) (lf 86866653331472) (lf 1140924423) (lf 1140924423)) (node (lf 1564851) (lf 8265060166213724373022) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1144024268729729096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 1130533259983028262) (lf 2072701) (lf 2072701))) (node (node (lf 188425) (lf 138550679928848) (lf 188425) (lf 188425)) (node (lf 98531217821735768159698950) (lf 1080973873006903368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 9298113886230101524552) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 1108015261108060268) (lf 3522847) (lf 3522847))) (node (node (lf 126455515512999) (lf 6420241642551826022428) (lf 126455515512999) (lf 126455515512999)) (node (lf 1062962225558880396) (lf 9298077842039919706156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722466349) (lf 747682759421771784) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162467) (lf 8560262104693537964044) (lf 3162467) (lf 3162467))) (node (node (lf 8781442908838841073806) (lf 9372026939125384740892) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 9298167915131978907694) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194289) (lf 698140415546802196) (lf 16175194289) (lf 16175194289)) (node (lf 1008893184392585246) (lf 7305793455477668479024) (lf 1008893184392585246) (lf 1008893184392585246)))) (node (node (node (lf 13758734477) (lf 117659019165712) (lf 13758734477) (lf 13758734477)) (node (lf 12953559213) (lf 9371909846634584522782) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 1135030263614505056) (lf 16980353237) (lf 16980353237)) (node (lf 17114833137) (lf 1071953478740197424) (lf 17114833137) (lf 17114833137))) (node (node (lf 10478164998020038606868) (lf 1135017065582231568) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 48933166964745) (lf 1008922876038611028) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986864231) (lf 8855401037858544992332) (lf 7986864231) (lf 7986864231)) (node (lf 3457327) (lf 8781316786604770230280) (lf 3457327) (lf 3457327))) (node (node (lf 1044928033423917192) (lf 9371729701549977747484) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510207049) (lf 9371954890327439704108) (lf 6510207049) (lf 6510207049)) (node (lf 139104127590605) (lf 1130533257969762312) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408249) (lf 7969885230639977381902) (lf 3408249) (lf 3408249))) (node (node (lf 132503030849705) (lf 7822194193255813709854) (lf 132503030849705) (lf 132503030849705)) (node (lf 8191327264458147414166) (lf 918844287226576968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 1130534358286712852) (lf 2007157) (lf 2007157)) (node (lf 139650191573059) (lf 8707908145663846449220) (lf 139650191573059) (lf 139650191573059)))) (node (node (node (lf 1140973581) (lf 1144008871808172048) (lf 1140973581) (lf 1140973581)) (node (lf 12953575583) (lf 100067236446254) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1080976073640771660) (lf 15101321375) (lf 15101321375)) (node (lf 3187075) (lf 1130533261996294212) (lf 3187075) (lf 3187075))) (node (node (lf 15101075613) (lf 1008922871206674448) (lf 15101075613) (lf 15101075613)) (node (lf 119310502125705) (lf 105565197271084) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 1080987063388209230) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 7969876220142187741192) (lf 3342661) (lf 3342661))) (node (node (lf 90673421238059478307651620) (lf 900825489059938332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473472877428808) (lf 1080963977804906542) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 69826438291535) (lf 792718755963994124) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473791) (lf 8560172037099036901396) (lf 3473791) (lf 3473791))) (node (node (lf 134702322458773) (lf 954862087652933662) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 123157382692942) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 1130538756467507222) (lf 8523800691) (lf 8523800691)) (node (lf 131948912164931) (lf 9076870070726705397868) (lf 131948912164931) (lf 131948912164931))))) (node (node (node (node (lf 882795696851353736) (lf 1008892084880637968) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 1007677) (lf 1080969474289303582) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 116561118937172) (lf 1810635) (lf 1810635)) (node (lf 974937) (lf 1130538757407031332) (lf 974937) (lf 974937))) (node (node (lf 1237015) (lf 123157382692880) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 12886278222) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1135039060378615920) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 1130534362850115672) (lf 3424537) (lf 3424537))) (node (node (lf 12148121765) (lf 7822131141761518780444) (lf 12148121765) (lf 12148121765)) (node (lf 7315497029) (lf 1080969475228827692) (lf 7315497029) (lf 7315497029)) (node (lf 15906726059) (lf 9298240000213807661152) (lf 15906726059) (lf 15906726059)) (node (lf 3490135) (lf 6493992581253686394892) (lf 3490135) (lf 3490135))) (node (node (lf 91277957943850287122169894) (lf 1008892084881047580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726246480931749908) (lf 954858784151945262) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211049) (lf 747682759824424974) (lf 7584211049) (lf 7584211049)) (node (lf 1080949679992627228) (lf 8560081973902582349860) (lf 1080949679992627228) (lf 1080949679992627228)))) (node (node (node (lf 13423149193) (lf 1080950779503951888) (lf 13423149193) (lf 13423149193)) (node (lf 1466539) (lf 954849988058923038) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1080976072969683020) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050138345532) (lf 1107976778201088038) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972860937) (lf 12885540880) (lf 5972860937) (lf 5972860937)) (node (lf 15436677319) (lf 954875282463555660) (lf 15436677319) (lf 15436677319)) (node (lf 15638241445) (lf 9371954905720602493000) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 1130538762775740532) (lf 3309861) (lf 3309861))) (node (node (lf 92919941079177) (lf 774704903049543708) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214727) (lf 1008900880974069804) (lf 5302214727) (lf 5302214727)) (node (lf 110016824881924623630630988) (lf 882780298318929928) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178857) (lf 9076861010750892507148) (lf 3178857) (lf 3178857))) (node (node (lf 1450033) (lf 105564391850014) (lf 1450033) (lf 1450033)) (node (lf 103366625961301253300994070) (lf 12886393012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919587504) (lf 792718756500865044) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 112161460944931) (lf 8560262124484747264048) (lf 112161460944931) (lf 112161460944931)))) (node (node (node (lf 25840603766799) (lf 139649252048912) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058205) (lf 9298239963929923944478) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 918844288031883336) (lf 16980353181) (lf 16980353181)) (node (lf 17114734785) (lf 1107982275759226928) (lf 17114734785) (lf 17114734785))) (node (node (lf 14832345237) (lf 963882476215304208) (lf 14832345237) (lf 14832345237)) (node (lf 4899512329) (lf 1080987067146436704) (lf 4899512329) (lf 4899512329)) (node (lf 7986798631) (lf 9371954907919625748556) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 7969669054559328321544) (lf 3244337) (lf 3244337))) (node (node (lf 3154485291) (lf 1008905283047260188) (lf 3154485291) (lf 3154485291)) (node (lf 6510206993) (lf 900818893198131246) (lf 6510206993) (lf 6510206993)) (node (lf 9298240007368016167116) (lf 1130537656016338952) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3219847) (lf 9076770939857856561166) (lf 3219847) (lf 3219847))) (node (node (lf 132504104607917) (lf 9297933719155262193694) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798001593970114710) (lf 1008916279774150728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 1130494776001740822) (lf 134706483601589) (lf 134706483601589)) (node (lf 116561118134339) (lf 8781623065464292442182) (lf 116561118134339) (lf 116561118134339)))) (node (node (node (lf 26939175837705) (lf 900815587817930768) (lf 26939175837705) (lf 26939175837705)) (node (lf 17114325175) (lf 1008901985317683246) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 117660629778510) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1130538759554515012) (lf 3350935) (lf 3350935))) (node (node (lf 15033958558) (lf 1008923970718318608) (lf 15033958558) (lf 15033958558)) (node (lf 128106595131529) (lf 954862088592457772) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 1144046255204073550) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293511) (lf 7969885227341442498568) (lf 3293511) (lf 3293511))) (node (node (lf 97318390243469) (lf 963875883843239964) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 918839888777412654) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 891797947766325260) (lf 140203907735787) (lf 140203907735787)) (node (lf 12885450768) (lf 9003056024455457079316) (lf 12885450768) (lf 12885450768))) (node (node (lf 1098977826827436180) (lf 1135006072748081182) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509781) (lf 1008922876843917396) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310421687) (lf 1130500274499485732) (lf 140204310421687) (lf 140204310421687)) (lf 1144037459110920259))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 92369445945360) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 135802505322663) (lf 963870386419318814) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866687700) (lf 1135024765922148438) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805189939383) (lf 972867689868099620) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1543675923) (lf 1008901980485435408) (lf 1543675923) (lf 1543675923)) (node (lf 1581245) (lf 112162267005004) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 963886881375436884) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 1062958374113345606) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 1135030259721961488) (lf 417827) (lf 417827)) (node (lf 1044953874296258696) (lf 105565331488812) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108474212521) (lf 8855446078252865290324) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178833) (lf 8707836055084459556872) (lf 3178833) (lf 3178833))) (node (node (lf 8707709976289488486564) (lf 900805692616146972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309199059) (lf 1135012670891589678) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 1062934733606715404) (lf 140203773452463) (lf 140203773452463)) (node (lf 131948912074768) (lf 8781442895090918227990) (lf 131948912074768) (lf 131948912074768)))) (node (node (node (lf 1543626759) (lf 774706000279355408) (lf 1543626759) (lf 1543626759)) (node (lf 417835) (lf 7896107270340352737310) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 139650863120510) (lf 2056415) (lf 2056415)) (node (lf 1693418338862825560) (lf 891803996086911014) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14362591383) (lf 109963377180688) (lf 14362591383) (lf 14362591383)) (node (lf 14295867589) (lf 138551351378044) (lf 14295867589) (lf 14295867589)) (node (lf 7047258181) (lf 8855355999663247949896) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 1071984265065775208) (lf 3490077) (lf 3490077))) (node (node (lf 10847144907794593103878) (lf 783718704608559132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 8855337969871575646252) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1130480481410842632) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 7969786150348663422988) (lf 3539291) (lf 3539291))) (node (node (lf 131403519221927) (lf 9298113862040845713436) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117540287063797563540) (lf 1144009971320078382) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194609) (lf 972862741193359374) (lf 7584194609) (lf 7584194609)) (node (lf 98966650249246) (lf 7969885242734605287460) (lf 98966650249246) (lf 98966650249246)))) (node (node (node (lf 24740957921293) (lf 12080971792) (lf 24740957921293) (lf 24740957921293)) (node (lf 2056347) (lf 1144001175227056158) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 131953610063950) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529118) (lf 1130512369932877872) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 253979) (lf 138551351017488) (lf 253979) (lf 253979)) (node (lf 48933166964805) (lf 1144026466813460556) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 1008918473160114252) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 5460875831733246869512) (lf 3309863) (lf 3309863))) (node (node (lf 97318121808009) (lf 864786796436111388) (lf 97318121808009) (lf 97318121808009)) (node (lf 43435743043599) (lf 9298113870836938735660) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639725) (lf 1130512367248523272) (lf 139104127639725) (lf 139104127639725)) (node (lf 3244397) (lf 9076473702282449567758) (lf 3244397) (lf 3244397))) (node (node (lf 1369155862660497452) (lf 1134999475678314526) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 119311441649815) (lf 112163072409676) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896691) (lf 972862741596012564) (lf 16577896691) (lf 16577896691)) (node (lf 1008901980485435427) (lf 9076861030542101807152) (lf 1008901980485435427) (lf 1008901980485435427)))) (node (node (node (lf 11678236815) (lf 918828887084204048) (lf 11678236815) (lf 11678236815)) (node (lf 9298023808193998979228) (lf 900814494748966956) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054863) (lf 1080973874617516104) (lf 6376054863) (lf 6376054863)) (node (lf 16175079617) (lf 972885277557686299) (lf 16175079617) (lf 16175079617))) (node (node (lf 10551960982613777399830) (lf 116553870327824) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5973286921) (lf 819750801236148268) (lf 5973286921) (lf 5973286921)) (node (lf 15638257831) (lf 1080980466318344270) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 8707601867903835865096) (lf 3506491) (lf 3506491))) (node (node (lf 1417261) (lf 918834390011314204) (lf 1417261) (lf 1417261)) (node (lf 7584096333) (lf 1080962878293278766) (lf 7584096333) (lf 7584096333)) (node (lf 9298240007367613317292) (lf 698139315498287116) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473789) (lf 8707538824106122330132) (lf 3473789) (lf 3473789))) (node (node (lf 1466419) (lf 8855220868584682405918) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 954875283268862028) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980628) (lf 1130512368188047382) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 139650862661699) (lf 9003056061838852423768) (lf 139650862661699) (lf 139650862661699))))) (node (node (node (node (lf 1613961) (lf 100066027339792) (lf 1613961) (lf 1613961)) (node (lf 1107989974220161174) (lf 1144014371514466334) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761939) (lf 1144037462735044704) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 1062939682415673380) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 46731190509587) (lf 12215287824) (lf 46731190509587) (lf 46731190509587)) (node (lf 614467) (lf 12886393000) (lf 614467) (lf 614467)) (node (lf 843843) (lf 1144030866470584404) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 1130537660177088582) (lf 3326217) (lf 3326217))) (node (node (lf 160535408844834) (lf 1144052852273938448) (lf 160535408844834) (lf 160535408844834)) (node (lf 99740291179273090748661770) (lf 963870387358842924) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855486620552901755048) (lf 9372026969911710318676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375445) (lf 5534662810227242549260) (lf 3375445) (lf 3375445))) (node (node (lf 8707709976289488437388) (lf 918820091125661724) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327403610181) (lf 9298059828740921819182) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788374702) (lf 1130537656284774412) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 98966516031516) (lf 9076843001849941131286) (lf 98966516031516) (lf 98966516031516)))) (node (node (node (lf 4764917767) (lf 105563719712784) (lf 4764917767) (lf 4764917767)) (node (lf 1548459) (lf 918821190637289502) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1008916279908368456) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 1044926383417786406) (lf 2089211) (lf 2089211))) (node (node (lf 1543675913) (lf 117659958689808) (lf 1543675913) (lf 1543675913)) (node (lf 98531217821735768226848834) (lf 954873083440300104) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693605) (lf 1080973869248528456) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 1071986464089030764) (lf 3440927) (lf 3440927))) (node (node (lf 127005875314855) (lf 92369446354972) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306960629901) (lf 7896125292435443646508) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722662957) (lf 698140414741495816) (lf 62129722662957) (lf 62129722662957)) (node (lf 3440993) (lf 8560172032700990390284) (lf 3440993) (lf 3440993))) (node (node (lf 131403384938639) (lf 8855446047466539712540) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834291348) (lf 9298122879135705120814) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107185) (lf 1071941932995690510) (lf 132507192107185) (lf 132507192107185)) (node (lf 86866653634590) (lf 8781695104366632828964) (lf 86866653634590) (lf 86866653634590)))) (node (node (node (lf 9887797121270329483274) (lf 112161460944912) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8389107757) (lf 9298113863140357341214) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1135024766056366166) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 1130531061630828592) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1286173) (lf 963880277192015888) (lf 1286173) (lf 1286173)) (node (lf 7047028807) (lf 131952670539854) (lf 7047028807) (lf 7047028807)) (node (lf 7986815079) (lf 8855392030659290234956) (lf 7986815079) (lf 7986815079)) (node (lf 3457325) (lf 6493920521460625080328) (lf 3457325) (lf 3457325))) (node (node (lf 792726454291169416) (lf 8264925057125391384604) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6510207053) (lf 9371909854331165917228) (lf 6510207053) (lf 6510207053)) (node (lf 139104396091597) (lf 1044920334828765192) (lf 139104396091597) (lf 139104396091597)) (node (lf 3285391) (lf 7969786151448175050766) (lf 3285391) (lf 3285391))) (node (node (lf 106114751783085) (lf 7379472335485979164702) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068487) (lf 131954281709680) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880243) (lf 1062934734143586324) (lf 16577880243) (lf 16577880243)) (node (lf 139650057355331) (lf 9002902928456405270596) (lf 139650057355331) (lf 139650057355331)))) (node (node (node (lf 11678236815) (lf 1008900880973791248) (lf 11678236815) (lf 11678236815)) (node (lf 8523341855) (lf 1008900885806055468) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 954875284074168396) (lf 6375989279) (lf 6375989279)) (node (lf 139654084690112) (lf 1044942876092203076) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 12953313437) (lf 138546787237904) (lf 12953313437) (lf 12953313437)) (node (lf 128106595147973) (lf 7895990184446622285868) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1080981565829988430) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 7969786148149640167432) (lf 3195205) (lf 3195205))) (node (node (lf 59926672416781) (lf 1080963976596946972) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510157841) (lf 100067235708974) (lf 6510157841) (lf 6510157841)) (node (lf 62129856700463) (lf 1130493675819008012) (lf 62129856700463) (lf 62129856700463)) (node (lf 3383707) (lf 7231916391796985692180) (lf 3383707) (lf 3383707))) (node (node (lf 16308953267) (lf 900818892124389406) (lf 16308953267) (lf 16308953267)) (node (lf 729175) (lf 1135019268364009548) (lf 729175) (lf 729175)) (node (lf 9298262528114529304756) (lf 1062934734277804054) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 112155421147171) (lf 9076897081329353392216) (lf 112155421147171) (lf 112155421147171))))) (node (node (node (node (lf 1351829) (lf 85767141687312) (lf 1351829) (lf 1351829)) (node (lf 516157) (lf 954868684722700318) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 109964049170504) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986913369) (lf 1098968479434702884) (lf 7986913369) (lf 7986913369))) (node (node (lf 117110136348821) (lf 12080234512) (lf 117110136348821) (lf 117110136348821)) (node (lf 11953940561512800755778) (lf 138550680289404) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990885) (lf 1144031965982212182) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 1062968269717995608) (lf 3244303) (lf 3244303))) (node (node (lf 12148088997) (lf 819742004069253148) (lf 12148088997) (lf 12148088997)) (node (lf 5167996997) (lf 105564659630124) (lf 5167996997) (lf 5167996997)) (node (lf 7449976939) (lf 9298239994716249522262) (lf 7449976939) (lf 7449976939)) (node (lf 3359063) (lf 6493920523659648335884) (lf 3359063) (lf 3359063))) (node (node (lf 61026184060943) (lf 9298077833243826683932) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762089264516544363790356) (lf 8265060175009817395246) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 698140415144149006) (lf 62129856946281) (lf 62129856946281)) (node (lf 954848888547205148) (lf 7231916400593078714404) (lf 954848888547205148) (lf 954848888547205148)))) (node (node (node (lf 4899086345) (lf 954849988058529808) (lf 4899086345) (lf 4899086345)) (node (lf 1564843) (lf 8855355976573503766558) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 112162400485452) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347548) (lf 1071947981182058534) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972877321) (lf 139650191573008) (lf 5972877321) (lf 5972877321)) (node (lf 127008023060679) (lf 1135017068535447624) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 9371900862525073948744) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 1130537662861443182) (lf 3178789) (lf 3178789))) (node (node (lf 126456052383911) (lf 810742501396021276) (lf 126456052383911) (lf 126456052383911)) (node (lf 1062970472097464460) (lf 9371864818334892130348) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792429645) (lf 1130494775062216712) (lf 68726792429645) (lf 68726792429645)) (node (lf 3195235) (lf 8707836057283482812428) (lf 3195235) (lf 3195235))) (node (node (lf 8781505959783715651726) (lf 9372080982320913285148) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 47834326425623) (lf 9371954891426951331886) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177961) (lf 1130485979774369812) (lf 16175177961) (lf 16175177961)) (node (lf 1080950779504255006) (lf 7969876242132420296752) (lf 1080950779504255006) (lf 1080950779504255006)))) (node (node (node (lf 112711552966797) (lf 123156577386512) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953559197) (lf 8855446048566051340318) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 1144037462869262432) (lf 14832803997) (lf 14832803997)) (node (lf 17114833121) (lf 1130534360165761072) (lf 17114833121) (lf 17114833121))) (node (node (lf 10478164998020038606860) (lf 1144024264971190288) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729259986953) (lf 1008923975550238806) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 9298122895628379537484) (lf 7449927751) (lf 7449927751)) (node (lf 3506479) (lf 6124994647185017716744) (lf 3506479) (lf 3506479))) (node (node (lf 1044931881915957384) (lf 105565197139996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7583948873) (lf 9372026947921477763116) (lf 7583948873) (lf 7583948873)) (node (lf 139104127590573) (lf 1071941932593037320) (lf 139104127590573) (lf 139104127590573)) (node (lf 3449251) (lf 8560181040999756775438) (lf 3449251) (lf 3449251))) (node (node (lf 132504104607919) (lf 7895981169550786134046) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571222) (lf 109963243012168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566579) (lf 1130538756333289492) (lf 8389566579) (lf 8389566579)) (node (lf 109964048269379) (lf 9076861041537218084932) (lf 109964048269379) (lf 109964048269379)))) (node (node (node (lf 26939175854089) (lf 98967723819024) (lf 26939175854089) (lf 26939175854089)) (node (lf 17114341567) (lf 105564794585134) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 1135019269169315916) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 1071964473856475204) (lf 3195139) (lf 3195139))) (node (node (lf 12886196380) (lf 1080980466318344208) (lf 12886196380) (lf 12886196380)) (node (lf 128106595147913) (lf 900818893063913516) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1135030259721961550) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 8560172030501967134728) (lf 3162439) (lf 3162439))) (node (node (lf 90673421238059478307651596) (lf 918839887569453084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716463577138528272) (lf 1135007173333450798) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 69826438291503) (lf 1130500272888872972) (lf 69826438291503) (lf 69826438291503)) (node (lf 3506559) (lf 8781623037976501747732) (lf 3506559) (lf 3506559))) (node (node (lf 846776247694688404) (lf 963869286907691038) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510288969) (lf 131953475846222) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 747687708499165220) (lf 8523800679) (lf 8523800679)) (node (lf 138546787237955) (lf 9076897092324469669996) (lf 138546787237955) (lf 138546787237955))))) (node (node (node (node (lf 1006706695) (lf 1080949679992307728) (lf 1006706695) (lf 1006706695)) (node (lf 516147) (lf 1135012669817847838) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 117660630564950) (lf 2056413) (lf 2056413)) (node (lf 7852597337) (lf 792724804284579878) (lf 7852597337) (lf 7852597337))) (node (node (lf 2080563219) (lf 131953475846160) (lf 2080563219) (lf 2080563219)) (node (lf 125907840344261) (lf 116561118822484) (lf 125907840344261) (lf 125907840344261)) (node (lf 133056612319460) (lf 1144046259633373296) (lf 133056612319460) (lf 133056612319460)) (node (lf 3375389) (lf 1130537661385048152) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 7895918118056491204636) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167947789) (lf 1135012670757371948) (lf 5167947789) (lf 5167947789)) (node (lf 16040943819) (lf 9372026976508780085344) (lf 16040943819) (lf 16040943819)) (node (lf 3539287) (lf 7305649320498383061004) (lf 3539287) (lf 3539287))) (node (node (lf 91277957943850287122169870) (lf 1080949679992717340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400518164) (lf 963865983540903982) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913457) (lf 792718756098211854) (lf 62129856913457) (lf 62129856913457)) (node (lf 1134992876326379548) (lf 8707655926492527198244) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 1006739467) (lf 1134993975837704208) (lf 1006739467) (lf 1006739467)) (node (lf 1466523) (lf 963857187447881758) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1135019268498227276) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 1130538757541249062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 729109) (lf 116561118134288) (lf 729109) (lf 729109)) (node (lf 126458200129735) (lf 963882481718313036) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443613413) (lf 9298239987019668127816) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 5239505895649074839560) (lf 3326245) (lf 3326245))) (node (node (lf 128104447402149) (lf 8264916049926136627228) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731143) (lf 1080958476085739564) (lf 7449731143) (lf 7449731143)) (node (lf 110016382146554406048989228) (lf 882790748243132424) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211625) (lf 6493920524759159963662) (lf 3211625) (lf 3211625))) (node (node (lf 26941189365777) (lf 900812295054622750) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511432038939215151126) (lf 112162401321036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 882790749048438804) (lf 1990771) (lf 1990771)) (node (lf 98967589773356) (lf 8707836077074692112432) (lf 98967589773356) (lf 98967589773356)))) (node (node (node (lf 43432789811215) (lf 98967589584912) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091061) (lf 9372026940224896368670) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 109964048318536) (lf 6510338135) (lf 6510338135)) (node (lf 17114603713) (lf 1130538758212337712) (lf 17114603713) (lf 17114603713))) (node (node (lf 8117414155484147122316) (lf 1008918473160097808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745221) (lf 1135030262674980960) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 9298239989218691383372) (lf 6912794663) (lf 6912794663)) (node (lf 3309873) (lf 8707538817509052563464) (lf 3309873) (lf 3309873))) (node (node (lf 11745468587) (lf 1080962877085319196) (lf 11745468587) (lf 11745468587)) (node (lf 7583948817) (lf 918833291707645998) (lf 7583948817) (lf 7583948817)) (node (lf 9298240007368016167084) (lf 1107970729612066824) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375485) (lf 9076842997451894620174) (lf 3375485) (lf 3375485))) (node (node (lf 132504104607913) (lf 864786796570329118) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777753) (lf 1080973873812209736) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 792718756635082774) (lf 139104664461525) (lf 139104664461525)) (node (lf 117660629778499) (lf 8781695123058330501190) (lf 117660629778499) (lf 117660629778499)))) (node (node (node (lf 1140957193) (lf 918829986595848208) (lf 1140957193) (lf 1140957193)) (node (lf 12819226783) (lf 1135002774884286510) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348696) (lf 123158187999310) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3416479) (lf 972886377069330459) (lf 3416479) (lf 3416479))) (node (node (lf 15033958556) (lf 1080981565829988368) (lf 15033958556) (lf 15033958556)) (node (lf 128107668906121) (lf 1008905284121002028) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404841) (lf 1144052852273938510) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342663) (lf 8560181037701221892104) (lf 3342663) (lf 3342663))) (node (node (lf 130304007577765) (lf 1080969474155085852) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 105564793847854) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 1130512367516958732) (lf 132507192090799) (lf 132507192090799)) (node (lf 109955995164688) (lf 9076861015148939018260) (lf 109955995164688) (lf 109955995164688))) (node (node (lf 9002857884217955877012) (lf 1144013272002838558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764553) (lf 1080980470881976404) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805995245751) (lf 882795697320525860) (lf 135805995245751) (lf 135805995245751)) (lf 1135039055815114819))))) (node (node (node (node (node (lf 1155209) (lf 774704900767711248) (lf 1155209) (lf 1155209)) (node (lf 135801968320663) (lf 1008906382693105694) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 1144031965176905814) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280365782) (lf 1130522264732368932) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 3422740499) (lf 1080959575597105168) (lf 3422740499) (lf 3422740499)) (node (lf 1581233) (lf 116560313516116) (lf 1581233) (lf 1581233)) (node (lf 876645) (lf 1008922877649223764) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 1130533262130511942) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1144037459110920208) (lf 1351717) (lf 1351717)) (node (lf 1044953874296242312) (lf 900819992575541292) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789159081) (lf 9298167936022699835476) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211601) (lf 8781623031379431981064) (lf 3211601) (lf 3211601))) (node (node (lf 8707655931444491223180) (lf 8265042150715703230492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16309215443) (lf 1144019870146347054) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374758) (lf 1130533258238197772) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 138546787147792) (lf 9076590800270807924758) (lf 138546787147792) (lf 138546787147792)))) (node (node (node (lf 2617368583) (lf 783713199668314128) (lf 2617368583) (lf 2617368583)) (node (lf 94905178124558540946620442) (lf 8855337962174994251806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 918844287360794696) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 1130512369261789222) (lf 1024123) (lf 1024123))) (node (node (lf 14362787991) (lf 112162400469008) (lf 14362787991) (lf 14362787991)) (node (lf 1026937276964864197) (lf 139650863005822) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047258149) (lf 9298077857433082495048) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 1130534363923857512) (lf 3522845) (lf 3522845))) (node (node (lf 1324114368157466630) (lf 100066833694748) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871693) (lf 9298059827641410191404) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 698136016694919176) (lf 68727060930667) (lf 68727060930667)) (node (lf 3318163) (lf 8781442889593360089100) (lf 3318163) (lf 3318163))) (node (node (lf 131403519221903) (lf 8265105201110486532124) (lf 131403519221903) (lf 131403519221903)) (node (lf 9003002018649834406036) (lf 8265096203806836424750) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584161841) (lf 1044920335231418382) (lf 7584161841) (lf 7584161841)) (node (lf 105563720015902) (lf 8707755005684329529380) (lf 105563720015902) (lf 105563720015902)))) (node (node (node (lf 42333143965709) (lf 12215189520) (lf 42333143965709) (lf 42333143965709)) (node (lf 9224227824150015983770) (lf 7896161313535881281566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 138550679928910) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529086) (lf 972874286937866288) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 221195) (lf 139650862661648) (lf 221195) (lf 221195)) (node (lf 57729259987013) (lf 116559507521614) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1080976068271784012) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 6493893499862860808200) (lf 3326247) (lf 3326247))) (node (node (lf 128104984289445) (lf 7379481341585722294300) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028197523471) (lf 8265105209906579554348) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 972852292208517128) (lf 130307900154029) (lf 130307900154029)) (node (lf 3162479) (lf 6493992582353198022670) (lf 3162479) (lf 3162479))) (node (node (lf 11216124826914795126800) (lf 810742501530239006) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804250415255) (lf 12886376526) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 1130522263658627092) (lf 16443662547) (lf 16443662547)) (node (lf 1008901980485607470) (lf 7969885260326791331908) (lf 1008901980485607470) (lf 1008901980485607470)))) (node (node (node (lf 1294479) (lf 94563234840592) (lf 1294479) (lf 1294479)) (node (lf 1564735) (lf 918828893258481708) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1135017070146060360) (lf 8523604055) (lf 8523604055)) (node (lf 139654890127584) (lf 972885282054144068) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 10551960982613777399822) (lf 117653516173328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047028745) (lf 864786797509853228) (lf 7047028745) (lf 7047028745)) (node (lf 16577847527) (lf 1135023662652096590) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 7305658325498614562824) (lf 3350935) (lf 3350935))) (node (node (lf 59926672416811) (lf 100066027749404) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510190609) (lf 105565331505198) (lf 6510190609) (lf 6510190609)) (node (lf 1957999) (lf 1130484879725854732) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 6493992585651732906004) (lf 3506557) (lf 3506557))) (node (node (lf 1378164161560985618) (lf 9371729702649489375262) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 6510288983) (lf 963882482523619404) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980596) (lf 1130522263792844822) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 918844280247222307) (lf 9076843038133824847960) (lf 918844280247222307) (lf 918844280247222307))))) (node (node (node (node (lf 1220749) (lf 105563585478672) (lf 1220749) (lf 1220749)) (node (lf 1107986125593821334) (lf 900825489194156062) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 1135039059573309552) (lf 1007709) (lf 1007709)) (node (lf 1144050110474928310) (lf 1130533259848810532) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5704491029) (lf 12886376464) (lf 5704491029) (lf 5704491029)) (node (lf 680003) (lf 109963377967176) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1008923977160851542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3358987) (lf 1130538759688732742) (lf 3358987) (lf 3358987))) (node (node (lf 99517413531813) (lf 756691609286066204) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772262603) (lf 1008906383632629804) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 9372081013107238862932) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391829) (lf 6493893502061884063756) (lf 3391829) (lf 3391829))) (node (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 9371846805035894243374) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144046262788341934) (lf 1107970729880502284) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 100066027659292) (lf 9076861016248450646038) (lf 100066027659292) (lf 100066027659292)))) (node (node (node (lf 4765048839) (lf 900806791724777488) (lf 4765048839) (lf 4765048839)) (node (lf 1548443) (lf 7822338308443889827870) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1080973873946427464) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 1130531060959739942) (lf 2056435) (lf 2056435))) (node (node (lf 188437) (lf 123157516910608) (lf 188437) (lf 188437)) (node (lf 98531217785703672605851654) (lf 963880282695057480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1135017065582280776) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 1130534364192292972) (lf 3473695) (lf 3473695))) (node (node (lf 127005875364007) (lf 1008898685977493532) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097464516) (lf 8265060173910305767468) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 738675560167014408) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490145) (lf 7969885229540465754124) (lf 3490145) (lf 3490145))) (node (node (lf 7010555477762724118670) (lf 9298167905236374257692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 9371909855430677545006) (lf 1761367) (lf 1761367)) (node (lf 16175194345) (lf 1130534357884059662) (lf 16175194345) (lf 16175194345)) (node (lf 954849988058832926) (lf 9076861023945032040484) (lf 954849988058832926) (lf 954849988058832926)))) (node (node (node (lf 11611119757) (lf 11274928144) (lf 11611119757) (lf 11611119757)) (node (lf 8389107741) (lf 8855401012569777553438) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 1144031965311123542) (lf 15101304989) (lf 15101304989)) (node (lf 17114783983) (lf 1062946279485440048) (lf 17114783983) (lf 17114783983))) (node (node (lf 10478020865789331144716) (lf 1008916274136809488) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4899528713) (lf 138549740404814) (lf 4899528713) (lf 4899528713)) (node (lf 7047274567) (lf 9298113888429124780108) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 7969660047360073564168) (lf 3359023) (lf 3359023))) (node (node (lf 1044931881915957412) (lf 8855220867485170778140) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7583948877) (lf 8855446056262632734764) (lf 7583948877) (lf 7583948877)) (node (lf 139104396091565) (lf 1130531058946473992) (lf 139104396091565) (lf 139104396091565)) (node (lf 3482023) (lf 8781442890692871716878) (lf 3482023) (lf 3482023))) (node (node (lf 132503030849709) (lf 7527046288075924013086) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 138551351476348) (lf 135804116066455) (lf 135804116066455)) (node (lf 16309182643) (lf 1130533258775068692) (lf 16309182643) (lf 16309182643)) (node (lf 12886392899) (lf 8560262135479863541828) (lf 12886392899) (lf 12886392899)))) (node (node (node (lf 9346855575561) (lf 1080958476085461008) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953575607) (lf 1080958479844114476) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 963882483328925772) (lf 8523603999) (lf 8523603999)) (node (lf 138554573062336) (lf 1130531062973005892) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 15100797085) (lf 139646433083408) (lf 15100797085) (lf 15100797085)) (node (lf 110514274869385) (lf 8264925065921484406828) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1135024762163740750) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 8781442887394336833544) (lf 3227973) (lf 3227973))) (node (node (lf 59926403915789) (lf 1135007172125491228) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583899665) (lf 963870387493060654) (lf 7583899665) (lf 7583899665)) (node (lf 69826438324303) (lf 747682759690207244) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408255) (lf 7969786154746709934100) (lf 3408255) (lf 3408255))) (node (node (lf 133053122248883) (lf 918833290633904158) (lf 133053122248883) (lf 133053122248883)) (node (lf 6510288981) (lf 1144026467618766924) (lf 6510288981) (lf 6510288981)) (node (lf 1135041811574325428) (lf 1130534358420930582) (lf 1135041811574325428) (lf 1135041811574325428)) (node (lf 117653516173347) (lf 9076861061328427384936) (lf 117653516173347) (lf 117653516173347))))) (node (node (node (node (lf 1613973) (lf 954848888546885648) (lf 1613973) (lf 1613973)) (node (lf 499755) (lf 963875883977457694) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 112163072426060) (lf 1827037) (lf 1827037)) (node (lf 974965) (lf 1130537657895387172) (lf 974965) (lf 974965))) (node (node (lf 14295670933) (lf 116560312827920) (lf 14295670933) (lf 14295670933)) (node (lf 11953940565910847266882) (lf 109964049055816) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925351) (lf 1135030264285593696) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 1130533263338471512) (lf 3408145) (lf 3408145))) (node (node (lf 125906229469349) (lf 7379409283991684235292) (lf 125906229469349) (lf 125906229469349)) (node (lf 7315497035) (lf 954868685662224428) (lf 7315497035) (lf 7315497035)) (node (lf 16040960235) (lf 9372026971011221946454) (lf 16040960235) (lf 16040960235)) (node (lf 3408215) (lf 8559955859918876213260) (lf 3408215) (lf 3408215))) (node (node (lf 61026049777679) (lf 9371864809538799108124) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 8855355985369596788782) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211053) (lf 738675560569667598) (lf 7584211053) (lf 7584211053)) (node (lf 963856087936163868) (lf 7305703376888051138596) (lf 963856087936163868) (lf 963856087936163868)))) (node (node (node (lf 1188989885118226438) (lf 963857187447488528) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1564827) (lf 9298077834343338311710) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 963882482657837132) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347516) (lf 1130534359494672422) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 729111) (lf 109964048269328) (lf 729111) (lf 729111)) (node (lf 126458200129735) (lf 1144024267790205000) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443580645) (lf 8855401035659521736776) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 1108016360619688046) (lf 3195173) (lf 3195173))) (node (node (lf 126456052433063) (lf 864785696924467228) (lf 126456052433063) (lf 126456052433063)) (node (lf 8707854107422429315212) (lf 954857684640317484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429613) (lf 792718755695558664) (lf 68726792429613) (lf 68726792429613)) (node (lf 3228003) (lf 9076770938758344933388) (lf 3228003) (lf 3228003))) (node (node (lf 8781505959783715618958) (lf 783718704742776862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426780905495) (lf 9298239972726016966702) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177905) (lf 738675560972320788) (lf 16175177905) (lf 16175177905)) (node (lf 1134993975838007326) (lf 7969885249331675054128) (lf 1134993975838007326) (lf 1134993975838007326)))) (node (node (node (lf 112161730035853) (lf 131952670539792) (lf 112161730035853) (lf 112161730035853)) (node (lf 16980123837) (lf 9298167906335885885470) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1135039059707527280) (lf 16980353229) (lf 16980353229)) (node (lf 17114833089) (lf 1098975076504469552) (lf 17114833089) (lf 17114833089))) (node (node (lf 10537312397) (lf 112155421147152) (lf 10537312397) (lf 10537312397)) (node (lf 5973286981) (lf 1080981569588297814) (lf 5973286981) (lf 5973286981)) (node (lf 7449927719) (lf 9371909871923351961676) (lf 7449927719) (lf 7449927719)) (node (lf 3178801) (lf 6493929528659879837704) (lf 3178801) (lf 3178801))) (node (node (lf 1044931881915941000) (lf 918833290499686428) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302198289) (lf 9372080991117006307372) (lf 5302198289) (lf 5302198289)) (node (lf 130307497500845) (lf 1130534357481406472) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506553) (lf 8560262105793049591822) (lf 3506553) (lf 3506553))) (node (node (lf 106114751766697) (lf 8264916051025648255006) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076770979996205891734) (lf 954873084245606472) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 738675561106538518) (lf 8389566549) (lf 8389566549)) (node (lf 112163071557699) (lf 8560262136579375169606) (lf 112163071557699) (lf 112163071557699)))) (node (node (node (lf 1140973577) (lf 100067235446800) (lf 1140973577) (lf 1140973577)) (node (lf 12819292335) (lf 900815594260594734) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 1144026468424073292) (lf 14967038111) (lf 14967038111)) (node (lf 3219847) (lf 1130534361507938372) (lf 3219847) (lf 3219847))) (node (node (lf 15033680028) (lf 1135023662652096528) (lf 15033680028) (lf 15033680028)) (node (lf 128107668906181) (lf 918833291573428268) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161865) (lf 1144037459110920270) (lf 7584161865) (lf 7584161865)) (node (lf 3211591) (lf 8707745983091911983112) (lf 3211591) (lf 3211591))) (node (node (lf 97318390292645) (lf 105563585888284) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473472877395984) (lf 1144014372588208174) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 69826438094895) (lf 882790748511567884) (lf 69826438094895) (lf 69826438094895)) (node (lf 85766403489808) (lf 9002983966861419020308) (lf 85766403489808) (lf 85766403489808))) (node (node (lf 1098981675319574692) (lf 1008905283181477918) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794713) (lf 138550545711182) (lf 794713) (lf 794713)) (node (lf 8523800663) (lf 1130494776941264932) (lf 8523800663) (lf 8523800663)) (lf 139646433083459)))) (node (node (node (node (lf 1543577607) (lf 1134992876326060048) (lf 1543577607) (lf 1543577607)) (node (lf 516139) (lf 1144019869072605214) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 123158188703840) (lf 1810587) (lf 1810587)) (node (lf 958569) (lf 1130500274633703462) (lf 958569) (lf 958569))) (node (node (lf 5838725143) (lf 138550545711120) (lf 5838725143) (lf 5838725143)) (node (lf 13758963909) (lf 117660630450262) (lf 13758963909) (lf 13758963909)) (node (lf 1876069) (lf 1144052856703139964) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 1130538760896692312) (lf 3391773) (lf 3391773))) (node (node (lf 15369412773) (lf 8264852999531353325596) (lf 15369412773) (lf 15369412773)) (node (lf 7315496973) (lf 1144019870012129324) (lf 7315496973) (lf 7315496973)) (node (lf 16040943787) (lf 9372081019704308629600) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 7969732107153134878732) (lf 3359067) (lf 3359067))) (node (node (lf 97318524510375) (lf 1134992876326469660) (lf 97318524510375) (lf 97318524510375)) (node (lf 134704738771141) (lf 1008901980485697582) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584210993) (lf 1130500273023090702) (lf 7584210993) (lf 7584210993)) (node (lf 1144000075715338268) (lf 8781442902787499622436) (lf 1144000075715338268) (lf 1144000075715338268)))) (node (node (node (lf 80396297311661228071944203) (lf 1144001175226662928) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 2056371) (lf 1008893184392675358) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1144026467752984652) (lf 8389369941) (lf 8389369941)) (node (lf 16980549869) (lf 882802294390292528) (lf 16980549869) (lf 16980549869))) (node (node (lf 729097) (lf 117660629778448) (lf 729097) (lf 729097)) (node (lf 15436792007) (lf 1008918477992099916) (lf 15436792007) (lf 15436792007)) (node (lf 15906676933) (lf 9372026963314640552008) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 6493884492663606050824) (lf 3162407) (lf 3162407))) (node (node (lf 97318121824393) (lf 8855211860285916020764) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181903) (lf 1135001672419491884) (lf 5302181903) (lf 5302181903)) (node (lf 132507057873101) (lf 1130511267736879112) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309929) (lf 8559955861018387841038) (lf 3309929) (lf 3309929))) (node (node (lf 62125695688749) (lf 918826693564137502) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 123157517598816) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913395) (lf 1130511268542185492) (lf 7986913395) (lf 7986913395)) (node (lf 105564659540012) (lf 8781623053369664536624) (lf 105564659540012) (lf 105564659540012)))) (node (node (node (lf 43433863553039) (lf 100067101212688) (lf 43433863553039) (lf 43433863553039)) (node (lf 12684992669) (lf 783720904437121068) (lf 12684992669) (lf 12684992669)) (node (lf 6510338127) (lf 954873085050912840) (lf 6510338127) (lf 6510338127)) (node (lf 16980517089) (lf 891820483057057819) (lf 16980517089) (lf 16980517089))) (node (node (lf 1302559) (lf 1080976068271767568) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 1144037461929738336) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 9372026965513663807564) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 6493992579054663139336) (lf 3277107) (lf 3277107))) (node (node (lf 15772000427) (lf 1135006072613863452) (lf 15772000427) (lf 15772000427)) (node (lf 6510190665) (lf 98967724081198) (lf 6510190665) (lf 6510190665)) (node (lf 8855504637150434525356) (lf 1130538755527983112) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391869) (lf 9076861011850404134926) (lf 3391869) (lf 3391869))) (node (node (lf 1080969475564880044) (lf 7379481342685233922078) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332287348821) (lf 1135017069340753992) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664461493) (lf 1130500273559961622) (lf 139104664461493) (lf 139104664461493)) (node (lf 123158187999299) (lf 9076861042636729712710) (lf 123158187999299) (lf 123158187999299)))) (node (node (node (lf 3288473613) (lf 95662746484752) (lf 3288473613) (lf 3288473613)) (node (lf 17114325167) (lf 12215287976) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 131954281152590) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 1130522267014070342) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 1135024762163740688) (lf 303139) (lf 303139)) (node (lf 1044953874296258756) (lf 1080962878159061036) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108608430249) (lf 8855401042256591503444) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244363) (lf 8707754990291166740488) (lf 3244363) (lf 3244363))) (node (node (lf 103915460010125) (lf 1135012669683630108) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933395) (lf 954868685796442158) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 972862741059141644) (lf 132507192058031) (lf 132507192058031)) (node (lf 5234778128) (lf 6493992586751244533782) (lf 5234778128) (lf 5234778128))) (node (node (lf 1098981675319459988) (lf 900819991636017182) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123709622509769) (lf 1144030865665278036) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323415) (lf 1130511269615927332) (lf 140204310323415) (lf 140204310323415)) (lf 1144046255204073539))))) (node (node (node (node (node (lf 1220745) (lf 783712100156669968) (lf 1220745) (lf 1220745)) (node (lf 855784546461073558) (lf 1080963976731164702) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123159866671304) (lf 1080987067951743072) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050111280365750) (lf 1044925283906158628) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1220629) (lf 1135002771930857488) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 123157383282784) (lf 565315) (lf 565315)) (node (lf 827427) (lf 1080980471687282772) (lf 827427) (lf 827427)) (node (lf 3227913) (lf 1071965573368102982) (lf 3227913) (lf 3227913))) (node (node (lf 160531650748450) (lf 1135039055815114768) (lf 160531650748450) (lf 160531650748450)) (node (lf 1663051) (lf 918834391085056044) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 9371954912317672259668) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244369) (lf 8707908112678497615880) (lf 3244369) (lf 3244369))) (node (node (lf 8707709976289488486540) (lf 8855337961075482624028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 133055269994707) (lf 7527172397661583638574) (lf 133055269994707) (lf 133055269994707)) (node (lf 9372026984762366017710) (lf 1071941932861472780) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 139646432993296) (lf 7969885235038023893014) (lf 139646432993296) (lf 139646432993296)))) (node (node (node (lf 4764852231) (lf 98966649946128) (lf 4764852231) (lf 4764852231)) (node (lf 1564861) (lf 9298059819944828796958) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 109963377229896) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 972868789379727398) (lf 1040507) (lf 1040507))) (node (node (lf 117659959279767) (lf 12214452240) (lf 117659959279767) (lf 117659959279767)) (node (lf 1630279) (lf 918844286421270600) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 954873077803106376) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 1130537662458789992) (lf 3359007) (lf 3359007))) (node (node (lf 100617059377319) (lf 105564391833628) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306960629957) (lf 9371846803936382615596) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 698139315229851656) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375457) (lf 9076590794773249785868) (lf 3375457) (lf 3375457))) (node (node (lf 96218744414351) (lf 8855401011470265925660) (lf 96218744414351) (lf 96218744414351)) (node (lf 9002984002601856041108) (lf 8265105211006091182126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 1130531059349127182) (lf 132507192107241) (lf 132507192107241)) (node (lf 900806791725080606) (lf 8707836070477622345764) (lf 900806791725080606) (lf 900806791725080606)))) (node (node (node (lf 42334217707533) (lf 12886278160) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548349) (lf 8265096195010743402526) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1008922876978135124) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 1130522265537675312) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1286299) (lf 918844280247222288) (lf 1286299) (lf 1286299)) (node (lf 40136939708425) (lf 117659019165774) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1135019264605536332) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 7969633025762309292040) (lf 3375405) (lf 3375405))) (node (node (lf 128104447385737) (lf 783712102304301084) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644899552838074382) (lf 8855401020266358947884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823949) (lf 972862740790706184) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211631) (lf 8781388847497343172622) (lf 3211631) (lf 3211631))) (node (node (lf 1369155862660481040) (lf 819749700784979998) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 135804116164807) (lf 116561118920788) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 1044920335634071572) (lf 16443662515) (lf 16443662515)) (node (lf 12886376515) (lf 8560181070686570725444) (lf 12886376515) (lf 12886376515)))) (node (node (node (lf 1425551) (lf 954857684640038928) (lf 1425551) (lf 1425551)) (node (lf 4228243487) (lf 94569274916908) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1144024269400817736) (lf 6376054815) (lf 6376054815)) (node (lf 139654890127552) (lf 972885279906660420) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 10671546511) (lf 123151745400848) (lf 10671546511) (lf 10671546511)) (node (lf 57730333745161) (lf 7379481350381815316524) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 1144030862041055310) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 8707610875103090622472) (lf 3547567) (lf 3547567))) (node (node (lf 26941055082509) (lf 963870386285101084) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583932433) (lf 900819992709759022) (lf 7583932433) (lf 7583932433)) (node (lf 69826572574799) (lf 698140415009931276) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539325) (lf 7969732111551181389844) (lf 3539325) (lf 3539325))) (node (node (lf 12282405043) (lf 100067639017502) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 1008918478797406284) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513849524) (lf 1044920335768289302) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 109956397858883) (lf 8781713147352444665944) (lf 109956397858883) (lf 109956397858883))))) (node (node (node (node (lf 1351821) (lf 900805692213133328) (lf 1351821) (lf 1351821)) (node (lf 1107989974220062870) (lf 918839887703670814) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778323) (lf 1144046258828066928) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 1071946881670430756) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12147990677) (lf 109963242962960) (lf 12147990677) (lf 12147990677)) (node (lf 1613893) (lf 112162401222732) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1080981571198910550) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 1044953871208480856) (lf 3195149) (lf 3195149))) (node (node (lf 11611218085) (lf 6346391615862070296604) (lf 11611218085) (lf 11611218085)) (node (lf 15705145547) (lf 900825490133680172) (lf 15705145547) (lf 15705145547)) (node (lf 1080992019110232232) (lf 8855446079352376918102) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424597) (lf 7305550241306580729868) (lf 3424597) (lf 3424597))) (node (node (lf 26941189316623) (lf 7896125283639350624284) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135043605) (lf 918829986730311726) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983726) (lf 1130538755796418572) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 105563585798172) (lf 9076870023447705403414) (lf 105563585798172) (lf 105563585798172)))) (node (node (node (lf 1122313) (lf 918821190502694928) (lf 1122313) (lf 1122313)) (node (lf 2056381) (lf 7896125284738862252062) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1135017069474971720) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 1062940781927301158) (lf 2056427) (lf 2056427))) (node (node (lf 5972877333) (lf 131953610063888) (lf 5972877333) (lf 5972877333)) (node (lf 98531217821732469624815622) (lf 1008916278968844360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1144024264971239496) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 1130537662727225452) (lf 3490079) (lf 3490079))) (node (node (lf 100067236446375) (lf 1080956280015552540) (lf 100067236446375) (lf 100067236446375)) (node (lf 990904631520952460) (lf 8855355984270085161004) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930605) (lf 1130493675550572552) (lf 68727060930605) (lf 68727060930605)) (node (lf 3514795) (lf 8707754992490189996044) (lf 3514795) (lf 3514795))) (node (node (lf 8781505959783715651750) (lf 9371954881531346681884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254343) (lf 8855446057362144362542) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192074417) (lf 1107970730014720014) (lf 132507192074417) (lf 132507192074417)) (node (lf 963857187447791646) (lf 9076861025044543668262) (lf 963857187447791646) (lf 963857187447791646)))) (node (node (node (lf 13758603405) (lf 116559507521552) (lf 13758603405) (lf 13758603405)) (node (lf 12953559221) (lf 9298122870339612098590) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 1080987068085960800) (lf 14832804045) (lf 14832804045)) (node (lf 9408965512754617893054) (lf 1130533260654116912) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164980977407000588) (lf 1080973869248479248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57730333745223) (lf 139649252048974) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 9371900864724097204300) (lf 7047274535) (lf 7047274535)) (node (lf 3408175) (lf 8707529810309797806088) (lf 3408175) (lf 3408175))) (node (node (lf 8560081976655523119240) (lf 9297942725255005323292) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302231057) (lf 9298167914032467279916) (lf 5302231057) (lf 5302231057)) (node (lf 132507057627309) (lf 1062934733338279944) (lf 132507057627309) (lf 132507057627309)) (node (lf 3252619) (lf 7969876223440722624526) (lf 3252619) (lf 3252619))) (node (node (lf 106114751783081) (lf 774706002561171486) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798002144061571270) (lf 139650863104126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056519836713138) (lf 1071941933398343700) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 12214452291) (lf 8707836088069808390212) (lf 12214452291) (lf 12214452291)))) (node (node (node (lf 26939175854093) (lf 1135001672419213328) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953575599) (lf 1135001675372658732) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 1008918479602712652) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 1062957274601717828) (lf 3162371) (lf 3162371))) (node (node (lf 15101075615) (lf 963886874261880848) (lf 15101075615) (lf 15101075615)) (node (lf 128107668906183) (lf 9297942734051098345516) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 1144031961552699470) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 7305793433487435923464) (lf 3293509) (lf 3293509))) (node (node (lf 90671650296583557193433100) (lf 1144014371380248604) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7584096273) (lf 1008906383766847534) (lf 7584096273) (lf 7584096273)) (node (lf 69826438324271) (lf 1130494775330652172) (lf 69826438324271) (lf 69826438324271)) (node (lf 3441023) (lf 8560081965106489327636) (lf 3441023) (lf 3441023))) (node (node (lf 99517816152213) (lf 98966650339358) (lf 99517816152213) (lf 99517816152213)) (node (lf 729173) (lf 116560312827982) (lf 729173) (lf 729173)) (node (lf 2023543) (lf 1130537656955863062) (lf 2023543) (lf 2023543)) (node (lf 123151745400899) (lf 9076897090125446414440) (lf 123151745400899) (lf 123151745400899))))) (node (node (node (node (lf 1613989) (lf 963856087935844368) (lf 1613989) (lf 1613989)) (node (lf 499739) (lf 1008911880251244574) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 12886392910) (lf 1810643) (lf 1810643)) (node (lf 974953) (lf 1107975678689460260) (lf 974953) (lf 974953))) (node (node (lf 116560313417877) (lf 117659824472080) (lf 116560313417877) (lf 116560313417877)) (node (lf 11953940565911115702338) (lf 112163072311372) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990887) (lf 1144037463540351072) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 1071975468972752984) (lf 3457297) (lf 3457297))) (node (node (lf 15369314469) (lf 7526983236581629083676) (lf 15369314469) (lf 15369314469)) (node (lf 42336231399437) (lf 963875884916981804) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 9372081014206750490710) (lf 15906726091) (lf 15906726091)) (node (lf 3424599) (lf 6493929530858903093260) (lf 3424599) (lf 3424599))) (node (node (lf 91276186993368266130636814) (lf 963856087936253980) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974708232082422267924) (lf 9298077843139431333934) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946225) (lf 1130493675953225742) (lf 62129856946225) (lf 62129856946225)) (node (lf 1008892084880957468) (lf 7969786163542802956324) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 13490266249) (lf 1008893184392282128) (lf 13490266249) (lf 13490266249)) (node (lf 2056383) (lf 9371864810638310735902) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1008918478931624012) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 1130537658029604902) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 172041) (lf 112163071557648) (lf 172041) (lf 172041)) (node (lf 14362935495) (lf 112161460961356) (lf 14362935495) (lf 14362935495)) (node (lf 15638241477) (lf 9371909869724328706120) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 1130538762373087342) (lf 3227941) (lf 3227941))) (node (node (lf 97318121824421) (lf 7527046286976412385308) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062970472097415308) (lf 963864884029276204) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792233005) (lf 1130500272620437512) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260771) (lf 9076842996352382992396) (lf 3260771) (lf 3260771))) (node (node (lf 8781505959233624260750) (lf 100066833711134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 9372080992216517935150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175145137) (lf 747682760227078164) (lf 16175145137) (lf 16175145137)) (node (lf 1144001175226966046) (lf 8707755012281399296048) (lf 1144001175226966046) (lf 1144001175226966046)))) (node (node (node (lf 1171471) (lf 138549740404752) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 9371954882630858309662) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1144052856032051324) (lf 14832738461) (lf 14832738461)) (node (lf 17114734817) (lf 1130537658700693552) (lf 17114734817) (lf 17114734817))) (node (node (lf 12684861589) (lf 954875276826345488) (lf 12684861589) (lf 12684861589)) (node (lf 7047028805) (lf 1135024765116842070) (lf 7047028805) (lf 7047028805)) (node (lf 7986798663) (lf 8855446073854818779212) (lf 7986798663) (lf 7986798663)) (node (lf 3211569) (lf 7305586267904576503816) (lf 3211569) (lf 3211569))) (node (node (lf 1400875) (lf 98966516121628) (lf 1400875) (lf 1400875)) (node (lf 7584096335) (lf 105565197287470) (lf 7584096335) (lf 7584096335)) (node (lf 139104127393965) (lf 1098963530357309448) (lf 139104127393965) (lf 139104127393965)) (node (lf 3187075) (lf 8781623034677966864398) (lf 3187075) (lf 3187075))) (node (node (lf 132503030833321) (lf 8855211861385427648542) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061472918) (lf 963880283500363848) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 747682760361295894) (lf 139104664576181) (lf 139104664576181)) (node (lf 12885540931) (lf 8707836089169320017990) (lf 12885540931) (lf 12885540931)))) (node (node (node (lf 3288473615) (lf 105564793585680) (lf 3288473615) (lf 3288473615)) (node (lf 12819292319) (lf 918829992770109486) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 116561118134350) (lf 17114587295) (lf 17114587295)) (node (lf 3227907) (lf 1130537660042870852) (lf 3227907) (lf 3227907))) (node (node (lf 123158188507292) (lf 1144030862041055248) (lf 123158188507292) (lf 123158188507292)) (node (lf 119310502109321) (lf 98967589863468) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 1135039055815114830) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227975) (lf 9002893888271801679880) (lf 3227975) (lf 3227975))) (node (node (lf 95119232770189) (lf 954868684588482588) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473472743178256) (lf 900825490267897902) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 110620845065368920025317422) (lf 1130511268005314572) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 86865915133968) (lf 8707908119275567382548) (lf 86865915133968) (lf 86865915133968))) (node (node (lf 1098981675319574676) (lf 1080962877219536926) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 729161) (lf 139650057355342) (lf 729161) (lf 729161)) (node (lf 140204310421719) (lf 792723704772952100) (lf 140204310421719) (lf 140204310421719)) (lf 1135030259721961539)))) (node (node (node (node (lf 2617319431) (lf 1144000075715018768) (lf 2617319431) (lf 2617319431)) (node (lf 516123) (lf 900806792127774750) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 131954281726064) (lf 1827027) (lf 1827027)) (node (lf 958553) (lf 882796796832153638) (lf 958553) (lf 958553))) (node (node (lf 118209782210711) (lf 139650057355280) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377215173) (lf 123158188589152) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 918844280381472840) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 1062977065811017832) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 8855148809891132719132) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 7527172396562072010796) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 9372081028500401651824) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 9076536751577721241612) (lf 3391835) (lf 3391835))) (node (node (lf 97318524510351) (lf 1144000075715428380) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704738771093) (lf 1080959575597367342) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194665) (lf 882790748645785614) (lf 7584194665) (lf 7584194665)) (node (lf 774706001822973982) (lf 9002803831672416895012) (lf 774706001822973982) (lf 774706001822973982)))) (node (node (node (lf 1155085) (lf 94569274638352) (lf 1155085) (lf 1155085)) (node (lf 1400987) (lf 1080950779504345118) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 116560447045710) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 1130511270421233712) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1261056275651919880) (lf 123158187999248) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1646665) (lf 1080976072030158924) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 9372081006510169096264) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 7305541231908302716936) (lf 3211559) (lf 3211559))) (node (node (lf 128104984289447) (lf 9371720694350722990108) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731087) (lf 1144008871808450604) (lf 7449731087) (lf 7449731087)) (node (lf 132507057873069) (lf 891787497707888648) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342697) (lf 6493929531958414721038) (lf 3342697) (lf 3342697))) (node (node (lf 62125695688721) (lf 954855490583167006) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110881943) (lf 131953610621040) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852679251) (lf 891797948303196180) (lf 7852679251) (lf 7852679251)) (node (lf 95662746656814) (lf 9076770958549554233392) (lf 95662746656814) (lf 95662746656814)))) (node (node (node (lf 43433863667727) (lf 105564659351568) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091053) (lf 98967590600748) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 963880284305670216) (lf 8523620447) (lf 8523620447)) (node (lf 16980517057) (lf 891820488761327684) (lf 16980517057) (lf 16980517057))) (node (node (lf 10551816850382935736334) (lf 1135019264605519888) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729259970569) (lf 1135039058768003184) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 9372081008709192351820) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 7231862342004387381256) (lf 3359035) (lf 3359035))) (node (node (lf 15772016811) (lf 1144013271868620828) (lf 15772016811) (lf 15772016811)) (node (lf 7583932489) (lf 963869287981432878) (lf 7583932489) (lf 7583932489)) (node (lf 9298240007368015970476) (lf 698136016963354636) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3416479) (lf 6493929535256949604372) (lf 3416479) (lf 3416479))) (node (node (lf 1080969475564880040) (lf 7895990176750040891422) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 48934106603593) (lf 1144024268595511368) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664330421) (lf 882790749182656534) (lf 139104664330421) (lf 139104664330421)) (node (lf 131954281152579) (lf 8707908156658962727000) (lf 131954281152579) (lf 131954281152579)))) (node (node (node (lf 3288473609) (lf 954858784151683088) (lf 3288473609) (lf 3288473609)) (node (lf 17114325151) (lf 12886376616) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 138551351017550) (lf 1843421) (lf 1843421)) (node (lf 3482023) (lf 1044943975603830854) (lf 3482023) (lf 3482023))) (node (node (lf 319523) (lf 1144031961552699408) (lf 319523) (lf 319523)) (node (lf 972888033719779464) (lf 1135006073687605292) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789388489) (lf 9298122900026426048596) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359055) (lf 9002902895471056437256) (lf 3359055) (lf 3359055))) (node (node (lf 130303739076749) (lf 1144019868938387484) (lf 130303739076749) (lf 130303739076749)) (node (lf 102158438002440724053245970) (lf 963875885051199534) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203907735727) (lf 1044920335097200652) (lf 140203907735727) (lf 140203907735727)) (node (lf 5235040272) (lf 7305658333195195957270) (lf 5235040272) (lf 5235040272))) (node (node (lf 100617327796375) (lf 918834390145531934) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493385) (lf 1008923976355545174) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310323383) (lf 891802896575283236) (lf 140204310323383) (lf 140204310323383)) (lf 1144052852273938499))))))
set_option maxRecDepth 524288 in
private def p29145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104c38b87530e414566267910ea2af128c264859b09ed455628a864d0b091cfe345873f09ed1b6e39f868a8797168427b43c787960f1a344c689038a1c9436d515189c245423a3c3cd05751cce2bb848d0e8e1d643995153889e0e928a8c2bf0571453e2d685068e931d3c3a4514d82d612a418f913a8d7b1af40e2514b80d606340e2512b829244aa36fc76b0dbe0892892c4e12249443e07f910ea293170c30251438762450a8a3c4b30a2a169c2ae514589a60d141564499893216228a1c28909b6450a1d5c4e105e60ae21d3c3a7082e0eaa8a1d10d22020aba8a0c0610d261bda89fc4df0a1144f62138421079d1b560f3824f03e51af636a86bc8a1b138c0a082f90a1944ee289853aa27303fc092513781aa03ca874c4e105de43a289ac3c3014544460d0908ca1e30a2488890f0a203440437c5111a2221be2892c4b722490f1e1e38430a2670634033508f89be0bbc84742038402080c12251318c7a156a897c2eb0a1544b627082eb0a1b12dc286512b8b6e143a894c28501f1445e07f801f222d449e31e8492a24b0bac28351238a2a1622890c5a709ba162288fc3d70ab144762e1863d0bc5446e34e86a8a18f057c12246eba18e1baa88cc0ff222f1364092511589c20bbc15c511389c604fc2db8508a2231c94361910ca21f063c091510d81fe136c092510b831a01aa884c1d70cd9441e2408404a20b415437a51038cb61822880c7250d8543fe210832ca1fb12642c343bf877e0ef421850fba16e1ce287cc1910245107e2ad83d78932178a1eac3d5083e0f5a87bc38107a543d62e184c1093543ce1c68294a1e3135c1da82aea1df1c94344420f89d60aea106c20d0462083a876c4b50a1942a607e90a8936b03fc4da50eb8d821a4e3a78692a1d30f0c15d49b5899e00a409245ed85f600e20fec113012a07e60fe822903f1179e5e6824b15e1158e02d805d1369124e2f684930bcd157e2b184910abd439e3128441008e428429b817321cb1d8c365c74d0d95438e102814ca1c3170c2f250df84ea081a661c35b06de0d9c661500b8336189c805473f8dca1cfa084c0fd02da042286ec09303ed183631586290cd1182630484970c19436e2768134a13f09bc84f50d989ca193430350d78c0e181410283d0a1ab0e0c2e746f380421bca869c4db055b0a241564feb8c3a18847f550d1851200b415750cf83ce0912866c4e90935432e2c68682a19322742ea88948d6b00d435a90c78eb21a1236cc74f0db1431627b81232187163439c46d58eae1b52379c289055a00d437987570d051da63b4876b0e15430617282cb1a8542fe0ad81ac99570d6465550bd87221d763b0870f8ea61c3a2e4c49b0c5a1724218467b8eba19ec85dc72908f542e621b863285270a1c14942ab85120aaa85bc7570de542d620e842f065d42ce07e81088c6b189431a50b189ba141a855c62d215542be14384a305ae0a4a856c6910d6d42ae2e28430a153129408550a7889e0a6419750a58186099c02f80e4a147189c2fa8642a143092c29b8638a13f056c0e581b28ceb0eec33e86aa8ce7000c33a8672a13b146c187509b9ffa1c9a34cc7530d3142661e69064a12f09f43275095896e0a92849c4a5021142461cf8402a11f0f0415d508d89c604fc098507b840a41ea845c0e7014542260f58244a10f113c199507783ce08227adc0c720ed3d668428f5b0c423d62842c6190c2e3d52327c62b0c9d420e1c08430a1030bac83c47458eae1d126d6cdad1b5610c2377c7250ddd41fe3ac86b4a0fb039c034507b8b86182a83cc4e105711aee07380648cf319e435d5077886208bc06d507589ce13bc0d75069a082366a353d0690d4d403e2b281b28cff19fc35646338c4a18ca380d00f0e0141ce28a8584a0e318ac09a84e909da193a837c4ef057141b62768132a0d7032c07d50698ed61c9a833c44f0745419627582bca0c713bc15e506189de04d282fc6510cb2325282ec38107511a463a78690a0b7416c32d865718e1416e66b865918dd1bfe3b586fe8e871d3c3a150598b86178a82bc449065d41563ac86eaa0a713bc09950518e4e1c4e3b58712a09f1a74394467f8cfe1c02364c75f0d9141368028728a0971c4c3b5875a8e331cbc38c467d8cfa1c5a824c6ef0e4a1ae2823c455066941161289024a0871bac3ac873aa0830324032503f89ca161281ec15b035d40ee26f85068223056c2aa8111030540e625a85e5092e141a288c48f0c0d143e287848f0a2140de24b84990b0940d624784910b0940ce3408764a06300fc2919024a05f09ac4fe502d812a0a8c1d5501984924062815cffd0eb540a631384690ace190a813c239036d40960ad8186a04718a412f85570c7d404631290108d3b1d7c34e5021821a095c0c0501f87c20dec1ca501d86f60eea80dc0870ba20e9280cc4450a5e18e280bc1e7202b056c12b8244a027030422280d0a023111431b458d8eae1af22c5c58b092a1632800ca0d0e63016c80046718ce21cc4246500ba0161922807c74d0ee140360cd900b8ee21b463a686d08d9b1dac366500987020e92803c11302a140163af875ca003189c80050038ed61a9a800c46b0186159c135864901ca3ffe3b986af8e5e1aba7fec76b0ed13fee01f81869ff3095c0c146818d021a8a34ac69d0ebe1a527fbc30d06593fd6290823f0861) (ReplayFast.packedGroup 6 0x9e09280271f86143417d80051e7201f42f6814710ba3eb40c28f8d02ce43a44308fdd00160b047e9485d8132009c7e180051e7201f4286814702823eb40c2820d02ce21727d7d1b10d7d17b609285ed0a192a1687d82ac8a1b3fb40138fc300163f4c28682d70b4a410c895450d824a14347f684c9099a3fc48b68fdc8a1b049417d850d1f5e136c26a8fdd22d63fc2286c12505f6131c241850d028200247e9800721da3eb47bd81f91fe6042c1c78a810d722a1416086ef1fba0a5c15d835d07f22a1a888c167216543ce38786dca11b10541e9505f84ae4092824d07f0e7613da7f4c4b120bd04967f480271f8641247ee80091f5a002c00380051fa63dec79c82c3071a059c092505fa36a0e3414a50499fd2009c7e1800b0012001c0028fd31f5a3dec79c838d02ce41240b3905f20f23fb282fc2db0249412615f81248dcf0ec416482ae828713748a74125896242cc8248294804f009c15f81251f5e04f609e8038804f04947d790f31fe244447ae81431fba009c8a283450dea1bdc82a8693000a3ce401d807100c206348468fed203244ca0a1d12b024a3ebc8798ff1000e3dec8888f5d067e01c483782ed05e20bcc7e98fe91fda1b9c18d8599231104968d68fe9024a001c7bd91111eba417c7f6800b1fa60e340a182f31fba45cc37a9055052a12c40048faca0bf417c8d6c12522223d740a182f705e20bec7e98fdd1fda45cc37a9055203244ae0028f38828700e48888f5d004a05240a18fed1f5a133c854917b0d6504968888f5d004a0afc0058fd322563eb42588124a2570afc0a18038824b042c359858d024a44ac7f6511180163f4c8d691112267002c7e95111a22200e417d91af1fd944467f480071ef6417c7f691111f5e002c7e9838d00123eb42588039057e0bcc14a91331fb946b60a491ad1fd944ce89986e8a35b001479c8143235a3eb28dbd019236b1bc433c810aa3671cec8d8d07f021546be00480051f5a3ce48d6d0190de219e4854505f8c423fa219bc4cf20bd0cc61988419066d3fd63268ff4a357163488646c589b600b40c8833b0d8944ce26d802d0b1a44cc09151a9835613a409a51a783561d7a821d0432031469613b820aa347133439d873920aa42dc857834f055941ee276907aa34314640b050a38636428a8cfc47b0cee1ca2851c3730e0a1c0c82a90b7214546763108f96a283009c8a281932281466e0f381f2a33313b4098519782be126a8cac4950ab1464e8bd8738a32311e407c518fa1e240628c6c4dd0966169c284518b863242ba8c4d0f106e5461e1c68290a30b09e4122518388f203d20f0c28503c1460627382bca143111c1d1505fa0be1694850517f8472437a8bec449065945ee2c69138a2f3002c7c95177895a0a52880d13922020aba8bac1410071000e0018060a2b3079c0fa514d89be4522001c6930005450e88282aea21f113c87ec3a3084e0cba879c13d034543c637e86eca1d721341a88852a1cf11dc07450d79bfe380421850c584720842861c31b0525428e14984830559410e8219036a143430c81b5093a06e128c39d90550529417e0129158a06f128c27b4fab8b4a16747d5502d8b86456a80cc31b215d1b1636290d29feb40dc8ad4f4789ba41ca3b5c33d06763d1a37dc06121d6048a362c6fb0d8a048a0d1c1a30ebf13a409842bb89de0aea3acc4e105751d5e27690d68e9f133c86243cb893e0f2a3a6c4e521f91d2e01691428e6f092c87347358c5e3fd2397c59722991cb600f910e8e4b00b4878472381fa424a390c62521411c7e23290a28e3b195c82f4709889e40b2068c0c101a1037e06180de81cb030c072463b8c4a18ea083c0fd020d042e07e810a81a7030406940cd81820332067c0c1019d0a461438290852f0a1c14b40e38186038a070c0c301c1048607f8120855f0a24157412381fe048a322c6270c89192e313864a8c8f189c32346438c4e190a088c1c902211c1e31290188c6f189431b42b185120ac231cc6250c71192631386488dcf0b6c87946b18dce1ac2352c6e70d491b96397872c8d171b9434546f98e4a1be234bc74d0d2d19de3af8676844b1d7c112468d8ed61a3201ec76b00790dfe3a5837e83cb1d2c0f2430b8e9e0c2a37ec74f0e0d1a3e3ac868e8cdf1d5c337448d8e6e1232370c7350919104e39184128dbb1c84209468d8e3a104a33bc71f08250dfe384837e86171bf418542258dc208920f2c6dd03c900f6346803c800719dc001466f8cde000a20fc63d0976107a8b9c4db005a0cf415642b589ce0ad28a2c02722894436016910ca1ab18b486a410989560422869c02d21a5429623590a48b9f18b42e740db818e036a290c62f0a4103a606480e88c7f18a431f5011849a40423a3c4eb0e8d408e22a9022a2e308e41198208a2df0e041e7448585e2441a0c5c4850aed06160c2822b031545b6178916b89ce0ae28b4c5150ab11b8e13a90168d471a8c112872f0dc51b1637286c4a2b713948ad50c581fe06442cd90c4a2cf430c27b506d840a41b287dd0fb09ed30a61da8c28a2cb0c1415c51078786441a8b1c7290e1b1d7c38650f3850e128c8795161a1560e1e1c38430a2bf0a1407d50fda1fa181214ac2870529049607f84cf0249457612d8244a2b71934302511d80da00d286dc20521b543e625d911c8ea703fc87c4717876e)) (q (ReplayFast.packedGroup 6 0xf046c6525b81fa2ba492b8d7909ce10bc20e83330b46495400b80131aea49046b182b9057a0bbc9158d7d071a16b4665525595d201fc2d1923d1ad212ac92a81c78d6e1b640e3525795d241046af82cd00e6008401a868520aa41fc92b8d690956495292bc0171aea12a49208292a4ab48f48598d68a49b41046d2508f9b42423c711523b85261bac01a52138192423e0d5806a95d301e40b5822d047e061c217841d06660c7443147bb80ca06ca397d07f0dad03f611f823501fa41040d945bb816e36fa289c015016e36d207ed23b0e5e144c07e8d2d045a08fc0c3924d0b2e48f406485bb02aa1eec34386d924b24952570c43714bb118490947bb80f210bc212841d08561eec01a8021003a02f486b8dd521d2380a3ddc0b7017a02c46da8e031baa00548748dfb058e37fa39ac6db006916ee064925714b9144e07e872f045a08fc0c3923b249a165c91e80c902121adc36c92590a26018c692451381fa08b411f81872476493491e859702121adc36c8079038d03f6397822d047e061c91d924d247a1074212842f08561cd46b48d21095642cc359858d15d203f46b6801f0ea503f628985971ad212ac859907f0e761acc07e822d0476496c6bf84e3026a1eec6ba828715c219c42dd849b096a14040fa8afc95c313442698d8d1af2423c91f47bb9ad203f4116823b002a12dc0f9849b0b761eec570867109a215cc6c685f91601496e26484f705be0b4c1738d751af235f400a91af2497358c0558d6695d308b411f81870192492c52e472f845a08fc0c3923b249a48f43978d690956165c85986b70db2491c6af819303851cbe20e842f00160cd4116823f030e48ec9268597247a032457481090d6e1d0c36c872f24b2018c6cf5259832601bc0e24ae9801603246fd831f15d2495e0c9925580c63652926d23d1c1e12ac6c381090d721bbc926800b002a354c929c0b71b9d49460358daca49b361c21780c7083a0cd4739831f126e0a4c14b82d91aa6001c0468dcea47708b411f8187085e107400b8335247639cc6c3831f02d629940898af4a47710742178017066a0024116823f030e493491d80c902d6494418f8ae924a601ac924525395d2109411a813109da193c5998575165149460b58d3b00f220fa926c0130012005c089923b249a34ec05b8dbaa49f0f04105524d82d60c7c57a524b832601ac6af523da49648f46c1524b82ce05ac7055249a492064c0c78e32a49310bc212841d085636640c88daca48f0324035524580d6366a921ce1f031e367a91cc33d2471490618e83191ae948fe05e8d7ca47b05a46b4523b8012004c69080b71ac548e68208d5ea46f027407052358092034a919c57d057148c629e8547093548be317851b086148b614e8304a4570e041fd83a2a453175c2ee849aa443056402e9220a44f116c22f8c928bd3125c24785e8a44b0c1417f922389c20af2910c1bb04d215d4805521f88724842827c4392422413c23d521d802a0cc290dc4f924330acc17e5217809e036a90ac42708420f4a909c0e50d4f1a9c23d509d83a24272908c2490086034a84ec127036108ce28b830e836b427421841b1836a08cc0d8520f824e0832906c5ef0411482e0939209a2e206ba903c5f523dd48163b78646a40715d40cd520182b206ec39b51ff8e8e0aec10451fd84d611b432451cb810e472a8fdc4410c7147e62e581eca01f015c80751f783361b4e35786d2a3eb193410451f3810e0e528f8c159037a05ca390c4410e4147be1bd83e1077547b62b28648a3d7103c1ca51e98a9214fc24d51d388ca474a8eac46923a9479e3b3915c8ed30dec1f085f5072a1da432351e588d609ac8ea51e3821a07ca8f0c4e30a0d477e2b48648a3bb079c0fb431386260e428edc427066547667fe8648a3af1a9438851d58ace19228e9c5f50c8d474612684450a4618e28e7c10d03e947361c083d0a39717440fb49dd84d209ac4ee51c984d6191c8e3cfff01c947162ba8648a38708e40c15177887a175431b515d8baa404238cc7190ee544be27582b8a2230c3c2185105830205742ac4f7f813217bc1054ee5824e06b276bcb3b198a01244cd4ed39efe3b5c016802b1da53b5e7bf8ee500523b5a7bfc01d003e00847bf5101896244423acc2f30eb13f7625b912e9ef712d47bd4fd38bd2178c0f3915c87331a3438583989f8701fc01a45eda22201e435a4027804e1aec2f64fad80f21ad48dd4f7b89ba16b42844f5d871e45da784c3ad2201009e7e180271e123d7400d8fdd1fa6441401a868520fe3dec0098fad238312c408551059eba009c03a8f088933125c24c4f7b804e3dec78450d3a20a434a8dfc3c3057946f609886e3026546ee2529110a2db059c41f4f8da2da00d239fc4cd05a6129439f45ed8bda3e328dcc4a522d9412625284c90b3641248885189894a462288ec01b223946be1e182e9057546b603d8034a313132403d85990e7f1cfc01a516da3621a128a7d1b309ed2a16264859906762a12899c16703891d4e26a8752a25712d42834fc3804e3f0c78450fb89620a4a79cc4d500da3ce2257c4af021543b625890c29fe7134c03d833b0de53fc618685209fdb079c1054fdd804e3c2400a8f7b816e3dea7e1c2d9016e3f4c00a8f7a9e73065442ec0352196048a2f6c02701623c22286c4ef026104962d282cb09ed) (ReplayFast.packedGroup 6 0x4492396c1c7015208fc1168d7f1a9638ac03c872d1cd6005c0c08e07029e45b2396c01f00f20c6c16c80350d0a1a0c82a858d0526120c3968123194636926b3c0b91d1d358e0d79246994321dc42f81bd11812c8e06380c901e91cd605e8e648a2742b402541c7838e144c15f8735059645ac6a0473585ca144a0e3c513038e005c35bc2e505ae34ea0e3c51301520b946908d531a5a166c0b391bb00fa071a289c0a91646188403f85131afa169439a8d631ad212946b390ef0e7a13dc26384cb1cb238e2289c0a91646144c6ea842f083a144c00b832f01fa12fc59180a900fe328435b85150aba043c2d288549947063492346b7885e10742898017065e02a4650862109e6169435b8e65060a0c6c65146b781522c8c28985a51b75144e0548b2300fe18847d68eb50a26377c2d286b68a2702a459185a52282383c26490430a2637ea8a0c0a90b4a18847018b2300fe3eb475a8ca1236e1a1482a90191bf60ba44674fad899a00843798fad248932860548b230c4203f42c8807f228232846ea8eb5099a1cfc3799245867a41268208d949d6b13cc2178425083a10ac86b8fad2092007c00d8e871c4636840aa91a69bab01fc279842f083a005c19783011baa397c26686f31c8b0cf47224dd586362a9c0898bd099432c8c07e80a90c424504279842f018e10742158dd51bbe380c00b8e65065e0c14009831b0746370c4c0808d1941377e7d69049003e006c74b8e272426368a6eac0fd01521884591914100fe164435b8ddf1ae202c46ea4ddf81fa02a45918621228216a42c88dbb802e004c75a8dbb1ae202ac6ef4eb59d6a1cec82a90189d6b455c81b84c70996396475a51b7a23a00d400f801d1ae2375c9098d928d6f059c8dd8fad0d6e006c00e86d9038a06346b892471b25450603f85911afa1cd46b18d69094a359c877873d228213dc6ba84c909960ba46c38e3907820ad28a0d1570b52361a6b3c035003a359a6b1c7350026358c0558d679ae2359a39acd792282133401080171aea1cd481b51419ad235e439fc0210e7d3ce601d806f068a4502591cb231a7618846a38d210152169479c9042a15316a427291549e73131c26584cd1ab6350472cc3c105792c8e69080a901fa08fc1168017030234b40b390491aa614542d484bd0aba169414e8b229c8b41046cf4e399b1a385c7d69049003e006c75a8e39242636ba6edc021055d042628a90cc815304247248621021239240548ddb05ca34d26edc00b05ae38f26b8c0c9226902a60848e491c3635c4054800b001238f48db8df6815304247248e451ae203f469a80a91bb646b270dc4a3094a38f400b8df69bb71a1483f90551bb638f425182950712396430e90f91ca9376e00b90a91bed02a60648021003e00747208e1b1bb60f0c05482051cb3185c72c431f8966497a084c1091c7a03f4259823f045a0c7c7228f390b4e14549228d350012001c0c08df71b721574258838d062246d414b5245863e491292bc38d15713ce618f8f391a6a491605e8e449e73042471e831f1c8a001c6dc838d085610741d180091ae242d418d925715710c7e0848e3d1ae208fc11a831f09ba138c2708e511c3606bc7208f391a6a002400382fb216a0c6c1609257154d3ce601680c9058e3ce4922431f821238f407e8d71047e08b418f8007002634d40c08df724c6394403d82d91fe643b472086f121d21a2c6ed801d0069498e259842f083a169c28a925b865e157218fc1091c7a03f42598d7124b6169c28a831f05f642d400c831b0aba04640878a82a4b736e40848e3d1ae2394493180091a6a0b647f9925b1c81498e08480fd0966006417d85070b6603f292bc23f045a08d411d80c9028206bc0f980631b3601c4448410981fa12cc005801524ae0bd4084925f8b66141a18fc4b30b4e141a084cdb91a6a08fc11a80c9098e137427184e11ca2386c0d78e41003e02ac6ed8109075a443436186f905620d1492241098192028a07ec0fd1c9a35c418f8e3d24ae005c6fb816d001634d408486b70d721a44877925f1c920c7403d82e50096000401a5261803e44e292fc017002a0bd46b88e4d1bee05b4116823f030e10bc20e823b0666425418e839d03f62bd292dd0e90156376a92bc00b1a6a005492d8db8863f03f46b88e4d063e05b492b8df6a4b702e4722431f81fa0c7c92bc009002634d492ac0b71b710c7e20e842f051e0cd407e8d711c9a0c7c254822d047e061c92a8d351bee0c7c254810914ca1ae40aa86ef05260afc16390791c8149566fb80071b72031c85986b90dde495414b523d80fa497a07ec0fd045a08fc0c3925b1cde495c6a78009247a107421783351b0641046d4806f24bf0c6c431525da2021ae437790eca4af03f492d8e6f1b064974705801324ad497603c91010d7243bc92f8e9f24ba3a0c01082c70069497e88086b921de01e416f911d006a41246d4801f1d56491c0d58e2ea4bb440435c86ef22a243b292dc00b002a353c92bc0b71b95041e83f8106a4ab023449b5241807601bc02540fd845a08fc0c380fd248205ac217841d06660c7403e886295d3001c004822d04762ba2920c42f045a107411d8d21001600240038335247a4904574c1f315e903f607e8ae924ae35e492d8d7f24aa168427380170026358c6ba82df093e462c82a873b09ee02e426582bd1afa))) (q (q (ReplayFast.packedGroup 6 0xcec18d800081174104045455f885e109420e842b1af2059c86b408b847e022c03580a901fa08d40d686890abe492434787050e6a46ec35c86ef0016406492147359b4a063c71547059be6063c6ca468f8a2a44822afc0a90d1201f411a823f035a157c0354689846a08fc0d6806b015235b46af8077031e157e217841d00160cbc43d887d10820d2401b88788a17059c91e41c7918e203c0248860838b00dc401884b009220fa0c5c23f046a358a083c1671bf5022e004806b8116142c347806b020e0c6c91c8d78820f391472f406b8116062c347834d069202a403f8311038e142c2af80fd085e08fc1168425083a10ac00b8181228e1b6403590d71d0e059c08381c480d710bc212841d08560324010833b067a383c6d6816700d600d40c686888db31b646bc468f8316142c3478d79059a02a403f80fd038e157c37984c709a6135c6c38d8d0b4e4552347c18b01160c4405481c70a16157c07e831b0d1e397c1668a650152071c285855f01160c6c34787050316397c16680fd0e6a169c3f24735845a08fc0c0811917e51c1618880fd015208fc116859d1ce638e48a3468f831602a403f808b0622071c285855f01fa08fc11680c7002e06048a385b31dae16741af8e0f1d0e008437984830bd9062e04583110152071c285855f01fa08fc1168d211a820c6c69d8017030234b48a381671aa6167419d85b31675022e07e80a9038e142c2af842f083a022c69087351a5a005c1978d3b0e8a062a000c2c106e6428c38280010d1e012a3a2cddf228d062e6a082c100fa03246a9859d0676134c79c84871a4a1c14381806b20aa1d140c6818b05251cd6045822d047e04140c08d210152059c03e850b1a821cd46a9833b10c91cd6116823f020a060405480fd038e142c2af84b3170d1a1e2598686811703f405481c70a16157c259842f084a1074215807f01160afc16682d91af2397c00b90d702ce041c0e28e870d0f169c85841c58192167492c81c522163682083c1070dad022e054807f038e142c2af808b0d0e35e236cc33b1b0d1a1e01086871ad2005c6ba80350d0a4154149848324721bca343c02101fa12cc054823f045a04140c080350d0a1a1c82a86fd21f635d42438d870b4e2cbc8a3408b8152071c285855f01fa10bc11f822d083a1b6408287350302022c1978e5f14cb451c3f2cff31ce5022e04580a90db208b411f8105030201fc431822d047e04140c080a900fe0a7443046d98152071c285855f01fa10bc11f822d084a107421586d90302435c2598ff317291b6604580a900fe03f40e3850b0abe10bc20e8017065e1f94532813b1c46007c01a86850d061a3c2c692410ea61b62532ca6502322a0a3f2c021085e107400b832f011602a403f81c70a16157c07e80351fe61a1434792410fca1b6609d86d9021e451a3f2c42f083a0cbc42546d9885e08fc2128235083a10ac06481af24a1121e2ce833b06e5022e36c86830b1a1a14054816702c601fc07e81c70a16157c25987e501163fcc2438b959c1e2e1e2d39147216a2cbe26e829d0a0d121e7f9905502c610bc212841d0856005c19791471ce60a4c24186f3067a41046d6408ba0aa059c0b1842f018e10746ff8017065e397c8a3828705263a1c24387531c46004c09d8dbf1252010404547e58a161f9236cc0a902ce142c36c87e5804237fc00985ba8db33f0c054455f885e031c20e8d7f1a9639fc03f82cd051200842af86d902ce381c00b832f060239ac4c087e50082004c6e3808b0d0a00d2045d0550ce6022c14846d99afe352c73f807f0abe008416680350d0a1a3c920924c8abf008416680c9063639ac00b8e0702ce00d42f6868709061b64379833d069a452c6d2450b838e142c2af8d4b165e00546e380ab1bce46bc6b34b2f8152071c2af8d4b1cd635fc39a8e0700262b9e05b8dc68e6b0b6492e455f8a1603f411f822d0966157c28a85a7231a04ec0c0855d224a42d22afc0fd0b66157c83c82ef247e157c83c82ef085e1074840832f0a161cd4054823f045a0c6c05e8e970b3a2afc09d81811c06059c597455fa0f20bbc217841d21020cbc07e84b30a1613bc11f822d1a8e16cc30f85091aae04ec31e81810abd1cb605e8dc28a171cb48a88d7d1a421cb427080fd096610bc20e842b15ce14542d38b87002e0cbc69d80130a16157418d8d2705de043c6a383a324ad2e1e07e872d15ce169c28a84b3085e08fc116841d0302328c92d4ae79afa34c4690872d015208fc1168235035e354c0c8859d170e005c17581811a5a059c5734b879a4210bc20e832f1a760c6c53b8b870a0a2e526ddc0b91c4d35f6054807f0e5a03f4259842f047e08b420e8dbb1ada007c6be8e65065e00d4341858d0ea639646c34e659afa36ec6b6801f015201fc7328d87006a432c3a94d7d9b761cb416c82e31aea35f400a90e9249536ee39691511b7539963968ca301f937566fd859d2265142e07e84b3047e08b428a85a70aba142c08781809b7702a403f872d01fa12cc217823f045a10746dd832f1baa396628a85a70aba38e60c08ddf821e46326eacdd50026377c00f80350d0a1a0c82a858d0ea639cc6e7831b230e445474b4ddf9baa004c6db80ab0172375c8748e269bab375470f925d1be5375600f80350d0a1a0c83f858d0ea6383c8808e729b7742043964ca38b4e) (ReplayFast.packedGroup 6 0x126c2afc4d522aa157a339c11f031619cc6d086c51b5519ce00f8073006a1a0c2c690b70ea645cc74345af80d6004416c82cd1cbd13562ac80510ab510ae05b842a89170234404442b803601ac00691150e59006e017806b0036004435b801b00d6004416c8e6a8037006c035800d15cd109600f874e883b36e40398d90803710740358011001a003c212842b09aa169400d9213091616bc8ab92528b5f1cf48778035003a02dc6d88d710e59122e6fd84a51ce613248a7412182421cea00dc0110856003c00d8dfb1b3e1294245401b8b4a10ac007800d0b5e032437890550d161cec01a9037003600742658d931b5e081405045af8946169414a85af0d0a00d400d801d07de364c6b88da28b5f128c83f85af0e7a43bc01a801b021636522d7d07f094616bc0858db48b5f40dc265915720fe128c0258f5d0216383c70b8e130a2a170c25d90cc89ab01ac215800f1bee386c8208d9b0917006c7c64425884a10ae03f807520d11096035800d083a109401a801f003a36dc6eb8d711b751096035800f002243bc39e91b91bf637dc6f984a30b4a133c27b441d80d6122c3398011001a003c20e868906221a4482a84d91cbe37ec03f84d4883b003c0068011085e109420e842b02c61a4483f872321ae37ec2d7807320911a4634880c90d0a1bd401a80730d6a133415783ad2082028c6c880ab1b251ad68208da08d230324010801f0036423a344c0c700a916be010803521de1cf42d746738096390401084cd0ce600d434290ef20aa41fc39e86890022003470d8e3d1b7213dc14a8f5d0b220e2420f8e548d13012c0b1817f0e4637da339c021099a031c008800f1c3638f46fb867300aa058c39186b30d7242dc37782ad069e0a4a339c0111c7a386c266831105261ba48d190b7206e0d6c156448b891601fc7208e510042386c542448b80d6122c33980b7001a36fa339c021099a1bcc01a90ef0e7a0cec33945af899a16ba339c4cd002239cc2d7c4a30249122e820848a8abf08ec215863d0b9d1366251829289ab169439f448b8d1239046cd8e491ca2132411ac3450de507162728588834708fc11680c700aa04fe007818281ff0b1c156404b8096360c0088e6f208236a407f8e0b0096360c09f8163000a353c03a82d9003612c40c7c6b5216504fe21780c7083a0154008832c81ff012c0078d8281fb007c01a404b809641046d4404b885e107401f8333007601c407e8d4f01fe0cfc19e8eab1d06139c00582b91cde0bcc18d8e9f20321bb4348804b02c6031c0e240ff81fa353c038842f083a00fc199800b1cde0c6c46a40fd807e01ac07f801b085e107401f833301fa3aac19f813f031e10bc20e803f06662adc18d80171cdd063e01f823f045a031c0c48ab712560124533413f826e04fc705855f1d3d03f607f803f01fa068c09b813f223a382c8dc8e9e824312948d840ff9c5e006c038803b007e135475580fd223a432c07f40fd859a0b9416c8e831d3e39bc07e85af224903fe01d8071003638bc26a8eab09b237ac07f842f083a00fc199823504764474342868320aa42dc0909173031e3a0c72684e7227226d42458e9f0ce616bc0418dcb040e1bec70581451fba2a3c18d8e6e8df743b400a8e6e89b338bc00d86fb223a1a143419055216e45cc741917b0906133c26c8e9f1d621d1c17590c31cdd1bee16682e505c63a0c74f90e91d2513560ca84d5067e1bea090c58d02411c1623680e48db343c414946bd893e13da347c445049a18e2344ce4905a639022afc2e52311143622286388a17031c06480f2890f1a943b3863886e70b347f9431783221af43a94107862e1a32054c2d10e95022e02c8b6c80d710bc20e806b0116002c19780a9047e08b4063823b0a1a01f41b9814102720604003803703e6071c24382d7020e216a243ce6b0a16381a1b9c06b0016157c344837305960b5c72f43738d1202a42af85a5011610bc20e806b00160cbc24391a70a1a01f411f822d00120604347831b20321bb437886fd0cf20dcc8dd8d95067a37fa344c0a90abe1694045842f083a01ac005832f090e13a4098850d00fa08fc11680c7019200240c086890d1e0c6c80c86ed0dfa460c1bb468f8012031c08381c514c51a262d282bf05ae48cc0838a6c8abf03f4217841d00d6002c1978487231a02a4286823f045a39ac18d80090302381c0b38ae88a1b02a404584870a1a469c03580091abe01dc003822d047607cc421450d80d6022c0058d75090e02a407e822d0476050409c8d7f0b4a0b5c003803703e616a45ed448780d6022c00580a90d12143409c868f015201ac045800b0d12143409c822d047e0604217841d065e1c1439786d9020e157c16b84868db310bc054806b01161074005832f0a1a08b411f813903021c1403e86d910c91cbe73f8e071d4639ac19d816706362ca2382c4ef006e0ae2286c06b001202a4035808b0d121c14217841d00160cbc11f822d03021cd4286818d0d1e01f491e8e6b1bf639cc6ea872f23751a3e6bf8d7505ae1a3a39ac42f083a0cbc53386d98db248f472f833b1ce51c16004800b020e1c1416b8d7f02ce381a382c00b020e1a3c0b38e071f56383c26490428d1f35a46bf8d87096246cc8ab448780fa059c18d8e071c1e463c243468980d6022c11f82350192050427187bb0261041e0838d748003)) (q (ReplayFast.packedGroup 6 0x3eae13d857f1cb236627c6c09f04153dfe810823903e53d760298e829ac7114c6b14f3988820c7431c4ee59c922b2276bc00703e53ad623b827f20e13ac6300864e9d5727546c18aec9d47031c0bb82449d3f275435b8a469d2f24ec749c83f1331375e2a68dd69bd737ac0b74e878bde15943254b2f84ae2cbc0f94e83821a075c0c24e7f8b0616046d44e7386b633ca737c4bf03f539ae3548d409ccb446c6b44e5f822607ca72cc27d0b0606bc72ac4ed1acd39465a686b71a05393631e81f89c9311a48e24e45989e2e1c4b44e418e5e38f67ff80e29c731cbc7bf80e29c6704140fc4e2f95b2348455e4e2ba3fa403c3824e27807e388e31c8e1fa066157a70dc62f02ba091270bcd750e09360e2368d829c2714bc0ac81709b6f36dc5d74d9f80a6367a707c257023207ca705c5d10dcd381e5768b95129537ee01f90869baf075c3394da184ce03926a9c445049a379c0684579979219a46fd8c1d0af203e2637c601041515e62bc84770afe425c2fc85ff18f60d3c6378d53153d15e6064827903ce18ac6d0857901f609640b082449b43368463780c904f2079c3158d670bfe17e491880fb04b2115c1228d951bad380e2db81b09aa748c46a94dff811e485a6fdca9f0a0a075c6f9c10d006e05526f5c10503e5350602c82671a81379e81990109bbf1b2c3504ae7853248aa0bbc25702ee2b9a0c4c1890b6a06026ebc333065a035414d82991bab178c0fb4dcf80ce0c9a6e5c239035d35b62278d6c9b8f0a641984dc38ba236fe12c90dc9b77148c31a41ef84ae08e40f781809b73095c0fa811b093536de02c8a529b6b055c1224db1847208ac0fa4daf83ea004c0fb4dab8b02160c13e862b019236a680a81e90935369622782991a4e0e826d1d0a504ce47da243c24b088a121c5ca4da1869e31ea6cfc45701b5356e2ff8d5a9b3304cc0d74d95861a05826c9c27f01f1363613e862b0bfe17e46c64d9180220c126c6d1970489361e0f482449b0701640724d7f965e07ea6bacd75173a016c4f04d7d957a10744964d79823606126bac05900ba28f22b1c563159135c615e82fc9adb0a641964d6980b611ac0724d6788ee09fc3274d638126036a6afc5830935356e2fc849a9aaf05747f84d538afe14146a7c1d10b71350623380e49a77097402981869a6b16047f84d3184ee0912696c1d7021a19cc0f94d2b82ba1482693c4270659349612b809300a6036a690c52d23f5328e08a8154972b11149084b878e0e11148199210965f08e40c44ae983de06220efc1850312056c0ef4ae781aa07ca542c1e7234929b6086815494cf095c0e6811b02b6060a532c57b0afa126a14ac2c50529062e165818a8d7b133c35e49b585962a12092c4cd024921e616b904290c309a48ef43dd88b60f7207fc02101fd20fe23492208fcb119c91b47bb88da4722373c257239d0dfe01586e6818b0a341bf403d818a00f20f2c10303c90c2e145830a8e7b092439e472f88da1cba2afc24d0abd1d4e1e2907a8e97185c7f5474584d6400c7fe846d0e5e038c2f7809907a51cf622192348e6b024406d472f84d6191a396c24d088a1a7480280d12396404237dc43d011a093406846f3824e437a35bc43f24211076221841c8d6b117c23d46918d22126c31681e920291a46094857d20791a2622d843908f519d633a80e28d0f119c04e80e28d0b11ec84d864687bb0f7480e467984ea3b92339c239045204340c145bb84ae470c0fa455f888a034a215c65706b6318a20ec04501a50c9e13f90e686430c841938430852b133425183ef07d6450c14a43378782182211ac4e70b09062e0168a8482470a64182404ba2ce048a00dc04b003610ac6a3806b002234ec16a800f001a34b47f48d26809710ac11a801b0096031c0358d350abe0afc17782e91a9634ec2d284a3031600340078d271a5a10746ab84bb066e1cec8ab84f71aa6132c28a90cd0b86356a19bd05520fe42bc2d7831102c601520c5c2e91a760bbc6a58d350b4a0afc69884cf066e40dc69287390b1a062c2739247057a06341e18123005234aa2afc55f003601ac008823520f21adc6a5455f803608d42af90791a95157e00d806b002234ec69a82350b4a128c2af873b22ae13dc6a984cb056a0f046ad42358856006c11a806b002234ec2518d41099a34d4092873b0abf41fc251800f021634b211ac235003610ac6a5441da36a3d7211ac04b0b66006c20e82fb05ea34d42af823509ba012c28a801b05f60bd469d806b057e19cc00785ba8ce701ac2598509029605fc898455f8036107417d82f51a7601ac15f804b001e157c2dd90f907f60e7c83d8d27015a34aa2ddcd2d1aae12bc35c86ef1eba0034693455f85f6006c17a8d3b009601ac0078d2d057e12cc2af863d0b761bc433c91c08b7712c487d829506220e2488f455f9ab618546ab441d809612cc20e91e100961a1c2af45af896242ca2afc01b0abe01ac00880050469157e69a842b800a01aa20ec5b3009508d66a08d531a7634c416086c4803701ac006925500d60034215801b0b5e41042dd80b700d600346e7841d1b22134c11a401b803619cc271806b009612cc28a85a70abe4332339c673085601ac025801b09661a1403580111c3e388c1638e330316134c6cc8073046919ce215806b0096006c25985af0ce61a1628a85a709ba) (ReplayFast.packedGroup 6 0x5dc5a78b5104d205dc2e890110eb63ff474fce491671385e02e8b389b4709a4629491d8ad6368a0ccd0691c2e05640dd85df02ee3c9432f90a303ce09b47f5891d14ae3a7c529869b0ad23ff436681990c8a047c9064feb9fd601640ac81bb0492010c8568d1b1a0e1adc34d86a10d9a1b2c0cd859502e542b66c186a90d3a41ec72850a39e4a28147f590a30d361adc728907b1a0d428e8018d8318a5385e83485df174a19544a586b70d36400c4f08bb304d6385a834c17713aa2bb432f8b4d20f619545a8504989da181a80ec11f032d3fae4d7907b13553fa65a889d520f62d326cec1bf03762d32369ce411b06047c3694d9b9b36079c7208d83023e1ab43688d9c9bcf379c5ca4fc19bbe05ba703c5d102ee381a722ce451619268635289a08d2b010c34a4e079762252c6f38e0697272e741a78b929e4b099c1348a568da71b4c0cb4dd7969e010c4d645638852106c1d145098d3609a48018d8282ef05dc2848f250dce079c60e417782ee158c7f480c71e4a14246eb866b03ce095c7e082791c35375e2848c1c8a9b137485641779e4a04342b1854d04ae075c0c18e831bae05dc7f4c50901f53f0613c8fbd83ce17749148d5b1fd119d623386749eff10fc7bf4fad89f216e27bfc08d01a13d361f78ce09e4b2a7c284c2570ac614240ea810d1e4a079c37381f30c7a42c2792c5630cbe3c942ab8c4f06ce30da792c2570a1207540868673030a3bb600681f2974f2e944a58ba71c1f023480f45098ac618a42848b230dc62a4253cc25702323eb23a6c25702323faa284c5630caa158c53c8add04d2197c56c8ff3138209c41428add14f209a456c8ff3138203242b490c30ac618a412b8a9103ce091470d81571f7a1d3408f8f7f0a1206647e086d10ee2185c322474d83ce082473f80e7013e383c3a68eed1e9a00340368f249f7b079c8244f7f89d2161a284c4e30a113906236826b03ce082473f8d938bde02647204d7d935615a44a54d05808a033a2bdc24d0839158e2b1857b04e6364a64bc5f50f75325612690128af719a414085638ac632542bd8d7d192e03e431580c91efe405468280fa992f32543344a1786f619d22bdcc950ac635f481e857b142e15fc3364a17992e285a2bdc5631afa40f464a80c90af619b264bcda9192d38f6135846d1c7a47f26becc950ac607343364c958ac6072c0ad8c951afa40847d5c04d01e935f664a8563039635f407a80c7152204b4371862b0cca299c7de8e278c5a18bc24d4c958ac6072c6be8c9501d63eac713812712d13eae2b180c904ae072c6be8f7f0cca299c54881e7025a1b8c70d862d09353dfe064815b0c5639648de4d7d8ac6072c6be856302b636ae03281ac9b5309ac6d44d7d8ac6072c81e815b04ae35f4086814d030616b42598dab0cc935f62b1815b039606b40738d7d1cff079c1034d7d8ac6072c0ad80eb019240f464a8f7f1f5618ac0ad8257125a39fc6be811b0aaa060a7bfc57b0cc9341611c8d048d0300fc3404e23849a11147114db99bce157a4d0c7670c75158e2b18c1d03ce41a22b1d01d1b72158c4d08f7f03ce410c07a4f7f821a3dfc0aa84e30269268664a901d04ae158c713810d1b720324075896903ce04ac3738e1b03e617440438f7f02aa428c24d85c30bb2082c00689a1013e061421e89a50a46407c786c75d0c653b9602e89989d8b3b1403d8f0c8ac7432c80e8db914f2095c54881e7026213b4105809901ea031c08f85631382099c06f86ad0d5e1b443b980691b3a430c32c8ee515b936766ce8db5032d142628490a384ae428a865d0cb14f1437676280711d79432e6dc8a9103ce432c8cc820aa19736e464a82571522079c0758205013e04c42748d67125a2b74569872d0eda38ba861c1bf15b1389e0868257049a389c37381f30ba2021c80890332025389e222824d047219cc81085231c4d36e680e8db9216b04347bf814a9d4713ec24d4db994f22a440f38209203a325485a80f504ae079c0638e1b0bde158c4e087bb15ba18ac6ad85ff0bf23a8c08d90c31b7142d60f3820704120324075809f2169430e25d8184a16b095c0f38e1b125a2b4c396876d1c5e2b7432c8d5b1c1e35f408d8555216300340c250ad89be193a7bfc10d04ae001c0028f7e9a4b114c69250a3823612d40fa509b888a1bec0469070a12f137c303508f849a404c35291e6a10342045b746958abe1a540405081989e2814629907b84ce3fca838d1d7203d38be13491d29afb09340658d7d206638ba80ec2852039412612b90488d031a042af501da03a2a7a834d04301f5412608c8ed6a087095c08c808f03e540760ea91089fd700140c04fbd8dc6006c035852300a2068a6d4c15b035a40f402b85651fd61c122ddc11b0b75325664a8ada8af7299c2bd857d1b52299264ac10d04ae31440f381f3192a023c07a4da98c5a36a2682c04d204132560868c9503aa095c62881e703e634143328fbd02aa16cc0068e829a0b0324138825703ce386c08681f30dce075431586590dc634645d881bf1f7a052c0aa812b096a356c24d820b0bb2027c83e8d05001a100c1f790199e463bac0368f4a9f7b095c0f3810d1dad3ee67de8fb90b263eea807c00703f13fce2b48d831fd73ffc8fe4fe98256082273fc27d1cfd3f7623288609f8709ec80a4a678a92299a7d6c04d0301)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc2496c1c1189d1f0e3168d868ee3003400781f88d9300fc0bb85d10d921d8e4b48de718a11b4e68c8de713551b265a78db9127505ce0b98ada8d8f29ac0e08ad88d6f06cc0d684e9026518ee22790828c6b437403a8ec48af3115c12c8dfe8a23001c207c00501b505ce6f3892c80c7170c28885e28063018c018817303ce037c54f440984fe027c637417380c63072082c719076d037e12c808f1cbd018e5b780f901be05dc031865f0caa3fa47928d9d050204148408173147a295a0b9c15902ee367402c8ff3123a33d208fc11f040d041606f817700c6197c32a8fe902b23c946ce8d1b14a61b4c84040df80c619545d989e10cbe1dc45d740d98bbe36fa031c5790cda05dc2bc8b9d1b3a00c407580630f862d3a031c03101d6018c13981770af22e746ce862b04b2031c35b815904961cdc363852f01b228c422b8a0503ce09146ca80df0ec21d8c38786cb0c7605c46b180db0ba2107c5238087066a10f41f78ba481bf45dc31a8dc3148d0366297824b02b2189412c80c70186016413380d9020a1d6c3b190030d9a1b7c36580df032e078c04c811f0c7639fc6b18c46820b030c12586250c7218d420485d101ca1aa4364822503c605c206cc267018614bc12581590c4a09648bb875b0ec6400c36f86cb01ca078c709840f020a05cc06c81f28d8f092c5ce81590c4a05dc2bc8d9d00c600c412c8a531b6e2c34363875b22ee340c6b1863b03ce313a586c2670186400c36f8d4101be313c0f18c531a1d1ade01880eb00c609cc0bb8579173a36743158259018e2d344ea8059161a079c35b4c53813231ba5cec579175e0d6c5ce4173849610f42ea917707de05cc3b0803f0e1e47cc06d457980c619642bc865918c20d5463d4bb18ba2021c80f4b6f81d600c259cc00f03e5018e031803115db03ac334406381f205dc59c828116de2bb47928063169e28f468e40639e4a079c140803104b2018c1258159147a295c67a90a50d521b2480291771a0e18ec6b14a3d82b220fc3698a3c80c70a140314aed95da2ec25b7cb6f161a314c41f8c40974f40148bb4ba5851e0e6a369c0590da5018e792803104b205dc4ea8b5100b2018c6cd4b4188da09ac5a04b938eb645da59cc177174e2bb40dd8f2516a22ce47558fff1c912bb66ba803104b205dc57689e117662e4c125826b0e0a1aa48029177174a013c6b14ba7969e06ec5d84b41a0063ff471c4b2d83e6130c0fb463b84b200fc06a8dea82e7092c0b990e50c75285e0f38d30935f056448e417183ea0914082815702e1266623383e3142d1ade12281570d6d1f0e52a8d1902b2016448e8cf28d6f247459c464b849645da295c7730c95103609a814c86fb3654122419b8d5a3904368901c806303ec018894b02ee24ec0cd865506f9033622a80cc806300c407d40cd8a9618fa018c0c10336096c01881770d6e1f0c6ce8655133209240218159019a14ac0f181e71b461b7c313840d1a36484435086cb23e2148c298863f08aa33624ccc19b02ee1adc3e1825b0062266431f8177169a066c32a8b5120f6275412d862904e2032458681e7234209124cccb4d08aa0d9c59647c3833619540cd817715da1adc5d781c10062096c02186290f86032413887c503ce2dba3e2cdb50a551f0e5d986b7175e27843b8c73117391b3e3b986af0d0d1ade32f819a8d2f377c0b9419b833603ea322c11f0411066e018824f0332066c4b445d7813e39fa1bece93135d066e07d803102ee093c0cd85d71b3a19145a78dd706f919161278031033205dc72285d78336093c01881770bae2d3c6eb81bb06fb0564856852a819b092434d86c7019a0df40b7452b849207d40fb8105010e14aa2ebc19b049e03040188625049a175c02181bb02b22e5434d86a10d9605bc08281f503c6079c36f86591b45175e0cd824f006205dc2ee81e703ee175c126808720261a6c7fe817704d23a7a2eec1771619175e32c8b508a573f04066437d810e38ca0cdc24f16de00c40ccc1e71b5d020623a80e8806300c407d403d84d201749014031807a195401e8177033209c4018893b129626bc0dd815904d2020432f8d7d1356066c36887711fba19144b489a50bde042e0f38f8c81033b944a54031807a177c2e88177006214ac1be81bb02b2197c04086b72422394468384090ad209a480688608103010c124815903761a6c350869f0d9a1a5c365870f010205cc0b780330956042c35c86ef0cde175c68185dd1a0d175e21f85d68cdf0c6487d45dd84d215a40cd45d7811a0fbc1cd437d96a22d04134843f011a0fbc32f8d9d169a15a41be8f7f042a066c36786d10e1a1dc41ca840f10c114ae0bb805d1c2e197c6788cf519c215a41348f4d087e023435b837d8d361a7c7fe870f23d61922018c03d033209c406485dd0bae177c31485d102ee1f0c3e28aed174a10fc35b869b0d3e1c3c5d3847506fa03a402b865f175e070401881571fa62dba1bec09f16dd00f6703803d13560d6c4cc403d9c0e3a5c7398d188063010c124843f011a1adc1f786a10d3e1a5c365870f010205cc0b78395006214ac085841106fa1acc01e866ea15b079c6284e979c0e3a5c0bb8b4d06b62ce27f5c08d211d381e32c8e069d2f17446f34e079c0e3fac4d781771d2d428e23a809f01d13fae7038feb0ba2379c68e883f19e541a627586069fd7) (ReplayFast.packedGroup 6 0x48a431f468588be1a12728c80310ae3fac4274e45a1b60f3a720c1e704f2081a353c4610d4e038271cd06d036135d600b8d749c6717840fa4e2b886e10e421a89929c2f176486a4e13886e10d446f4d75874607c41d049a3886e10e421989a29abf35d46af4e0784f217e461b4dff88c21a9c0714d5b9ab6193a6f5c62b03ce4612425c36b06ba212a6efc4c10bc5375e26484f683f708e411581fa9bab11e407d4dcb808a24d26dcc437086a28d26dbc437086a31ca6dac497091e178a6d4cf2302da3e5a6d1c26714b9367e390883a9b3b0d945534d9b9dd602dc7b64d9383ee170c6c6cb2d1ba9361e7c08eeb01563db26c1c45b076d35f6572824b170535d6551824b14c1357e54d91771545310613386868a1b093434e90050abe143401f8c409a4321848158d209a6340ac31c4d1b89861792688c3b11e91341e12e8d9e8e6b114c12e804d0e69340e1348d8299eb11d487b4a5784ea295a679d0030d0d3386009818099b30e1421846d189d61722367c54f1a751ab613586cf23a5191602680da83c709d4093826b08da1bcc6c98208832f1aa435682250da2078c32281968b9b043c2e64c7b84be0912637c5011d45314e0c08515044712fc2ac411f8446078c08f8196988f113c21883230751310629181848b8f171c2f24a55849a29522e6c051030107b62e681ec9523072c1378251152130de0f58208983b072409382751b512ece0e4812704ea40f25d7c15d0b1d2e96087805103092e7603380e897273ff48e94b6f80b61f925a8c5c30c0d2d3e13c8eb0969b138424d4b4586f60e4a59cc27721452c360938679036206a611c81a895b309d409381cf15b21abc3b9872f23fa17bc2b2920895b3073c135846d0e0a038c02b809915b219e256dc0e10132483c379864d1b952b6611c86f295a3073c564c12722e2483c0738678957b07fc0d6419d833a45c252bd0031ffa2d0411c8a569523056c4ea876d0d52295a535c4e30265275612684450d3a40144ea4a5784d638aa52ac57b2066348251ec48f0bc927562af90310c71268625a85e492d3111412689a10abd05ce0078eec806305cc4b48031135b079c06f45818b02357a018c031183925a60188a9e82e703ec018c96903ce05cc01889ad04b6275451e4a5384b636ba51ec1731463096c22c8a05811e036a4d6c28503ce03d412d826f164626ac4d6825b245236ba4d6c1e7025a39fc10480e709ca06c24b4c9ad12d1275606a8b38938311b413580e288a3096c2ef84510c7d1c161358704935b197c0b949a5854602548334335889e0cd421383a88ec71a9438d473780160cc238ec00903e505ce018871d02e61cdc0e8866c8e6f2a7c38ec28502e51b261fd838102ef0a64833417382e605dc33641738b2205dc0b986c90af231ec1a7905a823b04740fc460b89da182a364c1770cd11b1e4d5849a82ef05cc12c80c7006203ac13786c903ce05dc38e86650c56091436381a98c9a06a2363c0650d8e06c238ec17702e600c413786c901d6295438e8d1d1c821b1e0938ada82ef05cc12c86c903ce1d8c36481e7006209bc0b98259018e05dc4d2803102e6031c12c826f0d9205dc39b80eb0cb216b453289ad0062130c2f086c7024e0532363c24b03ce1b1a39bc1e70b8606a43e146c795a227045c941778d9200c4137817301d605dc4ea8259018e079c332862b048a055c03281b1024e1b1c53587370af2330c66b49d582e600c436480eb13aa019484e49d582e615e4564834f1579270656e8b41138126b6018817713aa2d44720812714d525a6627835b188124b6239864e8f8b09646b1809316711b260b986c9069e31023b1c08f03ed1b4e8fe826b08da471a364c579186d177625f855a881304a40d8417381f61b240188177049e09bc2ee892d03ce03d406486d31bae26b4204817315b61f1409386f30c5a082404f915a82e717440b98763024e47d433244098062093c49681e701ea032436986c91b5e25a468c86650812359c6888d8d07d62cb425d84b521223ee24d5c62f218d1b4e07a80c9125a079c018826f049e25a436989a58cca18ac3268245035306a410446d392d203d4064892d03ce177412786c90cca10246b38daf03ce00c42e886d31bce14bc4d28d8d07d62cb425d90911f7525a64968a050bb924b6628892d02ee3912496cc51049e177449685ad1356294c3b88969008628c46f3492d8bba1b245488a3d12d2093c32c803104de379c3b8892c947b26ac2ee49e187020fec2278299074124b603585d10086121c6b985230f8a07a42dc84fb0c0e185479345dd806205dc2ee892d147a29aa496c031049e05dc49d8b4f0bba079c396876d0cb224b45a846c981f600c40bb86c913c21b1c51ec26f03ce049c10486f30cca1934300908b03612786364865913c22816127803104de079c07a8daf0ec717440b981270de61d8c104809f205927860f38031049e05dc5a78b5112761cb43b6892d81ea24b43798763013e159438f8b44925b05dc53547638de6039c84e46c98d9224b42ee46c98d92093c4f085dd140a28f42d687631462294e86c81e91b5d28c630a8a30947b17744f086590d921d8c6288a91147a044c6d84a3d8c2a25a4035824f006209bc3e181af0252181c24381691e3e04ec518c61d1e6d2816021896893c3177462889ab8ba2379c4b446c98d92)) (q (ReplayFast.packedGroup 6 0x43e4276861d0c42185c74e84c51d7107c630e802b0d860a540f88e9b016237bc30b8eb90db70f1436041f180561b6c0f88295016e02c46e28db30ea6185c6e946db8c5a18a468d46c3816e183e0098dbc840b18b431584ed040a183a360c62d0c561a4e27686048b5718b4315831689e318b43159068868b0b846a4431789d60f0430242b1862212fc0bf8560828b13dc36d80fc8153165c03f831680c316ac278402b856202a4015862f0c5a18ac03081450936130c7538345079a18121a2c6151d51051615880a900c243e471680091d021b6425086c280c3051405482b11c5a007c01584c70d8613ac2728e811d4a1be489c86c10d26003c6c080612116369a036c009185200d2030c01f00da0d1403046f9878a1b4605e8e908d8702a415881451d5218b431486151d4e346c0f88593816e3722158c02b084608dc11e84290972076c89284fb09be082415886290c56199433380ef014d0ac689083ce828b02a40048d4d028a12e40ed8d431c4e34cc26d802d1a6e090411b862b047a13ec26f84dd041235740d78d55223206443618b7122822dd437c83ad0ace0ac2250c4db005a18b43158f090c09076e317862d169902a6015800909e6054c00b81db1a6634f400484a11a8618846a483c30bba18b431580a88943133c00482c50c2e35742508621206e18746a485931ab20f148168d54894300b42679192848718bc21682430846106c73c86d11cc1076e015800909e6054c00b86210c2e1874250862d0c52346c0f884c30bc6158c4da81db090218324dad1210ac51286316862b09423a6c75c8e37078a456c00f86051d6613ac4da8e8a898b13143168629073930b630e8d588bbb185c6ae40a989d61812015c02b028a02a42ee8c2d05bd0e761ce85e2985b185c05447258b6238d2278c62f0c5213c22eec1450012185c6a645938c5e18a42c885931aa213c60bd85dc815300ac0a2823d046e081c004862d0c5602a427890691ab913c639284eb09e11c96317862d0c56126c26182df185a183c1e08724985b187475c47258c5a108c31584290c0e0f4a16fc0b11bd102a611e8237040e0024054872485a70b4c16f8e608e4b18b431587250c0e3572392c0b10c5a18ac3038df0815300240548d3301623762054c009015213946ae84f1816237c2054c0091da600ac0a2823d046e081c27884c7028a002489c86c30df202a41d687251bc602c46a1472580120abc39282d31853005c36c47258012353416283b5802e34f2054c62b0c1100ae11e8237040e0024211842902a6425c89884c709f613f426e84e107b200ac6ae8e3b1be23a3405491211d3900ae7698241046e06bc11e8207076a00ac899872518523762392c62b0e4a30c461691410ad237b21dac241046e06bc3158e431c4a3a240c891408057090411b81af0c5600ac6ec8e35076a45046268569189100ae31591190d861be40158ded228206446ee514196da17d45ba402b8c560ed40158c4d189202b42b380151ba144ce89082c6a26300240a991258972389a890c6290c56120433242c7a242352473e82c71cd144868908d3d05a23982890c2c305ba350a84bc62d0c56425a88fc2e105ae39a288ec3d10c110e7e1cf85e2a2370b2c16b8e60a22b445416282cf1cd1445673e82db1cc1442e317862b09ce163a884c6171cb5440619e8da68d8b1b1475250f98c5e18b4262849aa1df18bc216862d0486108c20d90ef0da2126c27390f921f7185c73c50f9a2ae43c630b8eb6a1df12fc26183cb099e187471b43cb879639de30e8eae8db33a0473682c71a99128625184a11ced0dde18c84a90db20dda78ec1691e39439e87389070a6e2372873c5310a5e237a872c4dd09d2053a015c02b076a0ac286ec2c1063212a4149404b899e012a295c46d04d242942ba86af0a552af611c8abc935f017c4d74d5b84ea356a030c03b032a0182868c4db21a1106621384190741402623791cc9e93113406d4f25888e0fe48044d7f84ae04346bf463f88723d24792863f0a96206c1ab88128c7f10e421988151e92114440445db8aa2176c31f50d984d6474a86ac45b07ca11ea48ec05f1239432e13486849a0b110c682429580420a5269ac15f1a6939261348e48845b08fc00d8523045a061a3b4c4650ed116ee25a85ba9fa7117c7e9847aa18f3bc416b8f00a18700540f950b1849618da856c24901a5428e113820a9e4f092479350918d3a1bea6d1c0591b45420e22f8461107942068198720a0cf1a742af803f04ae061c11c872c9ff71cb42af82391ff540c6390885e9b4301646d0501980ee18d275dc07f00fa3aea809c4ef093501be80c806f1d8e01e4788500d80ee01fc7634eed9dca3bc47768f0080df01bc0398ec09fe7109c20c83a49fd309240684fdd84b618fa7e9d1d90e4d3f06118822703e93e3612b811903053d3600b83009e9310dc21c881c9e6f08e40f38d989e4f093458d4d6384b2358a792c439086a204270bc1e91c2d0d761ae88a2942f032450b4f1f8e5a1ca2772cee51f9a0b1c7ea4eed858a3be2772c2d305be3f12762c435086631aa758c4bf0ac1367621a843311ad212e4258d9d1091367e6cf882286bb0d744524eab89f604d21ebc4bb07ae1582751c4b5097207d274fc07d1d813a5e21b8433191133fe1f683e719fd3a4e82686369ce71cb441d4e5f84b6) (ReplayFast.packedGroup 6 0x34f4007811b0a4a348c2c884c910f11496169862f0c5a003c25f811b0936164426384e710f23622276c62f0c5a39c473a84bf09bb139c24d44d989120b4c00e862f048218b411b8ea11cda003c25f80611b020a5424d8e4b063638b42738ea5035e13360c88a7689130024266862f0c5a35346aa84e70912126a266c5950012353469e84c9001e21e46914489891e130c6ac861b1a920af41e086111ab90f2e11b823d09be138c241438f803e012a1c6c207151903f637580fc848701e400f885c8447185c12141f78c5e18a4758418b804e1844757417b8c5e090411b862b0b0a162c27481ac82f313a42c7411b8c5e18a411140618c5e18a425f817b0ac10006000860f00020b4c00e862f0c520184738800f097e15842ac8d7702f638fc03e85a91cea0cec426406180020b4c08b801d0c5e18b4314852300c239b4266849f0b3e13dc39c818b15662a9c5588537063a298c6bb81790b72046c86691ab1c41046e08b801d02362a020c5c00100c2045c15382fd0316123c0fb8e7907961b6c0568de083ef00040308488831701840008e6d21f600040308e6d093e18bc316849b09da1394710818b1ce901860008117003a18bc31684b903ee018473c84df093507de317862d0936137473a833b1551018600e800109720b4c153806103e30c740078d7680c317bc317862d084618a431584290d8a126c1e783fd09b100061698289022e0074317862d0c5218ac00084a900c212e418c8aa715821ee4561829309361ba426384dd09be13e455f85950a4a3adc2f8867080c3000416982a7022e007418c8aa700120c02000c00103e207dc04380010ac60a9c08b801d00c213cc17e8aab071a0e3c74d406183ee021c000856305a6045c00e8598800307dc1698117003a000436180610b3316642ee838f15561284376c62f0c5a18a400784bf1b02126c27c85588b33021c00e822f083600fc18d80db15720234494406185a6000436181f7003a1334376831b10f22ae42d28599071e395c75980611d5d1bb60fb82d300021b0c2668117003a17741c78ab921260d9c42746c38c5a18a426185e2800307dc04382d3022e007420d84290752130c361800107f60fe45538aaf06962aa2000c117003a18ac00086c50dda2ab41ff8ad306962b1a376c62b0bea2ad41ff8add06962b3a362cac30bea2aea000c4c3022e007431786290dda003c2ac85610b22058c0bd86c51d52363c72d918d00fa000475b46c58c5a18ac8a686c10c0a392c71684e50d891bb63158ea1229a009a361c3890c5e18a431584cd212616442d285591c9e1a0e14286668bbb003c6c544d989f21992262c4b90c5e18a42d985588943003c6c241f7802607da1b9c37b21e6407a0fbc1f7098a0b4c08b801d083610a41d48563098612841b98dc8898b0c6c0078d64894318ac5538ac307f62aec8a685f51ba50dce3178629099a003c6b288790b22167c2ac8dcc83ef0b4c250862d0c52178c1538117003a18bc316822f047a07dc5408009001e126c69483011aca0dcc26e8dd089430074117823d097e2cb46e68319150507c626181f08913185c736448384122a321e5c4a11c410ed67578e950c26009a0f8c62d0c52004c0f84317832229d20f8c5630bc5045e0f88017022e0b341608d3c822f07c400b81171a860b6473042d3885a106c007832e858b0b146a182e31cf90b1616682c91a910ac61698d43058a34f20f8c2bf003a00e209dce81058239b2092c12505aa0b0473e41259cc20b247344117822e00240924117827601b408b80171cd904ee08b82e7002e04de316862b1cd2185c18b8e78824b045c1da402b9aaa34cc1208237035e00ac69b411785ae01b416c80091a9901b625c81da80570644538401d8056007415f906f003a01b4015813b0012350c1728e80803b0494015806d003a130c14a80b70026370200ec125005604dc09d800903e2045c15884ef052a43e424e83cb003a167c27b873b20aa462c0588de0803b392c7368de900fe0c6400e923a879713bc8df84ef22c90ac608b852303e201b4015813702763a0472183cb0e76415400b918b1cc108160068332822f045c102806d00560a5430e8e8a852b18bc3169012840b01b4015813b0c5e18b47408ea109de08120f8c12500da00ac09b813b001218bc31684c721f207c414a82051d410a56015813b026e01b409284c721f200240f8862f0c5a39dc102c4bf093507c60f885a30b3e392a0f8c4c70c5e18b410281f11946126a102ce6d1cc2132c73c80b11bc20f3410241f1885a106c291832d098e120c244831905261bb43a18539052a132c0f88e8b1d721b0431083c11d3507c62ea81f0852b3a0405e80b11d2246fc6f441f1883618ac2148bed17c62f442f983a107f61b0430e8ea8824b01b4015813b001218bc3168d4d1a8613bc0f8849a80db00240368295024a34f20f8c4c318590496015813b001201b46a684a3026e34dc092873b20aa169426688791a4607c4317862921ba354415884d8852b00ac09d800900da353487c84ed0bb907c6015813b001201b46a682a7218101b6166802b027607c401082a7052a00ac09b813b1c9601fc036429580421a0c85b82951d52135c15684c506763a92262c62f0c5613a42c781ab22010a56317862d0c5613b43608607075a049c6ed84d30b1e3a920f8c02b03e2))) (q (q (ReplayFast.packedGroup 6 0x16cc2ad413d9342002c1d0404b809602b405a8dc4809736cc05d8de4803f0004117823d027a007c025814d056207cc0028dc9000238247258241085a08bc211841b0c5218ac2148d8103023d6c0b38aff160224cc05d80ad088a3a446f484810db62bec754845f08f61ca4802861520210ac6003801e809700e400fc0011c1208bc11e8155058607d475384af15021acc2c6801f009641bc158404b9c960004704876b14be059c025401f9a9a38b400f91191d520b7c56142c3800205546a682c30da241bc16f84831d510b0e0008e091a9a392c74082c30042164c73684b1016e17b42428dc88587353474082b105a20e74748413d8002382409e8d4d058638b400f838d15860b7c75491190d7e41fc2578ea70da30b8c16c8e91073a39b216fc74705bd0e3609e82c30002054411b823d09063aa4368874707191b4609e82c3000205442418ea90c5e18ac36885b1207d1b465638aa88587353416f8d4d05860aec1e186d08b270004316822f0c5208f400a84c103e61792161cd4d058600542c942c39a9a3a040108e6d056202dc6e482c3090b00346c042c38002382487686eb235904f6503813d0002382471680070016372473691c10d66163485b8ad3014a0b0c7549119005a02ec74084851d210b0e1d68747078a3a0474882c321a12b4e7168237047a082488687471d01281e000822f047a3b5c09e8237047a081c1428bb8832b281c2978a08809700446c04025832a0094025439d8c5a18a4260839c868b0b941a24ac79d4a0cec740413ba23604ea561d0c11a9a0b347404abb800234bc0b48d508d87000455d86c31c192aee0b481671b091dae0008241045e00440c046c382d635aa18bc1250852106c1d08001085a108c86b86c30ed6329a0c8c9bb156a29d44948aa880db090411b81af000208bc0c1806d1576064416a82d91a910646531819102d20c5c71841918852106c1d080011bea1b0c0c88b8895770004120822f0306355474c8abb05c6298a036c0011c4239c469e8dfd1cea05a403641459c3a393c72981451c7d2afe55f8ac31752159c5d64ac38aea15ac68a4abf99de2e6c2b48cea822f10a421183cf1c8e045c72982c9067632a255dc0011c2205a47564ab98c5a18ac26f8604873f0004316822f0c5208f425a839f1341120e11b823d0bde120a558c38107f20e82556c08d019d2aae0878182925b09cc4964aa7847208ac0f944bf897e0422035c00f00d529de2e18c3694e3381c2c049b5936a0c7418c8f28936b3ccc18d8fce925339247ff90a490f3079c5a0485d8baa10f43b447b988f219a23a9c26d1fd91d3e13781cb20791c9613586868df310dc85846f1850a0552376c05915c11ba61258ba68db309247bf46c588be413a361c0011c0a37f41c58e148cf719ec31c461b8482186a35ec2cb05ca3bba345d02b0e410e7e1cf81f28d0734c48fe466f88f219b230dc001030518461358fd285630ac436c460f849205ac06944ed839613b22eec0b71ec116be1f3809d1bfd16ae32c8dd48b3f098406d4599849e47722cac6730dcd163e0f3826d040d158e1348fd28ac3072c822452588de0f3a27bcfb71f2a05b479044ed84de42fa273c1690b5d133613c8b0c898f059c79942e7a2c60e4a16ecee505a20b9c16e8fc6859f0b0c1678ef2852b0a5464a44c583ce095c8f144a3a1021cf2112c10102060892250c1cd20bd122602d8704884b079c39643afa1221ca21c7c69f0e1e0e4a169c24d0d3a401479c855e852b40cc34742438ba2021c6a94223807e388a0a2c33b028907de0028d90831f00840c741f1894a13da0c5c24b0a5e10dc31c41458582434c33741378c423a5208dc6170c423a7208bce431cb60ebc723402b841200aa07ec4790cc902a617c803880db007c05440358c5218ac341401d8c5618a43324001802e1314000801d20a613bc0368489005e08dc11e906f057a0c141e1924e80030004262806d0912045c01a80fd0b3e127c08d8e3f1c42007c1c7874f031a442c73a411b8002045c24484c500da00d407e859f2316415439d86bd21de387207ece6d1c9638b4254831900fe03f41494035800213140368489022e046c7368e2d09520c6400f82930de21a2c01a84c500da122403d800f1b01046e000811b03e213140368489005e0b4c08b801d154e0c141ed81368237045c000859f2316415439d86bd06320b4c00e8abf206e13243924061899e01fc2d28144800300040c58e7106361282000c18b098a01b424482d3022e18b400784bf00c2046c0fb91e9052a139c000831b1b0236246b98d6f09461092000c4c5097e01b400082231cd9062e26282d3003a090411b818b1ce213b425f80610aca0a5471f81af099a38820c5c561098a01b424482d3022e18b40c58ea1097e018408d81f723d21bb414a8e4b098e139c7168ea50322090a0c5c489005e13140368561060a0b4c08b84a3215e1ba482a858d0e76062c08d85250b22375a0c5c489031638c426792608317131414a84c30b56062a2b0c2d3022e007455344c5891200bc1698001022e007473084c50602003c6bd831b154d136618c8aa6898b000473084c51d0a0c64244811709520a4c374858d097218bc316849b09be138c74691171c49131616984c489131224000806d09b11226000848909b300246a1448985a6122426c80091aa2) (ReplayFast.packedGroup 6 0x56c12787c30ab2125428a8f37009a1d340088a6d2256178c16f803101de11fc32d922b062625a4489896f0d5a259a189ca0918961ab462b42df901625a445842dd85a200fc0ad865f0cc600c402687711f1a240c40c85d10a4625a2168c15b049e04640c042cf8aae1992163c36f06b228fa162c031119907be0ad808f049e09bc00681ef045a0912158c2dd1dda0b541678eee811f093c11e80010482023c0b98180811f093c11e800103e60034127823d000207cc04381f50c5a18a40478007012a178c75184bb02aa0ac2161c1ab0b710ac60928a6f14d2423c4904237888e0a6482b83ff084e0e8a103c5571a7507c6312843d0ced050e0a18c1e83b712d482c41c788760c4c346414381e2050c627419188b6045a0c7c5fd0bee126a0bdc3e70d1105e63138339067619dc3b6864282db11846d0414580861a5c90f414398860d644574121a03e0484343413b82b606b481284bf030104de34e9005192a406c31b412f813a2662090c70f0d55046e28a84dc822f10cc23d404b853a013c197403588de45ba015c2b9092a0c3a012c0251eae0cf47ec402586760cfc7a8401f804a048411e862b046e009401a802b022e012c00f84f30002053401c90c0822f1d1c10383368057012c00f8035004a13cc0008121029a00e4860916b05ca0004279814d047a08dc0154061886e117c342847b04263a4a025c01f006a13cc000804b02a201841428a9480c318ac00f803509e600040258151156a18a4559802507b6090411780610302298c092824b0a4601cc2408aae80e710dc22f867a80c3003400f84f3006a000408b804b803e00d42798001045e08f4030814d000e012a030c025045e106c003840f023500d6039813b003e13cc000806102aa04dc01a812f0c56039c0c840738276007c279800100c2055409b8035026213a401286db025e18ac55a8629156629d4837842d0846106c2149109155215d47248e891c2235546d6876d090212940399005155e063c0c5873e806b04ec00f84f3000201840aa8137046e08f401a4061827604bc09b801f004a10b42118237083610a403080050902001c7ad8b9d01e901860a186db20de41f4030910921e200042cd816d0e76051483f8e01237600146bd416d800207c430b8e18828b000439d873920fe42dc8a28d97237600146b0413b82420092097c01f025e04ea0a1c62f0c5605e209dc01f20de430209bc01f20de04dc860801f004a04842798001026e0554317862d045e08f42408a8d025a126c5408e33080d04de00f8025024204bc2408005080e09041178001030218bc316841b0852001c01c8129024e002c24d83a909760494582412fa0de13cc005813a82431204142860c823712048af40618996132475b4035a332082c0974025804a007c01a862d084618ac2148757023500d68378025803e00941a28035003e009400086211a92391c7028e29094a018201ac01f09e600040128151024200d42da8137085a106c31080151cd20cb426c4121803e13cc0008025022f0544117823d009707cc5404025803e00042168423083618a4214802f0096045c0dc85b50072075c0a1802500ae001c0028f5b066604846b58e0d063a071c6528b1f0d2a2602090c04b003e050c0a284cf0b220482012c01f0096045c0a185b10b6a164401281458c4238a2012c001028a38447068d97093e00920a2c4cf024304840f841438016447a08bc001003e13cc0a680388097007c01a8237047a012c103811b084618ac21484f12239012e00084f3029a08bc11e800703e6002c08b8a81222a1d1c0254117800e10a420d800b0746000411e822f03e6090431686290bd612ec0c18005024a297a025c23d000208bc0fa804a80db01b408b8af50a5a2bf208bc5370a5e2fa2036cbeb15fe14c4606404b846e08f41048a7c803f007c02585b70069012e00f80010c5e0904316822f009605b403691210b66060c6378143022e0004120822f03062a0452f82d9059a05140b48dfd225a38020a2ce71225a3a120a1cd3715020b641668e3f225a390a08bcabb14bd01b6314862d02da26840008241085a08bc20d862b0852050c25b84b30742060c03685010cce1994078832d00aa049457f8af91fd624ca036c4290c5218b40b689a10836050c25b83a10966143c2d6806d1c8e395c71f8d3707160b8c5ea406d822e41bc03641178002090411781830c5a108c3158429058e05143ab811700020ed40bd8d2f017a38120bdc16915e50516000806d028a37e20a1c0010c5e18b40a1416d800218bc316822f047a07d4751839f0287076c24d84e30286052c2874143858a13ec1e54117822e390a09ec4b30561049600086c31bf235cc0b68e4e8097007c8ba804b058608bc3168237083618a4315823d08520b4410485ef0e8e2ae404f82df062e16b40a1866702f612dc751813d01e2015c09289eb0f760e3665f89891fd632ca18bc04b05860b4411e823704121d1c26f8241000a06bc83e8241045e00040c0862f0c5a08f424d800b096a12cc7518125062e05143618af285bf012c16182d1047a08dc1048ab9013e1d1c26f862f048218b4314862b0cca16b40d7800b024a126c2808190828b051472142d1884610a484b9079079e0292161c41b08520b0a025c41b0852012c161c481073e101c00580070751012e003804a8563)) (q (ReplayFast.packedGroup 6 0x116c1d6843304c211641c48237050e0a34145811708061c9c394870d0726021c06d80111cce398c34646dd846e1fe432a87dc8db708dc146828b0186119c04e86d10db61c6c33e86b10dd6038c11086dd0866104e3fc87dd0caa1fda082c413043e0412209c627051a0a2414584650bea1c5a1c8c287051a0e4211bc4130ef2104c3eb823706aa1f4a209c7390e2a189c33186610ff603bc07887b30f061e64236826b088a093420947398cb608dc39c87e906da1e1a39cc0ef0e7208dc3bd87a70e621f9a39cc35306da1dfa38ac6630cb61ff21ccc28d05120e62388c54d0a0d0e76802869d192a0e7480845db88de176a311c01f08610416146828908ca17d408291d284470a6431185d11b4a10642918223214d18d63b691d2846f1c440778236873318d438a83b8846f08dc1cc87768e231de411bc7390cb61d5c3c787110ca61f84222824d0eca1f6432b87df06ce1f5411b82990d4a188c3b3876b8ba218e42918da48ecb0fbc3b247118e72196c3ab878f050e0a341ed83ff0fb210fc04683930e221a9437d86530fc11d5e39c83990cb603b43d24755a3ae3dfa39dc69d0af51ce61cc873b0e721d5407787b48eab1d5407787568ecb1114143828d22ba175485e475787320a1c3db87570f5a0ffc14286630f660d9c5c387a30f521e7c14c808f0c461e842e881bf0ab23ecc1f587ae8eaf0e6422280c10c4a0a3414586fb0d361a3423487aa8e731cec1cc87e10fc61e943eb873908d21d5c1a787d48eaf1114146828b0c4a0304346869b062208de12684450abe034401f8087011a08da39dc6610fae198432e873a8eab0e6407780f10f111ce6076878e87330e6433087390ef11d467fb849a8e8f037439fc0cb01e51ce61cc865d0cc21ce439dc35b0fbd1ce61cc86610fad1bae236826b0d0e0f8c37546db88ce030c146828b07c607c439f439987321fcc1cc87e10cc61fec36d87ff0e621e12375c6ab0cfa1b4236dc3990cb61f821ccc73b0dd61cec3ab80f10cc61d543a380c30db60e643c9879909021d4435680990f2a11bc87b85ef0e721cba3abc73b0eae1d1c3c787e301860a34145876503e21f6404987c68eaf1cec3a3862501860a3414587e304d61d5c33b87658d521f5c24487788eaf1e3c2268481088210f43ea87d90eae2b9c3ad8cf30fb51d563a386250902030c146828b010e02b43aa874f0d5240140f8863508821d5e3c787d9046e1f5414c817700a60e9c21387bd0ba235b41258dba8eab02b43a3866301e21b6c3cc87519c7a159c3c842378fb208dc3ea47478c4a030c146828b088a093434686770d361d6c3548c950c6e17443a380ad0e9f27043f14747810e02b44e087cb0b321f4239fc7150da11cee32d87790cae196c3ef835b0fad0e663128287051a0a2c21e85d507311ce631280c30eda18d4222877506b61e42209c0c3051a0a2c20986b10d4a039403880d28dd711ac23687f48dcb14b434746db8f1e196c3ce43918baa10f41c846d1851a0a2404e83b88d9f11d48e6439b849e433a1cbc39708160e6a361c6c300ba016451f46c3973e016c4f146bf81aa3382359c5d121611a5601888be8d23079c3e2468191be0d2c475467b8062240a2e7c15b0452060c00785ce8327400c7fe81928c6b0a2c14686768c5f17d41db4623889e354c80880870eca1a0487e45418a82126a30dc1c90cf118360d580668bdb09d40e7920a8bd7153c2b042c5858a2f62118c0bb1d9502e61189026805300a488c40af815e02e476a448384d2402a01dc03b0905176e1c083f907a5175e20e921f1661008e0a980090299000e011803b0005173e0e690248b77061400b8330835309e40d4404b88ae012a2cfc43f1559164e0648fc28b1b08c455e4317837a26ba01ac3f9006909f613e83168ab709b483b4559888e2ac228ac4550bb5144e25a90e08287050c4b544f3845e186a278c5451aad13be0008df88437299c348411f8436047a271c4b30b75135606e847901f20d64267865f09a913760f585ce83bf09842ab80531a0e004c0ef44d986b213561b78aca899f10dc42b84cb86b22b32264c15b0d9d12fe1fa8072893f18a463d4495808a388a242c27d0489064e382819323f9120e28990b28877096c50b442384ee175a1cec5d10739103e6b381a5064d0f2e0fa824303e50ed623083f5073f10dc23d439d810e3c921c5c45f0c910da61f68116868b09647a4433788b2167a196c0dd01e50c7613a815b0366031c12e824503d6013409d43178afe193a189c313119e0d5c464431386d60da41a888e885bf049c83b42dd8c6a406475d42d186de0d6459d423b808e011449f41efa1ce218c436852d10dd023e047822d049e08ec0b9417f86de2b52047c15b05a20b7c16e82d104de056c12787c303de05fc0fc84bb06261d3c028874d0022023c29f85b323d21a4427783011095023e137824f03de0b440bf81f90c7a056c3e184bb011e405416e847902120c4c028874d009a174429185590cca125479b8a6d09e601946b385ef1c5611e41fa86230ea21d5480286e5217211ec22e88eb198633da189c17f03f212ec31e85150b521352084c1b3021206b216ec2d103de0b74189817f1c990c4e168815b05bf003c7fc42dd82b60b747fc800f05a10b76168805103de0b440bf81f90976174429182dd007e09bc04790150dc6) (q (ReplayFast.packedGroup 6 0xfc21e5c1cb07950fc61ac836f19d5066e1b78a4c8117022c07a820703b2066c264836506b233021e5c08f13e5066e103819303360f2c229900307e1114e6818b6c87970ed439390031ffa340c4e0872f013217bc3a98b5e8337081c1ac8a3a8327293c5d5892919d9022e103808b02cb00c45ff408b850a03d404583cb04d6026c21b816516160fd41da86850e5218540c9416594ae0fc204dcc4b15b22b5a045c20701360f2c13581650336312c21b83f50115066e136819b0496065c1da872710f22d7a0cbc26b0186189c681805902b21eec2f7819682cb0594575419b84d62d245d581591a0601640cd8c028117022c52e440186b233b21e5c45f149e274c4f983f5086e092c23d83990e52280c522900503ce36fc2e886f88327401437c416596920fd437689d28137041431383cb018609ac0c987c117562bac1da83f5086e092c3938dff1fa61a14039809b09a217c429481650a6a12340f286de832706ec0c98b4907e31c9c1da43cb93a606ec4ef41178aea045a143d1e90b9d08de12b810d03ce0f2a103c8bd040e20d411b8286851b154c2c04237917a0a3411b4399a2ee41341b4428d840e03ac41a4237846e0e62145c1cb0b1a029211bc28d07320a2c47282370696236211bc8ff102e08dc47e428b8cb222f211bc4790cd20a2c394869d200a325480888ab010e174411b43a5849e079c78f4399874a23ea103c8bd040e0e6447d83a50cb623e21d2c35711c90e6632c820791fe081c440892911c90d1e12781e70e5a0b9a146c65f1179078e0f381e2840f0a3444b41df82b6077c0e48206851b0d1c14688f901e222f2146c34711fe037423c80f907ea0a34455843303ce1f14477434791fe205c1cc88f9068e23f433088bc868f0d1c43488bd0cc623ec383875b1ffa4794472428d84d637fc342828d11550e7e06e80f4873303748c14347868e21421c8c1cb011d0d1e60e88aa85cf1aa43b6872f13820a362f780990ea50a2e222845f06d211ec47783db07e2088c465428781de23e2130c26d10f108de2cc889684430a749124105820a0884065826084430a1c200810508720a3414582e704421894060919f08ba08dc3fa82e704420d1c20086590e2d0d1e200810508720a34145862501821c048cf42e78caa08dc38a8400850f0fd420042378802117c0828439051a0a2c31380c107ea467a10bc2790bf2193a082c1050801064633f834682bb0574888410587ea041208bc159090504160828399032210041738237086e117c313828d05160e7c143919f086e085c23d8729200a18dc2e8870d022e03ac3bb836b0f4e0e941c887ac874b114c1c083a4822f021c08b86dd01d60dac3d687a713c20d943d44287850e10dc22f86eb08f50a1e3ec8627086e08dc22f828d0516467c23d82170e52401431b85d1050e1f544f087d306d61de211bc6270c8218c433b87af046e2bb233bc437073d135632f80f885cf0644200839905ce088407586db0cbe189c1cf86d106b21fc483d87bf0f9e2b6426a422184421002173c76508010a1e1b28778822f0a1c146843305ce045a209c38108a6177c0498d6300220ea20c8c399046e06442098399032219dc110c2210f0919de33b86550f0e0d643fa46778dfe1f8a1d2c3fb07490646200867703221edc07587e28cef10040c886770dba1de2380c45d0efd19de20086770f4a0dbc32c87b28cef03ac1ac87d6821709fc300810a880308dc39c439f851a0a2c0618461233d0e663ba8791046e0d643cb42898e020d1a0c8c4610321098611b80fa84430d643f9419181860a2c1468625086e19dc394839e820b1004110809903221e343c781050f3610dc22d828d051211ec393878b0e261dec3a94105820a19543ce4105873204120c8c19108020884130871b0fb11ac62e8902284c3027407586dd06b21eaa110c19108021ac41108289051a116c1dc867d0e5611ec21b82610db61d3c07587d88e9f03ac38dc7cd0d221f1a38bc36f06b21fc236dc7a50cbe1ddc1b787b28d631e3c144828d08b60ee433e872b08f60e6621b871684430a24146845b07721c6c35880c301c608841cc84370db51c5e3cd865f0f320d5c3c846db9382038436d874f0ffe1c5632f878706de1ff236dc7150db6016c32a87f28e2b1f8437fc6510fbe0d5c3eb46db8f0a1944368c78306ae1dfa200c2370f2e08dc200823708ce1b4438d86b10f021f9402d87ee832308dc36d81910f2e10063d8823701d61f72174c011002a0cda0c8c19108ca0e241d68237050e0a2421986ff05d2398c72e840105e21c5469c42e983221bfc219846507120eb411b82e90802002c38a8d4485d3064437f843308ca0a24174871588f60a1c14682890e4e1ca4389870d077202ac1c942e985d239ec17b8d3e85d30ba41768d448dff10cc2328627051a0a2c8cf46dd81d61dda130c7b501d61f820c8c6db046e0a34144828b04c21e5c3ce878908b61d5c0c885ef0e4e359c37f87130aca0ee404c832700ae0d1c3c8426184c21b7411b87150e2e1ec23bdc5ef1b051d963eb83590ef11d5e14682891b0641440c8471581d61c5239cc7c9046e00c43c047158e2a1c5e22d86eb022d1c5611b87dc8dd71ca438683908dbb08dc146828905161fdc3ff87b508b6045c39386ff0e260ee41db80990bde0c9c6b380570aca0d1c3f942618dba) (ReplayFast.packedGroup 6 0xef6447835111250cde02c8b7a85d30a8c158c05106610a3625c8506831308e40c4425d80a216ea017c02f1ba9077e2458894834b06941ab834b11b90696474836311a902fe315815b090900be39a847901f21b6c05f802f034a05946e741a58db602fc01787930e9e0c9c13f825d1ace0a345dc820d0416469c11c8aaa817f11e407c804d0db600bc193866f066e02fc338860d114102fe0d28066805f183436d8479005e0fd407c804d0e9e02fc0ef8007051a0f341e285b7243a0c0c00a89b50562231a146c5b11acd077e0098184817f1d3c02680bf013e2ee205fc119165d00be23c80f90c1a0fd404c86db08e618ac063847904fe17dc04385fd080e0f141de83c31ace19b422c83bf245e077c2bc828d1b3a0ba42c4854d060200bc05f86990e5614a20efc30f03be408c2f485888bfb17dc36d860d08f20c4c2fe8007002a0bfa2fec4730c56031c1e483cd0566359c3368459086248bc2c481df061d17de0268479066e19b2294c47b08ba22e224fc25d0c89103e1b7836b1955069607380c704fe056c24f847304ba14a40d2840f169e47e2146c04d04ba031c13f815b0f8618ac2c98459066e17dc3c3828d1acd17de2fb85fd0a86397c3c38e1a8f2718045dc4791821a075c7fc460d88f203e436d879108e62ee45a786011672027c306820c8f2315e437f474f8a7e15240c785a91acd1b6e36d874f0f111e3e443892911d51e3622e88ec8f17105c8464789916e0d2c45c478784722ba23c2c1e7042115162aa854509351e0e21b843311e91e060ad81c903011dfe21990ca8ef70d641b28c32872b17541ca477986de0d641b28cc48eef0acc27e82fc8db71b6c0268a310f711dd61348b648ed70dac1ac8cae8ecb0d641b28cc8805700ac21846db8db61d3e23c874f0cd11d5e0338b388e9f341c2ab805324391d261b5835906ca327a3a1d06f22d640f239dc04d0e73043c0c2473386b228e2370c4330dc11bfe1ac836518d11b8621a8cce8db72f0c1a78bc48da311e42a980f487e3066c04d865f0cc20fc22a9c09b0aa6197c0cd4553833603c41f8c3f1040d14a60ad86be87e30fc42a98d0e8337026c0cd865d0a5119de14c83ff05fd066e0cd8c8c8aa70d6c67445438aa6150c24d467183ce410a305c2030b96182a246c4a7091a44ea284c69d1ff5064e284857a813705fc648817f0e72293c3388d170136064a338c65b011515de2bb87490849162e31690888a7714ec246c7430849041668a8e4919d5000e0828002884b04143704401820a12321e5c1050ce105fe04584010da2198c04587330b1603bc32d817f149a300468a824f18921094173417f8cb603bc1038b87079605fc4e943cb83960f2c54886da82ff2e1c0bf87311695162e33b82070e66022c07780690cb6162c55f873b0e021bfc3a7473b957e162c3ab86ff8dfe1cec3548481200a3d5c30f90108eaf29341b68a228e9f3fac522473b8e0a2eb48528cee8cef022c33182070e66022c39d80ef0e9e196c3b28a9104d619dc732817e8e77081c399808b0eae1dac39d80ef0e9d1cee681907b0d521cec668476b840e1ccc045865b0ecb345452a8cd48eaf2ea452a8b908e9f293452a8a2e8e67022c33189a70116081c39c891b132e1cc4399473981de022a399c65b13511b46200808b040e25e43688feb190631e41aa870118bd1c6e2a7805109411c061ff82228803022c07884008dff016402d8b9a8803100404585290da21bfc63c8701040e285432b8c9304d631e46b486a9200a132458b824b22ee320c1ff8299153a141438bc03706091c06103835518bd1bfe2948401011628545bf8c791252195c64946dd85fa13ac6b846d1840e31b41a78c788a53323c103835b18f11006076808b8116100464644c9839a1322200c08b0337081c1ac8c7882cb07340ad8a788117022c0b2820681171bfc045417f8dba265a045c6d10802022c103870101d605fc0e5819a82ff05fc29447018da2100404580eb03a6066c1034677972a15ec595419b886e1c041ac8cef0cee117c1fa8251033519de33b8cee8e2b117c2fc470186b2265a368c6d10dff19641f882068ddb1a74802855f192a4044347803f010e17442918335210e1bae14c84051fe51b766758b87166d1b46200808b040e1b443324425934e109462446d181d61b441ac8cee8da30d641b286d1132e2e6c1fa810504d209340b1845f0b2210dc865847b1fa601cc39485730ade401431b84a70b7a44ec3a087ed0ce11b464cb867788be2cdc2fcc3f5209d14a61b78b4682ff05fc22f89a9170e3452045c08b01f113363b5863688a7041412587270e523ff480291fd0e5e42c431c85bd09a2129c29487328337275485d417f86de269c6f384870946413c1b585d10a4633441ed83ed196a369467e408b840e0594045820708a6066c2fc86d10cee0a140bf836f086e0fd46248127099a015c35380991c82300236dc08f18091b46526836f040d19fe09384cd00ae2b6a0cdc453040e17e40cd83b50e4e400c0b6836f175119de1b78d148bf30dbc689445381ea022c2fc867708a61964230843703a60ed46268729200a301404781e71696092c85883990ba236fc68046778cb2345a2fcc08b0802114c2fc8659175917e621b82070b9f0164133858d87ea2972229c65914a1100620082068117081c0b282070116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150e0ad861a85bf09d416f417988d205e210dc1d104350516124814489e300bc43144858eca17da1aec6ff0f11020e1fa8fd28007020c001428784ae1422116cb530a5a2d520e5c8e910fa15a447641a383462e040e08ae4834706fc0dd8b18826b15a463e40db91aa14dc432408f963a480463a406b82b601aa017c02f011e04d406d805180a217aa06dc02f011e196409a81cb08f2068c06d822d00ca072c0d1826f04a2056c2c584f0845b09bc128815b0b16150a06dc0db114a0d2c45341a38036068c116408f805e04d40e5808f01b6061e242889282a7201c49488128273222441e805f11d904d609a8153005e061c32c813901b611e414381e70f8a03d2143c875116620a449488a6826b1d5c06d802f01d618fc1fa8251030e076432f865902a617942b18fd306ba0434143813509f61d0a143c2870295179631f890b103e23b422e847b0e521426802850882a7036c0c3802f0cb2054c44f882710e61036494889282a71d5c0a9435d908215d4426415382a6036c421415381b600bc0c381390cb211d4075889f0ac618fc1c081d908f20fd434285ef06ba0fec282879302a60f4a1aec02f030e076406d87b5021e00140c2854f06b90a1e002810f0f0e16cc0c241538e9e0a1c0a943cf89c20f3a0efc575112504e609c80db0d6e179401781870cbe036c09c80eb1ca104e60ef802f030e076423c80f502721d342d98e8301aa17f209cc47903be03d40c3802f03b204e42d9873a8273036c01781870cbe1e0c1fa81df0d6e227c864879b0bde124c23c828104a219cc203806911161ec420687b7027119ce3a58fe283bf00bc0c386b701b6197c0ec825108f203ac0ef85b30a0a101c35f8e830ce605ca0efc0eb0cbe076423c878b080e37cc1fa8783113e124c0ef809721923de430b879ba1960184443478b81d6197c0ec86bf0e9b04343a1ca6d000e2a9c3a646bf87ea124c0ef809721923dd235bc1870cb200ba2f2c841109a21644948820830f061c06d885506ae2132284d1d10a11158e134887489bb15a42b14287a0c239120c3c5e5006e0a1c0c3802f03aa11e426e878b0cc9061e2f280370bca061c01745e581b60c4a167c90906c62382143c0db034907b67a580751dd50446136858a80d70a1c035824481b707b401780db08f20444167858380a215822a1c26f0396094484f87b102750c760e5831c89e3027c278855523d2150a2aac12d0aa913c60e5815b04a21eaa0f6c02f01b6072c04787ae822300bc06d847908e617940888b4f0c02160c13781cb02b6094459187490b1603d42a28d3a8223179401780db0396056c1288479022203d435f8d06822300bc12884791646036c0ad826f0396023c0f685e50cb2396435b80e70e8624b46cc811109e11d0e239864d07b20f4c3a182f105de1e9426c46b784de072c0ad825100a21e6c35b47499672027c0d5820c8bcb00bc32c8778859f153c16741a38a46068a143c1eb025a0a1a06dc74900d200bc07585e501b60d641b284d912562adc32f8acd1fd60f1456244df8566137c1ea4799882a43fa3a4c74901b60d641b28ab70a9e00bc142805105ba00240c2474981b6136239ac007001207e2378c473169d060612081808c0f0e1419045e581b617361ac836b1551150e2a186648aab180c106440d821e1bc2174c3d507a213ec1c2860681b7019c3a48037005e07543cc872b01b611e439a87990e92036c017844f070207541288007021e0ba42e682a30752155c2aa8aa72072179424b840c8f5b0e041d1479981b611e43cc873596721cd407a479981b611e401787490ef21d3c1fd87ac8e9f00dc14081d507021cd4087800501ea06142d9874e8747002c00383a28e9300bc3a481d50f311d2601784790e9207543dc4749805e061c3a447b583aa043c3788eab02951e2e0ea8557174913762398b4f021e2e948729122830f07540878186851b0e1426e41878de2052c27e813481b700bc23c80db030e075420380510f690626837828c830f036c017828103aa094423c84070ef21964282877b0f6e1ef43c587b1027217ec30191e9030e2ebc2dc4139841a082c09c81888f7b0bc43dcc7b105b91ede1e180370f173d3437840db805e1edc06d81d50e57153c5d240db81b611e43d8877a81b700bc0ea82dd006e00bc0ea82dd0f6e094423c87ad167203d4395800701b6105c20a878b225e0f42395c2dd000e036c087873b082e10542d9878721c61caa3dbc77900a2103c01781d50f6b00dc16e47b386b20dbc5f947b196723eaa146c28d09c2054a26ec5fb09b90a360a9828d02951ebe1ac836517c11eb61b2836b18491eae09f85608db71eac02c86da8f57290c02e89e48f530dbc66d47a7a0f20f3a3d2c10f02a908c66cd80bd04611e8e24791948f433bac05a8ed48f3f039c07a479d847205ca3cdc10f0f011e6602882dc8f2f44140c24795821a36c4810479381ea039c67a474f88ea03a43a78787821e05323a7c47521b61cae83783ce88533db40568f8083db10a40f682448db7016c5d1469986b22daa1d7c3af06d10cde34c833714211a6602d805d13b519be17e800b0605191620b8d268c1b14b440d45fd84ae34b22fbc8e1069623b2278c64d09e117a62a28d788a530dbc1b2899088ab115472f44f189e2063a242c35711350f164f082430d910efe40783511025) (ReplayFast.packedGroup 6 0x1286598921111bd066607b91830ab617ac0cc862921aa1c9c3948ffd0d3a197c63a8973182a38bc0f38b790b262c4490888b6833317ac86a87270e523ff434e9005033231d44b98c731c5e157c3478b79007e148c2508b11172a22da0ccc3e7049e175c4ca89930bea01844b185d10331175e86a8729200a1a743938ffd07ce175c66f8c952022021c2e885991879175e802869d23a638bc10980d101a6021c01f867f172e0e442eb88de8cff01cc80885230ba216645b484a1160e2e5445245eb8bd6197c5e145eba1aa1c9c3948ffd0d3a40144aa8bed17d638bc1268bc301a62fac5ad803f0d1e148c2b08af5172a22422adc0f701b6335463680db01ee263c22f83f508f630d45f2872903ce093c396865f19a513a638991ee8347068c650443581b6026a0bac25f03ce386c0ba41c5838a1624274855a86cb0134518436384a204648cd42cf84a204648ac41079b62285a07bc36501ee0b3c06d8107040e0f9c1b186510bd50d8e21a820708b60d8a06cc1e701b1041e16780f7020d1836139867e86c711ec39490050ef1041e06d82070caa10d422d83e708f61ca480286590db503de07b81071142036c1b180eb086a081c306839110e91836242882886c70b3c32a80db059e196421a820707ce116c23d8729200a202c45886e5115d041e44680f7059e19641b188ae81ef0b3c31584790dfe079c08383910dc6164c06380f6820f1bfc33881071ba905d60f382791f7a1b9a083c6ff0ce20b3c37f86810caa0b3c12b8659086a0f9c22d847b0e5240140f3862b0f021e6c50b810703aa05d40fa85d110ae1cb43068632820f095c167862b03ce10d41f3845b08f61ca432c87810f36285c3ce9005020e207440d852d0c66382c4014107886a0f9c22d847b0e521c3434e872704ae142408388f510ae043437385e10f2d1e6e73988008f0310d4242836311091bfe167843501b61e0437f888d0c560c74103805708b60f9c23d872720061f9407588268f03036c37f8207111a10d40758827090a21ca37fc2cf01b6081c4468655086a116c1f3847b0e524014404889d0dca196444d410781820dec7bf859f011a041a35fc1e7021a07cc5d886e68d03036c1034309821a1e02167c2cf06120d94462434b824e06da184c3650696036c167819b244e10d431383e708f61c9c7fe88a1111a1a4445d91d306f6087c8cf8309117117ae1b188c08727159c45c434b9baa0b3e1a58365059e17ac06d83930aa60f9c22d843508f61ca4802865f0d7d17ae1b2843501b60e4c2a9889f01d61a021c9c36501b6207c103817b0e521a7439e85eb10e1041e1c98219020d17ae06d82070bd60b3a340c83d090a0e4444445eb903e05ec394889f03b2197c128881f0a12242a1a5c34b06ca03ac06d84350aa61e1c2f5865f0f3517ae1b2843508be036c2a983e708f61ca480287870dfe036c2a983e7086a1e1c2a9843508be11ec07587271ffa209c717839110490d2e340878b07ce117c21a847b0e521a741a583650bd51ede390881c8d031e2c340836306ca206c0bd87271ffa226c1c88e2f11091a0632f878b07ce117c21a847b0e520d941a5881305a61a023dac1e700c2174437389228f17036c1f8478784d616ba3bdc3eb09e317d4865448584ce16ba229c5671c79036e06d835c874b092c8bb8bc30d2231aa06dc0db034906f61da904d0315036e06d86590909036e1d280eb0cbe06f41d2877b01b613c47098786837b197c01781bd0b22036c0c6878b08a6384a3c5c1bd01b6074c017878b074a16440c6878708a70d6422943a58cb21214017845f0cb2036c3da863f07491ed61ac8b290bf2262a3c5cb31139a1ed41da47898ba21e223c3c78b11bd0e961d2878688a7331c51587eb165210dc22983b48f6b1c9c52b89cc8e9318043a486f08f630de434647af81922ce404f87ab8736069c2c747a58e5a29ba204c1d10afa102229bc9d70a6e296233fc1cf0cfd1e6e1b188388db70d8c36d4779a062230a38ec0070e3919e609390c50cf101ae000806a8e77063c13e46a38a6e347a2fec0c10d464842294c69d0db106f606d81bd10f60d645c741bd8bfa036c1ae873b0ef214a427888dd01d605640de882f123a2352294c4390a5218fa39dc35d01b617f43cd843706b21cea3cdc4391c26204432a80eb11c220bc49488d48f2703ac51a478988be0e644ff8a2d0f1227b23c5c24b08be0fd41cc847b114a235c39490050df217444488789812616623c3c65f11bd1e0e2f78765813e1d4a1d2c3f511c2204422f88a508f60e9444845fd8bfa06923a7c24b073117f61ae80db0e9e1d941ac85fc8ecb1964470474f8e9e036c1ae876514560d64417476587ea09a422f802f1fa615d446a8b29209e03ac4c5474f81b60d740d282670e9e17f402f858c8e9f099c49488d500b216323a1c56901051cee32f8cc68bfb196466444bf8aea020a06dc1a506ba036c1b2834b0cb223b206dc73b02c60d941a585fd11d6036c12584be8e770d941a5802f10c91bfe0758d9e8db7241c390886c8d7f242c39088708d6f117422f8a42881f103c187411d8bc2025408e461b8a5a14c44ec45fd86ba17de32f81a48bd7204c39e8864847708ec40f804910e1103e28f824482731b6c09c4313881e0c4a0d2c779034905fe318817e8bcb08e43e2439b84da0e6a2b1c02f07e1)) (q (ReplayFast.packedGroup 6 0x230c1fa843704d23f4c2ba83ec884b00bc1ac8c7f07db117c1e5cb13182e092c348839918ed0e2e04d83f509e210dc2198c210d2232221bec80d06b225d2185c0c5020723141ac8c80818b0314075806d020600bc18541038206026a0b7c5f502de432a185c30b1c921db48028359103a20141df824b0df245dc2e889e110290c2e1fa899d086e432c3c18964820709a4081857506b218fc041410384d2040c86a816f886e2672081cb930e4d031608180c4828b458c0d2410381d60d6440f40c581d6267a044c42d06f90106020808908720d640628269097d0316462865f06ae2422044c3590112242c462845d049a10e41fa847b0e521a748028c950c6e021c2e885991165022613485750872020a020c061087214ec344845f0082197c45c83f5209e432c58985f50ac50106344831108f201041f385630116022406288eb07da0fcc47183c5119103160ac824904d2117c31385910872487c02181bb0bfa1a6c350814502063ff43658647071605bc26885c10ade12ac1e587410a72184c6f34089967a0fb41f9868b16690106134845f0c4e164421c80c11fa6432c23d856f0ae61ca434e90050db6158c246877d11d621941268073075e157c64a86370a6a010404485bd08021094062830b233d123622f843908f61ca4802869d0196413c2f5824d0c6e16f424646db887213c2246c45f087211ec39490051fa6189c060824d00e618dc112848c8d1323b4640865f19f61a9c1f386888d4f197c67d88ed08f2022c1b58caf078a3fac6734689849e116c0bd904f0e522cfc0ec85088a7714ec1fa826908be10e47e9847b0d12117c21c8fd3209e072a345c3c516411a262b4872716763ff471785628a7723b41b78cf88a53026c22d8cff0d12413c394852911e9129e253853a8d0f117c1d740cd84b60332340c45f08ba267a2f4c5e9093519fe1ac8b5c819b177c066866a8cf30dbc1ac8b9e8ceb08e412b872d154e043453d467188be1e32306c5f50d0917de1b78359133517ae59e921f1339175e4d98b55243e242a2d7c35711d9164e2a78f5c8abb148c6fd455ba18e128616a82e105c63bca24cc499017602f476844999ee602dc78240af9b0e02bc7af80b31d951156046843f20e10d0613590031ffa1c144e08057013242747438340886b027471e440b8bbe27821d2c15f207d085e24c8216872b0a8c198435d8aa211521a0c2750cf1042611c81e902110c7613c90770ebe193a080c10102061b7a184c1bf0905090e23285f523de412c8bb421f8ace1a0a0d2c37b0729066634591d2831711b406186270f621d1209bc24d026d05d608690210f2a090c553412b87c22d1208cc12b245103de04c85da819f095c184406d86ba17dc03680f7182a033c075847901b6022c08c806d01ee38ac86a8729200a1a741f3845b1876258c452904f0abe32543479011160e00fc04385230ba235fc54740cf88f2036c045806d01ee033c1f38c3b13fe229421b86a700b630ca08cc0f700da2eea067c09d13fd01b606780f700da04640f380df152d046610f806d80da03ac067406da322018432a806100da033c12c80c71bd605d407b8435023228d45198db921aa1ca43869005031627342f28a2d0d7e26f208cc17501ee0184067806d086a0464338872720061a1c109845b018e09646f585e503320dbc46f81bd10c5066666d83991995046686a84370f52384a036d1910bee033c03080f701b606640368db701b603dc03080cf0332046403689ed21aa1c9c80180f718d22dbc45b411998da01b604d806d086e0462036d0d50e524014393900308b618ac4f685af090a1f94109805700da2e5c3068ac080db18e4036831d16b5066607b8bc302eb196403041199c260d6466340cf80c203dc06d80cf2306046432a8973033205ec394869d0872194432a862b04b6285c0f381751622092436c80d118d6021c22885df0a3239bc2ae41758caa032413c8175152d066632a819a8233033c07b85f71785033e6ea8e2b00c203dc06d809b21aa1ca43869005033206940678993031624dc16783630ba2021c80f80951319033e2c8824f03ce1c3434e872d0942093c08c82cf06c61744043901f019e333401f85e1050a1e5a0d2c1e7034a19644c841a5849e1cb432c8cda8333018471580db01ee026c86a8729200a1a744aa8beb0abe1a3c01f85230cb201b454181d50e71018603081a482cb177c529406181ee05940cc8061086e337c3708c3d01b22fb20b2c19900c205940758ec50332059407580f7182a06640b286910ab5087e07b8bc282cb06640b280db01ee154c32f86ad141d059607b8061086e31cc030843701ee0664205879301b603dc66983e7013a09ac2fa867480c303dc0b28c750cbe01820b2c19900c2117c31380f701b60e942a983e721aa1c9c7fe871302ca03ac60a80d90bea474c38f8c6b043e0dec8cf8d83068231a21d2c0f701b60e942adc0f701d62f0a1d2c55302cb1e1c32f8a0e80c303dc0308c7519be03dc5f6819901d6036c07b8cd521aa1ca4802845b146e30f42d781e704260e6431b8dc3199d01860cc855b01ee036c2a983e721aa1e1c39387291ffa401403080eb18e630541d28e2f162205945bc4061941e28d48e985f504261e24030455b81b603dc2a98787178603ac4f6419981ee066421c8e2b0cbe25ca274c4e90d35) (ReplayFast.packedGroup 6 0x6f632f865904e2173a07ec1cb037a03f20e5c47901ea104c0de81cb08660b1c1ab88e320f6339a0e5c3f504ce368c52e805f0272072c30841bd81b611e407a84590caa00bc18b843704ce06f41b1858c837b0dbc1ab81bd10c90c5e017826708c20ef407290030e4e0da46848ce5062e2d0a1b2cff109350716066808b00820714045804101b6197c32c83a9005e100412584370d6e0fd423d87270e523ff480290b1073217441b289e1091a20c41b58a1e891b392441e8355145110064118359139d079604980f4838b460c0f280fd005e07144e381e501b6100422cc0930d920c4a200c40108b228fc1b7883088b3092c22e835707322922200ca5906ae29020f2c413080210cc0f2440194920dbc41941e587ea195435b847b0e4e3ff40f28a3f09ba290a0f2ce4906ae296a042c1590c4a099c23080c308f637fc3428fd300e61c9c2f985f10ade14d436f8401010a0792212c8eb1252242a138c437086609c44948d0c877b017c02c88ea875329041ac883a86cb1ccc41943638d86017c47442c799c624a46854271886e10cc6724261858e20e41ab88308117022c0c7c041031d07661308726831f063c03641c5818e18ac0e286f0831f11e40b7c57901e90336020919081130cdc43b40418112010433c80c5910a0d5c43e4089811219640b74089808205bc0448041011719fc439408980c2032423c865f031e022c22d8089110e2edc1f38b7301d6253c21c817b209e03343948aef04261a742a781d901a213cc04386750735022621b84790cbe063c04580eb21aa1ca4044854f03b2419c1f389510bea1ed44a04089886e435439490050d3a0f9c22d8089192a404404385d10b3221d48278ae281130f9c1278271019224c44038951018a092c03989410a46079c0448d6d06d625120c7c65f04e2032423a802f01d6063c4438bb7129e1c5457740c5926225444a4824b0189063e017824f06ca063c1e2801f0c7636541cd869910e9063e0c7835906c50d96340893112a2092c1fa839900e625044a4852303ce113c1c08089086235b400f436390fe1a1c444418f928e1a243438b9882df010443b835916f5020e24b8a3c80830104041816f031e0d8c31f888d101201b432a889d0ac6116c86a83af0e52225434e9005192a157c808868f010e00fc2e88523066a0a6413f436380820d943d9416f810601040b7888d0cb2061a0b7c36300da010404184791baa19541b2816f0116116c1b783bc82df0ea40b7835712ad0d9604183630b5505be1ac8bf51fd60d941b583c517a50536075814c81070104041818f0ac605bc44f863f0ef505be0c7856302de10941b78c0e884b09a41b7842512b505be0c78563005e11e4030816f179e257c32f817b18221ca47f586ed17f905be134845906b209a41f3865f084a05ba22cc953084b10e406643bd95fa17e44ad41df81d62232041c04106c60ef444f863f04d2077c04143bd877a0fb61ac8bf6877b117c1ac83bc879725748278afe877b255c2fc8af687530d645f9438ba1624044499436597de0d6444a43638082063e075818e84ff0ef41b5835917a5063e446814d86b22f120a2c427029904562748f7e81b3045471940418082036432a8659050a0514075824f08ee09fc31580c900da063c0f3821706c6071470d8d670bfe00342f4418f9d6a42d42b184cf21aa1ca449285091525053622786eb0751051603684770caa03ac127827f0c5603240a685ef0cb20e2c31f8145089e063c1f883f508b64354393871306ca079c044843106f20f2c1dd414581d618fc32c836502160fc486a8145079702646e7438b8cb21954075838b0796063e23b862b019218ec186818f0bc2278418943e591d63fac47143dd8bc21dc20a6c65501d618ac0648d670cb20a140e2814d06c907160e2851d073505360a683cb87e2116c1f382d185a2413c2fb414d9d6a13640a6838b86de0e1a0a6cd6708ee09fc31580c90c760c342c481130a9a05321c3c3590bee0df66718feb19ed0d964578357114d051639387290e2640141ee881511e6219c38388f481b3010423c80fb028a03641b2866c81b311e407d814501b20df41ab88c086fb11e407d835901b3051423c866d08b2096423b827f0c560324036837d182e079c10b80d901120e1a1bec10b182d0516328847901f60df41c581450796164c03643cb88b619441ac88c310be092c1cc88bb0d2222821c5c45b18fe0f941e5437d88f203ec328808b0af2036a0a2c37d07160f9c22d847901f619441f688c300da10dc6838d2508f6021c0a288ba87db194423c80fb07160df41ac83e587ce116c63f806d086e341c692847b010e051463b437d87160f9c22d8a9908f203ec328837d0d223a5c23d8729200a357a1c5c4790ca2022c0858a9906fb0d6445041358aea04d20bcc5f51835040e0bc83b6819b0f9430640c588be0e62020c041019a031408180eb103e197c1b789b082070314066865f04d2040c1be863f0e86206a1bec65f0bed040e07580cd819a040a185c56b19010336062847900da03341fa830b03360df445d85f50efd0df6134835918ee17d42198684861711e403680cd061622ec2198269097e22e2185c02f07ea0d64134845f162631dc0ac81bb08660da486587270bde305c366827703ce2ce404f8057203a0842062c0c506160df41c5802f084a))) (q (q (ReplayFast.packedGroup 6 0x692193c43f1c1d0c5e23292068613022c5b042e9855213da168c2d11b5205ac78e42d19f4e131c7dd427183a20d0211dc35b18d108b62978cde843745dc4fc421184d6099c5c2420584f208420fed0a7066218f420c41f5847623820c3c7b3030d07b62b48308839f20241ac8956832f17d45054171a32e1482000c00102e105ce0dd819682df08b4599416583ce1bca0afc47909a90516096878480330064036413984921a5c8564133891e12441ae401988f200640b74001800207d2094c15b0f2214fc10d411d859a3f5207ed00d03d9036e20b91da80df001439b402f8226403a00cc01900d900760af81b2803311e400e818f01b601bc094869108f203ec037812903ce00740c7802f075a09ec0648479049e26ac38e811d080a03f414c80e70f5602540b980010031047612781e7012a0a8c0b9910e81fb10140f3811d1b5e176424d812d01f904a6037801d031e00bc1d6847902660df413d86590c12385c04a811d0226299455381af025248c41b241338af211e407d806f089e00740c7871b005e0eb413d86590c12385c04a82a3023a04cc8878005244a0ba2099c3ad08f2101409c85b3026504e61d68479080a0f6c0c78a650cbe16e4291813920c60c0439a85d108b6133c23d8729200a211431984ca82730f6c127845b035e08e46d784cf0ba211ec3949005108a18cc09c896c826713e43a840fd836216a453283dd1b8d01be00e818f08f201bc06dc1d306f901be2bc806f01ce063c01783ad019211e407d80db03ce1eac86f86c11509036e0c7806f08f203ec00e865f0cb2093c017871b04f60324209813301b6069c09487c3246216e47f88c6e81b7116c1d683f5134611ec1d48729031e06bc11c835901fa1cb406d41338b5a04260d5802280df15e423c801d031e01bc0e980fa80df00740c7871b005e0eb413d847901f6093c32c806f01d21054210813303ce042486f4133875a116c23c80fb0cbe04cc1fa89a308f60d641d4413387ea268c23d8729200a1a7407e8425007e0ccc291868f01b50426542812d229236ba037c01d08f203ec32f818f0e3600bc22d83ad07ea268c23d8729200a11e407d824f080602940f3871d02e636bc03785d101fa404406dc52910dd0346124843901a1007600e806c81033ee404085970b363f7a040cfe70b423f8200ec01d08f20df200ec285049e11e400e802f075a063c13d80c90266020404a811303fa047455381f30bb2177c33281cf0b02182c6b3408181d604241fa84790102063c07583910192007406d87ab04e104ce0c7808101b6032423c801d0f560594075824f005e09ec1c881450caa04cc08e8205039e0d440bd41cf847207a42c081ae828b02040c780c908f2007406d87ab02ca0a8c04a844f005e0eb433285df028a1dc419740db81ce020623c80db039e0c9c33280810bbe07f20e7c0db031e00bc1d680a5039e093c0f38ad1024e06c48168dae82cb063c075839105a2042632a831681b70204127818f04f611e406d83270cca0a140b284510a2a042206dc18f0102093c064847901b6079c0b286651bd606a41428e391acd0d4639482050e5a04e442b4205925e0d5c49541398d3a0812040c02f075a063c23c8139064e1994040818f027203ac193839105a104e60c78391049e036c0f381731b5e107c1988015002e466a06dc02f075a0292040c1e721be1d4c529812d229100be1cc83870396036c040840b0732113c1c3865f005e03ac32c809506c60a8c82e83db0ba20d44338863f077e11ec3949005202204e4475435186d60d643b58b210d8a260a174c4790b9a0f92102d21f0f4902061c3818f01b60e6423a81d30cb211e4216808101ce08141a88407077a41e41744351831e0e641c3842d03a6141401b84008103063c1cc838701b610b401780eb0cb22ce420d835906a2228c2828081006e48b2040c27b01020f0c14e8505006e0c02216c18f073200bc1c380db0cbe03ac32c8205082510962af90ad10dd106e1fa865f13460ea423d845f0d4e1a02209c3f51346104c22e835901fa213c1d7885688270ea435a8ace840b197c12781e70eca027c3d785550bf6364c20d842d246208121f2d0eb10910e1e3c583f107320f941c3840b06250e1e0758317862e0e1c48388f31fd6206a099c1ab1caa04ca205c3fb06c50f961cc856307c90ef61de906f00451006089815487cb0c4c0c786290f5e1954075840b05a30fd4138c27108be0b4431f847b07520d5c45743bd88ea0f441ea83852092008a1d4c7290d3a30fc4b286d916110e6623c819b01b60df62bc80fa86c70e044d2431786ae0dbc1f2881284e309c448482c786b233e2138c36f0b5d07962ee8ed883b319940f381648397197c04d40858082021436841c58e7a1eda07ec81d01fa20520dec9b11252266a07ec74f1009021604281c4819b0df44cd4085819a022c020808501f904e61a888d0810b010404586590cbe02140de8425086e0fd4133846114ba11ec0e581d9027106f606d865f005e11846d086a90d3a06f421b836b04e224a465f81e50bad09c62f58cad03cb024c36441bd88c23684354900501b6197c01784791b460d641b583db03ca0e043649153195a1acc59040858116196432f802f04e206f404284248397099c52e805f114d0216045826700820fd452e805f027221943be824b0109) (ReplayFast.packedGroup 6 0x8fe020830b1709057611f815c839f30e40e78c7101de28cc2008cdb02fa0fd466e834707f510060e7866118e10fee078899087cf45dc2ea87610e1e0c9a1edc2570d7d0d5e460835707b620e21abc8c107f624241f380f1103619841ab43fb9182196c1f343db81de0f9a1abc641120e0f9c333835711e603dc356820686af09348bb817d200a0b9c457417982f20d5c64943399902474c63c42e986720ee2116c5f5062e1c648144003818214b4001422985d208a448780ef126908a617489350452196c49f4229845224f44028731127108a606e80f30cc60ba20f7c3590e62061a0f2c1e51ec602dc76d41e5816202b4767416f83ca02f405d8ec882db15840f7816d0cc2196c114816f07b614c411643db8d463372114c56502da03c402b80ef04521b4c30d8917139a2e1c51a42298da614dc51941ef83de19841ed83350a620f9a0b6ccc304520d3c0e7406d80da05b21bbc03100e60ed4847826681cb00c4039829504cd038e29682948007093437282951c461d6c801810101c6000c072436985b20dda162c62904b6285c23880c90896146428f8fdd08a245820a2c2750c0605120bec17d13ee0da40778bca82fb2f2c1b4817d0cb6303a00cc01905890dde00c837687eb006482d43f3803222b21f6c01911050f9e00c890087cb006468c43db8032236a1bac01906e90f2e00c8bbc877f006461543bd803231421dac01911e10ebe00c8a46875b006464243a9803227d21d3c019106d0e6600c8c608717006457d437180322f9a1b7c01911310dae00c8bf886d300646034365803230221acc01918150cd600c886a8627006454342e9803224ea163c019130909fe00c895884cf006440c42618032214a129c01906e108a600c8cf08437006447342058032240a0efc0191295073e00c8cd68393006468e4195803224120c8c019197105f60c8895b032a05f400c8661180d06565f98c010bea2a242958b6315b22efa0c8c019180e03c45e5417d8032303460380f71fd62fea07bc26b08da0e743b686a90e5e038c2f780f6827f0934404410f87fe0e9a042c543176602140e4813f032208a40878185024e1e8c83986bb2152081209fcbb30b52072439c8085810a05f40e48127000a052a042c1c902b6065409f801b8a46152400d8084832b07245d9812702b60014555810f22d212cc0a7419182b6314c81240e1832203820c7ca65232e06ca097c12f0c2a04820c3c01917e1060e0ca89c682ff05fc339874b0c323fba0bfc5d10c2a1d2c30f8fe482f7156c25082e505b23f320b6c0191791057e00c8a9e829b34ac24d4135869e3162082ca0f069e2842068c3e10eba0692039c0190cf500c600c803080db006434a40618bea22ca02cc52f0a5a2c42028c3e10349010609a8058803300640af845f02da01042fc818300e605fc0b6815f08be0ebc03680610082014457c83c501a101ce0b6815f08be060c1d7806d00c20104126805107ce05ec82780730e522be4291869d0abe00fc6e380d186d62bca020c16d03060934318843902be117c028810500da216c03083af112a01040bf83c5111e0fcc23d80730e52148c34e9005084a03441c5803f010e17441518334808305b40af845f03060ebc44a806d00c2014442d824d0c6210e40c38041029a074c08283ad07ce05ec03987290a461a748028893084a0344307838b007e021c2e88dc7066a223c15b801705d1060e0af845f00a205340c381050306197c1fa83ca830705340c3865f113905b608281ce82bf01b41f6889e80a305340c3804100da0144030412d82b60944088812d0a8a160a0a6cdd5020b057c08280190299057e082801903bd041600c815f020a0d644f7415f82da0414020806d00c20ef426480190306057c21b878706b2154c57b824b04fe0fec1d484cc8307006403683ed020905b6020806d00c20ef4264801902da27a44fd89f1138a197c22f836913f21ca41259005043505b6082804100da01841de84c9003211840af835917de1d3c57b415f877a041400c91910cbe0d645fa410580da0ef423c908301f20064036806104a6057c082889482bf0064020806d00c2132442d865f0e9e2272082c4570122485a045c6ad105502160ad82750b162994035c1cd02b609d42c58365025a01ac8f4818280b32e042b38b7a8083010402c808506b2063c4f7408580b2063c413405981160414042815f02da400c3938059076a05b4801872704c224a45fa4261876a01b41ac8cfa82bf1034036889e820b006402c810502da1abc3b990d902da400c393801900da0ed4608410580b20e62062c4d10aed01660af82610032022c13380c502da1abc3b982c720f60dbc1ac8059077e0fd42b1806d08f201a459d8105062606ec1fd91291e95099e062816d0d5e1dcc163826723a50efe2198ce286df173c06242c7818a01b4163836f018b0314206806d121216bc036c019077e0f941ed804108ee0fd43288bcd086e01b45e2845d08f61ca4802857f0802179c31c85231a6a2ee46ad8a7f0a02353a200c3bf008201b41f28479099203ea1f2c019077e2f2c1df836f11190f760278dc687b746441dfc659077b00640c343a9a09a0ed21ccc827113a10dc24243879b962c421bec1590bf90d960e6903c86bb08a485143578bea308a185c13506150d463ba8c22868309d490441a5887a)) (q (ReplayFast.packedGroup 6 0x792088c111023904de8c08fad0579042623b906504f9003e0078109022303bc5454109823a003e10d801903a214142dc857d001e042423a821b003214140e880c9009e044c22483fd05fa0a6c1918111014b389c66c400f83a2086c00c85050b7204dc238850503a209ec05280e903560014007814e84c313dc1308f1b02d23cba130c16702d63e9212ac6072461086e09b80ef11420d5460b4137826e01b20f2c6690c6207920d4c0170309065607680eb00d906460778136827316b40d8413781d6044a098c5b3066104760398031062503d6181811d00310396180830b0031037e018807380da039407583a706de0fcc039855301be065407a83ed03c6098207ac0e500e6154c06f80f50329037e072836f07e6079c12c80c71bd6180437884730352037c18e407381ca03ac1d3836f0d5a0654098865500e504c607280eb074e1ab40ca8137076a18ac1f5836f07e609b40f38259018e18c421e81390e161d6c0d2808723ba364c6da90770262192c19a41318dc61afc0984139887a18941bd809d08ce030c80187130d1a1f941dc8343043504de1b783f301ca031c12c85e51bd503d607580f5074d04d612c8a0481a70a0414182448107113c222824d0d3a401409b80d30d1e109c2ae4019803204d400c8bc10322020c2e88709027108760068c4683b3027c367912f19e9020e00c8083043a3192041c019116a020c0ec8d531bce304c0438b0f1782131454a423f8baa426a09cc139003208761cc865d18c622d41ad8c5a83230064240839882730064632801918ba020c7f581d88033006407780190cc204e4447808303b2095409c8bdd0abe087400c804315e6198c32d8bdb17be41ec5488b5882730064330821d0322020c0ec8255047e006409c83470df6196c659423f91a232c412a808303b21b64592801907222e2c331865b197641ec65f4191843a04e400c844704aa020c0ec865b047e32541a3808703221b541fc83811ae908fe00c86610cb632fc3318cbb047e234210ec019043a198c512421d905a04e410e8a27010607645c389cb13d608dc4dd42558032198435287670d363ff400c808303b2099c331865b050e4044347827f0ba2148c145825517be32f43838b27050a165455a428b8106076432d866313d628a451287071396287c8ea839113b9095634d90030d3a006404181d90e4a03dc12a8bd6850f0a1c65f427f84ce1a7404181d904fe0a1c7f58a2104aa2f52143c2670d3a2f7412a8a2684ff020c1c6426781de0062041c267010509ce37486a881070e6407688b518b609fc633828b0d5e1dcc506826b0106474c2a9408384fe319c62d88b5073209cc0418b0f01da283414586af0ee6479463184c912522dda041c39904fe319c62d88b504e60a1c631865d058e317407683f9141a016c3dd85ef006a0ae41b5836301050b1e1cc828718c609fc32e8c6518b6319c45a864b0eb6400c076828b89122832143c27f18ce316c45a839901da400213fc39918b610ac45a427384ce04d662d81351169099e078801884ab0b9c09c423f8e6232b210ec66100310756236826b20063ff44e0864721b202642f785db033506466338bdf032207540778a2883ab234c10e81d9196e2ad40c886630cc232f465f8b87164e07541c882871cd62e3210ec19101e2319a102cf0f1e160ec47884047808e09fa0efc017218507660ec81df131208144078915130e1cc44c14205858e198c4b841df858e196c4b841d9858e03bc4b8413998260efc09c8661185d04e660983bf027203c44b0413998260efc09c865b186104e609c89fd088a304c451902f184e35a449486a916ce1a745489211160904e660980ef077d04b610e8138803b0c3c28d801c822309ec204818e817f09cc1cf838b04a20ea40648477025a077c0888749017e0a2c074412d8192052c52a830906e2044409684ec8227039401883ca81eb24a410d40e581ea03ec1b78113010e039432f809506ed03960ec865506de03940438113840a0dbc0898260840b1b541f940e5840a0dbc133814b01ca354c29785d1066a0b3c1f941d987e608fc1da81d906dd08fe1f98195047e052c133843f011a0e6c3b6886107da0dbc1c883350cca3fa48eb82548737099c046870d200a4574102836f04ab18a4133843f01920e6c12a85d1203e081c59c8423034e019a12ac1e704aa36ba11fc469043507960f2806c84070ea4075827e83cb052c32f83bc82db09dc106820901ce02e20a5c17d00620d5a009c28504ea049c1018239035e03d43cf8ac909ca1934854802307ca16b481a85852076146c01b814b002e003c009904702da0792101c79f0de504463a48659050a18ac064879f050608fc6b3820322fe0442101c1a7040508fe0d58ff50419047611f811d08063be2137c083229106b60d683a50361044613781af0222456a202c02307cb16b433241c98392198c32d8d1e8393072432c83e4870f10a405d80b51ebd01160228387008625ca1fdc80d11763fac461436b8ab200547924047811a0daa022c045008e08a210fc5510a81000e12683fb08da189c221852d049a087c0014403847e0b2c780423f823a0b841648efa823b0b94171811c808308fc0208c9a880326e45398a9912522a92185c30b05ae1af21fdc46d1a410fd6896922486170c2c16c82c11df50c2e77982cd1f8d) (ReplayFast.packedGroup 6 0x7be26a80f90296037c039865503de0ea2122c3ff046b0a6438b415f809e03ca0a6d0110d1e2e5425340ff83ce0b7c0938daf006e453480340eda3d2053205ec01b137202f40af80ff14c22a94356819b01da2a6c0ea80f70eb6249c3908a97009e358c53f40ed82be006c4dc80ff154a02f41358a61049645dc3ad90031ad22a6205ec0bd0522057a00dc15f003606fc54581b904a603b4493823515461bec35287670526091412b8a7e848b056c13b80c9048a4744279429383ce29fa11ac0c90c5208d2129c15f017a094c148c65d1545094e00d82011fd6249a100c0ed02bd006e0df8a8b0192006c0af8aa30c52080411ac6e314fd080632e80bc803706fc0648a8b02be2a6c00d80bd04022a8452a8a7f152e1b8c380801e8037057c10081b9151606fc00d8a61090e379c251852314fe174454b87710729006e0648a7f0dc6095c00d84f2837f2a2c0df8757033506fe0df8a97069e2a620dfc15f01da249c0df865d1546093453984810cae0f9c5528a9b1c5e020c3b6420181da249a0d5c1ab04e20a047a941ab9ea20a1c7aa411d84fe3bfa07fc6570179034e2e58604817b2a840e08a60816702cc78b40b789c20c7a058c281057a3ba2016c64d046900860168edd004202f47cb402d816e00b417c8f9900424672016c0b700423e5c01682f301a500b67ca8021016e0bf401680211f2e134c26d8f9d1f22050430f8f7b1f3d00b601080b71f2a3e4c7cb80051e320c6c0168f7d01620dfa016cf931e320c6c05b80211f2e00b4058c6f520aa0fbc148402d816202dc15582af067a0cec0168f451f3a3e440d5907c81a718847cc40b780423e5c05b82811f2902de15c80211f2e13847cc801922f102c601083eb1f2d008624080d300423e541788edd016e02c47be80e7226902de06980211f2a0bc407f4021816e008415380e501a600dc08e40b781a60bdc76e80b7066903fe76e8f4500ea01ca069c0d300423e6413e8edc81a700847cc82c122f100860108edd05f60d0c7ca80d304fe3e4a069c02100163b72010c48106863e54145825309fa03fc17a8f930042052c039807506ce0d6c0188f4501a60ab437a905505260a4425484ad07123e6c8938f9e81a713bc6fb84d709a6136c7d08f9d1f2219340d591a90cd6161c100851d01a5094e240811c81ff0d0c7ca828b05ea3e4c2c88505057e3d141a485ad1f3a0cec07f86f70dfa094c18c85b31f350d2626984db1f3a469c7c842bf8b220a2c0108075067a0da415f8f9b0e06169c85b8f9d09a60ab21a1d0e91efa0bbc1d58edd058a02ac7c98335802a3d9208bc469022d0cae2318372865301cc330890a864b03c4039431d81de01ca185c66300e50c1603580150211080e7f582288027004c101430384920df2180c1a51e050b961808a4b075e284c0788919137e0b944e889f1046e2802180ca130cc20eba172ca13075e0c0450983af06060b9450943038cc62922172c83305ca0eba180c66114950b960788b8712310b8e146821e81a303448bb42e1849a092c11442db8ca601ca16cc5d5111a079446142d7a2ee322a16ac2d105020982167cf231e2e0ec479041bf9542211c0df8a72857f0afc1ba4291857e0a42149c2bf05250abe15f82ae855b0afc15642ab857e0aaa129c2bf04a5006616d8018859b0d8400c42cb86a60062164c34900310b1e1fb8018858b0b6400c42c185ae006215ec2e300310aa61f4801885370f7c00c428b859a0062143c2cb00310a06164801884ff0b0400c427d85ca0062138c2e10031099e27a801882f70f840bd4251a0ea0af20aec24102b9088616280de808f011c72f421b8cba037a0f2c65301bd074e0238fdc8207119408141bd88da09c20ddcf4b1a223cfa0d2c2d5003106461c087a6831b103c2184033806600620bdc85d034a175421e82130e1e1d8431b416f80e6227444f80f7101101ae035816e82b33b2c03b8ec2829f25340de891e826f137c90c41118f4202f40588f80821305ec1828018816b0d7c00c406b815a02d40588ecc808f112c06f403d85520062009c031079600c402380fb007a41ac065865906b209a418482850626049c00984052139011e07d865f20d500f6018906b007a0d9432f80fa807b03ec018803d0716042403580cb030e0d3c1b8854f02221db434e855f192a00fc0238dc702270d5400c4111861239241ac403d806204241ac806b06122e540dd81590d361b3401e8186821341ac32c80fb8062052c1ad8186817f0db400c406b806241ac065818d050a04240b1825100d627543b680fb06b202fc1e540fb829647540c3406b821241ac01880fb075219641ac818708d2094414280c9019627543b686490aca01ac0894109806241ac1c58b870296042432c8358821300c4189803107162e5434d8ffd20d6032c0c384690c92191c2b285ef0bda044a07dc0cb073d02960e6872b010901860308206801f029400783290436006407d8005244903ee0528191001e0ca42a5821b003203ec15e800501ca141454540fb890213e43348109000a0392052c191001e0ca4192832b0a8e152c29e821b0032032423a873b014a486c1fe8668814b151c0529230801f086c00c800f01f604440e98136822303ec10d80190222120400282208223003c07d8109029d03ee027821b00320444282819101f60ff40fb414f8b22)))) (q (q (q (ReplayFast.packedGroup 6 0x316001859118d231fc221826b08da030c313824d0af6064c24a82d30d361a9429383150a661db408087670d1a192432390110b7e03120c5c2a500060aec036831f117211b406183490c4e31a463f82cd08820cd402682b518ee17540ea874503160de418a8f0d038d0756001806d063e31fc1528c69009a31dc2ea82b508820ab4385875b0e4218cc5898319072e021c24f404d83aa1d6c3908b13178a01346b142a580da0a9215dc06d0aa61ab4152c1951421000e00182fd055d0a4606580dd04ff0bf407940cd84fe0dc40c3400385220a9413f82bb019a0d9c47588311026000c15782fb11d9033615d8291054a09fc1ab8cf7147e266c126841d0d36400c15780cd01361c9417d8cf8819b0abc152827f19ee0aec4cd8291147e0bec67c80f701990aee03682ae852303bc15740cd854a09fc14880cc854b073c15780ef030e0d6c6638a2b054a01b44c542a5970e2ca417d8cc920f62a445c7429186ce23b44758201102509fe1a6834f06ad09f618580e884af0dec046859f087e0e3a011c0390eb20aec011420383ce0aec8ff8e7e805300a412b82bd0405095e0148efd0502080e0598290815720f441d8203100100a601480b3051e095c1804029805209f413f9079054a441c7c480ab002a3dda152c2bd1fbd09fe01490791fa109f601490791e0d00a613e8ef5005209c47814029856e005c77184a507863b6c1e0802720de3b9c7d7802880773da479e8f711e2a01c42588167007502de7a7827f1ea1014e05b82a50b66014a01dc31b00750b0679482c11e6102de83780b3016e014c2da837d004600e21bec02b02110a96059813d001602c2015d079054a0adc00f8381069200aa152d095054a002c24782b901e90b2608982c9030d0dde19287ac827b0ddc09e42c5857e001409842bf857e0b14778827f1df10db6165836d10990b1614582c51f8905c624d8a6502e100b61a48427242a146c01683d085e30614178437784e20a040d28fc686eb2c64021897a86e728441ad8a1883b7076c00b81f8852f1e3c485402b864a0a5c015437186b6073a165c2cb02260d5a157c2af030e08ee11d81ce855f0abc1ab834d11710abe1b3834f18f900861a48021055e0f3a1b7c4bb20b10da61c0836882ab005c0aa436d817e044c565428786da09c41438fd886db3f841408fda827b04f47e282871f9904f613f82c11fa9004e09e801286d740240094245848a004a1b4d0a1002507560ea801286cb0dac009410f821e004a07bc0f700250d861ce801286bf176c0094345868a004a01ac03500250d662ac801286ab440c0094353a0ae004a1a4c46f00250d0e1fc8012867b0ffc009433587fa004a192c44700250c7e32e8012863b195c00943138ca6004a185c47100250c26331801285fb198400942fb8cb6004a077c0ef00250be623f801285ef11f400942ad889a004a0f7c4490025047629280128093012440640fba26e01aa078c0650361037e1568012816712040094053823a014c0c340b18026120407a40738cee004a036c0f10027004c03940218a1e0084283403181623bac1458fb4802701b407d803101be004a03fc07700ca3d0a03dc07b00fe02cc791407580ea01fc79d40eb8cc203ac0f742f5875a197464381c591760d6c63b40b581f207140c34053816a014a178c2d1136a2c42171c41f05c50afe15e8281034a3bba157c50f004240ea14bc297057a09c46a54297855e351a101c20106160d5a100c187069a0c74418800384d6000a0c3c073116e061c32d88e0830f080446f88a5112222dc1928811030e0d1c4174201916e1984039418780e603bc45b4169830a03e642f807302d203e4433807301e2080a07cc0730402081c07c8073030e01cc07880f70451080642f80730cb6080210ec7110042143a100c87104021ab44114201863a217a0c3c65b10e105a6330886e81f303bc41140df82d2037c07c807306b2061c02d87bb0da624a42f78565061217b4189416981be0f2a07cc65701ba196407c414b807a3f520a4c0eb0401047605f82cd039d008610e85010a060084029c1cf059a0d5a010c503091e0ae401084b70a0208740a58503096a014c0b48149023a0afc30f829682d33ec41408168852f05a40a484811de105a62408fb280a70084281821d0a020d5c08984b3096e052c19884b900fe014c14b8b3b02d2001476f4297843a14040dc84e302f9014e7e4828109023f3a010c4b3096e140410e814b0a060d5c0898331097212d4247849d034a09fc010829700a60ae42408fd6852f0ae41784053807e0c440b484e716761ae402990230dde266c67b82971c3e4572178c4811f450086281827f058a12cc25b8501043a0d5c0898331062212e425a849d20f20bc401081491dc10bc61788149023a12bc0be86b903a61bbc67b85d5052d0bc60028ee8857f0a2c15e84811f89087628182cb016a02fc46a8503017e0b2c45c8503017e0b2c25984b700e645f421783310c8a1e6415f801f096a03c44098feb043a238a15fc503059602fc15f80730cc223aa15fc503059602fc45c413d821204f419842b587de31da157c27d1d1d04f682b851702790ab624081088557088c63a429185223c0a149d09920c60822148c28b1fad083e15a820f0c9d095e16282bd1f9d047608e8fcb05163bda08ec2c50239094e58a83e7162d) (ReplayFast.packedGroup 6 0xd5c2d2859d0b463e2c7c78f47004d003e184807101e6017400d81cd001e153c12e400f80ba006c0ad81cd05f202cc13d800f0502007407a810904a241d402281f70351011602e815b039a09ec18580c90b5247a429f8d9903160a3200ec05d02b6073413d830b0192001400e800904a241d40c2817b046633648f4401b9516006c059805d008a007484c9063230205b2022c01d20c64194106401d801e19bc140401b9516006c0598377000e001417c831f001e0a0402e8b39013e0024337801d008a0814249842303420b0a022c31f07ae081200ec00b065e01bc10a921506de0a3200dc0b3001e2a2c04f8304801f0a0402e84f909fe389c00e82ef05d60bcc022922320820d2418f85b70b5a16cc0aa80d304f6006c8298d99207a08e411582f9031a003c009401b803a488c14085b705e60bbc04f884700360442022c281003a0bcc177805d01a60fd459c90530171007603880f3016616cc2db807101ae03c400e80a90012001c17881850176211c022801b1e25007600e85b7108e006c073811081e30014008807481af017400e80d7034e29ac2d985ad0b6e09ec18580c9050213fc27c81ef1fe2039c24d858b06ba172407885bb000a0c8c03a40f1850213fc27c85b30b5a017400e80d7034e3fc424d8a6b01ce032413d858b06ba17ec0cd85c30b6e0c7c038801f0302098c0fc800d14c2211c168826100360ec419d8f8281af16b42db805d04f60a0427f84f9035e06048cb805d14fe2a2c53b81b0803b02cc02e827b01ae00140548007026200242db801d050213fc27c805d04f6063c18580c905f216b485581b303f629fa06bc28109fe01d406b80172226017413d805d002a16b40d98aa714fd035e2d68e0300b9034e03880f2817316dc09c407180e204d40264071855a01c407d851080e301c454580b9066a034c07885b70609034e0a48071151602e419a80f10b6e04242d882b300ba09d406383cd033a034c0ff80d70b161b1c260817e81af03c402e8149151601c405c85b1079a067406981a10b6e0cd400f80d709320cfc7ac40d384ea01940db40b980ba09d483180d32116460405c829281a7418c02e831d041a437c27580d281e32a2c07880fb84b229fa078c11d024a07fc02e807101e20f2407d82ad05660cd41a48275063e04d40638511031a18b471384ff02120a7c6ef817e824b03ec02e82751fda29fa07dc07100ba03c4156833504ea04d406390990bf6077c07d801d02b903ee0a482ad00ba08bc1208511036603ec2d482dd0276049407c411d80ba01c413a8149023a426486f82391b55047602e807101e20d2413a8135055a031c104820d068208f41e481b481e3418c8329181068101c6078819b02920474059807501ea16dc2d980a300ca0044038411d8166052403282ad00ba2a2c13a866f0b6e16b40d9822b0a2103c619a866f066a0d240a4805d0b6e13e427f85b30b5a05541e8811d20da03c210ac03900160acc0029231066105562138154817b02f44234135855a013c09a8a7e840b07e453f41df829201920dfc2ad026901760ef80ef063a2a94140820503be02cc18f8847037e007c5398469069e392402e85750eda120c34e82151efe2a8c54d8223152d0a0601a8846829b401434e90110ba60532121cc9d0556322a102c1df0292249a0efc31d0612100202fc05f1055054e40f808982a6200202fc05f0111072e005811a80333db47b580191edd00ce1c0834300660b1c133807d00423c020e3c929003d04be233809d011a10fc097821302b2185408a4123867a048a0ddcfeb05c906c67e08db1035d06b60d88a7103590606004801700e905ee117818082ef094c58d4171803e31f20aec3c720c905663aa8326823702cc09e403d816e00f400f410381820dec7bf843f0ec6040a080c243015a05ea06dc11d0022036a062c2fb0d2502de0e5819a812312f408d407585fe0afa034c07502b10136164801e806b044c00fc31d063e0c240598035009a03240ca8c8118fe22e44ba8171178a01a404182230eda007c0808b131bce17443844069818a22e2026c19b19021ab4508403581660c7418f8309190200d415a81710376065445c8a110066305c5e28a9904b2079c0f181df00d20cdc05b87bb1d8e0eac842403586120c7c63f80b3070200d40ca8975178a01341e281d9182d0136184819512ea0be445c831f18fe0bdc63484a3092a2c4c291815d0f222a6201ac309063a32040598a11117200d43dd8057066e013418488b9058e01f407e81d1153100d618488b9016617bc01a804d20f20b1c03e80330c2e3c02026c309063a320418f8c7f01ee25d41c080b3009a31a4048817683770c7c184831d190202cc0b881951172284460b8bc5153214140f18069066e42143dd417198ee31fc7f5897482ab0e140b8407d86860dda015c109005603d203bc155021101c6038801707d6071a038c2dd00e20bb403e8077040901c616e82ed059e01c40dd41c7830a071a024c045030e012442f416985aa05a2132c265057a0a0475f42659e5a0a2c76041a5858209c40d28f2a83ab07bc19941c785a203e20c5c30f215503160018309063e062c4ba80c5142203246348c7f1fd615ec25182d3092a2f1463b86a516261db42918767202217440e381d71531071e2798365020319040cd83391c5e099460b901716f5)) (q (ReplayFast.packedGroup 6 0x48046a08c750d5240148bb8235191500f601a802b06120c7401e808512fd00f601a802b01660c7c184800b063a00ec0308c9c807700d4042802a806b00ac01483f101660c7c184800b063a23144618269011606640ca8187101a088c1fd402b80520fc4184850b01660c7c005831d005621dc46288c3011622340ca827b101a0fec094822301f2128c0c3402b80520fc418f8309063a003c01a803b170a2b945c1802b01a606544a18b57021a08dc28683510c6900ee01a802907e202cc18f830900160c741f5803b163a2c6c35689c9032a08a40c082231622007e1a7801e807701c401480b30612002c022831d001e164401e860902f23efc7f281c30dae41fc01d810d0e463ea201ec31f014a003a01ac01f02c600a41f880b3063e0c24005831d007a065400c8035170a2e0c4a1834f02022de41118b7c806b0654059831f0612002c18e803512fe32747f584a3048500d60b18195003200a41f880b3063e0c2400580450bea00d44be804307d601340fb831f061200a41f880b30016011479a86dd02060a64644404d863e0c241a78c72806b00a41f8846302c602cc184800b008a0d3c01a804900aa25cc1f58f310c3a379a01ac02907e217d40388163003202cc0058045001e040411a81630612002c022803512ee1a6c2438ffd0a46190c2b285b8807b00a41f8831f0612002c022831d001e00f450d8a1d020a092c02e403d80b600a41f8831f0612002c022831d001e325c64e8b6f04960d3c3548c75200a091416b402b80520fc4184831d170a1ab44ed4029863e0c2418e802b01a601c400f8029007a065402989db1afa21dc1088d69069e1aa45bc9005009a45dc5be4053807a065400f802b00e2034c0dc8309063a014c07c805f022e2312029c02b063a0c2401e81950052007c0698075143a2c74029846b04e6368203ac03d032a007c01580d3061224a441f89c880a700f4014802b01a60c2418e808f009a322a01ec0290056034c059831f0612002c18e803d00a623144bf8b1d00c348047f58242807b00a400f802b00e20c2443b8943069e3fac5bc803d16f9014e014801f0056034c724876d0d3a401402980f904520d848ae803480a7007c724876d200a00a4015831f06121c8441f8187007a0fea014c01f005601c4069831f061200a45c1404d805616d41ee800a807b16d4059800b008a07dc6e34035863e0c244bb8b15172a3222018c4690512190a017c46b01c100ae005800f006e02cc005804500ee003a014c31f06120c744618b1b107e327200cc31f06123c9c170897c802f18a421d401384ee09f2005c30900150046030801a801701fc07980350032228413b816d111a080c059800b084e04f40588035114202cc00c807f01e605b44468277040616cc00f82c9014e00441ca400b803201fc079816d056e0bdc00c83250a16188c1c1803500520014009800b06a6014a009c013001e05a40a38017023500a600980750162035c06a85b30b5a00a4076801101f200c40b58264803300d400c88ba804b3a7c775401380e2007c05985b10b6e004c1438067067e06aa009c2b7002600142db801101bd004e069802b068601f418f80250546004a015c01f050a006408988ba804b0d0c2db802a803300bc012801901660b14026402fa0f20062012c01920f2006403f802f061203cc073801f007a02cc05b829b0b5a009201ec2f70712006484a807f005e0c24079809f0076086c06a80d71c4e142c12a801503b602cc06d403b86122ee2017c3090712006484a8011005e0c3429e81d4805f0bdc03f80f30a160e2400c80150022002c00b909501aa035c71380b9005e07a40f981f9044e43d42e280e906420f6403380b3007a02dc038803a805f006401780b880770994018829b02d201e477c402f85ee01fc079800f177209dc0f580e90de6019a00cc1510016007c164807f07120544003801f000a0d4c198854f023644bc15b800905720c24079854b1b6a00640078113005e122a00cc11301f202cc2da81a5242a0064073803b02ce09c47b34151816241bc00780df002e054203fc31f006a01fa081c3e302050606126825282ff0c7c171417b87c6095a0b6c34303b104de19a813682bb0cd43bb41298252003a0adc00f03c1055617e81c882930d0c1b1413d864a0e8a09dce83001d04e6007913e826b07bc7fb4131801e2b7a092c00f125d04760078aa08223007c6714109803e310a083c01f173d03ee00f899a81eb007c67b40f186860daa06bc501001d035627d800e81a7075c00740b998de003a056c54f001e075c5d240a9864a0e82042c83f003d01fe042807f00da0c74462408580da0654415407f80fe01b40568085038e21da042c00f114202a404280f8815b01fc03681c710ee132407c80a9801e230c45d88a1049645dc0de875a80ff02cc036819500fe154c01e82a90152028c00f8f870226027441540a980fe0ada053c2c5027901fe18f807d014e0da4084835901aa01fa053c011014e01f4015831f00fe0d92053c07d05460da408480d5026101fe17b83431ac6144c0c8407183a2003a037c01f19f10176080824505c90116282800e804f061c10d823a803b096c314810680370fc400d82fd00da027448980ad1412279c14a8d530a4617444db82850b2a0c240c1401b850a18240538f8500fe18240538f850612) (ReplayFast.packedGroup 6 0x36c12486d90d361a943b3915d188a09b417d828519f6029c52b808a81b73fac59e40d982222cd40428ce4815b01dc01e8b1c80b30a4402c80d901b602b40708a9107222fd2070c06f19f6024466440ad815a03d406b8cfa815b03840188107015a01ba070c09101ae332206dc05905f603660b88c69012231fa02cc74705f60bf406c806f01ea1ab47f5805907e1036617d82fd017e036406d80d681b333ec7f580d881b70e4417e8a9117e9036667d801119cd035e047808b97421ab47f58b9b01ee2e6202cc0f7022100960188c73162225cc02c808a802b025c0998025043e126c00a8134804b00540ae400f804a003a019c14d001d002e007800b006503560058375001d00b6005802c819b002c06640d380160b2a068c00b06e6003a001c00b000501ee03d800e80d301a400740bf817e003a05cc00b029d02de181800e8083002c02040b581fa003a058c1ed001d02b60c9800e81572dbc00740a98016068a053c173001d0296244800e81274034007409194aa003a047d07b001d022e243800e81130d3c0074085970e003a041c2f707a5010e021800e80b7016c007407f801640d203cc367001d01de0058c9a80eb002c68540718016050a033c00b18a901860058c1e80bf002c643405d8016296202ac00b1431014e0058b8080a3002c0be404d80162c62025c00b12f5012600589b0808f002c48f40458016077201ec1c1001d00ee1ad800e8063002c0e7402980162ed2010c00b1931003e00580210016003c0c380ef00da00a41ab82fd069a23aa014c00b001e00a4320818706ae18c42968201088202ac018813f0d06159c409403180160d5c014800f0c8218c4055820110160b9c34e9005016a0e440a940298016003c0c38357005200c417e890b0a5a01b4142881f1c4600fc0fa889f02ea2162018c2fb0053002c010c00f055d007e00686c88033123c25a8d70801f02cc00780191172002c0078019007a0654406801f0cce231401482070bea0d5c814876d0d3a1c3401088bb0db20c9c358885e8043002c0148207003e003c00c8357118a17d4814876f0cfa00f41f584650ace011404c801300ae00c41db82a7004200ec423403188220ecc01840458016007c007801906ae231401482070bea40a43b7867d07d600843338465045a0eec45d888d06f20a642ef80a8807b002c0078019003e23141ab882b072600a4103800f0032007c21a88c48053003c00c80291056007c46288b9125221dc42381e3111900a600582f7001e006400f88c506ae032404f8b3900ae22e42b386670c5200a41af863b01e217bc18382a7006100a6005800f0032007c3338b39013e09dc064888d00ce096c0f38629028a1b8c4d5817f008d0086005800f00320b2c45c401f801e006400f802101e6003c00c8029037e223201ac2f703de0d4c0ea8431070a0242015c601066a44f402580f28053003c00c801f02be0086085888c803f002c103800f003202cc1ab8279117200ac0108313118600a44068195003e00d401dc03700e500d613c9063014639fc446402b80160bdc133821d0552083c0a5402980160044165402185ee002c007801911760b6c46182d9003e081c11f888d101a079c12c8021010e36346c982df042d00860078019047e20340ca882b087a03441098120803f003c423801985f6002c059801f040e00642fa835701de01b4356880105fa20ec7f582e501061db48148830803f02cc17e8019003e0a0c03680ef0052008401a80f7005500d640181e3011100860058381050a01b417e80ef10762004410801100fa00840c480b0805303bc014883b03762002014c0ef00320b9c014802b90ae078c14b402983ce1cb440181e302a5007e03680ef104e2274404816f1fd6225200cc32900da207c00c8feb11ee052444f4019801609b410380ef00da20f440f812f11ee0bf4485889f049e079c39686a90fca310442c805711120b7c06c8285024e06b2007c00f11420bec4594011867a088a007c8a101de003c04c8018801f002c036864101de004414282fd001e03c400f807d03120db200fc0ef00da190400882fd001e007c14c89e1026e2d4200fc00b0c82004400f835706be229c814876d0d3a202c45486fb1161007e2f7835f001d006600583571052114c453400f9152202c7f588b0801700a41f8831f06120c74007802b0032007c4618c9d1c5e1ab43b68a1b0d3a06544be8bcd001631cc6828087098a3082005c01f06120c7c5e6802907e2002c18e8c9d0d5a286c0ca897d005638bc3b6869d003202cc022800f0a9e04ec01f859f046a322200fc019015a0064069802b061200ec01e8269003e22345e1803512a5007e01483f1005600f4717876d007600640698309001e0434286880d003e25ca01ec03b003202cc184800b008a0c74462897f18ea12545e7852303ee04ea01dc02b00520fc4184831d032a00ec4628a1d1a821aa43868bcf007a021c0498051191500f600c800f06120c742628c228077065401483f106121ab44f4801901a6002c022874d001d00d601483f108ca002c022824d083a125434d85231ffa47b42dc4019805600a41f880b3063e0c24005831d006a2c7458d8e2f0d5a1db44e4869d032a006411481770abe088c024403580520fc401580b3063e0c240058045063a003c01a803d032a00ec64e8a1d0496))) (q (q (ReplayFast.packedGroup 5 0x4400e846500762f1460b813304ee005c0ab800f0132004c02b80b116f6069c0b281390f09003e2fa846523de045433e8213240900360018021005e0034007803702b5003e017800d066a00840158037017a001c1c3400d805e0044065827f066a008400e801f0076005400680e7056a02d2006c01d00760094007800d015d009601e8b12801f007401d807b001e0fbc0128b3500863af200ac011004200bc00f850b019609fc19a815b008a09ec015827d033e01ac04b801504b61f0a015c01d00760044065827f013e305a012c03d1629007e00f802c8043007405f8011053a155c15840118056000c010802f1fd6004454d8feb00222f1c11b8c18804300740658021005602440128011017d00ae015801c805f02fc00e4021803a0084042802b807631fa010cb151fd62c6a00ec01d0056017c7f58020803b00bc18980770056017c08e801d0ede1a7c2cf803f00a2033c0b88e4900a50076014802b00be04740178055087e1c3c02880310336018408680c904be09dc0f3809f1cfe007470d811880630f6c030402f862601dc015805f019603542cf811d0d361c4c3668ffd087e018402881e7005e066c18b8e2f01321bcc029402f8052015413b8627009a108c59c809f024e015c02980a904d2047c05b402d85320cf40fe402b8056034c0b8402b867a00ac008802100a2177c384402b806202240b8402981ba00ac06580f300b2034c02c80cd011e00ac02c805b01860c44016862704d6029436985710ada1aa4014824d044a00ca014c05900b600b43dd85ef0da6159449482fd011e019c01485ed026100b617d808f005605540088feb00e900ae01682fb00560cb2016c02b011e012c015805901ba023c05c805b009201c43dd85ef0da615942f68124805701b40158553005a016405586ab0cfa1aa404e83eb08d6030c01d806f00be0dec17481f0805b00ac06e80a30aa602741f5805900b60374069833d00ca3d02015c08f0082026c3788565016601b431580c700b2016c06e80d30006013c89b802b054e00d4183802d013200ba027c04f0115026e047806d00c1023e01d8058808301b402c803b00ee016401d805b0da601c4020811d04ea016402d87bb0bde1b4c2b28127011e45c41a5408f81ba0192045c34500a101be35680770626008202cc05900de022c03680fa811701bc02c806d12560bec4cf808f12ca2b644a3406f80b225d460b8a99135a2f1202cc74705220164037829100b21d1c07a80d7188a2b64566406f85f633ea02cc74700b20144084834705f601ba02cc0590e8e0a44045808501222ca4008800b01361ab417d8b3e81171d1c02c829101b2) (ReplayFast.packedGroup 4 0x65c501400d800201b400082fd0052000c17280bf000b00a400180471fd60172001c0ef0003000c000804b007625d2001c19500520342000c00f005e000c000800d002200740f28013000a005c00a81d30a4600ec63b843f0b3e1a6c7fe8b13067200940964015802200340008003005e066c0028013003a174400a81c4802f0044006819b005e000400180050026408c17a85d1002b11542cf4005800a00b2009c011005e000c0f2803f005a010c01f801d002600ec5894013800600340cd801120460bd42e8801702b1003e00e803b1789000e00e80790022009c5e14001802a003c017800d0336004400080032046048c2e8815905e90006001801500261cfc064800f001a066c1f58011003e10fc046837b1efe056434d86a10d3e174438986cb0e1e04ac14780e5054e008458e80ad179e308c12d81d304ee079c291800080431194317401f805e003c09181c500390056009800f0006005400b803f01be00bc006819b00220a3c14c817b05e9005e00890230ba2155c0178219042600340cd80c1005a075417a8307087e02343b4832b190100560178249048e004c39f800d00222bc45308b03002e03fc110816080270c4c008400f80220c4c017800d0006003c9118072801f032c0798003003a0714007801d00763202007c00d0336)) (q (ReplayFast.packedGroup 3 0x3419a800106ee004a004c0050002002400882fb04dd0026000800506aa170c00480c50b1d0016001800501460054000800305f60014007875300250056000800305f6001400780090ea6003419e826d05fa082c2e3829f0031002600180a2800b003419a83770006000400280eb04fd0016014800900060b941f7800d066a000417d801507aa020c17985c50bc601b4142807f09760204002401580060282004c0010022124c00380090da9004e17e8492801b0004142800c80230bf4000400d80060004006807d00220bec00740118006003403e80a30002008c008858f017e0142008c0390282072a007c01b0052) (q (ReplayFast.packedGroup 2 0x24001800105fa021c036809700a227e4488800b01c60f144f64007800a001a004c003000a00041f883eb01660a14003c065016900160068037000e003400480050542043a004c0290006000417e806d05ca24347f589c2800b001c004800d066a0ddc002800f0002004482c84c30daa0bec031400f8012) (ReplayFast.packedGroup 1 0x1800500020a140598231000e024c05d8068800f03bc03240038052000c00482e507de001a004c0950011001e00082850166000c00340098052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29145 : (runProg 6 (evenMask 217) (s29145,get4 s29145 0) p29145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h40 h60 h64 h66 h72 h76 h80 h103 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u12 Z1423 12) 28) 60)
  have u26 := (R u60 (R u28 (R u12 Z1429 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1432 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1433 12) 28) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29145 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4751 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1401,(R Z5251 u27 27),Z1401,Z1401⟩,⟨(R Z2290 u76 76),(R Z5639 u26 26),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3044,Z6368,Z3044,Z3044⟩⟩,⟨⟨(R Z374 u16 16),(R Z4820 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5342 u20 20) u26 26),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z5731 u32 32) u103 103),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3337,Z6580,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4894 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1867 u104 104),(R Z5442 u26 26),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,Z5842,Z2667,Z2667⟩,⟨Z3684,Z6863,Z3684,Z3684⟩⟩,⟨⟨Z1142,Z5148,Z1142,Z1142⟩,⟨(R u109 Z2110 109),(R Z5538 u32 32),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6080,Z2828,Z2828⟩,⟨(R Z4031 u72 72),Z7336,(R Z4031 u72 72),(R Z4031 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4768 u20 20) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1476 29),Z5270,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),(R (R Z5661 u27 27) u32 32),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 (R u28 Z3072 28) 60),Z6412,(R u60 (R u28 Z3072 28) 60),(R u60 (R u28 Z3072 28) 60)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z4838 u27 27) u32 32) u72 72),(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u66 Z1753 66),(R (R Z5369 u20 20) u32 32),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u49 Z2524 49),Z5754,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,Z6656,Z3455,Z3455⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z5073 u20 20),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1956,(R Z5465 u103 103),Z1956,Z1956⟩,⟨Z2731,Z5954,Z2731,Z2731⟩,⟨Z3737,Z6973,Z3737,Z3737⟩⟩,⟨⟨Z1180,Z5173,Z1180,Z1180⟩,⟨Z2183,(R Z5564 u103 103),Z2183,Z2183⟩,⟨Z2853,Z6134,Z2853,Z2853⟩,⟨Z4199,Z7510,Z4199,Z4199⟩⟩⟩,⟨⟨⟨Z255,(R (R Z4785 u20 20) u72 72),Z255,Z255⟩,⟨(R u93 Z1497 93),(R Z5290 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),(R (R Z5682 u27 27) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z6458,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4855 u32 32) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u40 Z1819 40),(R Z5388 u20 20),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2556 113),(R Z5790 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,Z6724,Z3501,Z3501⟩⟩,⟨⟨Z1025,(R Z5103 u27 27),Z1025,Z1025⟩,⟨Z1989,Z5489,Z1989,Z1989⟩,⟨Z2768,Z5994,Z2768,Z2768⟩,⟨Z3810,Z7061,Z3810,Z3810⟩⟩,⟨⟨Z1217,(R Z5203 u20 20),Z1217,Z1217⟩,⟨Z2223,(R (R Z5598 u26 26) u32 32),Z2223,Z2223⟩,⟨(R u49 Z2908 49),Z6200,(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z4397,Z7674,Z4397,Z4397⟩⟩⟩,⟨⟨⟨Z323,(R Z4803 u72 72),Z323,Z323⟩,⟨(R u93 Z1536 93),(R (R Z5316 u20 20) u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),(R Z5712 u32 32),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3306 128),Z6536,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4875 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u40 Z1835 40),(R Z5418 u26 26),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2604 113),(R Z5818 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3591,Z6797,Z3591,Z3591⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z5128 u27 27),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u40 Z2043 40),(R Z5516 u26 26),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2785,Z6032,Z2785,Z2785⟩,⟨Z3876,Z7181,Z3876,Z3876⟩⟩,⟨⟨(R Z1253 u72 72),Z5230,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u60 Z2245 60),(R (R Z5617 u26 26) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2992,Z6256,Z2992,Z2992⟩,⟨(R Z4547 u32 32),Z7819,(R Z4547 u32 32),(R Z4547 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z4755 u26 26) u72 72),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R Z1408 u92 92),(R Z5256 u27 27),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2297 45),(R Z5645 u26 26),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3048 u124 124),Z6380,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4825 u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5348 u20 20) u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2495 49),(R Z5736 u32 32),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3357,Z6588,Z3357,Z3357⟩⟩,⟨⟨(R (R Z906 u2 2) u20 20),(R Z4900 u72 72),(R (R Z906 u2 2) u20 20),(R (R Z906 u2 2) u20 20)⟩,⟨(R u45 Z1873 45),(R (R Z5446 u27 27) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2676 u124 124),Z5848,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3703,Z6876,Z3703,Z3703⟩⟩,⟨⟨Z1146,Z5156,Z1146,Z1146⟩,⟨Z2136,Z5544,Z2136,Z2136⟩,⟨(R Z2836 u103 103),Z6088,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4123,Z7383,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4772 u27 27) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1485 93),Z5276,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R Z5666 u27 27),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6424,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z4842 u27 27) u72 72),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1770,(R (R Z5374 u20 20) u103 103),Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R Z5762 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,Z6668,Z3462,Z3462⟩⟩,⟨⟨Z969,(R Z5079 u20 20),Z969,Z969⟩,⟨Z1969,(R Z5473 u103 103),Z1969,Z1969⟩,⟨Z2743,Z5964,Z2743,Z2743⟩,⟨Z3759,Z6994,Z3759,Z3759⟩⟩,⟨⟨Z1187,Z5182,Z1187,Z1187⟩,⟨Z2187,Z5573,Z2187,Z2187⟩,⟨(R u128 Z2868 128),Z6150,(R u128 Z2868 128),(R u128 Z2868 128)⟩,⟨Z4219,Z7550,Z4219,Z4219⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4789 u20 20) u72 72),Z267,Z267⟩,⟨(R u29 Z1508 29),Z5294,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R Z5694 u27 27),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),Z6470,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4860 u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u40 Z1823 40),(R (R Z5392 u20 20) u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2576 49),(R Z5795 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3528,Z6748,Z3528,Z3528⟩⟩,⟨⟨Z1034,Z5108,Z1034,Z1034⟩,⟨(R u40 Z2031 40),Z5497,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2773,Z6004,Z2773,Z2773⟩,⟨Z3821,Z7109,Z3821,Z3821⟩⟩,⟨⟨Z1228,(R Z5211 u32 32),Z1228,Z1228⟩,⟨Z2230,(R (R Z5603 u26 26) u32 32),Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z6212,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4451 u26 26),Z7736,(R Z4451 u26 26),(R Z4451 u26 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z4807 u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u29 Z1568 29),(R Z5320 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2396 45),(R (R Z5717 u32 32) u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z6544,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨Z776,(R (R Z4879 u72 72) u103 103),Z776,Z776⟩,⟨Z1846,Z5422,Z1846,Z1846⟩,⟨(R u113 Z2614 113),(R Z5823 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,Z6820,Z3632,Z3632⟩⟩,⟨⟨Z1108,(R Z5133 u27 27),Z1108,Z1108⟩,⟨(R u40 Z2047 40),(R Z5523 u27 27),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2796,Z6046,Z2796,Z2796⟩,⟨Z3880,Z7209,Z3880,Z3880⟩⟩,⟨⟨(R u93 Z1287 93),(R (R Z5236 u26 26) u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2250 60),(R Z5621 u26 26),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2996 u124 124),Z6272,(R Z2996 u124 124),(R Z2996 u124 124)⟩,⟨Z4587,Z7825,Z4587,Z4587⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z4759 u72 72),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1412,(R (R Z5260 u32 32) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z5652 u26 26),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3054 60),Z6388,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u66 Z503 66),(R (R Z4829 u26 26) u72 72),(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R Z1734 u2 2),(R (R Z5358 u20 20) u27 27),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u113 Z2507 113),(R Z5741 u32 32),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,Z6632,Z3375,Z3375⟩⟩,⟨⟨Z922,(R Z5060 u26 26),Z922,Z922⟩,⟨Z1924,(R Z5455 u32 32),Z1924,Z1924⟩,⟨(R Z2680 u124 124),Z5855,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3715,Z6894,Z3715,Z3715⟩⟩,⟨⟨Z1155,Z5161,Z1155,Z1155⟩,⟨Z2157,Z5553,Z2157,Z2157⟩,⟨Z2840,Z6102,Z2840,Z2840⟩,⟨(R Z4159 u103 103),Z7489,(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4776 u72 72) u103 103),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u93 Z1489 93),Z5280,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R Z5671 u27 27),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z6432,Z3158,Z3158⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z4847 u27 27) u72 72),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1791,(R Z5378 u20 20),Z1791,Z1791⟩,⟨(R u49 Z2532 49),Z5772,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3467,Z6682,Z3467,Z3467⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5088,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1973 u104 104),Z5479,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2750,Z5978,Z2750,Z2750⟩,⟨Z3765,Z7016,Z3765,Z3765⟩⟩,⟨⟨Z1197,Z5189,Z1197,Z1197⟩,⟨Z2198,Z5579,Z2198,Z2198⟩,⟨(R u128 Z2875 128),Z6170,(R u128 Z2875 128),(R u128 Z2875 128)⟩,⟨Z4235,Z7643,Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z4793 u20 20) u72 72),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u93 Z1528 93),Z5302,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),(R Z5700 u27 27),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3292 128),Z6478,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4866 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1827,(R Z5398 u20 20),Z1827,Z1827⟩,⟨(R u49 Z2586 49),Z5803,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3540,Z6760,Z3540,Z3540⟩⟩,⟨⟨(R Z1039 u92 92),Z5114,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u40 Z2035 40),Z5502,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2777,Z6012,Z2777,Z2777⟩,⟨Z3859,Z7138,Z3859,Z3859⟩⟩,⟨⟨Z1234,Z5215,Z1234,Z1234⟩,⟨Z2237,(R Z5608 u26 26),Z2237,Z2237⟩,⟨Z2946,Z6220,Z2946,Z2946⟩,⟨(R Z4511 u27 27),Z7754,(R Z4511 u27 27),(R Z4511 u27 27)⟩⟩⟩,⟨⟨⟨(R u40 Z357 40),(R Z4812 u72 72),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u93 Z1582 93),(R (R Z5328 u20 20) u27 27),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R Z5721 u32 32),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3318,Z6552,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z819 80),(R Z4884 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1853,(R (R Z5432 u26 26) u32 32),Z1853,Z1853⟩,⟨Z2626,(R Z5828 u103 103),Z2626,Z2626⟩,⟨Z3641,Z6841,Z3641,Z3641⟩⟩,⟨⟨Z1117,(R Z5138 u32 32),Z1117,Z1117⟩,⟨(R u40 Z2051 40),(R Z5528 u27 27),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2804,Z6054,Z2804,Z2804⟩,⟨Z3884,Z7251,Z3884,Z3884⟩⟩,⟨⟨Z1353,(R Z5240 u26 26),Z1353,Z1353⟩,⟨(R u60 Z2259 60),(R (R Z5627 u26 26) u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3000 60),Z6288,(R u60 Z3000 60),(R u60 Z3000 60)⟩,⟨(R Z4635 u103 103),Z7844,(R Z4635 u103 103),(R Z4635 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z4763 u72 72),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u29 Z1472 29),(R Z5264 u32 32),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),(R (R Z5656 u27 27) u32 32),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 (R u28 Z3062 28) 60),Z6396,(R u60 (R u28 Z3062 28) 60),(R u60 (R u28 Z3062 28) 60)⟩⟩,⟨⟨Z512,(R (R Z4833 u26 26) u72 72),Z512,Z512⟩,⟨Z1749,(R (R (R Z5365 u20 20) u32 32) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z5748 u32 32),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,Z6640,Z3434,Z3434⟩⟩,⟨⟨(R u66 Z926 66),Z5066,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u40 Z1936 40),(R Z5460 u32 32),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2714 113),Z5864,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3722,Z6947,Z3722,Z3722⟩⟩,⟨⟨Z1170,(R Z5167 u103 103),Z1170,Z1170⟩,⟨Z2161,(R Z5559 u103 103),Z2161,Z2161⟩,⟨(R u40 Z2846 40),Z6118,(R u40 Z2846 40),(R u40 Z2846 40)⟩,⟨Z4175,Z7506,Z4175,Z4175⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u76 76),(R Z4780 u72 72),(R (R (R Z192 u67 67) u72 72) u76 76),(R (R (R Z192 u67 67) u72 72) u76 76)⟩,⟨(R u93 Z1493 93),(R Z5285 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R Z5676 u27 27),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3182 u64 64),Z6442,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4851 u32 32) u72 72) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z5383 u20 20),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u113 Z2552 113),Z5782,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,Z6704,Z3495,Z3495⟩⟩,⟨⟨Z1018,(R Z5094 u103 103),Z1018,Z1018⟩,⟨(R u40 Z1978 40),(R Z5483 u103 103),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2755,Z5989,Z2755,Z2755⟩,⟨Z3793,Z7029,Z3793,Z3793⟩⟩,⟨⟨Z1201,(R (R Z5197 u20 20) u32 32),Z1201,Z1201⟩,⟨Z2211,(R (R (R Z5587 u26 26) u27 27) u32 32),Z2211,Z2211⟩,⟨(R Z2889 u104 104),Z6186,(R Z2889 u104 104),(R Z2889 u104 104)⟩,⟨(R Z4277 u20 20),Z7667,(R Z4277 u20 20),(R Z4277 u20 20)⟩⟩⟩,⟨⟨⟨Z308,(R (R Z4798 u20 20) u72 72),Z308,Z308⟩,⟨(R u93 Z1532 93),Z5308,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),(R Z5708 u32 32),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3299 128),Z6486,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4870 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u40 Z1831 40),(R Z5408 u20 20),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2590 49),Z5810,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3547,Z6772,Z3547,Z3547⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5122 u26 26),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2039 40),(R Z5511 u26 26),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2781,Z6020,Z2781,Z2781⟩,⟨Z3868,Z7156,Z3868,Z3868⟩⟩,⟨⟨Z1242,Z5220,Z1242,Z1242⟩,⟨Z2241,(R Z5612 u26 26),Z2241,Z2241⟩,⟨Z2982,Z6244,Z2982,Z2982⟩,⟨(R Z4527 u32 32),Z7778,(R Z4527 u32 32),(R Z4527 u32 32)⟩⟩⟩,⟨⟨⟨Z365,(R Z4816 u72 72),Z365,Z365⟩,⟨(R u93 Z1592 93),(R Z5335 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,(R (R Z5726 u32 32) u103 103),Z2435,Z2435⟩,⟨Z3328,Z6564,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4889 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1860,(R Z5436 u26 26),Z1860,Z1860⟩,⟨Z2660,(R Z5834 u103 103),Z2660,Z2660⟩,⟨Z3649,Z6849,Z3649,Z3649⟩⟩,⟨⟨Z1133,(R Z5142 u32 32),Z1133,Z1133⟩,⟨Z2083,(R Z5533 u32 32),Z2083,Z2083⟩,⟨Z2815,Z6066,Z2815,Z2815⟩,⟨(R (R Z4007 u32 32) u72 72),Z7280,(R (R Z4007 u32 32) u72 72),(R (R Z4007 u32 32) u72 72)⟩⟩,⟨⟨(R Z1357 u92 92),(R Z5245 u26 26),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2269,(R Z5633 u26 26),Z2269,Z2269⟩,⟨Z3038,Z6356,Z3038,Z3038⟩,Z4707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4752 u20 20) u72 72),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1404,(R Z5252 u27 27),Z1404,Z1404⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5641 u26 26),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3045,Z6374,Z3045,Z3045⟩⟩,⟨⟨(R u1 Z408 1),(R Z4821 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5343 u20 20) u26 26),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2490 49),(R Z5732 u32 32),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,Z6582,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4896 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1869 u104 104),(R (R Z5443 u27 27) u32 32),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2670,Z5843,Z2670,Z2670⟩,⟨Z3689,Z6864,Z3689,Z3689⟩⟩,⟨⟨Z1143,(R Z5149 u103 103),Z1143,Z1143⟩,⟨(R u109 Z2115 109),(R Z5540 u32 32),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z6082,Z2831,Z2831⟩,⟨(R Z4035 u72 72),Z7339,(R Z4035 u72 72),(R Z4035 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4769 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1477 29),Z5271,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),(R (R Z5662 u27 27) u32 32),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6414,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R (R Z4839 u27 27) u72 72),(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u66 Z1756 66),(R (R Z5371 u20 20) u32 32),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u49 Z2525 49),Z5757,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,Z6658,Z3456,Z3456⟩⟩,⟨⟨(R Z959 u20 20),(R Z5074 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1957,Z5469,Z1957,Z1957⟩,⟨Z2734,Z5956,Z2734,Z2734⟩,⟨Z3741,Z6975,Z3741,Z3741⟩⟩,⟨⟨Z1181,Z5176,Z1181,Z1181⟩,⟨Z2184,(R Z5565 u103 103),Z2184,Z2184⟩,⟨(R u40 Z2856 40),Z6142,(R u40 Z2856 40),(R u40 Z2856 40)⟩,⟨(R Z4203 u26 26),Z7532,(R Z4203 u26 26),(R Z4203 u26 26)⟩⟩⟩,⟨⟨⟨Z261,(R (R (R Z4786 u20 20) u26 26) u72 72),Z261,Z261⟩,⟨(R u93 Z1498 93),(R Z5291 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),(R (R Z5683 u27 27) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3232 u64 64),Z6460,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4857 u32 32) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1820,(R Z5389 u20 20),Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R Z5791 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,Z6731,Z3505,Z3505⟩⟩,⟨⟨Z1027,(R Z5104 u32 32),Z1027,Z1027⟩,⟨Z1990,Z5492,Z1990,Z1990⟩,⟨Z2769,Z5996,Z2769,Z2769⟩,⟨Z3813,Z7066,Z3813,Z3813⟩⟩,⟨⟨(R (R Z1223 u20 20) u32 32),(R Z5206 u20 20),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2224,(R (R Z5599 u26 26) u32 32),Z2224,Z2224⟩,⟨(R u113 Z2921 113),Z6206,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4401,Z7680,Z4401,Z4401⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R Z4804 u72 72),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1552,(R Z5317 u20 20),Z1552,Z1552⟩,⟨(R u45 Z2393 45),(R Z5713 u32 32),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3310 128),Z6541,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4876 u72 72) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u40 Z1836 40),(R Z5419 u27 27),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2605 113),(R Z5819 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3595,Z6801,Z3595,Z3595⟩⟩,⟨⟨Z1095,(R Z5129 u27 27),Z1095,Z1095⟩,⟨(R u40 Z2044 40),(R Z5517 u26 26),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2786,Z6034,Z2786,Z2786⟩,⟨Z3877,Z7183,Z3877,Z3877⟩⟩,⟨⟨Z1254,Z5231,Z1254,Z1254⟩,⟨(R u12 Z2246 12),(R Z5618 u26 26),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2993 u124 124),Z6260,(R Z2993 u124 124),(R Z2993 u124 124)⟩,⟨(R Z4551 u32 32),Z7820,(R Z4551 u32 32),(R Z4551 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z4756 u27 27) u72 72),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R Z1409 u92 92),(R Z5257 u27 27),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2298 45),(R Z5646 u26 26),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),Z6382,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z466,(R (R (R Z4826 u26 26) u27 27) u72 72),Z466,Z466⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5352 u20 20) u27 27) u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),(R Z5737 u32 32),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3359,Z6592,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z907 u2 2) u20 20) u26 26),(R Z4903 u72 72),(R (R (R Z907 u2 2) u20 20) u26 26),(R (R (R Z907 u2 2) u20 20) u26 26)⟩,⟨Z1894,(R Z5448 u27 27),Z1894,Z1894⟩,⟨Z2677,Z5849,Z2677,Z2677⟩,⟨Z3707,Z6885,Z3707,Z3707⟩⟩,⟨⟨Z1147,(R Z5157 u103 103),Z1147,Z1147⟩,⟨Z2150,Z5549,Z2150,Z2150⟩,⟨(R Z2837 u103 103),Z6092,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨(R Z4139 u26 26),Z7386,(R Z4139 u26 26),(R Z4139 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4773 u32 32) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1486 93),(R Z5277 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z5667 u27 27),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6426,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4843 u27 27) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1786,(R Z5375 u20 20),Z1786,Z1786⟩,⟨(R u49 Z2529 49),(R Z5764 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,Z6674,Z3463,Z3463⟩⟩,⟨⟨Z971,(R (R Z5080 u20 20) u103 103),Z971,Z971⟩,⟨Z1970,Z5475,Z1970,Z1970⟩,⟨Z2747,Z5966,Z2747,Z2747⟩,⟨Z3760,Z6995,Z3760,Z3760⟩⟩,⟨⟨Z1193,Z5183,Z1193,Z1193⟩,⟨Z2188,Z5575,Z2188,Z2188⟩,⟨Z2870,Z6154,Z2870,Z2870⟩,⟨(R Z4223 u103 103),Z7553,(R Z4223 u103 103),(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4790 u20 20) u72 72),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u29 Z1509 29),Z5296,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),(R Z5696 u27 27),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z6472,Z3237,Z3237⟩⟩,⟨⟨Z671,(R Z4862 u72 72),Z671,Z671⟩,⟨(R u40 Z1824 40),(R (R Z5393 u20 20) u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2577 49),Z5798,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3531,Z6752,Z3531,Z3531⟩⟩,⟨⟨(R Z1036 u92 92),Z5110,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u40 Z2032 40),Z5498,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2774,Z6006,Z2774,Z2774⟩,⟨Z3823,Z7111,Z3823,Z3823⟩⟩,⟨⟨Z1229,Z5212,Z1229,Z1229⟩,⟨Z2232,(R (R Z5604 u26 26) u32 32),Z2232,Z2232⟩,⟨(R u113 Z2934 113),Z6214,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z4467 u26 26),Z7738,(R Z4467 u26 26),(R Z4467 u26 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R Z4808 u72 72),(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨(R u29 Z1569 29),(R Z5322 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2397 45),(R Z5718 u32 32),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z6546,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4881 u72 72) u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1847,Z5425,Z1847,Z1847⟩,⟨(R u113 Z2615 113),(R Z5824 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,Z6822,Z3633,Z3633⟩⟩,⟨⟨Z1111,(R Z5134 u27 27),Z1111,Z1111⟩,⟨(R u40 Z2048 40),(R (R Z5524 u27 27) u103 103),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2797,Z6048,Z2797,Z2797⟩,⟨Z3881,Z7228,Z3881,Z3881⟩⟩,⟨⟨(R u93 Z1293 93),(R Z5237 u26 26),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z5623 u26 26),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2997,Z6274,Z2997,Z2997⟩,⟨(R Z4589 u103 103),Z7830,(R Z4589 u103 103),(R Z4589 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z4760 u72 72) u103 103),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u29 Z1468 29),(R Z5261 u32 32),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R (R Z5653 u27 27) u32 32),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3055 60),Z6390,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z504,(R (R (R Z4830 u26 26) u72 72) u103 103),Z504,Z504⟩,⟨(R Z1735 u2 2),(R (R Z5361 u20 20) u27 27),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u113 Z2508 113),(R Z5742 u32 32),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,Z6634,Z3385,Z3385⟩⟩,⟨⟨(R u66 Z923 66),(R Z5061 u27 27),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u40 Z1925 40),(R (R Z5456 u32 32) u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2682 49),Z5858,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3716,Z6905,Z3716,Z3716⟩⟩,⟨⟨Z1158,Z5163,Z1158,Z1158⟩,⟨Z2158,Z5554,Z2158,Z2158⟩,⟨Z2841,Z6106,Z2841,Z2841⟩,⟨Z4163,Z7502,Z4163,Z4163⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4777 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1490 93),Z5281,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R (R Z5672 u27 27) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3179 u64 64),Z6434,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4848 u27 27) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1799,(R Z5380 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2549 113),Z5773,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,Z6692,Z3488,Z3488⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z5089 u26 26),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R Z1974 u104 104),Z5480,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2751,Z5980,Z2751,Z2751⟩,⟨Z3767,Z7017,Z3767,Z3767⟩⟩,⟨⟨Z1198,Z5192,Z1198,Z1198⟩,⟨Z2204,Z5580,Z2204,Z2204⟩,⟨(R u128 Z2877 128),Z6172,(R u128 Z2877 128),(R u128 Z2877 128)⟩,⟨Z4239,Z7645,Z4239,Z4239⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4794 u20 20) u72 72),Z293,Z293⟩,⟨(R u93 Z1529 93),Z5303,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),(R Z5701 u27 27),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3293 128),Z6480,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4867 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1828,(R Z5403 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2587 49),Z5805,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3542,Z6766,Z3542,Z3542⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z5116 u26 26) u32 32),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u40 Z2036 40),Z5505,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2778,Z6014,Z2778,Z2778⟩,⟨Z3861,Z7139,Z3861,Z3861⟩⟩,⟨⟨Z1236,Z5216,Z1236,Z1236⟩,⟨Z2238,(R (R Z5609 u26 26) u103 103),Z2238,Z2238⟩,⟨(R u60 Z2947 60),Z6228,(R u60 Z2947 60),(R u60 Z2947 60)⟩,⟨(R Z4515 u32 32),Z7761,(R Z4515 u32 32),(R Z4515 u32 32)⟩⟩⟩,⟨⟨⟨Z359,(R (R Z4813 u26 26) u72 72),Z359,Z359⟩,⟨(R u93 Z1583 93),(R (R Z5329 u20 20) u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),(R Z5723 u32 32),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3319,Z6554,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4885 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1854,(R Z5433 u26 26),Z1854,Z1854⟩,⟨Z2628,(R Z5830 u103 103),Z2628,Z2628⟩,⟨Z3642,Z6842,Z3642,Z3642⟩⟩,⟨⟨Z1119,(R Z5139 u32 32),Z1119,Z1119⟩,⟨(R u40 Z2053 40),(R Z5530 u27 27),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2805,Z6056,Z2805,Z2805⟩,⟨Z3885,Z7274,Z3885,Z3885⟩⟩,⟨⟨(R Z1354 u92 92),(R Z5241 u26 26),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u12 Z2260 12),(R (R Z5628 u26 26) u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3004 60),Z6350,(R u60 Z3004 60),(R u60 Z3004 60)⟩,⟨(R Z4643 u103 103),Z7846,(R Z4643 u103 103),(R Z4643 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4764 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1473 29),(R Z5266 u32 32),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R (R Z5657 u27 27) u32 32),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3066 60),Z6402,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4834 u26 26) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1750,(R (R Z5366 u20 20) u32 32),Z1750,Z1750⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z5749 u32 32),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3451,Z6644,Z3451,Z3451⟩⟩,⟨⟨Z927,Z5067,Z927,Z927⟩,⟨(R u40 Z1937 40),(R Z5462 u32 32),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2719 113),Z5865,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3724,Z6950,Z3724,Z3724⟩⟩,⟨⟨Z1172,(R Z5168 u103 103),Z1172,Z1172⟩,⟨Z2162,(R Z5560 u103 103),Z2162,Z2162⟩,⟨Z2847,Z6122,Z2847,Z2847⟩,⟨Z4183,Z7507,Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4782 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1494 93),(R Z5286 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R Z5678 u27 27),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z6444,Z3183,Z3183⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z4852 u32 32) u72 72),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z5384 u20 20),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2553 113),Z5784,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,Z6713,Z3496,Z3496⟩⟩,⟨⟨Z1019,Z5097,Z1019,Z1019⟩,⟨(R u40 Z1983 40),(R Z5484 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2757,Z5990,Z2757,Z2757⟩,⟨Z3794,Z7041,Z3794,Z3794⟩⟩,⟨⟨Z1204,(R Z5198 u20 20),Z1204,Z1204⟩,⟨Z2212,(R (R Z5589 u26 26) u27 27),Z2212,Z2212⟩,⟨Z2893,Z6194,Z2893,Z2893⟩,⟨(R Z4319 u26 26),Z7668,(R Z4319 u26 26),(R Z4319 u26 26)⟩⟩⟩,⟨⟨⟨Z309,(R (R Z4800 u26 26) u72 72),Z309,Z309⟩,⟨(R u93 Z1533 93),Z5309,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R (R Z5709 u32 32) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3300 128),Z6488,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z722,(R Z4871 u72 72),Z722,Z722⟩,⟨Z1832,(R Z5410 u20 20),Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z5812,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3550,Z6774,Z3550,Z3550⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5123 u26 26),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2040 40),(R Z5512 u26 26),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2782,Z6022,Z2782,Z2782⟩,⟨Z3873,Z7161,Z3873,Z3873⟩⟩,⟨⟨Z1245,(R Z5224 u32 32),Z1245,Z1245⟩,⟨Z2242,(R Z5613 u26 26),Z2242,Z2242⟩,⟨Z2989,Z6246,Z2989,Z2989⟩,⟨(R Z4531 u32 32),Z7783,(R Z4531 u32 32),(R Z4531 u32 32)⟩⟩⟩,⟨⟨⟨(R u40 Z366 40),(R Z4817 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1593 93),(R Z5338 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5727 u32 32) u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3331,Z6573,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4890 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1864,(R Z5438 u26 26),Z1864,Z1864⟩,⟨Z2661,(R Z5837 u103 103),Z2661,Z2661⟩,⟨Z3651,Z6850,Z3651,Z3651⟩⟩,⟨⟨Z1134,(R Z5144 u32 32),Z1134,Z1134⟩,⟨(R u45 Z2084 45),(R (R Z5534 u32 32) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z6068,Z2817,Z2817⟩,⟨(R Z4011 u72 72),Z7285,(R Z4011 u72 72),(R Z4011 u72 72)⟩⟩,⟨⟨Z1358,(R Z5246 u26 26),Z1358,Z1358⟩,⟨Z2270,(R Z5634 u26 26),Z2270,Z2270⟩,⟨Z3041,Z6362,Z3041,Z3041⟩,Z4715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z4753 u72 72),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1406,(R Z5253 u27 27),Z1406,Z1406⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5642 u26 26),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),Z6376,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4822 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5345 u20 20) u26 26),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2491 49),(R Z5733 u32 32),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3352,Z6584,Z3352,Z3352⟩⟩,⟨⟨Z883,(R Z4897 u72 72),Z883,Z883⟩,⟨(R Z1870 u104 104),(R Z5444 u27 27),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2673,Z5845,Z2673,Z2673⟩,⟨Z3690,Z6865,Z3690,Z3690⟩⟩,⟨⟨Z1144,Z5152,Z1144,Z1144⟩,⟨(R u109 Z2121 109),(R Z5541 u32 32),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2834 u103 103),Z6084,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨(R Z4043 u72 72),Z7341,(R Z4043 u72 72),(R Z4043 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4770 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1483 29),Z5273,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R Z5663 u27 27),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6416,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R Z4840 u27 27) u72 72),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R Z1759 u97 97),(R (R Z5372 u20 20) u32 32),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2526 49),Z5759,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,Z6660,Z3458,Z3458⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5076 u20 20) u27 27),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1960,Z5471,Z1960,Z1960⟩,⟨Z2736,Z5958,Z2736,Z2736⟩,⟨Z3756,Z6978,Z3756,Z3756⟩⟩,⟨⟨Z1184,Z5178,Z1184,Z1184⟩,⟨Z2185,Z5567,Z2185,Z2185⟩,⟨(R u40 Z2859 40),Z6146,(R u40 Z2859 40),(R u40 Z2859 40)⟩,⟨(R Z4211 u32 32),Z7534,(R Z4211 u32 32),(R Z4211 u32 32)⟩⟩⟩,⟨⟨⟨Z262,(R (R (R Z4787 u20 20) u27 27) u72 72),Z262,Z262⟩,⟨(R u93 Z1499 93),Z5292,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),(R (R Z5685 u27 27) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3233 u64 64),Z6466,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4858 u32 32) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1821,(R (R Z5390 u20 20) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z5792 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,Z6736,Z3506,Z3506⟩⟩,⟨⟨Z1028,Z5105,Z1028,Z1028⟩,⟨Z1996,Z5494,Z1996,Z1996⟩,⟨Z2770,Z6001,Z2770,Z2770⟩,⟨Z3818,Z7083,Z3818,Z3818⟩⟩,⟨⟨(R Z1224 u20 20),(R Z5209 u26 26),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2225,(R (R (R Z5600 u26 26) u32 32) u103 103),Z2225,Z2225⟩,⟨(R u113 Z2927 113),Z6208,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4403,Z7734,Z4403,Z4403⟩⟩⟩,⟨⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R (R Z4805 u72 72) u103 103),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103)⟩,⟨Z1553,(R Z5318 u20 20),Z1553,Z1553⟩,⟨(R u45 Z2394 45),(R Z5715 u32 32),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6542,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4877 u72 72) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u40 Z1837 40),(R Z5420 u32 32),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2612 113),(R Z5821 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,Z6809,Z3613,Z3613⟩⟩,⟨⟨Z1099,(R (R Z5130 u27 27) u103 103),Z1099,Z1099⟩,⟨(R u40 Z2045 40),(R (R Z5521 u27 27) u32 32),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2787,Z6036,Z2787,Z2787⟩,⟨Z3878,Z7203,Z3878,Z3878⟩⟩,⟨⟨(R (R Z1278 u26 26) u27 27),Z5234,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u60 Z2248 60),(R Z5619 u26 26),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2994 u124 124),Z6268,(R Z2994 u124 124),(R Z2994 u124 124)⟩,⟨Z4553,Z7821,Z4553,Z4553⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z4757 u32 32) u72 72),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R Z1410 u92 92),(R Z5258 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),(R Z5648 u26 26),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3050 u124 124),Z6384,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4827 u26 26) u32 32) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5353 u20 20) u27 27),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),(R Z5738 u32 32),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3361,Z6596,Z3361,Z3361⟩⟩,⟨⟨Z920,(R Z5057 u20 20),Z920,Z920⟩,⟨(R u109 Z1905 109),(R Z5449 u27 27),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2678 u124 124),Z5852,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3708,Z6889,Z3708,Z3708⟩⟩,⟨⟨Z1148,Z5158,Z1148,Z1148⟩,⟨Z2151,Z5550,Z2151,Z2151⟩,⟨(R Z2838 u103 103),Z6094,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨(R Z4143 u27 27),Z7390,(R Z4143 u27 27),(R Z4143 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4774 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1487 93),Z5278,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R Z5668 u27 27),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6428,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z4844 u27 27) u72 72),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1788,(R Z5376 u20 20),Z1788,Z1788⟩,⟨(R u49 Z2530 49),(R Z5766 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,Z6676,Z3464,Z3464⟩⟩,⟨⟨Z980,(R Z5083 u20 20),Z980,Z980⟩,⟨(R Z1971 u104 104),Z5476,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2748,Z5974,Z2748,Z2748⟩,⟨Z3762,Z7002,Z3762,Z3762⟩⟩,⟨⟨Z1195,Z5185,Z1195,Z1195⟩,⟨Z2189,Z5576,Z2189,Z2189⟩,⟨(R u128 Z2871 128),Z6156,(R u128 Z2871 128),(R u128 Z2871 128)⟩,⟨Z4227,Z7559,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),(R (R (R Z4791 u20 20) u72 72) u103 103),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u29 Z1510 29),Z5299,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),(R Z5697 u27 27),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3242 128),Z6474,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4863 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u40 Z1825 40),(R (R Z5395 u20 20) u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2578 49),Z5800,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3536,Z6757,Z3536,Z3536⟩⟩,⟨⟨(R Z1037 u92 92),Z5111,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u40 Z2033 40),Z5499,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2775,Z6008,Z2775,Z2775⟩,⟨Z3830,Z7114,Z3830,Z3830⟩⟩,⟨⟨Z1231,Z5213,Z1231,Z1231⟩,⟨Z2235,(R (R Z5606 u26 26) u32 32),Z2235,Z2235⟩,⟨(R u113 Z2939 113),Z6216,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨(R (R Z4471 u27 27) u32 32),Z7748,(R (R Z4471 u27 27) u32 32),(R (R Z4471 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨Z354,(R Z4809 u72 72),Z354,Z354⟩,⟨(R u93 Z1580 93),(R Z5323 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),(R Z5719 u32 32),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z6548,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4882 u72 72) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1848,Z5426,Z1848,Z1848⟩,⟨(R u113 Z2616 113),(R Z5826 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,Z6825,Z3635,Z3635⟩⟩,⟨⟨Z1114,(R Z5136 u27 27),Z1114,Z1114⟩,⟨(R u40 Z2049 40),(R Z5526 u27 27),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2801,Z6050,Z2801,Z2801⟩,⟨Z3882,Z7231,Z3882,Z3882⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z5238 u26 26),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u12 Z2255 12),(R Z5624 u26 26),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2998 u124 124),Z6280,(R Z2998 u124 124),(R Z2998 u124 124)⟩,⟨(R Z4625 u103 103),Z7835,(R Z4625 u103 103),(R Z4625 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4761 u72 72),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u29 Z1470 29),(R Z5262 u32 32),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),(R (R Z5654 u27 27) u32 32),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 (R u28 Z3056 28) 60),Z6392,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u66 Z505 66),(R (R Z4831 u26 26) u72 72),(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R Z1736 u2 2),(R (R Z5363 u20 20) u32 32),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u113 Z2511 113),(R Z5745 u32 32),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3393,Z6636,Z3393,Z3393⟩⟩,⟨⟨Z924,Z5063,Z924,Z924⟩,⟨(R u40 Z1927 40),(R Z5457 u32 32),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2708 113),Z5859,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3718,Z6911,Z3718,Z3718⟩⟩,⟨⟨Z1167,Z5164,Z1167,Z1167⟩,⟨Z2159,Z5555,Z2159,Z2159⟩,⟨(R u40 Z2843 40),Z6114,(R u40 Z2843 40),(R u40 Z2843 40)⟩,⟨Z4167,Z7503,Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R Z4778 u72 72),(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨(R u93 Z1491 93),Z5283,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R Z5674 u27 27),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3180 u64 64),Z6436,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z4849 u32 32) u72 72),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5381 u20 20),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2550 113),Z5775,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,Z6694,Z3489,Z3489⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z5091 u32 32),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1975,(R Z5481 u103 103),Z1975,Z1975⟩,⟨Z2752,Z5982,Z2752,Z2752⟩,⟨Z3769,Z7020,Z3769,Z3769⟩⟩,⟨⟨Z1199,(R Z5194 u20 20),Z1199,Z1199⟩,⟨Z2209,Z5582,Z2209,Z2209⟩,⟨(R u128 Z2881 128),Z6178,(R u128 Z2881 128),(R u128 Z2881 128)⟩,⟨Z4247,Z7653,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4795 u20 20) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u93 Z1530 93),Z5305,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),(R Z5703 u27 27),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3294 128),Z6482,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4868 u72 72) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u40 Z1829 40),(R Z5404 u20 20),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2588 49),Z5806,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3545,Z6767,Z3545,Z3545⟩⟩,⟨⟨(R Z1041 u92 92),(R Z5118 u26 26),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u40 Z2037 40),Z5508,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2779,Z6016,Z2779,Z2779⟩,⟨Z3863,Z7152,Z3863,Z3863⟩⟩,⟨⟨Z1238,Z5217,Z1238,Z1238⟩,⟨Z2239,(R Z5610 u26 26),Z2239,Z2239⟩,⟨(R u60 Z2958 60),Z6238,(R u60 Z2958 60),(R u60 Z2958 60)⟩,⟨(R Z4519 u32 32),Z7776,(R Z4519 u32 32),(R Z4519 u32 32)⟩⟩⟩,⟨⟨⟨(R u40 Z360 40),(R (R Z4814 u27 27) u72 72),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u93 Z1590 93),(R Z5330 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R Z5724 u32 32),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3320,Z6556,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4887 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1858,(R Z5434 u26 26),Z1858,Z1858⟩,⟨(R u60 Z2645 60),(R Z5831 u103 103),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3644,Z6843,Z3644,Z3644⟩⟩,⟨⟨Z1122,(R (R Z5140 u32 32) u103 103),Z1122,Z1122⟩,⟨(R u40 Z2055 40),(R Z5531 u27 27),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2807,Z6062,Z2807,Z2807⟩,⟨(R Z3979 u72 72),Z7275,(R Z3979 u72 72),(R Z3979 u72 72)⟩⟩,⟨⟨(R Z1355 u92 92),(R Z5242 u26 26),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z5630 u26 26) u103 103),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3005 60),Z6352,(R u60 Z3005 60),(R u60 Z3005 60)⟩,(R Z4647 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4766 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1474 29),(R Z5267 u32 32),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R (R Z5658 u27 27) u32 32),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z6404,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4836 u26 26) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u66 Z1751 66),(R (R Z5367 u20 20) u32 32),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨Z2522,(R Z5752 u32 32),Z2522,Z2522⟩,⟨Z3452,Z6648,Z3452,Z3452⟩⟩,⟨⟨(R u66 Z929 66),Z5068,(R u66 Z929 66),(R u66 Z929 66)⟩,⟨(R u40 Z1940 40),(R Z5463 u32 32),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2720 113),Z5868,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3733,Z6952,Z3733,Z3733⟩⟩,⟨⟨Z1175,(R Z5170 u103 103),Z1175,Z1175⟩,⟨Z2176,(R Z5561 u103 103),Z2176,Z2176⟩,⟨(R u40 Z2850 40),Z6124,(R u40 Z2850 40),(R u40 Z2850 40)⟩,⟨Z4187,Z7508,Z4187,Z4187⟩⟩⟩,⟨⟨⟨Z218,(R Z4783 u72 72),Z218,Z218⟩,⟨(R u93 Z1495 93),(R Z5287 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R Z5679 u27 27),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3195 128),Z6454,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z4853 u32 32) u72 72),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z5385 u20 20),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u113 Z2554 113),Z5785,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,Z6719,Z3498,Z3498⟩⟩,⟨⟨Z1021,Z5098,Z1021,Z1021⟩,⟨(R u40 Z1984 40),(R Z5486 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2763,Z5992,Z2763,Z2763⟩,⟨Z3799,Z7047,Z3799,Z3799⟩⟩,⟨⟨Z1205,(R Z5199 u20 20),Z1205,Z1205⟩,⟨Z2219,(R (R Z5593 u26 26) u27 27),Z2219,Z2219⟩,⟨(R u49 Z2895 49),Z6196,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4327 u32 32),Z7669,(R Z4327 u32 32),(R Z4327 u32 32)⟩⟩⟩,⟨⟨⟨Z310,(R (R Z4801 u27 27) u72 72),Z310,Z310⟩,⟨(R u93 Z1534 93),(R Z5313 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2384 45),(R Z5710 u32 32),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3304 128),Z6533,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z724,(R Z4872 u72 72),Z724,Z724⟩,⟨Z1833,(R Z5411 u20 20),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z5813,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3559,Z6794,Z3559,Z3559⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5125 u26 26),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z2041 40),(R (R Z5513 u26 26) u103 103),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2783,Z6024,Z2783,Z2783⟩,⟨Z3874,Z7165,Z3874,Z3874⟩⟩,⟨⟨(R Z1251 u72 72),Z5225,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2243,(R Z5615 u26 26),Z2243,Z2243⟩,⟨Z2990,Z6248,Z2990,Z2990⟩,⟨(R Z4535 u32 32),Z7789,(R Z4535 u32 32),(R Z4535 u32 32)⟩⟩⟩,⟨⟨⟨(R u40 Z369 40),(R (R Z4818 u72 72) u103 103),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u93 Z1594 93),(R (R (R Z5340 u20 20) u26 26) u27 27),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z5728 u32 32) u103 103),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3333,Z6576,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4892 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1865 u104 104),(R Z5439 u26 26),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2664,Z5839,Z2664,Z2664⟩,⟨Z3665,Z6851,Z3665,Z3665⟩⟩,⟨⟨Z1138,(R Z5146 u32 32),Z1138,Z1138⟩,⟨(R u45 Z2090 45),(R Z5535 u32 32),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2820,Z6074,Z2820,Z2820⟩,⟨(R (R Z4017 u72 72) u103 103),Z7308,(R (R Z4017 u72 72) u103 103),(R (R Z4017 u72 72) u103 103)⟩⟩,⟨⟨(R Z1359 u92 92),(R Z5248 u27 27),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2273,(R Z5637 u26 26),Z2273,Z2273⟩,⟨Z3042,Z6364,Z3042,Z3042⟩,Z4719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z4754 u72 72),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R Z1407 u92 92),(R Z5254 u27 27),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5643 u26 26),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),Z6378,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z459,(R Z4824 u72 72),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5347 u20 20) u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R Z5734 u32 32),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3353,Z6586,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z904 u2 2) u20 20) u26 26),(R Z4899 u72 72),(R (R (R Z904 u2 2) u20 20) u26 26),(R (R (R Z904 u2 2) u20 20) u26 26)⟩,⟨Z1871,(R Z5445 u27 27),Z1871,Z1871⟩,⟨(R Z2675 u124 124),Z5846,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3691,Z6869,Z3691,Z3691⟩⟩,⟨⟨Z1145,Z5153,Z1145,Z1145⟩,⟨(R (R Z2133 u73 73) u97 97),Z5542,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2835,Z6086,Z2835,Z2835⟩,⟨(R Z4047 u72 72),Z7363,(R Z4047 u72 72),(R Z4047 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4771 u26 26) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1484 93),Z5275,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z5664 u27 27) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6422,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R (R (R Z4841 u27 27) u72 72) u103 103),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨Z1765,(R Z5373 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R Z5761 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,Z6664,Z3460,Z3460⟩⟩,⟨⟨Z967,(R (R Z5077 u20 20) u32 32),Z967,Z967⟩,⟨Z1967,Z5472,Z1967,Z1967⟩,⟨Z2742,Z5962,Z2742,Z2742⟩,⟨Z3758,Z6980,Z3758,Z3758⟩⟩,⟨⟨Z1186,Z5179,Z1186,Z1186⟩,⟨Z2186,Z5572,Z2186,Z2186⟩,⟨Z2867,Z6148,Z2867,Z2867⟩,⟨Z4215,Z7547,Z4215,Z4215⟩⟩⟩,⟨⟨⟨Z263,(R (R (R Z4788 u20 20) u32 32) u72 72),Z263,Z263⟩,⟨Z1500,Z5293,Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z5688 u27 27),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),Z6468,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4859 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1822,(R (R Z5391 u20 20) u103 103),Z1822,Z1822⟩,⟨Z2575,(R Z5794 u103 103),Z2575,Z2575⟩,⟨Z3527,Z6741,Z3527,Z3527⟩⟩,⟨⟨Z1031,(R Z5107 u103 103),Z1031,Z1031⟩,⟨Z2003,Z5495,Z2003,Z2003⟩,⟨Z2772,Z6002,Z2772,Z2772⟩,⟨Z3820,Z7091,Z3820,Z3820⟩⟩,⟨⟨(R (R Z1227 u20 20) u32 32),(R Z5210 u27 27),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2229,(R (R Z5601 u26 26) u32 32),Z2229,Z2229⟩,⟨(R u113 Z2928 113),Z6210,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R (R Z4427 u26 26) u32 32),Z7735,(R (R Z4427 u26 26) u32 32),(R (R Z4427 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R Z4806 u72 72),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103)⟩,⟨(R u29 Z1567 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z5716 u32 32),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z6543,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4878 u72 72) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1838,Z5421,Z1838,Z1838⟩,⟨(R u113 Z2613 113),(R Z5822 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3620,Z6813,Z3620,Z3620⟩⟩,⟨⟨Z1107,(R Z5132 u27 27),Z1107,Z1107⟩,⟨(R u40 Z2046 40),(R Z5522 u27 27),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2795,Z6038,Z2795,Z2795⟩,⟨Z3879,Z7208,Z3879,Z3879⟩⟩,⟨⟨(R u93 Z1281 93),(R (R Z5235 u26 26) u27 27),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2249 12),(R Z5620 u26 26),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2995 u124 124),Z6270,(R Z2995 u124 124),(R Z2995 u124 124)⟩,⟨(R Z4559 u103 103),Z7823,(R Z4559 u103 103),(R Z4559 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z4758 u72 72),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R Z1411 u92 92),(R Z5259 u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2302 45),(R Z5649 u26 26),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,Z6386,Z3051,Z3051⟩⟩,⟨⟨(R u66 Z502 66),(R (R Z4828 u26 26) u72 72),(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1712,(R (R Z5354 u20 20) u27 27),Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z5739 u32 32),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,Z6630,Z3373,Z3373⟩⟩,⟨⟨(R u66 Z921 66),Z5058,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R Z5454 u32 32),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R Z2679 u124 124),Z5853,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3710,Z6892,Z3710,Z3710⟩⟩,⟨⟨Z1154,Z5159,Z1154,Z1154⟩,⟨Z2156,(R Z5551 u103 103),Z2156,Z2156⟩,⟨(R Z2839 u103 103),Z6096,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨(R Z4147 u32 32),Z7393,(R Z4147 u32 32),(R Z4147 u32 32)⟩⟩⟩,⟨⟨⟨Z141,(R Z4775 u72 72),Z141,Z141⟩,⟨(R u93 Z1488 93),Z5279,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z5670 u27 27),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6430,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4845 u27 27) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1789,(R Z5377 u20 20),Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R Z5767 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,Z6680,Z3465,Z3465⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z5084 u20 20),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1972 u104 104),Z5477,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2749,Z5976,Z2749,Z2749⟩,⟨Z3763,Z7004,Z3763,Z3763⟩⟩,⟨⟨Z1196,Z5186,Z1196,Z1196⟩,⟨Z2197,Z5577,Z2197,Z2197⟩,⟨Z2873,Z6162,Z2873,Z2873⟩,⟨Z4231,Z7625,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z4792 u20 20) u72 72),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u93 Z1527 93),Z5301,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),(R Z5698 u27 27),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3263,Z6476,Z3263,Z3263⟩⟩,⟨⟨(R Z693 u16 16),(R Z4864 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1826,(R (R Z5396 u20 20) u103 103),Z1826,Z1826⟩,⟨(R u49 Z2579 49),Z5801,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3538,Z6759,Z3538,Z3538⟩⟩,⟨⟨Z1038,Z5113,Z1038,Z1038⟩,⟨(R u40 Z2034 40),Z5501,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2776,Z6010,Z2776,Z2776⟩,⟨Z3854,Z7130,Z3854,Z3854⟩⟩,⟨⟨Z1232,(R Z5214 u103 103),Z1232,Z1232⟩,⟨Z2236,(R (R Z5607 u26 26) u32 32),Z2236,Z2236⟩,⟨Z2942,Z6218,Z2942,Z2942⟩,⟨(R (R Z4483 u27 27) u103 103),Z7749,(R (R Z4483 u27 27) u103 103),(R (R Z4483 u27 27) u103 103)⟩⟩⟩,⟨⟨⟨Z356,(R Z4811 u72 72),Z356,Z356⟩,⟨(R u93 Z1581 93),(R Z5325 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R Z5720 u32 32),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,Z6550,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z813 80),(R Z4883 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1852,Z5429,Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R Z5827 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,Z6839,Z3639,Z3639⟩⟩,⟨⟨Z1116,(R Z5137 u27 27),Z1116,Z1116⟩,⟨(R u40 Z2050 40),(R Z5527 u27 27),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2802,Z6052,Z2802,Z2802⟩,⟨Z3883,Z7232,Z3883,Z3883⟩⟩,⟨⟨Z1341,(R (R Z5239 u26 26) u103 103),Z1341,Z1341⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z5625 u26 26) u103 103),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z2999,Z6284,Z2999,Z2999⟩,⟨(R Z4631 u103 103),Z7840,(R Z4631 u103 103),(R Z4631 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4762 u72 72),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u29 Z1471 29),(R Z5263 u32 32),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R (R (R Z5655 u27 27) u32 32) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z6394,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R (R Z4832 u26 26) u72 72),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨(R Z1737 u2 2),(R (R Z5364 u20 20) u32 32),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u113 Z2512 113),(R Z5746 u32 32),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3395,Z6638,Z3395,Z3395⟩⟩,⟨⟨(R u66 Z925 66),Z5064,(R u66 Z925 66),(R u66 Z925 66)⟩,⟨Z1931,(R Z5458 u32 32),Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z5862,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3719,Z6920,Z3719,Z3719⟩⟩,⟨⟨Z1169,(R Z5166 u103 103),Z1169,Z1169⟩,⟨Z2160,Z5557,Z2160,Z2160⟩,⟨Z2844,Z6116,Z2844,Z2844⟩,⟨Z4171,Z7505,Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z4779 u72 72),(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u93 Z1492 93),Z5284,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z5675 u27 27),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3181 u64 64),Z6440,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R (R Z4850 u32 32) u72 72),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z5382 u20 20) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u113 Z2551 113),Z5778,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3491,Z6696,Z3491,Z3491⟩⟩,⟨⟨Z1016,Z5093,Z1016,Z1016⟩,⟨(R Z1976 u104 104),(R Z5482 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2754,Z5984,Z2754,Z2754⟩,⟨Z3771,Z7025,Z3771,Z3771⟩⟩,⟨⟨Z1200,(R (R Z5196 u20 20) u27 27),Z1200,Z1200⟩,⟨Z2210,Z5586,Z2210,Z2210⟩,⟨(R u128 Z2884 128),Z6182,(R u128 Z2884 128),(R u128 Z2884 128)⟩,⟨Z4251,Z7655,Z4251,Z4251⟩⟩⟩,⟨⟨⟨Z300,(R (R Z4797 u20 20) u72 72),Z300,Z300⟩,⟨(R u93 Z1531 93),Z5306,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R Z5707 u27 27),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3298 128),Z6484,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4869 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u40 Z1830 40),(R Z5406 u20 20),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2589 49),Z5807,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3546,Z6770,Z3546,Z3546⟩⟩,⟨⟨Z1042,(R (R Z5119 u26 26) u103 103),Z1042,Z1042⟩,⟨(R u40 Z2038 40),(R (R Z5510 u26 26) u32 32),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2780,Z6018,Z2780,Z2780⟩,⟨Z3866,Z7154,Z3866,Z3866⟩⟩,⟨⟨Z1240,Z5218,Z1240,Z1240⟩,⟨Z2240,(R Z5611 u26 26),Z2240,Z2240⟩,⟨Z2979,Z6242,Z2979,Z2979⟩,⟨(R (R Z4523 u32 32) u103 103),Z7777,(R (R Z4523 u32 32) u103 103),(R (R Z4523 u32 32) u103 103)⟩⟩⟩,⟨⟨⟨(R u40 Z363 40),(R (R Z4815 u32 32) u72 72),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u93 Z1591 93),(R Z5331 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2424 109),(R (R Z5725 u32 32) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3321,Z6560,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4888 u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1859,(R (R Z5435 u26 26) u103 103),Z1859,Z1859⟩,⟨(R Z2651 u20 20),(R Z5833 u103 103),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3645,Z6845,Z3645,Z3645⟩⟩,⟨⟨Z1127,(R Z5141 u32 32),Z1127,Z1127⟩,⟨(R u40 Z2056 40),(R Z5532 u32 32),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2810,Z6064,Z2810,Z2810⟩,⟨(R Z3983 u72 72),Z7278,(R Z3983 u72 72),(R Z3983 u72 72)⟩⟩,⟨⟨(R Z1356 u92 92),(R Z5243 u26 26),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R Z5631 u26 26) u103 103),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3037,Z6354,Z3037,Z3037⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4767 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1475 29),(R Z5269 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),(R (R Z5659 u27 27) u32 32),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z6410,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨Z557,(R (R Z4837 u26 26) u72 72),Z557,Z557⟩,⟨Z1752,(R (R Z5368 u20 20) u32 32),Z1752,Z1752⟩,⟨(R u49 Z2523 49),(R Z5753 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,Z6654,Z3454,Z3454⟩⟩,⟨⟨Z936,Z5069,Z936,Z936⟩,⟨Z1943,Z5464,Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z5871,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3735,Z6957,Z3735,Z3735⟩⟩,⟨⟨Z1177,(R Z5171 u103 103),Z1177,Z1177⟩,⟨Z2178,(R Z5562 u103 103),Z2178,Z2178⟩,⟨(R u40 Z2852 40),Z6130,(R u40 Z2852 40),(R u40 Z2852 40)⟩,⟨Z4195,Z7509,Z4195,Z4195⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4784 u20 20) u72 72),Z247,Z247⟩,⟨(R u93 Z1496 93),(R Z5288 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),(R (R Z5680 u27 27) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,Z6456,Z3209,Z3209⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4854 u32 32) u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1818,(R Z5386 u20 20),Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z5788,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,Z6722,Z3500,Z3500⟩⟩,⟨⟨Z1022,Z5101,Z1022,Z1022⟩,⟨(R u40 Z1987 40),(R Z5487 u103 103),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2764,Z5993,Z2764,Z2764⟩,⟨Z3800,Z7056,Z3800,Z3800⟩⟩,⟨⟨Z1211,(R Z5201 u20 20),Z1211,Z1211⟩,⟨Z2222,(R (R Z5594 u26 26) u27 27),Z2222,Z2222⟩,⟨(R u49 Z2901 49),Z6198,(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨(R Z4391 u103 103),Z7671,(R Z4391 u103 103),(R Z4391 u103 103)⟩⟩⟩,⟨⟨⟨Z320,(R (R Z4802 u32 32) u72 72),Z320,Z320⟩,⟨(R u93 Z1535 93),(R (R Z5314 u20 20) u26 26),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),(R Z5711 u32 32),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3305 128),Z6534,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4874 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1834,(R Z5413 u20 20),Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z5816,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3589,Z6796,Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5126 u26 26),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z2042 40),(R Z5515 u26 26),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2784,Z6030,Z2784,Z2784⟩,⟨Z3875,Z7176,Z3875,Z3875⟩⟩,⟨⟨(R Z1252 u72 72),Z5229,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2244,(R Z5616 u26 26),Z2244,Z2244⟩,⟨Z2991,Z6254,Z2991,Z2991⟩,⟨(R Z4539 u32 32),Z7818,(R Z4539 u32 32),(R Z4539 u32 32)⟩⟩⟩,⟨⟨⟨(R u40 Z372 40),(R Z4819 u72 72),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u93 Z1595 93),(R (R (R Z5341 u20 20) u26 26) u32 32),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z5730 u32 32) u103 103),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3335,Z6578,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4893 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1866 u104 104),(R Z5441 u26 26),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2666,Z5841,Z2666,Z2666⟩,⟨Z3680,Z6853,Z3680,Z3680⟩⟩,⟨⟨Z1140,(R Z5147 u32 32),Z1140,Z1140⟩,⟨Z2107,(R Z5536 u32 32),Z2107,Z2107⟩,⟨Z2822,Z6078,Z2822,Z2822⟩,⟨(R (R Z4019 u72 72) u103 103),Z7323,(R (R Z4019 u72 72) u103 103),(R (R Z4019 u72 72) u103 103)⟩⟩,⟨⟨Z1400,(R Z5249 u27 27),Z1400,Z1400⟩,⟨Z2279,(R Z5638 u26 26),Z2279,Z2279⟩,⟨Z3043,Z6366,Z3043,Z3043⟩,Z4731⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29145 ok29145)
