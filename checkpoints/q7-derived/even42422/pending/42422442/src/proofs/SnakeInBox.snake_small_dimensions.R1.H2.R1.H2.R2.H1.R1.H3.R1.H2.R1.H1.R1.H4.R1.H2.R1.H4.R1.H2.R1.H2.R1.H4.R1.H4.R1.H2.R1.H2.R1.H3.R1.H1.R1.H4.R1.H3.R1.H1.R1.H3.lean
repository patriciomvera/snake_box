import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s29973 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 891813891356016662) (lf 90117)) (node (lf 1581229) (lf 9297933719155262193694) (lf 1581229) (lf 1581229)) (node (lf 12396716473473078755400) (lf 9371954895824997842998) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574823) (lf 1130512371275055172) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1215997189164187654) (lf 3449251) (lf 9002902911963730853926) (lf 1215997189164187654)) (node (lf 135801968418967) (lf 105564391079976) (lf 135801968418967) (lf 135801968418967)) (node (lf 991305) (lf 9298113888429124780108) (lf 991305) (lf 991305)) (node (lf 136905641320661) (lf 12348145672) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960982613777399830) (lf 1135017068199903304) (lf 1099005860212703312) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 7822338316140471222316) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 137999715434504) (lf 1876163) (lf 1876163)) (node (lf 141303956283577) (lf 134148203872264) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 57727112241189) (lf 963865988238589998) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 100067638165556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751456828358694338600) (lf 1044920335768289302) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 9482770504547611443392) (lf 891802890870751246) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1335443) (lf 3260753) (lf 8707610890496253411364) (lf 1335443)) (node (lf 16308953267) (lf 100066161770526) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 138551351017536) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 1130534361642156102) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 1335452) (lf 9076897053841562697766) (lf 117110136283283)) (node (lf 136901614280873) (lf 8265060171711282511912) (lf 136901614280873) (lf 136901614280873)) (node (lf 1728715) (lf 131955757547606) (lf 1728715) (lf 1728715)) (node (lf 9150688575524852891828) (lf 747680004065902600) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 319523) (lf 16107462768) (lf 1153056760375722092) (lf 319523)) (node (lf 17114325167) (lf 8855401020266358947884) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 138004682096648) (lf 7315693637) (lf 7315693637)) (node (lf 2056427) (lf 5368823820) (lf 2056427) (lf 2056427))) (node (node (lf 1044936279962468516) (lf 1008911880117026880) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 116560312827956) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150634525732254580904) (lf 1044925283906158628) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227913) (lf 17181376526) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 8560181053094384680996) (lf 13221798021)) (node (lf 103916265447573) (lf 117658348077086) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002017000365523092) (lf 116561655005256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177961) (lf 1130537662458789992) (lf 16175177961) (lf 16175177961))) (node (node (lf 5838921751) (lf 1135014319756378152) (lf 134152767570000) (lf 5838921751)) (node (lf 1548467) (lf 9371900844932887904296) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 9150548947436481200212) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672231) (lf 101166210138120) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 88255274378863047984037892) (lf 756691609286148126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 8264961095818015064110) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 129752774836236) (lf 1892455) (lf 1892455)) (node (lf 2089087) (lf 891803990382395404) (lf 2089087) (lf 2089087))) (node (node (lf 11068316684945203691532) (lf 16107405424) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127556839325892) (lf 9298167918430513791028) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930637) (lf 1130512369261789222) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490079) (lf 140753326931982) (lf 3490079) (lf 3490079)))) (node (node (node (lf 108862792450183) (lf 3309935) (lf 1153051257985663012) (lf 108862792450183)) (node (lf 65424633258023) (lf 9298167906335885885470) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 8855446071655795523656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867123) (lf 140754334629998) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1543675913) (lf 12886237248) (lf 891820483728162884) (lf 1543675913)) (node (lf 4362575917) (lf 8264952087519248678956) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 9150666047623862812768) (lf 17114587295) (lf 17114587295)) (node (lf 9150697582724241866934) (lf 135252279214088) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88858040197222780681601030) (lf 1080956280015552552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713432342661) (lf 9298077843139431333934) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 698140415546802196) (lf 16040911047) (lf 16040911047)) (node (lf 141304359002353) (lf 1108015258624950284) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11142112669538808283150) (lf 1135030261869674592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 123157516910646) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 138001998348358) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375413) (lf 891813891221798932) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 1071957876451164182) (lf 77978150488493595035746308)) (node (lf 1974465) (lf 7379481342685233922078) (lf 1974465) (lf 1974465)) (node (lf 1513271053890756680) (lf 8265042170506912530496) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826438291503) (lf 1130533261996294212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3422740499) (lf 3391869) (lf 1071947978161913894) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 7527172394363048755240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007711) (lf 9298167931624653324364) (lf 1007711) (lf 1007711)) (node (lf 134706483601589) (lf 127550328258568) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 999903581552459926) (lf 13690830915) (lf 1108015258624950352) (lf 999903581552459926)) (node (lf 4228309023) (lf 116559775957036) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 16845832200) (lf 1892547) (lf 1892547)) (node (lf 9445854497302812360888) (lf 1071984262045827080) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1333122667058085924) (lf 963869286773473332) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 127008023044231) (lf 8265006135112823734324) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404873) (lf 1107970730551590934) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195139) (lf 1071946878649925646) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 882806693040783396) (lf 1409359877)) (node (lf 64324987412517) (lf 105563719991326) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704818709) (lf 8855392024062220468288) (lf 5704818709) (lf 5704818709)) (node (lf 62129856913489) (lf 140754334302278) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 10940039198) (lf 1044942878038360132) (lf 117110136283269)) (node (lf 1116998273120780468) (lf 9371864816135868874792) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1663131) (lf 131956428636256) (lf 1663131) (lf 1663131)) (node (lf 66528440377399) (lf 1071939182068416520) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1368227) (lf 16643981379) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 9150593961442522431532) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 138005219033096) (lf 6778560549) (lf 6778560549)) (node (lf 14020088513050675347516) (lf 1044916484389896204) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7181017131) (lf 1008916278163537992) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 136351522422836) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 1071946881670430756) (lf 7449976939) (lf 7449976939)) (node (lf 3195149) (lf 1044943972181000206) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1044925280483409956) (lf 1543577607)) (node (lf 134702591025301) (lf 138549069316126) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667591) (lf 136352864600136) (lf 7986667591) (lf 7986667591)) (node (lf 1990771) (lf 1071986464089030764) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 963864884028997667) (lf 1099005864776204392) (lf 118208171532435)) (node (lf 1564851) (lf 8855446054063609479208) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 9150593983432754987092) (lf 16980353181) (lf 16980353181)) (node (lf 136905775440055) (lf 1062940778772611080) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413499013) (lf 10604478494) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 105564793733166) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 17181138956) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544902398014) (lf 129754720993292) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11068532865973856010252) (lf 963886878959517780) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15570903238) (lf 7896071254737473241142) (lf 15570903238) (lf 15570903238)) (node (lf 68726792429613) (lf 1062940781927301158) (lf 68726792429613) (lf 68726792429613)) (node (lf 3260709) (lf 828744804740546580) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 101166210482214) (lf 1006739467)) (node (lf 11437512784544503578662) (lf 9372080983420424912926) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510272585) (lf 9372026963314640552008) (lf 6510272585) (lf 6510272585)) (node (lf 68727597867061) (lf 140754334695542) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 153933104447496) (lf 1008911880586788928) (lf 1153049061109858372) (lf 153933104447496)) (node (lf 8389107757) (lf 8264961094718503436332) (lf 8389107757) (lf 8389107757)) (node (lf 17248821469) (lf 9372081019704308629600) (lf 17248821469) (lf 17248821469)) (node (lf 66528440393833) (lf 1044942872669356040) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100617059377319) (lf 819749700650844204) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 131953073193006) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 101165002874900) (lf 15503777959) (lf 15503777959)) (node (lf 141304358969537) (lf 747678904554258446) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 16040452267) (lf 1144046257217454192) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 139650191573046) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 129754720993307) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408183) (lf 1098979474081218580) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1098960780235767830) (lf 1335429)) (node (lf 3557187603) (lf 7895990176750040891422) (lf 3557187603) (lf 3557187603)) (node (lf 102158438002440724053245970) (lf 112163071557696) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203907735727) (lf 140750642962500) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 3539325) (lf 8781695105466144456742) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 8265042157312772997160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 9372081008709192351820) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 738671705165299720) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1581215) (lf 1008918477656555596) (lf 8781713156148537688168) (lf 1581215)) (node (lf 8523341855) (lf 136350985551916) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 138001997414408) (lf 1925283) (lf 1925283)) (node (lf 1153058410180968632) (lf 1108015258624950280) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 128104447402149) (lf 963870386285101110) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 1130494776941264932) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 891803990382395406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 1062950678135930916) (lf 2483134469)) (node (lf 11363716799950764670996) (lf 109961766567966) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 117112149942421) (lf 9371909865326282195008) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657386792662138960) (lf 138004682096720) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 954862087049461892) (lf 1134993975838007326) (lf 1044943977549987910) (lf 954862087049461892)) (node (lf 516157) (lf 131952670539816) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 136355548954736) (lf 6510321741) (lf 6510321741)) (node (lf 69826975260727) (lf 882795691481792520) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29140078370853) (lf 17046986878) (lf 29140078370853) (lf 29140078370853)) (node (lf 21475369022) (lf 9372080991117006307372) (lf 21475369022) (lf 21475369022)) (node (lf 15638241445) (lf 137998641561612) (lf 15638241445) (lf 15638241445)) (node (lf 141304224719085) (lf 882795691481792524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15772000427) (lf 954875281658249292) (lf 15772000427) (lf 15772000427)) (node (lf 7047028805) (lf 8855392017465150701620) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 1107975678689460260) (lf 16040943819) (lf 16040943819)) (node (lf 3162383) (lf 127550328799246) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3228009) (lf 1107975676206120996) (lf 2617368583)) (node (lf 6936804533563976614036) (lf 9150539910550412492830) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 8265096218100487585864) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 1130538762238869612) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 11678277678) (lf 1099008063799459948) (lf 118209782210711)) (node (lf 1466539) (lf 9150666016837537234984) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 9372081013107238862932) (lf 6510338079) (lf 6510338079)) (node (lf 135805995245751) (lf 140748628738056) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113757855906) (lf 1116979579476443166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 12349300750) (lf 7986798663) (lf 7986798663)) (node (lf 141304358887615) (lf 1044943972181000204) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15906218149) (lf 1144030864054665300) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 8265042165009354391606) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 1098969578946330662) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309863) (lf 7231862348601457147924) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1207006482449645572) (lf 3277173) (lf 1098979475289178150) (lf 1207006482449645572)) (node (lf 101717107957911) (lf 8264916056523206393896) (lf 101717107957911) (lf 101717107957911)) (node (lf 991319) (lf 117661435084876) (lf 991319) (lf 991319)) (node (lf 68727329300533) (lf 91262015340552) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1269907) (lf 918844288233209928) (lf 140750776565830) (lf 1269907)) (node (lf 12685058205) (lf 8265006130714777223212) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 138005219033115) (lf 827459) (lf 827459)) (node (lf 1693419988264583272) (lf 108857020432392) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 127005875298439) (lf 963864888726962220) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 8265096203806836424750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1062934734143586324) (lf 66528037642341) (lf 66528037642341)) (node (lf 141304224751809) (lf 738672804676943886) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1071961176664260774) (lf 7379454321087469649950) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 129756131049668) (lf 9371900852629469298742) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298240007368016167084) (lf 138004682702958) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473723) (lf 8781695095570539806740) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 7231871364596804927524) (lf 1335431)) (node (lf 12282405043) (lf 9297942726354516951070) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 117660629778496) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 1044943975603830854) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3556941829) (lf 3441023) (lf 9076861025044543668262) (lf 3556941829)) (node (lf 136901614297269) (lf 9371846801737359360040) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 136353669906516) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 81369229328392) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1843393) (lf 14362632278) (lf 1153052362060709992) (lf 1843393)) (node (lf 12819292335) (lf 8265096202707324796972) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 138004279394312) (lf 7852597349) (lf 7852597349)) (node (lf 1007723) (lf 81365202747404) (lf 1007723) (lf 1007723))) (node (node (lf 12416524453) (lf 918839887569453120) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 112162266251316) (lf 4899528773) (lf 4899528773)) (node (lf 136904835670185) (lf 891802896575283236) (lf 136904835670185) (lf 136904835670185)) (node (lf 3482023) (lf 1098969576328445966) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 140749837729828) (lf 4630814725)) (node (lf 99517816152213) (lf 8265060166213724373022) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364932) (lf 8265060189303468556360) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194349) (lf 17181925456) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080563219) (lf 13087604776) (lf 140750777417798) (lf 2080563219)) (node (lf 516123) (lf 8265096200508301541416) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 139654620758136) (lf 15101305045) (lf 15101305045)) (node (lf 113038991888536552793096246) (lf 1062939679260966920) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 55528894341157) (lf 1135024762163740707) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581241) (lf 8264952088618760306734) (lf 1581241) (lf 1581241)) (node (lf 16443547845) (lf 16845832204) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345131196) (lf 1062939679260966924) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8633859947400709554314) (lf 1135019266753396812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416009) (lf 9150548929844295155764) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930667) (lf 101166211096614) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424537) (lf 1071984262045827086) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 9003056033251550101540) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 9298122870339612098590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 8265105225299742343240) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880243) (lf 1130537662861443182) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870386419851410) (lf 1135006070465912884) (lf 1108016362565845102) (lf 963870386419851410)) (node (lf 2056363) (lf 7084360466799689891884) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 9371954913417183887446) (lf 15101321431) (lf 15101321431)) (node (lf 135805189939383) (lf 127555697704968) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368103) (lf 11275567144) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9298059828740921819182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 129752774836238) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099733975230) (lf 130849266335756) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 25841409253391) (lf 1135024764311535702) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162635) (lf 9298077847537477845046) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639757) (lf 140748629696550) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391789) (lf 7231871355800711905300) (lf 3391789) (lf 3391789)))) (node (node (node (lf 25840603750411) (lf 3252619) (lf 9002893904764476096550) (lf 25840603750411)) (node (lf 135802102669479) (lf 7379508369780556333096) (lf 135802102669479) (lf 135802102669479)) (node (lf 696393) (lf 138552156323916) (lf 696393) (lf 696393)) (node (lf 112434676557187077582258228) (lf 127550328242184) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14832607389) (lf 963880277192015907) (lf 9076861042636729712710) (lf 14832607389)) (node (lf 16980091037) (lf 7896107278036934131756) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 16844439560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956300009) (lf 140750776483848) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8486322021408760414342) (lf 1135001674567352364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504451858498) (lf 8855446057362144362542) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 66527500509225) (lf 101165472858134) (lf 66527500509225) (lf 66527500509225)) (node (lf 9482770506747171700960) (lf 1071939182068416526) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1581231) (lf 94568603549726) (lf 1581231) (lf 1581231)) (node (lf 53331750395977) (lf 9371909859828724056118) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 138005219573878) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408193) (lf 828752501456273430) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 101165136740374) (lf 286725)) (node (lf 1974445) (lf 9371720695450234617886) (lf 1974445) (lf 1974445)) (node (lf 1513262256791060552) (lf 9298276005921082507318) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856897071) (lf 138001863278660) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 1153030367398641702) (lf 1215997190170861574)) (node (lf 105015642742935) (lf 7896071247040891846696) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900407449786155080) (lf 8265105227498765598796) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905641320629) (lf 107756703039496) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777399822) (lf 1135017065582231619) (lf 1108013059601662032) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 8265060173910305767468) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 91269867290632) (lf 1876131) (lf 1876131)) (node (lf 136905641238713) (lf 135247849717768) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727112241161) (lf 1008901984512376878) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 8264961099116549947444) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487591464) (lf 1062934734277804054) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 9482761497348356702400) (lf 90165322481678) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 8781397866791225835556) (lf 7158066364012550996100)) (node (lf 16308920467) (lf 7896026205547059920926) (lf 16308920467) (lf 16308920467)) (node (lf 6241820741) (lf 139650862661696) (lf 6241820741) (lf 6241820741)) (node (lf 1974385) (lf 1130537660177088582) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 1278019) (lf 1153055656166457382) (lf 99516339626117)) (node (lf 136902151184553) (lf 8855355982071061905448) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056403) (lf 136353804124246) (lf 2056403) (lf 2056403)) (node (lf 9298262528114529304756) (lf 101165136265224) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 352291) (lf 16107044931) (lf 9076897093423981297774) (lf 352291)) (node (lf 17114325151) (lf 9150548925446248644652) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 134150821412872) (lf 7315693605) (lf 7315693605)) (node (lf 2072701) (lf 127550328258572) (lf 2072701) (lf 2072701))) (node (node (lf 1400875) (lf 1116998271174115392) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 117659824472116) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052579047833768) (lf 1130531060825522212) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293449) (lf 891820483057057806) (lf 3293449) (lf 3293449)))) (node (node (node (lf 107763146588293) (lf 3195235) (lf 8781541981979301953572) (lf 107763146588293)) (node (lf 134702859493557) (lf 123155906297886) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269653250196) (lf 117661166649416) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248952557) (lf 1130538761970434152) (lf 17248952557) (lf 17248952557))) (node (node (lf 30238650327059) (lf 864785697394393132) (lf 17181376592) (lf 30238650327059)) (node (lf 1548459) (lf 8265105207707556298792) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 9298122900026426048596) (lf 14832803997) (lf 14832803997)) (node (lf 140204444672215) (lf 891803990382395400) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88255274414891845003001860) (lf 774706007795662878) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 9297978763947629002798) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 138004547862540) (lf 7449944167) (lf 7449944167)) (node (lf 69826975227999) (lf 91264834125836) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11068532865973856059428) (lf 16644276344) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490503876) (lf 9371954894725486215220) (lf 13490503876) (lf 13490503876)) (node (lf 68727060930605) (lf 137999850012710) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178789) (lf 1108016358136594446) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751537157) (lf 3375473) (lf 1153052357497307172) (lf 2751537157)) (node (lf 65425170161703) (lf 9371954882630858309662) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510272597) (lf 9150593976835685220424) (lf 6510272597) (lf 6510272597)) (node (lf 66528306159669) (lf 140753864188020) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 188437) (lf 12885450816) (lf 8560181070686570725444) (lf 188437)) (node (lf 8389140541) (lf 9297969755648862617644) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 9372063017957162926262) (lf 17181376520) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811084653856798556166) (lf 1116985077034582056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 116559910174766) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 747682760227078164) (lf 16040911015) (lf 16040911015)) (node (lf 141304359002337) (lf 140753326931980) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11142328850567594852390) (lf 1144037461124431968) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162573) (lf 131953610063926) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091597) (lf 16845832272) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391797) (lf 101165002522644) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1107986673470193686) (lf 1106053)) (node (lf 1080969475363537064) (lf 7527055295275178770462) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 12396716473473078755400) (lf 8855337980866691924032) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503521126143666995246) (lf 1071964473856475204) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 3416479) (lf 1098969576328790054) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 109962437656616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 9150666036628746534988) (lf 778267) (lf 778267)) (node (lf 139104933028069) (lf 129749619949576) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302685) (lf 13691805772) (lf 140753326932048) (lf 1302685)) (node (lf 8523341879) (lf 117659287601196) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 107762541953032) (lf 1892515) (lf 1892515)) (node (lf 1153058410315284664) (lf 1099005860212703240) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1333122667058085896) (lf 1008905283047260212) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1035945575462789314) (lf 9298023803242437673012) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835915977) (lf 140747891458070) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 1098968476816801806) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 891813892295540772) (lf 2483101701)) (node (lf 64324987297813) (lf 7896071241543333707806) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433429) (lf 8265105220901695832128) (lf 7852433429) (lf 7852433429)) (node (lf 62129722695761) (lf 138004279394384) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810733704834072708) (lf 10603749406) (lf 1062957276547874884) (lf 810733704834072708)) (node (lf 1116994424628740264) (lf 116559507521576) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9224371956932425629850) (lf 136354475212896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69827109511255) (lf 1098960780235292680) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1400995) (lf 16912449571) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 9298167914032467279916) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 17181138952) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050675216444) (lf 101165136265228) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7181033515) (lf 1080973872201597000) (lf 7181033515) (lf 7181033515)) (node (lf 5436416069) (lf 138550545711156) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 1130534359360454692) (lf 16040960235) (lf 16040960235)) (node (lf 3244301) (lf 1071965570347876366) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 1062939679261327396) (lf 2617319431)) (node (lf 103915996881045) (lf 139648580960286) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839052823) (lf 138551887888456) (lf 5839052823) (lf 5839052823)) (node (lf 7986913395) (lf 1130534364192292972) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 963864889196724268) (lf 1108013064030961768) (lf 118209782145171)) (node (lf 1564843) (lf 9150593959243499175976) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 9298167936022699835476) (lf 1826911) (lf 1826911)) (node (lf 136905775308983) (lf 1071947978161569800) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229502117) (lf 954849992890810398) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 7896071250339426730030) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 17181925388) (lf 7986864231) (lf 7986864231)) (node (lf 14093884496544365527102) (lf 135252279214092) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11611234469) (lf 1008922875233304660) (lf 11611234469) (lf 11611234469)) (node (lf 15570903236) (lf 8265006136212335362102) (lf 15570903236) (lf 15570903236)) (node (lf 59930162339885) (lf 1130533259983028262) (lf 59930162339885) (lf 59930162339885)) (node (lf 3309861) (lf 675621313334919188) (lf 3309861) (lf 3309861)))) (node (node (node (lf 111062084173963) (lf 3178869) (lf 1044936279760633894) (lf 111062084173963)) (node (lf 11437512784544503578646) (lf 7379472340983537303592) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967255) (lf 9372062992111659581512) (lf 8120967255) (lf 8120967255)) (node (lf 66528306044981) (lf 939622408) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 253979) (lf 1135012670153392192) (lf 9076861041537218084932) (lf 253979)) (node (lf 12953559221) (lf 9371765739143089799212) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 16844980251) (lf 140752589668572) (lf 140752589668572)) (node (lf 8121147509) (lf 1062957271447273480) (lf 8121147509) (lf 8121147509))) (node (node (lf 127005875314855) (lf 918828892453175340) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311429) (lf 136351119769646) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266164902) (lf 138001058529300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358904033) (lf 81369229328398) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12819226791) (lf 1135043456009207928) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 7896161326730020814902) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 129754721378412) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424567) (lf 1107986673335975956) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 9076861016248450646038) (lf 1597573)) (node (lf 7717953587) (lf 8264925058224903012382) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 8265060184905422045248) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 140754334285892) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 9003056034351061729318) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 8855337967672552390696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 117661971955796) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 747678904554258440) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843359) (lf 1135019264605519939) (lf 9076861061328427384936) (lf 1843359)) (node (lf 12953575607) (lf 138550008840236) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 10402529288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056315) (lf 140753326931976) (lf 2056315) (lf 2056315))) (node (node (lf 12416524455) (lf 1008906382558887990) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575395639430) (lf 8855337974269622157364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 101166076878884) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326211) (lf 91264834125838) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 1071957877390688292) (lf 4630618117)) (node (lf 101716973740197) (lf 8265042151815214858270) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 9150593972437638709312) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657386792527921232) (lf 138005084799056) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7822230220957683957892) (lf 918826688060915747) (lf 1062958376059502662) (lf 7822230220957683957892)) (node (lf 499755) (lf 138549740404776) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 138554572243056) (lf 8389402717) (lf 8389402717)) (node (lf 69826975031351) (lf 891802890870751240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 55528357437477) (lf 17046683715) (lf 55528357437477) (lf 55528357437477)) (node (lf 21475369020) (lf 7084360467899201519662) (lf 21475369020) (lf 21475369020)) (node (lf 16443613413) (lf 90170355646476) (lf 16443613413) (lf 16443613413)) (node (lf 141304224719069) (lf 891802890870751244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745452171) (lf 1008918477186793548) (lf 11745452171) (lf 11745452171)) (node (lf 4899512329) (lf 9150539922645040398388) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 1130538757407031332) (lf 16040943787) (lf 16040943787)) (node (lf 3211535) (lf 129749620490254) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 140748494864420) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 8265105202209998159902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 8855392028460266979400) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662547) (lf 140753327317100) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 1008901980485435427) (lf 1108015263054217324) (lf 118209782145159)) (node (lf 1466523) (lf 9372026945722454507560) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 8855446079352376918102) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 107764488110088) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412490009117514285188) (lf 1134993977985957918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55530505150469) (lf 9371810776238875213870) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986798631) (lf 16845832206) (lf 7986798631) (lf 7986798631)) (node (lf 141304358756543) (lf 1071965570347876364) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15906349229) (lf 1008923974744932438) (lf 15906349229) (lf 15906349229)) (node (lf 15772246155) (lf 9150485880549023481910) (lf 15772246155) (lf 15772246155)) (node (lf 110016824868412175078228012) (lf 1130537658029604902) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3326247) (lf 738671708118220820) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887797121270128132100) (lf 3309941) (lf 1107986674543935526) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 9371720700947792756776) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510256201) (lf 123158993305676) (lf 6510256201) (lf 6510256201)) (node (lf 68727329169461) (lf 12348129288) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 13422362659) (lf 8707908146763358076998) (lf 1269899)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 10401972232) (lf 827427) (lf 827427)) (node (lf 141303956300021) (lf 1044943972181000200) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 6715398561535624495238) (lf 1008900885000749100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 9150539919346505515054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 1071941933398343700) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224686305) (lf 891795194289242126) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11745468585) (lf 8264898036627138740254) (lf 11745468585) (lf 11745468585)) (node (lf 129757137707210) (lf 8265105215404137693238) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855504637150434525356) (lf 134152767889524) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506491) (lf 9076861015148939018260) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 7305658340891777351716) (lf 1597575)) (node (lf 12148170899) (lf 9371729702649489375262) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 123158187999296) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 1130531063107223622) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704687637) (lf 3506559) (lf 1153051258119880742) (lf 5704687637)) (node (lf 136902151184567) (lf 112161460944936) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827019) (lf 138552693194836) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 1044916484389896200) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123158188507292) (lf 14362001475) (lf 9076870070726705397868) (lf 123158188507292)) (node (lf 12819292319) (lf 8855392013067104190508) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 129752774836232) (lf 7047258181) (lf 7047258181)) (node (lf 2072827) (lf 90162369511436) (lf 2072827) (lf 2072827))) (node (node (lf 15637749925) (lf 12886179904) (lf 15637749925) (lf 15637749925)) (node (lf 57729259987013) (lf 7822338320538517733428) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 1130512369127571492) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 1107976775717404686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 78582687194285503361908741) (lf 3490145) (lf 882795692287361060) (lf 78582687194285503361908741)) (node (lf 134702322573477) (lf 9298077834343338311710) (lf 134702322573477) (lf 134702322573477)) (node (lf 990909030104334484) (lf 8855355999663247949896) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16175194345) (lf 1062977065811017832) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080563207) (lf 954870334661230632) (lf 127555697705040) (lf 2080563207)) (node (lf 417835) (lf 8855392010868080934952) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 139654889193596) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672243) (lf 1071946878649925640) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 55528894275589) (lf 1135024764781297750) (lf 55528894275589) (lf 55528894275589)) (node (lf 17248559289) (lf 9297969756748374245422) (lf 17248559289) (lf 17248559289)) (node (lf 16443547813) (lf 138001863180300) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513900345000124) (lf 1071946878649925644) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1417261) (lf 14228357204) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 9298122882434240004148) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478797) (lf 138001058676774) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359007) (lf 1108013059601661966) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 1153049058962374692) (lf 11208417415)) (node (lf 9002857885867424645268) (lf 9371909846634584522782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 8855401035659521736776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16309182643) (lf 1108016360619688046) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870385950048390) (lf 12215148598) (lf 140753461772398) (lf 963870385950048390)) (node (lf 2056347) (lf 7527082324569524437036) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 9150666042126304673878) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968363734) (lf 129754720993288) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30239724216359) (lf 954855490448949288) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 9371846805035894243374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 138004682096654) (lf 15638257863) (lf 15638257863)) (node (lf 9445881521099197104318) (lf 17180524556) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 61026049810471) (lf 1144031963566293078) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921869) (lf 9371864823832450269238) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639725) (lf 140754334040102) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457325) (lf 8560036929110215540756) (lf 3457325) (lf 3457325)))) (node (node (node (lf 25840603750407) (lf 3277175) (lf 891803991053746214) (lf 25840603750407)) (node (lf 135802102669463) (lf 8264952085320225423400) (lf 135802102669463) (lf 135802102669463)) (node (lf 991317) (lf 139651667968076) (lf 991317) (lf 991317)) (node (lf 112434528969722038816768052) (lf 17179967496) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 990895282651873428) (lf 963880277192015939) (lf 1153052359779008582) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 8265042159511796252716) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 85222083428360) (lf 1892581) (lf 1892581)) (node (lf 141303956299961) (lf 127550328799240) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8486322024707295297670) (lf 900815593455288366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 9150593962542034059310) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807751488355205487820872) (lf 101165137092630) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9482770506747171700928) (lf 747687700647411726) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1974447) (lf 7895981169550786134046) (lf 1974447) (lf 1974447)) (node (lf 62127843418185) (lf 8855446061760190873654) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 17181376539) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 7305649325995941199894) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 1044936278686892054) (lf 90119)) (node (lf 1581225) (lf 6715398556030482104350) (lf 1581225) (lf 1581225)) (node (lf 1513271052884082760) (lf 109964048269376) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574767) (lf 1130531062973005892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 3219847) (lf 1044926379995037734) (lf 1204243)) (node (lf 135802505322663) (lf 8265006128515753967656) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 8855446073854818779212) (lf 778333) (lf 778333)) (node (lf 139104664576213) (lf 108856348885000) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12819095703) (lf 13690830883) (lf 140753058463824) (lf 12819095703)) (node (lf 8523358271) (lf 9150503889449974857772) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 137999849668616) (lf 1925351) (lf 1925351)) (node (lf 141303956185273) (lf 17180524552) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 57727112224777) (lf 1116988375569465390) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 105565196386356) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205353373736) (lf 1071941933532561430) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162371) (lf 1044925280483049486) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3195219) (lf 9002758795676143108132) (lf 1089541)) (node (lf 8929043885775664726162) (lf 8264961087021922041886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852499029) (lf 7896161332227578953792) (lf 7852499029) (lf 7852499029)) (node (lf 62129856946281) (lf 1130538759688732742) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670533) (lf 864777994370547742) (lf 1153056755678101542) (lf 117108525670533)) (node (lf 864792845495992488) (lf 9150503887250951602216) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 138552827412566) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 82468740972552) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 16643981347) (lf 417827) (lf 417827)) (node (lf 9371810785588483047582) (lf 9298122878036193493036) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 138005084798984) (lf 7852564549) (lf 7852564549)) (node (lf 68727329366109) (lf 17179983884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3154485291) (lf 1135012669683630144) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 123157382692916) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 1062939682415673380) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326217) (lf 107757508788238) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3228003) (lf 9002902910864219226148) (lf 1105927)) (node (lf 101716973625493) (lf 131951999451166) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 123158724870216) (lf 1761367) (lf 1761367)) (node (lf 17248952553) (lf 140753058881640) (lf 17248952553) (lf 17248952553))) (node (node (lf 47832447049751) (lf 11543085091) (lf 1062977067757174888) (lf 47832447049751)) (node (lf 1548443) (lf 8855401018067335692328) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 9371909876321398472788) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672183) (lf 91264834125832) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 88255274414894044026257412) (lf 783713207050420254) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 7379562416274619760686) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 138004682096652) (lf 7986815079) (lf 7986815079)) (node (lf 69826975227967) (lf 1044926379994693644) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11068532857727317475340) (lf 16912711804) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127556839325892) (lf 9150666023434607001652) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722466349) (lf 1044926383417786406) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195173) (lf 140753461166094) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899282953) (lf 3408241) (lf 882806693175001126) (lf 4899282953)) (node (lf 65424633159703) (lf 9372026940224896368670) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120885333) (lf 9298167929425630068808) (lf 8120885333) (lf 8120885333)) (node (lf 68727329415221) (lf 140754334679156) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 188425) (lf 963875879145439267) (lf 1044942872669454404) (lf 188425)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 9372026976508780085344) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372058511608756486326) (lf 891820483057057800) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120682653817520134) (lf 1134999475544096808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 117659421818926) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 101165002088468) (lf 16577781959) (lf 16577781959)) (node (lf 141304358969585) (lf 140753461166092) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11142328850567594852366) (lf 1117024659453182064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468997) (lf 136351656640566) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091565) (lf 127555698122856) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424565) (lf 1062950677062189076) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 140749837615126) (lf 1138821)) (node (lf 1466419) (lf 95668115193886) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 1130534361507938372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 3441021) (lf 140748629082150) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 7822320299542938452008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 9372026965513663807564) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028053) (lf 130849265795080) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12953313437) (lf 954875276826345507) (lf 140753461166160) (lf 12953313437)) (node (lf 4228243487) (lf 123156845821996) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 138001863180296) (lf 1990891) (lf 1990891)) (node (lf 1121531563521933496) (lf 140753058463752) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1333122667058069512) (lf 1135006072613863476) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 963880284776317062) (lf 109963242962996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835915945) (lf 140754333909014) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227907) (lf 140748494503950) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 101166076264484) (lf 4630585349)) (node (lf 11363464594523139899412) (lf 8265006123018195828766) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 64327135043605) (lf 8855401031261475225664) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 129752774836304) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 954848892909928580) (lf 963859941058854942) (lf 1071964475802632260) (lf 954848892909928580)) (node (lf 1116998273120780456) (lf 117659019165736) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810525) (lf 138553498501216) (lf 1810525) (lf 1810525)) (node (lf 69827109511223) (lf 747687700647411720) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 9371954890327439704108) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 17181925384) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050138345532) (lf 747687700647411724) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745468587) (lf 1135017067730141256) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 139650057355316) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1098968479434702884) (lf 15906726091) (lf 15906726091)) (node (lf 3293453) (lf 1107994367903711246) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 1071946878650286116) (lf 4764803079)) (node (lf 134702859460773) (lf 7896161313535881281566) (lf 134702859460773) (lf 134702859460773)) (node (lf 7986667543) (lf 139651399532616) (lf 7986667543) (lf 7986667543)) (node (lf 7986896979) (lf 1130537662727225452) (lf 7986896979) (lf 7986896979))) (node (node (lf 100615985488007) (lf 1008900885470511148) (lf 140753059119208) (lf 100615985488007)) (node (lf 1564827) (lf 9298167911833444024360) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 9150666041026793046100) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421719) (lf 1098969576328445960) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229436549) (lf 963857192145567774) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 8265006131814288850990) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 90170355646478) (lf 7449927751) (lf 7449927751)) (node (lf 141304358953199) (lf 17181376524) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15906218155) (lf 1080980469271363668) (lf 15906218155) (lf 15906218155)) (node (lf 1663051) (lf 109963377180726) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1071947981182058534) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162407) (lf 6125057704176870785044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42334217674757) (lf 3195253) (lf 1062950678270148646) (lf 42334217674757)) (node (lf 93696104730988573316399126) (lf 7822194198753371848744) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794711) (lf 9372081006510169096264) (lf 794711) (lf 794711)) (node (lf 66528305913909) (lf 81365202731016) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286299) (lf 1135012667535679552) (lf 1153051260133146692) (lf 1286299)) (node (lf 16980123837) (lf 105564659515436) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 138004682096667) (lf 843877) (lf 843877)) (node (lf 8121147497) (lf 1098986069003108360) (lf 8121147497) (lf 8121147497))) (node (node (lf 100617059360903) (lf 11544002604) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 138550143057966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 137998642053140) (lf 1908841) (lf 1908841)) (node (lf 141304224751857) (lf 1044916484389896206) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 16040452263) (lf 1144050655263965304) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472097464516) (lf 8265096208204882935862) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 138004548485228) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359035) (lf 140749837598740) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 1153051257046138902) (lf 1138823)) (node (lf 3691405331) (lf 8855220868584682405918) (lf 3691405331) (lf 3691405331)) (node (lf 16309199059) (lf 9298077853035035983936) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 108862053679174) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 3383707) (lf 1153049059096592422) (lf 1220629)) (node (lf 106115288719541) (lf 9150485872852442087464) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 123159530176596) (lf 2056413) (lf 2056413)) (node (lf 136905641074869) (lf 101165002031112) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1581213) (lf 14227767363) (lf 1153051262549065832) (lf 1581213)) (node (lf 12953575583) (lf 139649520484396) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 16844980232) (lf 1876069) (lf 1876069)) (node (lf 1024123) (lf 140753461166088) (lf 1024123) (lf 1024123))) (node (node (lf 15637749927) (lf 1116992773615976502) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 9150485879449511854132) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 138001058660388) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424517) (lf 1044926379994693646) (lf 3424517) (lf 3424517)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 1098979475154960420) (lf 2483200005)) (node (lf 101716973740181) (lf 9150485867354883948574) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 9298167925027583557696) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 138005219033168) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087519248516) (lf 918841537642201128) (lf 1071965575314260038) (lf 954862087519248516)) (node (lf 516147) (lf 139649252048936) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 139654083887216) (lf 8389369941) (lf 8389369941)) (node (lf 113039213253971786519593046) (lf 90165322481672) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 29139809902597) (lf 1008923975214694486) (lf 29139809902597) (lf 29139809902597)) (node (lf 1581247) (lf 98967723868206) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 137999849668620) (lf 15906676933) (lf 15906676933)) (node (lf 141304224653533) (lf 90165322481676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15772016811) (lf 1080976071224852556) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 8265105214304626065460) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 140748495478820) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244303) (lf 135247849717774) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3342697) (lf 8707908128071660404772) (lf 2617434119)) (node (lf 9002857885867424759956) (lf 8855401012569777553438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 9150539933640156676168) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 140754334613612) (lf 16443662515) (lf 16443662515))) (node (node (lf 819742003734659206) (lf 12080144436) (lf 140753327554668) (lf 819742003734659206)) (node (lf 2056371) (lf 7084333445201925619756) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 9150593984532266614870) (lf 6376054815) (lf 6376054815)) (node (lf 140204310323383) (lf 108863999754248) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526037914533249156) (lf 900812294920405032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 109962840309806) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 138001863180302) (lf 6912794663) (lf 6912794663)) (node (lf 9445881521099734106334) (lf 140750776483852) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1062952877763674276) (lf 1080981568782991446) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 112162400469046) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091627) (lf 1107976778201088038) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457321) (lf 8560027921910960783380) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1207006484530044938) (lf 3162487) (lf 140749837746214) (lf 1207006484530044938)) (node (lf 105015777091735) (lf 95668786282536) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967253) (lf 131955086458956) (lf 8120967253) (lf 8120967253)) (node (lf 112434676557187077582389332) (lf 108856348868616) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12684861589) (lf 13422362691) (lf 8781695123058330501190) (lf 12684861589)) (node (lf 12684992669) (lf 109962706092076) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 16844423176) (lf 843843) (lf 843843)) (node (lf 136905775554793) (lf 1071965570347876360) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8486322024707362447522) (lf 1080958479038808108) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 8265105211006091182126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 140754333892628) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304224686273) (lf 82468740972558) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1433773) (lf 6641602572536254922782) (lf 1433773) (lf 1433773)) (node (lf 1062970472097464516) (lf 9150548930943806783542) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 138005085356148) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3350935) (lf 1153051256911921172) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 747687703466000420) (lf 1204363)) (node (lf 16308936883) (lf 98966650126366) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 131954281152576) (lf 16309182611) (lf 16309182611)) (node (lf 1144046262788374702) (lf 1062958374113345606) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339626131) (lf 3539327) (lf 9076870032243798425638) (lf 99516339626131)) (node (lf 136901614297257) (lf 7822338313941447966760) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056415) (lf 139652204838996) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513108) (lf 1071938082556772360) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1335331) (lf 15033720928) (lf 9076897092324469669996) (lf 1335331)) (node (lf 17114325175) (lf 9371900847131911159852) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 138004547862536) (lf 7047258149) (lf 7047258149)) (node (lf 2089211) (lf 91262015356940) (lf 2089211) (lf 2089211))) (node (node (lf 128105521160357) (lf 954868684588482624) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063144) (lf 90170356006948) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178761) (lf 140748628738062) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 9002893903664964468772) (lf 11074183301)) (node (lf 134702322573461) (lf 9371864810638310735902) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364884) (lf 9298077857433082495048) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248952559) (lf 1130533264412213352) (lf 17248952559) (lf 17248952559))) (node (node (lf 3691241495) (lf 1080971124227833896) (lf 129754720993360) (lf 3691241495)) (node (lf 94905178124558540946620442) (lf 9150539916047970631720) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 8265105231896812109908) (lf 16980386013) (lf 16980386013)) (node (lf 136905775538391) (lf 1098968476816801800) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88253503491431971867082756) (lf 1135024762163740739) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559289) (lf 7084369475098456277038) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 16844980236) (lf 15369543845) (lf 15369543845)) (node (lf 9445872513899808129212) (lf 140748494503948) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 24741897609229) (lf 14362574934) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028745) (lf 8855446060660679245876) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478765) (lf 1130511269750145062) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408159) (lf 140753058463758) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3211631) (lf 8781713118765142343716) (lf 13355901063)) (node (lf 1499191) (lf 8855446048566051340318) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 9150548940839411433544) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056519836713138) (lf 1130538762373087342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870386419851398) (lf 918839888039215168) (lf 1108019661100728436) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 98967589650476) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 9298239994716249522262) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363702) (lf 130854232637448) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 56628003282983) (lf 963862689703706664) (lf 56628003282983) (lf 56628003282983)) (node (lf 117111747322053) (lf 112161863598126) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 17181138958) (lf 15638257831) (lf 15638257831)) (node (lf 9408965512754617893054) (lf 1071984262045827084) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 61026049810447) (lf 1080987066341130336) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710789) (lf 116560447045686) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 107764488822852) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359023) (lf 8781397857995132813332) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9961448981879698046982) (lf 3309943) (lf 8560181054193896308774) (lf 9961448981879698046982)) (node (lf 100617327796375) (lf 8264961092519480180776) (lf 100617327796375) (lf 100617327796375)) (node (lf 794697) (lf 8265096220299510841420) (lf 794697) (lf 794697)) (node (lf 112434676557187076642734132) (lf 90162369511432) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1302559) (lf 963880284506996808) (lf 1062977062656868432) (lf 1302559)) (node (lf 1564735) (lf 9298059827641410191404) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 85222217662472) (lf 1925349) (lf 1925349)) (node (lf 136905775456441) (lf 129749620490248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1384489) (lf 11678220334) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 9298167915131978907694) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205487820840) (lf 138001058545686) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 9482770506747171569856) (lf 101166075904014) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1417385) (lf 8264916051025648255006) (lf 1417385) (lf 1417385)) (node (lf 62128917192781) (lf 9150593966940080570422) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574827) (lf 17181376667) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473729) (lf 738672807629848598) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 1062950677196406806) (lf 548871)) (node (lf 1974441) (lf 7084333437505344225310) (lf 1974441) (lf 1974441)) (node (lf 1513271053890756684) (lf 7896107289032050409536) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 69826438324271) (lf 1062957274601717828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 3375485) (lf 1062940778772955174) (lf 1543675923)) (node (lf 135801968320663) (lf 9371810772940340330536) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 9150593979034708475980) (lf 761883) (lf 761883)) (node (lf 139104664576181) (lf 5368823816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14966579351) (lf 13691543628) (lf 1071986461069115472) (lf 14966579351)) (node (lf 4228309039) (lf 9371864818334892130348) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 12349300744) (lf 1990887) (lf 1990887)) (node (lf 1153058410315284712) (lf 1062977062656868360) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1333088032240467976) (lf 12080873524) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 127007083520135) (lf 7896071253637961613364) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803303) (lf 1098963531296833558) (lf 136905372803303) (lf 136905372803303)) (node (lf 3187075) (lf 1062939679260966926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3293523) (lf 1153012775078117412) (lf 872488965)) (node (lf 1482805) (lf 9150404802561591132190) (lf 1482805) (lf 1482805)) (node (lf 7852433477) (lf 8265096213702441074752) (lf 7852433477) (lf 7852433477)) (node (lf 62129856946257) (lf 140750777180230) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136348821) (lf 900806791725080606) (lf 891820490707484740) (lf 117110136348821)) (node (lf 9150449853405433594024) (lf 9298077839840896450600) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 2056395) (lf 139652339056726) (lf 2056395) (lf 2056395)) (node (lf 69827109511283) (lf 1044917583901540360) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1351843) (lf 16644333688) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 135250333057032) (lf 7852564517) (lf 7852564517)) (node (lf 68727329366077) (lf 738671705165299724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3020251147) (lf 13423050824) (lf 3020251147) (lf 3020251147)) (node (lf 4899528713) (lf 131953475846196) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 1130533259848810532) (lf 1925227) (lf 1925227)) (node (lf 3178765) (lf 108857020432398) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3260771) (lf 1153030367264423972) (lf 1006706695)) (node (lf 134702591025317) (lf 136350046027806) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839151127) (lf 131954818023496) (lf 5839151127) (lf 5839151127)) (node (lf 1153054011731837160) (lf 140754334580840) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615985488019) (lf 11544059948) (lf 1071984267011932264) (lf 100615985488019)) (node (lf 2056381) (lf 9298122875837170237480) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 8855446078252865290324) (lf 14832738461) (lf 14832738461)) (node (lf 136905775440087) (lf 1044926379994693640) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125906229469349) (lf 810734804814692382) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 7527136368864564609070) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 138005084798988) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544902529086) (lf 140748628738060) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11068532865973856059404) (lf 17046929534) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127556839325892) (lf 105565330604086) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792429645) (lf 1130531060959739942) (lf 68726792429645) (lf 68726792429645)) (node (lf 3227941) (lf 6124994653782087483412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152082650513412) (lf 3457393) (lf 891813892429758502) (lf 9740205152082650513412)) (node (lf 11437260579116744491030) (lf 9298275992726942973982) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 712789) (lf 9298239987019668127816) (lf 712789) (lf 712789)) (node (lf 68727597867093) (lf 140753998405750) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 172041) (lf 963875884313002048) (lf 140750642348100) (lf 172041)) (node (lf 8389107765) (lf 7896026213243641315372) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 9298276029010826690656) (lf 17248821471) (lf 17248821471)) (node (lf 2039929) (lf 107757508788232) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120685952352403462) (lf 810742501396086828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 123156980039726) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 101165472841748) (lf 16577781927) (lf 16577781927)) (node (lf 141304358969569) (lf 738671705165299726) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11745452199) (lf 1135039057962696816) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 138550679928886) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 138004280049768) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359031) (lf 1071957876316946452) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1044917583902015510) (lf 1204357)) (node (lf 3691421747) (lf 7822203200455068467230) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 9371846814931498893376) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 1130538759554515012) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 3473789) (lf 8707908129171172032550) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 7896107275837910876200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 9298276018015710412876) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 17179983880) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15100797085) (lf 963882481382768716) (lf 1108019656671526992) (lf 15100797085)) (node (lf 8523341871) (lf 131952938975276) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 108862053597192) (lf 1925315) (lf 1925315)) (node (lf 1153058410315186360) (lf 1071986461069115400) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11342766245) (lf 12215091254) (lf 11342766245) (lf 11342766245)) (node (lf 1035937878814244998) (lf 7896107282434980642868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803301) (lf 747687708499165220) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293443) (lf 882796790993436686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1044936279626416164) (lf 1409392645)) (node (lf 11363716799950764785684) (lf 9371810767442782191646) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134704470319301) (lf 9150548936441364922432) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792662171728) (lf 138004547862608) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 954862087519248530) (lf 1008895937332641822) (lf 140750643200068) (lf 954862087519248530)) (node (lf 1116998273120764072) (lf 123156577386536) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510321749) (lf 139653010145376) (lf 6510321749) (lf 6510321749)) (node (lf 66528440148023) (lf 101166075904008) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351717) (lf 16912449603) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 9372026947921477763116) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 16844439564) (lf 15638241477) (lf 15638241477)) (node (lf 114852565098911132447113276) (lf 101166075904012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11611234443) (lf 13691486284) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 8265096207105371308084) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1130537657895387172) (lf 15906726059) (lf 15906726059)) (node (lf 3326221) (lf 140750776483854) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543626759) (lf 3211625) (lf 1098968476817162276) (lf 1543626759)) (node (lf 134702322458773) (lf 8265096195010743402526) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 7896161336625625464904) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896947) (lf 1108015261108060268) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171532423) (lf 1135001675037114412) (lf 1071986466035187820) (lf 118208171532423)) (node (lf 2056383) (lf 9371954888128416448552) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 9298239993616737894484) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421687) (lf 1107976775717404680) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6641602578041397330052) (lf 1008893188419354654) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 8855301942174068244526) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 137999849668622) (lf 7449927719) (lf 7449927719)) (node (lf 141304358887647) (lf 108857020432396) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12684992677) (lf 1135023664799907924) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 7896107283534492270646) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623630630956) (lf 1130534359494672422) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227943) (lf 828752501322055700) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1206988890263601156) (lf 3228021) (lf 1071957877524906022) (lf 1206988890263601156)) (node (lf 101717107957927) (lf 7895981175048344272936) (lf 101717107957927) (lf 101717107957927)) (node (lf 712777) (lf 116561923440716) (lf 712777) (lf 712777)) (node (lf 68727329300565) (lf 90162369495048) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1302683) (lf 918844280247222307) (lf 1044943972181082182) (lf 1302683)) (node (lf 12685058221) (lf 7896071249239915102252) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 138005084799003) (lf 942181) (lf 942181)) (node (lf 8121131113) (lf 140750642249736) (lf 8121131113) (lf 8121131113))) (node (node (lf 127005875364007) (lf 954857689472204844) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 139649654702126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243881) (lf 1044920335634071572) (lf 62129454243881) (lf 62129454243881)) (node (lf 141304224751841) (lf 1071938082556772366) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 131403384971431) (lf 1144052854287220860) (lf 131403384971431) (lf 131403384971431)) (node (lf 120960038027460) (lf 9150539923744552026166) (lf 120960038027460) (lf 120960038027460)) (node (lf 9298240007368016167116) (lf 130854233006190) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391803) (lf 882786896194338836) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 828753601907441700) (lf 1204359)) (node (lf 7717969971) (lf 9150368773764572102686) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 116561118134336) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788374758) (lf 138001997496390) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3556941843) (lf 3408255) (lf 8781713119864653971494) (lf 3556941843)) (node (lf 101717107974313) (lf 9298059825442386935848) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 131955623329876) (lf 1810587) (lf 1810587)) (node (lf 139104664461525) (lf 882786895388639240) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1843357) (lf 14362001443) (lf 9076870068527682142312) (lf 1843357)) (node (lf 17114341567) (lf 7896161321232462676012) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 127553751547912) (lf 7315726437) (lf 7315726437)) (node (lf 1040507) (lf 1108019656671526920) (lf 1040507) (lf 1040507))) (node (node (lf 128105521160359) (lf 1144014371380248630) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 9371846808334429126708) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803241) (lf 882795697320525860) (lf 136905372803241) (lf 136905372803241)) (node (lf 3449251) (lf 1071947978161569806) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 1107986674409717796) (lf 4630683653)) (node (lf 134702591025331) (lf 112160789856286) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 112163608428616) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363565) (lf 17181139024) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1237015) (lf 11275624488) (lf 1098987173078532166) (lf 1237015)) (node (lf 516139) (lf 7896161319033439420456) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 138555109113976) (lf 8389369933) (lf 8389369933)) (node (lf 113039213253971786519593014) (lf 1044925280483049480) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 29140078338053) (lf 1080981565829988387) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559225) (lf 7896017207143898185774) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 12349300748) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345131228) (lf 1044925280483049484) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15771984011) (lf 1117004868243882060) (lf 15771984011) (lf 15771984011)) (node (lf 7047094345) (lf 8855401024664405458996) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 140754334023716) (lf 1941613) (lf 1941613)) (node (lf 3326223) (lf 17180524558) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764917767) (lf 3195245) (lf 8781695104366632828964) (lf 4764917767)) (node (lf 9002839869819446395028) (lf 9150548917749667250206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 9371900862525073948744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880275) (lf 1099009161364930670) (lf 16577880275) (lf 16577880275))) (node (node (lf 963857191810515078) (lf 963869282075574307) (lf 1099009163311087726) (lf 963857191810515078)) (node (lf 1400987) (lf 8264925065921484406828) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 9298167937122211463254) (lf 8523603999) (lf 8523603999)) (node (lf 140204310192311) (lf 12348686344) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113556504708) (lf 918826693429919784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 8265042160611307880494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 138004279394318) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099734106302) (lf 127550328799244) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1433647) (lf 1117010365802020950) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 1130538757541249062) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375405) (lf 828753600833699860) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1207006484530044932) (lf 3211639) (lf 8560172046994641551398) (lf 1207006484530044932)) (node (lf 101717107859607) (lf 8264925063722461151272) (lf 101717107859607) (lf 101717107859607)) (node (lf 794709) (lf 136353133035596) (lf 794709) (lf 794709)) (node (lf 112434676557187077582389300) (lf 5368807432) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14832345237) (lf 13423370312) (lf 1153049061244076102) (lf 14832345237)) (node (lf 16980091053) (lf 7822320301741961707564) (lf 16980091053) (lf 16980091053)) (node (lf 942187) (lf 10401988616) (lf 942187) (lf 942187)) (node (lf 136905775554745) (lf 1098987168514752520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8486285992611741450374) (lf 1116987276057837612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 738675561106538518) (lf 62129453998121) (lf 62129453998121)) (node (lf 141303956250849) (lf 1044917583901540366) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1433769) (lf 7527046288075924013086) (lf 1433769) (lf 1433769)) (node (lf 129757137707204) (lf 9298122883533751631926) (lf 129757137707204) (lf 129757137707204)) (node (lf 9298226494919463764140) (lf 135252279517302) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375425) (lf 6125057705276382412822) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3244369) (lf 8560036937906308562980) (lf 1335435)) (node (lf 12282388627) (lf 8264952079822667284510) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 136352327729216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788341934) (lf 1130533262130511942) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108525670547) (lf 1335363) (lf 1153052357631524902) (lf 117108525670547)) (node (lf 136902151184565) (lf 7896125290236420390952) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826971) (lf 123159664394326) (lf 1826971) (lf 1826971)) (node (lf 9298276040563618513076) (lf 1107966880112607240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 303139) (lf 15033172035) (lf 1153055660864077932) (lf 303139)) (node (lf 12819226783) (lf 8265105209906579554348) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 130852286480392) (lf 7852630117) (lf 7852630117)) (node (lf 2056435) (lf 108856348885004) (lf 2056435) (lf 2056435))) (node (node (lf 15637881001) (lf 963875883843240000) (lf 15637881001) (lf 15637881001)) (node (lf 5436416071) (lf 9298077846437966217268) (lf 5436416071) (lf 5436416071)) (node (lf 8855486620552901755048) (lf 137999715794980) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211529) (lf 127555697704974) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 891802891542118436) (lf 13221666949)) (node (lf 103916265447589) (lf 116558836432926) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098995421161226388) (lf 9371864833728054919240) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347177) (lf 1130534363923857512) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5838725143) (lf 1116999921246863400) (lf 130854232637520) (lf 5838725143)) (node (lf 1564861) (lf 9298113868637915480104) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 8855401042256591503444) (lf 14832804045) (lf 14832804045)) (node (lf 136905775538359) (lf 140748494503944) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88255274414894044227608610) (lf 1135030262339436640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2105537) (lf 100067235512366) (lf 2105537) (lf 2105537)) (node (lf 9003074085041038983332) (lf 138004279394316) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9335178535360133824700) (lf 101166210138124) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 59926403915789) (lf 15033663584) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 9150593965840568942644) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930564993069) (lf 891803996086911014) (lf 59930564993069) (lf 59930564993069)) (node (lf 3440927) (lf 1108015258624950286) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 9076861023945032040484) (lf 13356032135)) (node (lf 30239992635415) (lf 9150593953745941037086) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 9298122893429356281928) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 140753461534830) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 12885426211) (lf 140753864425588) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 7896017206044386557996) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 9298276023513268551766) (lf 14967038111) (lf 14967038111)) (node (lf 9372063017957968232630) (lf 134152767569928) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 56628540203047) (lf 1008898685977493544) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 8265060175009817395246) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 17181925390) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002361) (lf 140753058463756) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 61026049777679) (lf 1117015863360159840) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 117659958689846) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 138001864130628) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457327) (lf 882806691967041556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1215988393071165446) (lf 3424633) (lf 8781541983078813581350) (lf 1215988393071165446)) (node (lf 135801968418983) (lf 7379562412976084877352) (lf 135801968418983) (lf 135801968418983)) (node (lf 991329) (lf 8855392030659290234956) (lf 991329) (lf 991329)) (node (lf 139104933028083) (lf 91262015356936) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551816850382935736334) (lf 1080973872671359048) (lf 1071984262045827152) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 9371846803936382615596) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 90170355646472) (lf 1990885) (lf 1990885)) (node (lf 141303956283625) (lf 130849266335752) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 22542605918217) (lf 954858788983832622) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 9371954891426951331886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 882790749182656534) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 9482770506746634698944) (lf 882795691481792526) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 16174653609) (lf 9150359766565317345310) (lf 16174653609) (lf 16174653609)) (node (lf 62128917192777) (lf 9298167919530025418806) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929839) (lf 17181925560) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506497) (lf 828753600967917590) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p29973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ee31f9052900b1b841438ffc86b34124825927b2512407402592630f3e22144029195077e40ec1a0802d06b20f9c79a52898ab64a1e93b902ca50b1c148295283836a0b721c7c3bf071d480e9018804a50300b422f527ba4f6412293fc1210aaa05928dfc55d237d49ee93d880f24ea40b4373827b033e49aa93ec343024215540b2837f04ba1114370527ba05a49d440786fd0ab209ec0cf8a95078614bc2ce82090559203e81f804d20a249cc40788830f3a498a93cc81724d2058a93bd1bf24eb03947fe527386861544224837ea4e307b48db526f81ce3f4a936d171102149ae19c82aca4d320cc3e8526789360fb2932c55f0e9a489c2868618a4c7494c03352618a2e160292fc58124bb47b4426445f86821494213835a88bb117424c845ea317017c8c5525b8826116a92cc6510a72144a92bc42906b544ee1a4913aa4ab099402a52538056009c79a52518aa2113c1bf4107820e48c2148c8330f450a3e14782c90521493e29687030b4101560908054a49b186c31087650eb1492e3e7924990f21ed2923c00f00160352922c00b01ad01562a4805502c90e2e32886f70dc1096e1a5838a84af096c1608256a2df03ac38b84cf06221d2489981009717017c8b74ad995c62e2c1748ad895c70b8c16f82e115c5037624a848f063a1d6206cc0dd002e0362921c6c5086549062a285190c9615ec426888310ea1ada2fcc08b015517d62fc84fd0be948fe25d83f6a47b223c3edc8690fb548ee2a38580a47306940f252378a7a055a218c431095548d632885390d3d48ce18c8288a463022c06b522f89f613f430c50bfa17642fc31290bca45b1fd442a522b8a6a457a371c883101e48520a0c11f006206fc0a046df8dbe141c371417b8ace05ea914c349097212ec1ba489991321fae44087eaa44f157c3a686dca44b1b7436d828708b1488e20a865ca4432044436c88510d9487e09581af004548763758d22a3fb01348fe521b83ae186a90cc0190a25485e2aa921586860df286ec6ef21b9484e3cf8066a4230d0c02c837e90e3217c438520f84320b72906c03f0159482e09485630a2548269048ef300b23b1a904c04b009a41f2903c7cd0f39481603387c58f8a480e442879ea4031f3442648239066208a8ffd1ed103547f61a1837d00ce203c441879ca3f70eec1d08d108caf144c38f8657095547e608f80310a3a05128fbc5570b3947d615e87f7112a1fb28f9c11f22d2051243fc30106591e5e3cb887e8e530b8c39451f186820d628f7c34306f147b6441880ea3d7125c25483eea3d3047c0a047298e2a1ca28f3c71505ce1ca2329c71f0ca547961a0851b075a0d628f1c7ab0f8d194e32984aaa3c3146c1d88580a3bf1a6c39d51dd811602b28edc4e106461d6a8ecc4bf06ba0fba8ebc71d09ba1b5c3ac51d581d60c2405e8100a3570c048d551d38d2e1a1428951d185d2173439651cf89ca0cbc8e6c83b107a1ffa8e5c71b09821a3439f4865896e1704432478b862e1d6a39ec4c50e7902d638d873b0e7a19442998512815f02bc00780b48f1300243c58788872701741c951c98e3a1aec3ac84990cb9471e272874b238b44c441a47b991021ee21c9c34b08aa15941c951c386421d728e0c52f06d946fe0948277032e05e28dec51d028146ee094819304ee05e2219c31d0ead10be2178433095546e62ae8178a36f04a42ae819502ed46d6296859ca36712fc1f951b18d2a1c328d7c219051546b601f80b0a3570b8c19751a9807e10dc05851a78116036a3aec71d0eb946961a481270082008a8d1c4130955468629a83eb06e91e463c88872a33f4664427519d8a7a01041b8519b9066202a8ccc8850f89465e11382a8a32b156c8c85193811a0b72035c0f300d507ae0f581e705b920ae42f882a871b0d2c1c6519186960e3a8c5c34b2315463e11d853b0caa1a8a8c1c4d116191eee8c187baa31b1c740bd85630ace1d728c5c569071d46262b38178a30f04a40bd5185811603528c1c89510694606052809f004545fe25f843aa2fb0d2c1c9517ba2d613928bcc1290ad205ea8bbc5fb0c5d1eae43c87aa90b321e442c517589760fba8b9c71b0e7945c64428804a2df15a40bc516d90b221e440347d991161f628b5c889106d45a640588330f95459e2db8632a2cb16641e54829900a2214414512f89f244bc40147578e3a1d5a8b1c805110a213a8b0c66905ce1caa8afc5ab0be1218e431862e8b4b1f94440888c8b47168c27d85a4a2bb141c2868616912713ec27e861690cf157c36e48639126225443147998f32219a8add131110d456614982d103e1455e095812d05b9455638d82f70bda1cfa89ec2ff2279454e89f832a95fb0b8c1708afca2a308bc8a7c7f90fc7222c3f1514d869a0d3c255514b869615848a4c05d071d451e2e181c6a28b08648a1c1ad05de0b728a0c7150cd20cac394913f91121fe289ec20f04d544ee29c83728f9b220c3e6461fa2560cc230ec61d0a0a187a420c7f706552006195879b8f3620023c3c787108213e23efc8690fbd1f7644a87dca273104c21e48658c5e1cb443288899116222289bc7f7226b22543dd513391361f0641e87c0a2632254449512f91062102896c32f2257224c44a87f686671344523433186660ac4198512981d613441818100a24b4494658512785fe0cc2892c3fd18ed) (ReplayFast.packedGroup 6 0x1a404048fd8ac2464242ac5ab0bdd205e18c91448fe720f43f947d38fea1f4a3dac08b23ba008c26383d107e51e8e900857e886b13748e1438b806e47848b1838a86e748042c0428782520a1c8c44359a4ba15fa041ceb506e605f48168083009a4a7c81f408386b23ad41b98183203a40b40be92a906b23ad41b98183203a04a4816817d207e0d0c2a383a9086a11141bf881310f21ed43d18fd301ca3ff413b805b230a05cc07e81d701063e0a3d1ceb506b240fc2a38343075210d4222837f102621e43da837303064074094902d02fa1e8c7fe827700b605cc0eb8f351f0510d61ac8eb5207e0ea41b98183203a04a4816817d086a09dc02d81732556204c43c87b506b23ad41b98183203a05f402d8129205a09dc0b98f8303ae036407e8082900b04a413c856702e905e6094817902ee09bc0f547a381c23ad2229c12925210dce75a8359077a0dca1bec05f23210dce75a8805203a012c1ac8805203a1524956834b06e63ad440b904d1fa64a747fe845108a6215481d87a306f921561ac91e10f47214c41987a324c5205e1ac86ed20a2115493a4805a55a40b475a819325510e2e1a0851b24ad0df601f83591b3e36742c092610a2a1464825904f086e0dd48d0880486e73ad41ac902d071610d41be90510a8a489c045837300ba414c8d3901d04ba048402581650fa61fd442a91a886e7489c1ac837d20a2151421a838b205a3ad42b6903f079201349398449102e23f462e8a8f10660a7442991a723c21604953800b207614541b9904ea44f49bc75a505383262e2a1bec435205a3ad413d904d1fa6469c022805d06fa40fa826c0e71d6910d694e8ffc871740b475a83590dce1bb43779051209e414c3288435203a152402580e51ffa09ec1c592270aca4134957903ea54b0d0c95244358ace09e41c54431886a10c2959c12103be058a1adc34106b54ac60908164a55f3e0c93cc1212536077c93c52ada07e3ad4026837d86fa1fd43d2926286fb0d642a3834310320df20bdc05b02520a1c0bd52ab83da4a6c82652a9971649d2953c5190dde48ea8d4d1e10b0240ec28c904f049246a25c5c12917154a96225837ea53f012c94f812920394a7e0258049203a3ff45c5c27717154a462b39290a45b16ac3a68616a293214c41987a300cd41263d2922d0afd1fb691687a486b31fb41ac83952092156c1a59149253b039475a5149a2923ff242ec34b00ba11541c848438b52182c27c885d110a210a942c4bf08790dce21b8372a38f133c8e3512f8c76167a42bc88510ad1fb681f87ed06b121f6292842d0cf51ec644187b08fdb0e9c75a47d1912a1fb415e435986b21f4475a805d24e90e3e2ad838e8fa34124816928520920d6481f929d203a155475a902d008a4a7c0cf87d101ce205c7e98833067221f415782ad225e092412e9051209e112432586eb0d711f4681f92732536414482685590c761f4294fc061253b3ad402d9274a4fb49f494dc54d24294a66286861a86b30d6475a528f82522e2a8dcc6cb051d110e09491b8887f10fc2488442a51b1e4433d528b8d961172943c34906e549f60409249102549ee27e861aa4ef15642ce526b8942126c22b5269902e4a3435c512f84f60ab2120c241046a0b7243ac5a90ba1203e2d4912e8fa316742d1878b8a5e0f0a2d0c5090a16008a2cdc27105b913ce9348816871f14bc2cd4359a0920d6494c838f02fa1454279855b2542203c2ce44f38b420e3c943901d205a05f481f90510096145427984ed2536155c8269273102e20cc3e8929f04ba49aa2d0c38f205a05f428a84ed1b3e156493b859d0b42412c322863b0a3e1484827903b0ca20efc81f929d07161b7426e878b0559203e81d852124f6412a1c7d299071d20161f484aa8d6f1aec28944f1809a49ca1c7c38f251e13c2142c19510e909fe13f828505b913c635b838f0a2a40b40cf8874871f412c290903b069213c42ad838e89e340fc27886b78ab2203a278c04d2096147c82792630f4a1fd440c927320a2194427884ed0f4a1e8c3fa883310321f441bf927d088a112c402901c86b3412435b8358a5130efc2cf46b7a5321adc295817d2512156c94552898d6e49dc828817d207e01342a892890aba155c80e904d205a49cc40b88330fa249ac090825d253d4a8e442884309f14a36419887ca51314ac0be928aa4ef14ac0be855910eb19042ce480b825205e235bd2990d6d1e463c8880a90e7220c43a46b7a4ee156c825817d254240ec01692a320a24a2480e804b205a1adc946859d0a5a413c375864b084e117c405883310e619ec11382aa8d6f41442a9812106820974946859d09fa14b482786eb0c96117c405883310921f4443e84f902ce1adc2d481d70e8218648265289a51249da951c17d205a03947fe827b24d54a862ad83bf0a5e168293bd299207e49dc816529f82ce077c7c1527782fa49dc80e855524d64a76026825d01ca039c7fe8fd304f60ce482882af24e611241248817209e20cc375864b10fa1ae294dc59d251b191482952778aba49da79ac08100d23cd21acd04906b24a349479299a50a40b2947d02d0c82156c295928ea52f16ac2f9459b877e166a948c27902f14a36948928d20394a562d5861aa51b40fc929928ca52718d42ab861aa5234124943c55d250d4a3e0cf859ca51b15548fe528b8b3a)) (q (ReplayFast.packedGroup 6 0x3c4402492f51ec2446c890911300de147497b9108a5f3009c03352f7804e150c3149049a092019a97ad12122263c441dd9108a5e7077c1fb43598a8618a41ac52f1807e488a1b8c52f06e106760ce853125cb09140aa512180de446c9728f612242065484c854f1f7e01a40ef9160a5b301748ca52c58a5247c2950c54f004e4b62890cf6100de446c788910907724bc4869806f22424b1496692a0a58b44247b08f1121d60fc41d792c4a243448482f9109072a3c447b0802725ca01bc88d80670f3e45c497492f921d54ba629491d6a2434b94037911b25b64bcc88492f521d64b6c97485311e223d8401392e500de0f84033879f040645c42ce91f10a4a448437f911ca5eb4b6c97485311ec201bc88d8f1125ea4bdc97cc3bf25e343e42a692f0a5ef080c2cf52f5a5b64b94037911b25e7156c2ae90f9213221e47df52f1804e47f2977c3cf0b694bb62ad859ea5d7086414652e98a62054c01e8ff3008243ac0a88f111ec2009c972806f21a64b6c123911d0a4a10b41ad92e7901a1e9403352e59e224b8e0238fbea49f156c1df924ea5bb153c02592d983be019c969d20702c501be88d806f25ba444c78892d9213205fc82f803d25a54b8612e82a4a5bf039c78852d9a5b23c4296ec00b02fa3c440c181852132434c82f8041007a43ac7f98f61076a4b7487c804d25be404c13b817303ae3efc034927ca5bf038478852dd9e22434c0c1909902fa2e2c070901280df446c7b0806f25b73c441dc910880df3c44037911325aa417c0bf909925b3434c81f92d781ca404a96ac17d0a6205548698f11048a4b4e0738ff280df3c44013817d1ca2393c0c181852132434c82f92d100be016c87c90131f7e038403491551fe6204412287a9029e06ec03752d1a59e05e427d815502a608cc0e581eb05ba09cc0b952cf839e08fc0a74371877e0dc2966c70522414b2e2b48176a59305540a9823f258f072c16e52c587c22a221acc35924294b0e29d8154a583086418c828ca57f123c22d52bd89f6464295dc53102a54ae68cc884f0afd4ade214835aa56b14f40aa52af8a7a054a956c14320bd0fde2a4818302c50fc61f8849307ed4a9602b92a4a55719fc28952a981fa046a953c64b08be1ae44178808a3a300cc1f08405103a206c8b891ed23a14a7e10c8250a53b159c0bb529b8442413a948c1b50a2549fe8ff9214a4f310dc1ba52758a0a17ba66dc47f08da336a937c4e30235498e2ab852b0c6a1672930c52b0b39497e1ef91e4a4b341348ff8402a4af18ec8fb5251863a0b728aed15d0dc9492e28b862b0af549062b0917ca46f092421c51bba376160a913d1ff080902860508092a34300cc8d052258a4a0d6a004c081249200222c2d26d06fd160e2c284ed0b05488e21b913aa42f19142d151df89c204228edc3d100d536666cc8d9b0955456618c9158a3af0f848f851d1a3e213b490a51c1a352146c01b884f22e20d6a8dfd135020146f62a39214a377208c42951a98a3615fa1c8c5610721469e8ff840889e713cc8a251a187c247928cec7110ca21c3a44ac8952099463629a8370a31307ec2cf51618102492c0b151478c52077c5b4489590321f4c0b1488b83da158c0bb48858df21972441c3b7073e4102440c569072121ee2b3922482f3064c0bc48658e2a219243cc54d24f121a6374924090bf04a48c6484b85d2451a424c3a5254d0a162958284908f0d2492c48458686494241ec11f237920ee38a91d090671c6c8ef40ff81d603fa081c0eb02051cbe38a872e827f047c09f4145823e051209ec11f0279050e08f814286ab0d041aa435786820d5a080c0eb0201059e090816682c304840b0437f86860dfa0b1c12102c51d1e38b87468e931c5c3a448318e2a4582395c7150e550dee1a1837a87030d0c1c0472d8e2a1cb23a5c7170e951fbe41e87ee8feb20f441d47938fea1e4a3dbc7f50f6d1ebe3fa87ae8f4b1fd43d2479590661e523c7c8330f1d1eb641987ac8fab21a43ea403b910200ea3f2c8810fc91e36445878c8fe322543f847e7912a1f9a417c85f10f5207e43c881e8823221420847a9910a1ea23c2c8830f0913e642584f8905b212427c4827908e13e2412c84509f11236418848c8fe320b424647ef905e1232208c82508211e564138410857b1fc415e478d8fde0af201dc795007500263c680088f0b1e14004478f8f1e00223c9c793001145e628685f0a2ab014c94d514580b249fa278c3a709e141460939236a09f1c7c91141418a460502826c059242d1cf638d873ca0970d248d0475b869247023acc05b2375024e07880928cbb1c7c32e41b9825606e23aac71d0ea91cee38e875887ab1c743ad4177825205da0bac12902e90d361a683d481f703b407d4157824e055a0aac12702a90546093815082a7049c0a94173825205ca1b7c34906dd0dd61a483748b6b1c842da47398e361cea39bc71b0e71107e38d873687230d2c1c84225825a08921a7c34f083d053e093814e821303bc084473f8e361cfa1b8c34906e10db61a4836c850f016c143485d8aca217281fc05b237d40ee18e91d6a05b1c748ed501d80be45e27fec34923393f4e26291549f070b44165828a86f3151c1a1925f06f13cd6209845687170ec41c54eb58f021a343bf41658a9204841b981649b3f18942bd47f3891a0af43f9882e9b3b) (ReplayFast.packedGroup 6 0x157c916538b8e76185a9c4c03f0bf14e1e13d80d4a70b01341bf53838b56482a9c0c34906960f1a91bc0f101da125c25280ad246e02aa9bfc5450dda16022d0c0f101e616829bec5050bed47ce8f991f09c2b0e9c1dc8e14a5cf4b9c8f8537b9b6a1bfc6d653799a16010467f537784ee491a280c0f101e6054c093850100454dd6181832c906713041798832a6e7091c0a853718a6a14cc21c536f89664c2a991c76d26454db63b682f909924d548b9867f26c14dae19687eb0ff54da639093678b6212aa9b2c36107954d8e06480cf00454d862ef85d50a254d7e34386990a254d7628384fb0d414d6e1e583c30ab645f288dc30b22354d6607d92f107e10ace1c183c08393128424d845a838b072415981c4945f133c2688a2e862b0c541918780a6af0ebc1d68f0ca1d3439c77783bb21d14d5617c8738a0ab13249914eb99d7241540c19020a6a71434351535186424d3e36184dd0e754d360b4828ea69318449a4448d8f3612329a5c4db0ece4d2619083d4a68f44ac3a453458ace05d29a1c4b31061024e20d8092a6830bb48b9533f8922116a99ec1a502b6078a99dc60526730c4426b874aa66f0b9499ac13104614cce29b8152a1f314cc87c85f2a66312dc396532f84ee016c8c247d78fa21f5c0e1532d8a6e0542995c6c50e754ca60ad81e0a64f0694443888f0fba1f6c3cc81e30386060431653258a7614dc39f511b899e446a991c2f922e520ee25b883a838f1f643f181c7057608ba990c76f263f1a3c39c52978a664a5a98ec16d24654c062699300a6370c143a4531985ce19cc39553178c0a1d2a98ac21904a94c1e3469306a627126c1f953118a6a4a1a987d1530e554c3635280b7051d4c2e1959309a27e1cb2983c2f70ede12f439c489991321d222d2c2e70b4a1caa982c7eb0f7d4c0e2b18174a6031aac3a448638c0a218a97ec05d2309218e431874aa2bb157c8ae52fba47a070a96dc56504b516962d2822ea5af104c21c52d5896a199c39552ad8b9a279a944c6b30e914896060826aa23b0c2c88dc6ad0e91444e44990eb8aae167a869c55d02e9426629d8150869b0d34255505f88723fce01f918c9f7f00f40a74f61816e1a941464f118a6205423f9c151029e13ec00581768fbf15e4658438d80ba0e32207c52f25110df620787f2857b023411242aba2360b720f2c54900960fdc958820f060e07943ef82bc8537136c39d419d885a4892024cf1100de42647f9804902fe067401e905e8093434c96d8f111f7e011c7b090eb005a019c14888530f3a1f34037909900924ac412e829b2226146c2c086e705560ce415442aba1a64b6c7888fbf008e3d84875802d00ce1e7c8cc8ff3044e0914956429b80de42647888fbf008e4b6c7b090eb005a019c3ce87cd00924ac412e90d30f3e46648b88ff3259e0a6c0cf905f055614a411381428093434c96d8f111f7e011c7b090eb005a019c3cf919922e23fcc037909909da152488992cf20be050c11380490536067c155429b9e2200b4381845f223901262768f111ec243ac01692db1f7e011c033879f2332434c7f9806f2132152488992cf20be47a40dd85410f3a1f34024825d02c2075c31d819f04160df414d859ca44747b482650f98a1a1a827b0d0f91ec106767f9806f21323c440bf818320be434c0ce9112a1f33fcc01f806f21323efc78890f92226060c2a492d52446447428c83bd0dde4b443f68580a5ab0e5496a90d2a533141c94c52d580de42647888fbf008e43e4889854903064b443ce87cd2562097414888531fe64bec19c85810dce1bbc1548249223943e678880271fe600fc037909925ae43e42aa83a723fa05fc96a905ea5af0efc788919500ba4b5a96fc02907664ada7f9d2df1fe5465e8cb8142a5f7145428e851920be447402092fea5eb14f497e52cf807a0672966c65504494b2601e853b049e0552938c53d00820dd2890c7f90659404e28e90489ca306e416e406f8092158c7888e511c9e07b4037817d02ee05d400a800b202618ec889818521a6417c139826f259e0b740e5911b8b6606e2809c04903da158c93d804903da158c0be8177001605d47888e511c9e404c889818521a6417c139826f2591404e0be804923ee4b34869406f80923c44037911324e2016c96b437d809218ec93d406f8092158c7df8f1100de404c1ca83a906fa43e2809cf1125a23d82037c04903da158c7888fbf008e1e748f6806f20be063c0bb805f21f20ea48de406f80de434a19bc50d09fa1a82037c79f23323c44015883d037614741488853009207b42b18e511c9e064c0bb817500be09cc13790f90752151c2bf86230c36082c2d9833705b9012688d806f2242444c97a804920be4bec28e8543202615fa97dd2f51ec201bc788885305224b447df52e385224be2968c0272543011c03351098116091405850138c524422024cf11223601bc024909900964bd47b092a11f7d0126971804920263944727805b031e4c04875804125a2434a971cf1125c64bd47888f61004e01bc0334049a5ea3c447b0802700de012403390d325f6417c89091130f3e45c47b09109234243ac0208f11223601bc97a804925ee146488e851525fd4c063cf917125ea3c447b080272242444c28d92b708be3fcc88e803d049e434c29d819902a94bfe0cc824702a94bf60209286a5f7))) (q (q (ReplayFast.packedGroup 6 0x1fc222845b26ee37dc6ee854b254e37cc37f8dfc81af03c424f84a501de115c435805b01ad21ae295817d0c8215742ce886b071d2ece68d80e51af121f61c786410a5615740be825d1016016c2ce886b81ca362c3828d78871f1904295817d071e15742ce8d611a0d1f4e9538d230dfe34aa1c7c38f19fa4e941c78cfd1a061904295817d093e0b3416984a50896363c68d845b0526349c132844d17bd0e3e681817d10fa0e3c6c7844b807a05821c7c6410a5605f4078849f094a03bc68d92cf1a4e33fc2a98bb304ba0e3c6859237089600e400580d7088a115c2ad859d0dce1c0c9538d22871f09740be852b1a36349c2a992cf19fe03c4076803f0fa602b40558d23243a108411385270c9619ec435887305321ae41c784491a1d2ece24f84a501de461406c805d08ad21f668186410a5605f4162849705a6129467d887d1a92363c67f8d1b1a4e1f4c12c921d1a4610f4215822b176635863828d2a8fa705f42958d1b1a4e154c24f82cd094a1c0c92785a324c6343c22b83951a3e1d7402c844924e6329c40c8ca3194218143e986ad02cd3526020816090fb190424b84a50876342c43e8d070a5605f4381859d0a0e1a745c5c7311a5521f62258cfb085200dc1a08d0302421904295817d1a46149422f8803101221c42298d1b1a4e154c90e864b10fa19d43c3822b0e46169c6d08cfe88a705f416282d31b1e09540e88f10889705f41ca83990f66343a06fc05502fa03c40778d67089604bc29b816103a200f49b9800b004a054411380df08a64de468b8cfb1a46146c1d892b70dde202443880e310fa33f432593871a4d114e22980e71add114e0c180e71ac5037e02a844b0a6e05f40e88151044e359c9b98161008200f400580df08a62e2c0728d811afe35846c48d870dda146c96f84290c964a325c5ccfb01c633f2225cd6702fa127c2528d5901be2e2c67e8d170896114c4458d2708b6347c2268d491a2618a4650444b9ace35645c58d1702fa037c67e849f094a017c68793a708b2112c1e48c429aef18e46d24b8b82fa359c6ac80df01ca35da06fc0f1093e1294077805b050e09dc5c5845701bd359e6b38d831a0d359e0be8161007a341c0738d668323074429b8641032217d26c7cd8f1a0d36a66e6817f1b5136d66da817f1bb135c60768d131a2e347c31489c09ab335c46ac8d169b731e4443e4da58ac607b494a4d779b0206146bb4da183a217c26c7cdb902fe364a6c1cde5030a364a6b8cd711b8a05fc6d04d71830606146c74d599a06060467f4d418c8215749d04d1b8dfa49da48bc6410a5617ca3d9c6410a564bb20c9c55f0c3505860e8933280ab0154716415f80e2030e3d587a080ab01546a0407f81e203cc094805f004501f690291e880ab01546ac406f82fe019a02acd1b1bd6015401380690326030c03e8da500de07b40af8e5f06863872037c055004e011c0348e4925ee38ec03f8e1d068601ba03fd03f0aba127c252805f00fd01f603480550186064c01384a9092e0fcc24f84a500fa057c724806f20a6017c2b4807f88a6116c8be406f808e38741d1927d22aa075c4098805249201bc03f81611b061ec602d827702e5058624f84a5016e113c05c8461122e1e220afc193008e127c25280ef0772158c0f687591cbe20146c184611c3a01bc422844f1032290448b80b90f25030e0c980471022030c72483b90ac607b43ac8e5f100a360c70e884500dd030e40887b3008e02040eb8e5f1c3a0e8c8aa4055804e011c03484a9092e0fcc6e4812102c2360c02a8e6702fe37ac6d292cf0a6235c40618087001201f61a091611c0d01561dc92d1240e01a40238dc909ea39240b08d83004e4b443cf879d052245c48f6807d10a6413470e815f256201542a98e3b00921ec46f5415f83ae009c254849707e609740af82651bd601243d88e3b2342381c8b08da52756147431185811ca61b9c9325161892e12940cc80410a7a49c4727d2ff02aa091421e47b18ac218ec0cf86fd081e1674703851523ad05866e48027008e05841dc92d10f3e1e748b891ed209a387472787cd256209743d84e4f89da15242a98e3b1c9e21741df91d71c0d1ec63ce91ed01e203bc8268e1d00ba035227ac1df0a9e45820b0cdc91cce05fc6f58da5259e039c6b840c382fa077c724863b23ee1c14729407d82421ec43e6816302c201f427a80c30f094eae0bf83bb0a92404a965c4d70205399e6e481831c75398e28b81830afd384689b832c9a93190c10181fb1a9238446ae4e5f80be4b2a708c6431c6e18e432193ab0c823842722d3a90385384625484971a56391472f804703be37644028e6725ee36d429b937302a2054c731800b00821ba40b983ef1c220a6463b52f7877614740c292f6a75703b44be53a98fb61ff2708ce3707c238429d3cd0f0742344a9d2c0e319f54e8e2b09294832f16ac2b182cd05a614ac0cb926324161afc14653a18a56167a9cfc74d1a554e762818022a573147495c52938b564a4a9cdc75f0e714e663d48072a72f1f1409e53959c1635cc6f7819d26e6395a6b9cda91bde4b3c6b94d85a07e36129c9c67f0cb9065e094819723c54e4607680ef0235478e29582d3094a16ac93185130e061bf432e4501a3c601ca0c8c2c505a615740c8859d1e221404405868f007a4e3e14c8254a71b155c30b46378c6e) (ReplayFast.packedGroup 6 0x367e1ae843e9b3b144c364816f0515366616881d49b2f08e40ea46c98d7e1b242894d8f898e4d621cbc39723a1362e38b91c68ae30e6c2b844f580a213d26a6c6431a9936262a48e629b0f0b8c9b74d8580a649f2685c6951a15360e18793168323150c0c840b38a3202ca6c0c04b25e535fe01892e88f2b0d1c3ca4411868e1042681c4d71a0533f61858cfc955b0bcc5564d7980724b126a0c1951a8135ce26493229ae314ec9b94d6f896a4c62207c55b081d359e1d99280833b00dc0ce42858aba0a12422c0571089358e17191409ac3454c8f344a58dda437211ec23d0949065e29c81969a5701049574d2789924d52440c05f1101348e02090509a3f0c4489a913109ae340c08086a5016e116a689c4b107fa1392687c0a501f5342e10c80a7271d341e448879b2355340e188874899ff05a49194cfd89a64a2267dc4db063a1cea67bc4bb09d533ce05e91289717135405f810090c70c144314b3f89c20c8c39d4aad8d1e1cda43ec2e325a91f4e01f843126211f3e2f6873c8dd30c8430887568d6f1b0435b45a186461384816873b0c1e1ada2c2c32323bd0fae1f483eb095515f629993828ae3151c016851b0ae248ec23d84710b0a0d6a2b8c02d109e21348b891ed06b6119c9c244a5811a4b321fbc04b07ed065e01f92788323145c6cf41638c724e8a079c5ab0ac2185a059c5450dd2160203fc05500fe190c695407f8322345c06b80b30a82058c6878197008a4e9c03f80f324761b8c42640f38322345c02a80b30a0a13ec28e851919fe348c0e8887c80ff058c0c88d1700aa4e9c059850509f6150403f85190ae2348c079887c80ff058c0c88d17032e4e9c059850901ae344c03f8d1f0abe1bb469341979a26058c68781911a2e0e8425280b3032e1682252c05319ed065e01281631a1e02cc28284fb0a82064468b805501da4854408917123321f4c2f983d7032e342c1b089a682c702cc0b185611a3e0b342b28d270ad2340c16b82d300ba33dc0f88cfd0526077c1328b3e82c702cc2b08d1f0aca349c2b48d030a82064468b80d70b421bb467b81df00a2058c3e6884d23c24de428e8d130c5215f21acc5fd0d6902ce05984a480ff18a42a1857f109a1f34005804506b2343c03f8d03256633da252c1911ae103ce0c88d1701ae01540e887d3257233fa059cb8b155a064468b87cf1a4e01542d580d7016614cc39885f103a21f4c67f91990a3a213c9bf40b39a262e2c0c88d170f9e349c2a280550b56035c07880ed05a612940798d230cba1ba428c864b0b02213c8cc886d0fa6341c67983490a6a006c28985f30be24694008835d0e4633fc33b8227045602cc67d4cf39a2e349c2a286e90a321604427917119e6344a683c1911a2e1f3c69385451a461ba45c580d70a32160442791990fa621b48b8864b094a0b4c32e80550b56341c679cd0b234233ca683c3490a6a144c2f880110e464c4421086749717064468b83b71a252ab63e780550b56127c166938a8f471e8c0b1437386e6058a3e9c1911a2e035c02a81bb03a233cc67f803110791f3e695922d00a91f1634687388323064468787c5073e344a3e2c0550c821f4c2ab85ab0322343c3e78d0300b2035c90d87c48fa7347c3e78d0301ae0b5c1668b8b19ed1f3e0c8805501ae06542ae82851a56343c24f84a50df2115c69384491559064602a86410696156c3e781951a82064402f807f050a103c40583951a3e45f401286e71a16097436584451a4e152c3e947cf9a06035c16b82cd19ee1f3c68f8b8b83e2077c53a819f1a0d1f3e67b80510ab6015432080d70b564a5430b81d70f9e058c2a9939f1a4d1f3e67b87cf24923674679486b8a5221aa44ac0590f8921ae01c886a90f3016443c487d971617c200dc01b243121ae8f8916923d11f162aa889488a71f1441e438fa33e20f20cbc51b23e1037e8bd872c81af015424f82cd01be19041c780d710d6065c2fd875d08a6363c43e87031b6a35363988bb386761dea43ec38f01ae114c6da886b094a127c43e855b08ae0e3c06b84531b1e1c146a6817f1ba237545d98dbe9a9b12a424f8497094a36646d88dad176711243758ca290fb0e3c06b84531b1e1904295817d0b3a1c146da4453859a21ac0cb85fb01ae1904295817d05ae05840e8803d1a92054443e84531766167414f81f104152ece320852b176521f629581d11a92190443e8bb38a0a47ac2f9487d8a5607440a88d490c82167434791eb0be921ae06b86410a5605f42ac8d1b0b3a363c37a8161007a114a0cbc0d70c8205f424f82cd032e16ac2ab926310d6363c382938a90d7155c2d586410a560b14169812702c2074401e801302a217c48f1935f04a9065e06b838f0a5605f46e68da91cb605fc0b081d11a9237bc6b9802502a2382c9b982270766395c9ca864b0dd636e206bc0d702fa06441c780e51b0a37ba0c8c55d111607b400d805b032e05d206bc17d01ae05846a4800b23d6064206bc52b02fa19041c780d7050e2eca06bc5fb10fa14ac0be86410aba16746a08395071e12a424f82cd092e12943ae80d71a9a36c4023886b08ae3664699844900d23284653860524f921ae6d8854b0dce0e542ae834b00be0efc8be807f1b2e111401292a726f5035e24f887d0a5605f4320855d0b3a1b9c6a08395071e1294077802b01ae0d2c02f83bf22fa)) (q (ReplayFast.packedGroup 6 0x51762f4868b0e6d143e077871d22ae143aa2cc09128b1516e5d784671769516632c8224a60b0c249824ebf82623afaa2bc5330d45515689f887ea8a70bd4733545189860bd4687544f83023beaa26cac902622c9aa25c667175d4ef618584d7017a4ef4080544985da1f12a23c2df045d51162e18d62a5ab15242a7862c84d344c438b92d504d15066171872ca23b0f7c61d448ba2625064245911ca8871af420c84568caf159432b5441a6261ab4a1fc7bf0fd64c62a1ec1a505ca1e3298cc20f26314a064448da899ff0c640b4831109ae33fc940828a84531f643c68229038550ee243872ca28332146448b2b0b8a338a642cc850b824502642cc85164d1f3e17b87cea8730bdc33f8738a86f0bdc16e54358a6e17baa19c6c324b550c6362875ca85f19b466546558caa1a7a33cc6ad0cf150b604a822ca7d70c449f553d9860a4f6220ec41d0cb950ae38f822305b950a628585110c2d509e33984b501361692a12c4d3193d508e16f93b4a833083ca0c54218136272aa0fc2e71b515076365870e8f8b13043e2541b995e2d9c3028ca8a8331c5c3568268a82f0bfc1828c00a82744c4a099338a82b1adca08c4c52821504e2fd81f0a68316dc9a054118bce503e345841ea5db0c7497652ab898a1cf439c85d90bce4aaa331c6630cd613e2a06c55b0a25502e346841ea8131d7c9ac53a586364e92a03c16922b150166d889d2a6d71d949ac4415882e105411241558a62055289ed36b22791a4634886811bb9500e31d902c9b630c246d854018d82167a9ffd1310d4a4c6a95ac04125694c1606284d504d64c1408053fd8d22144a9dcc49b07dd19f63b0927a8cf34ee43fb44ef8cfa13bc33c53fb85c2070a6eec6131bb94fe600580aca7ef0bcc9df873ea7eb095401e8252a7e7135c1888100a7e30bcc34d84c10e7d4b2e18892caa7df0da4054917ea62f4c5c628847b18c54fb6296869d0a0e16729f5c32d226e4c4a9f4cdeb04f61612642c5cd19094f9e1c183c8a7cb06cc8ed53e3818202f452953e1812a03ea9efc41306ba45fa9eec0cd26394f6e29985f08147028c0a68256a7b344b43a553d789ba1d72828c2f120a1054e128923d02a54f5629b85f0a7a7086434986831b394a0e3909282a7a3104c25f835d08714f3e295859d0a0a17c2063c0cd018e008a9e6c4bf2271218638f8860a7370bcc347939aa34712fc8d14cbd88f632f29e5c68f0ebe349a287c4c50e7a176428753c98cc21e1a916c4c705e248b2912c6af24494f1e20d84aaa78b0b841974da582b23692991c31b26454f0634a84c327813d8626b8311226a44c47b0532b863a4caa91ec2510a760952397d23d0e5d36fe10c8dbea787094c16e812f0346070a9e0c0a722714efe129853722f54ef63df87b901d14eee26285e30e7d4ee68988d02a76f14dc8af53b5860a0cba134c30722621f9c13487d0a76706940e053b189be04229d7c6c505194eb61ef8d78a75712fc1f653a78ae618ca9d2c4df01a204229d1c5650db94e7e251849508754de62ab9378a72b11ec64a450f8e362cfc81684e10abe4532284c5090a1e185a9c7c5630c314e2e2ae859ca5031a9405b9280a70f106435e8683233d4e0e1438deaa6f740b46f586fb0f0544ce18884d722664ce29bcc5590eb94ade95b8ed0a6ef056c83a434f869e12aa11cc23905b94dce0ad8ec0a6df0864362828aa6b31b1459f535589a6360a998c31f22854c8e36580d105194c6605e826aa62f120423c8cc8a627135c8ea52ffa68a40740b9805b08b94ade75f81811e19205e10c9265102e1c7c95b485f89c20c8c42f5289a5122ffa979c2e30e554bb636b875ca5d31a3c96fc76d1a4d4b562458748a58f1fdc19852c585c225ca95cc5e50eda2ab2134c2690e8d4ade10c881706321c846ce4d9985de366412852af8ebe1b1406e8738a54f1a4c0a382568b4340b430685a08b5f16bc0dc514da29a02d2948c2cb03a94a362f1873ca5132b340ad8b7ca503340c899d13302013d866818f61020149f6096903ea4f718448165279891e4c4a93bc72103620b72932c2ef02961a4c12941e181d644d43ee81e10fa1498e2e1924f834a070a924c765248548de1d490baa46708343e842698576076c134522d814603ea90ec98302b6257a90dc64303a9486602d8176a40f119c664516da2da1742902c09d0146008a8fbc3031c222e2a8f3c35d07e1478e18083031425477e27d927a90bf217c8ebc05b021136862f58da0a3a30b4416182d71cb5471e16882c304a546965f980bf1449467e10e865c9b7336e40ce517b84a609548b4c03d02a5458617f832ea283170c58150dd843a1a0c8e45053896e26ca828c0a71c5910d63618434a07f086c0114dad897e0d7412fcdad087107860f0825f01fd399e26380fa9bab1b546ea4e63879e0f440dc4e5ba2ae4a4416e4e5786060bfc5124e4986023922729c88910f9392617f8b4090c3087416e48239046218271dcd9904b138b626180fa9c3b0b748ab81b10a25382e70891d49c0f0bbc11992c69bfb007406d4df78576078a6f9c0b704d537be59f8193205937ae27083230eb9377630a85129bb308cc0ea4dd58d9e144a6e8c1b125dd373626a81029b93184c9774dbf86360b726dac31f03e136c606284d5020136b625083ec9b5317049984da58bf6078a6d0c35f0a7d) (ReplayFast.packedGroup 6 0x17042e1886a84bf097c05386f90dfa14c4295852f0b2642bc86a90390b8235e440191ed11f211a483a48f9a51e4d147d090b903da455486d446982fe3b8a12fc0a70df21bd437e85910a5614bc362846921aa2acc2e08c5704be30fa234c6a50df21bd437e85150b2214c4295852f014e11a45308c050d961b1458d82e3060a2e4c47c88fb065642bc86f90d520721fdc33285c10b7244c46bc8747100618043c34b938b2211a460286a50e492c6e5cb8725171d29861138515215e435481c85c10b8600e48f949aba6122be2392c30509a64d1c9da40a7990a1be437a86fd0a5e16442c780a71566314a053c52f0e4a1bd437e853104ae029c37c85910b1e42bc58d89aa8e4b14bc2c785910e4a2e4c4b0c6f90dfa2ec2392c6f90dea1bf42c885310b1e14ac297859308d225845308c851526302c3928c530ce6437a392d0df25ae108485790d50e4a447481c813508be20244158ccf0d4a1b9c9fc848319c7133ca3f931a999f11b463081171355321637c86fd0a5e2ec68578b1b87663b8a4b0d055155a502ca12841f097a26ac4b08c851636319c2398bb0990b40d481484271399319ea268bbc963704c4a26847316352986297858f0b221bd45304a6f9da6109c76f4a6198ce11f4237847919c63374a708cce88d314bc29585910dea1be42348a6f14c12ffe26884e5238a340a530d4dd14c204544d64a61a9ba0464088806508fa11bc23c8cd71996298436586c3087e2ffc6748095277929be29786fd0dea1be45378ab3a15e109c86f4a6f94de2acc297852b0b1e164437a86f904024eac6428c5324ce11f466353ab8402537412f94df0232450288ed3ab07564472a6fc47d022a26aa9fccc690d86316a96bc4a1092610e2642cb1b0b9a31fa57bc49909d52bcea71911e958b3b6c818817f20d92ace29586fd0df2435437c8ab30dea1644295852f0b8608049338ac515f611b423b8af929be2bda562c47d08f211bc58c94df163d2ace2c7859114de04642e185c11566080423e8af2956708046424a6f8a561bf437c90d488d3164c297852b0b1e164437e86f915665394933846894db005c9fc44698df21bd437e85910b1e14ac29785931566539456290d50b86539c23b90d50b86539c1008a6b14da11a425f92d714dd539e1008a70958b1be437a86fd0b22163c295852f0b262acca728a93159211cc2348abb29be2b12a72c11929ca2a4c23e8ac8a9cb53942e090d4a9cb2a2423e8aa0a9c7109c87654e189724b5a559c5930dea14ac37c8ab284bf12fc12f4ab3a9ba2aca933c4bb24ce13aaa6fc4bf25ad537617687369ac30b7c2e18d609bb30bbc1688dd8a6130b8c2e193092789536e34794b0a9b3178ca6954158ebe502c59f85d92829535e2f18761083d1dd61768775251951263b89448a9ab0c843ab54d38eda502a1e0c58b07814bbe2ec92eea9a3179c34b873ea8bb0b7c196536f85324dba2b8c04d0ae135363808d4ca84b0bdca2e5053899e50926e4c1b51b91342e2599052883b0bc46854223844610720f2c18303c9071e17281c681bf12cc06f48ad88da22b2473c46d11cd50ae078942aa99f0bfc6c354cd88da11f423b8c4ea99711fc2368b22a73b094c9788250a7034e049ce83caa99314e41ba54c780b615aaa62c3031715530e02d9230a9830c9416e47bb8f761392a5fc5690a2552f623f847d18d552ee0c2908582fe4212a5cc1b70b6952de769839b1da942a6854839d216152d6a40836ea2431cb44448305224152ce2508493087952c6179873ea8ff51fc44d54af899e4c6aa56c2c9057e094aa55c4cf060a473a8e6d1cd066152a610e904ea94f023c05654a589921cfaa51c3c506920d7c28954a1860a362a050c41701411a2610e86889b7f03bc6df53b585c64ed2a4fc5370bed527697a83f0a93714b42988252a93314bc94348998d5a1acc617426d913209b2a4bc47713a1309623b846d1849330e23b846d19855206020948093231ab44c8549585e64d7c39f5493815a054a1a7c21b05aa08741a740a1843602829bec4fb26f95226402948905591a26344904ea92311fc236847d18b94bde02592f69c3b0bbc70e548f896612bc4e7548d857e1d729ced39d06e9522e1868b46a9130c743ae54878a6a0db2a42c3e715e525e617082e312f11eee3dd8100a90737543ae52518e3a0864928506ba0d6520c0c081851d81520e7578183202d41ae817906b02fe3b62a40c2ef007e38ea963d135258d315623f847708fa3152467c2e105c6233a60ac4b30962305281fc2f101da455c81f82dca8ff1fd4272547da27e0cc2a3dc50709f61a72987c2e3261d21f643e82e322a551e6444883aa8ef13943dd8102a8eb3844081547388da11fc23b8cc0a8e317346c353fd88da11fc6174dfd802a37f20ecc30d01d60762340c68127f94e9e1fd93a6a8df0c14a36d12d2601143e191850ea8171304a05546b860a0c0c53154699b622ed294bcd27252e4152a33c5330be551960328a32a8c734ac99683f0a683125c9a080d6a2b7360c8ad8da883b344d43f387d101fe076413353e381b24694806514d81da45328d2d3e323494536264914ca89714ac8af469f8a761a7aa17d44b285e2f02a25c6692895461e02d9186a8c3007410f82aaa54f0a8495354598502516289ec2ff2279517e26e83d49f3f3df47cf81851d01)))) (q (q (q (ReplayFast.packedGroup 6 0x164c01b89570a420e6c29888bb07be2a2455388b511662aa48f88513100615042c585570ab216245528aa30c4e16e472e86a70f0d22ee1cd853112ae164c04a8d79075a063c09388bb273e1c7c38d869d0e06378a45dc0950e421c7c24a871b0946110471991fb085a484455f88bb0b82144c2c48aba8737255c2c98037012a35e41d6818f092a1c6c251839b0a7611046a385471a6238cc2168abf153a17048e04d31a4be458c6984d479c5639041ef842d15390e6e4ab85210b2600dc6bc8343075a063c390871f0e361c740939049073638ac1ef8aa7116a22cc55491f1154616e428988030c4e15043e68e3f0f0e482c2af8dc71c861ac48a2439ba092255c6bc818f07360f7c3158aa28737151c4ab85210b2600dc6bc8343075a063c390871f0e361c740938d471a7a18941f38b931c622a9c45a88b31552200c8b885b90a26213c3c3855f07361a9c71a504992ae164c01b83ad0c46351c4ab8d7906ee0eb40c791431c55351e29085470afe213c8b8925f151b2e4c69e49578b2635e41d687210e36255c71785370bde188c8a48e2b0a8e10a48e049578b2602541bb83ad031e1c8438f8127273e255c29d904908522a3445d911c92af164c04a939f1af20ddc1d6818f12ae351c21683c31519255e04a818f058e12541f080fb12ad2a7e55486ab153d499e0e885f6a3530cfc3bd514387be0f145444d318a8e18ac8d44593831e34c496484a3092a10e40c78d31259235e41bb83ad0e36450c7198d15009a00b469e92671c560f145468a970cce164a933c18f259238cc1d687210e3e1c6c093853124ce38bc1f3921123f5499e29892238e421c6c8a485eea4232a9c45a8a9d0a26199c2c58aa4a3f7109c5464b9380662e4a8a4c63f1c71450e6989149228547ce31f8d4aa2930f841ef91491a7147161bb83c4a293063c87885371a85450e6988d7906ee0eb40c78a89153a450c96783c4a28735e40c788b50e362a9c1d68a8906ee1c8438f81272286199c55283c50a6236028a1cd31031e4b246fa4d319af20ddc1d6818f1ada34c41e18a889a630f84698511d8782144a824c53b209129e6123939f0d451b7638f871d0ace09e436e4673952e2a343398a78a2131c8438e81ed271d43c601e92e4a1bf0cfc3bf5049831e1c7c38d92c9273e1a72814cc4d0c0a311a6c0c58b0a2535e6253849507dd0eb61d68ce999d234441dc8e1699d30e9c1cf8d14999f346470d83a31c55314e8fd8d150752385a1d6cc53075a1a7c1ca83bd1c0a32167fe8c57831e129c24a8d4907e517462d486250ba1314e34f8b971a310eb662983ad076a3452629c69f18a6346234fc1270a621a7a629c3af1c551556016925e83331c8438f834b297d063e0c781990aa9302e01e910897631c7c38e93a2972f0edc68a4af38dde4782279c71f0e3a1b6c36e844504ba13cc12f469f8e421c7c1a5940c8b2745241cd45658696195a2aacd091b7615546ef88fb0b2637842ad85611bce37c45d888fb0ac237c42ad8de70aca21343e68d811aa5159647d855b1bce15941dd8de28b27164c0cd8de68b2734246dd83a90b261594911884c8acb36246f68af30c8637fa2aacdbb0aca37840cd8de70a3634241ce8555005a012c0be90490b27188c5798ded0c56378a284c71d0a111596390871f024e0d2c2b28de70a6250322b2cdbb024e2e5c684804b0aca37e42a9834b02fa0ed42c985611be21a7c8d48bb18c4618945798dec8d3f0ed4016804b2291164e2a98d09005a05f4390871f024e144c29b81471bda1a7c427917124be378a2b2c34b02fa1c84253871f05b6127424a871d10ba11542b28657072a1b9436d85150b26097437381651bcd2e5e68480e51af91a7e38f871b0a360ed42c080b30dce1a7c6fa4b9387ce47c258dc63d1bb52bce390871b03a24f52559c06909e929ae3768df894c3378402c8dba92c3370c02c8e1691f71c8438f8127069214f428943558a3e109c1ef835481bf0ff42e080de8737146c1cd923a91f3109c292867a870315242c0405780ae113c1c0486b8c4e16a40df85d08f4715243d1481986060b7c107832903b21fda406c6051b15202618184d1239d1ebe18c94828f4b0bcc25e93208ba700d4293814489ef0bbc8a192770c3513be27783a7077243c2277cf05073e3be21dfc3bf0dfa1be41ca8ee3074e42e442e84f6877f1bf437c8ee30df21bf427b84ef0dfa1be42e990b9077e21722e9c6f90dfa1e942e990748f4b065414345d389de1bf437c85d30ceb488c3ce45d38ba6206482645d38f5e3e8486185d31e9901be015806e8ba7009c968806902fa05fc81c8d2b1a9206ec86a83e300e513be37c86fd1dc613bc27bc0e5201913be37c86fd215e1bd486f8ee31ace20343d2880323da25842778393078513be42e90b909de0a1c826907489df0134016817d00cd097e2aa9210814f3214053413580720512053c25f014e164c297852b0b221bd437c8135152e502ca129411151a29ac4358a88826b1be437a86fd0a5e2acc37c86fd0a6240e437c86f50dfa14c4297825f09de04d4098825f0a5e14ac28a86fd0dea1be437390df215e43541ad880710122164438867509ee174c1f38f4c8f2340d4213902889df145437390df215e40e4559803909de1e441ad486b8b8a2bca12fc6f90dfa14c4295852f014e097c85790d52072) (ReplayFast.packedGroup 6 0x1c7438d87791a960f8c63a400380261a7c00183cb2315000e01b80130d3e000c6bc812700be38141ef819106961c8438f871d0ac2144c449863d1c8d06466ab8dc705b20b3c71f81f103be2d7202fc03700be000c0c88dbd030622cc009869f1af20eb40c783cb1511064600180370c56017c6bc83ad07be15548b8884f1b1236ec1ab8dd306aa150c1bd8dce806f000c01b83971c120f846a1403780261a7c1e580130d3e017c6bc83ad031e2a242848e3d0306462c6e540139af200dc00985091c3d004e01b8e010026386c28d800300be0f141a08d79075a063c390871b0e3a0f7c2aa8c3d11de2a2440191710306213c6f08dc106ae18847118e210b52150c9e481908027017c01b8e01005a000c6bc83ad0e421c7c093853106fa387c29083df23e2201c42c801303760ddc71085570a260f0c47843778c4e21d2009c0371c02000c1be8e1f07be017c01683ad0a4247c440185310682063c390871f024e3c4495d80130a260ddc71182471bc1017e01b805f0d3e34421bec0370d3e35e42c4863f1c51017e01b8d111af2017c2848d1c86ab0d543779171109e492a1bdcdd3092a128c21c8427163631fa02fc37b0696000c1d6818f0e421c7c0938d191a4234342b085130a7634943778cf50c56145c8d09171109e15ec2a48d0500be222a1bdc003075a34646868cf52342201c40f86270a6d0dde2a085570ab215747108e251b8216a432581210f0d0d5e0c7871f0e3614ec9648a7880a7117c8b18af2800735e400185091c5d000e6f180371c2e1a7c71583571c661bbc02981bb1c0633ac1d6818f0e260ddc6e1928f00be097413c8e350006222c71840038a8a192c28d83410b5218940c88869109e21343a2874310ae45c495188730ba2173c0918003024a1ae41ee83e50e4e0df41ad4377806e385c34f8e2b06ae38cc37780531c06146c1d6837709f60dec718842d03210dee34f8e2b0a360eb41bd842d909e45c4546437b8a921c8438e857b0c4607d430c43778d3e38ac2a481210a360d041a583ad031e1c84253871f05b6127424a81270cae43c42898e351ada1584325819d101e38c21abc18f0e3e1c6c29d92c914f2378a029c0371c2e1a7c7158d79075a34f41ab8e2f00a60ddc719405380a6378a1abc7210e36527a029c6ef1c060f9c029865f1c06125438d84a30872109c64040539c06146c5c99171109e064471883e70cbe12542518e3900a61bec71a84390a8a109c2bd85c31601014e58285c30c7a322a01bc0531a7a35e401b837b00a60d5c71586170a1216e4717854706860eb40c7842d1f7e09146f1442d8a362e4c8b8884f23360f9c71984950e36128c6b68441085a2c044868c810b7a20b42e186610af516e60dd837b00a60d5c715851b075a38bc2dc8e310b52189469e83e722da2e4a2dcc05306ae38ac01b87210e3a16e230bc51b075a1c8438e85091c5e34f41f38b93100e21641bb81bb0ba238c42dcc6211b86060c68a4377831e35c46f1435780a635e429892230a62014c1bd8377075a1c8438f81271c5e0d5c28985590aba38d44b08d3d0a422e4c40191ed24e50d5e0298e2f06f635e469e83e71215014e390871d06ae014c2ab863b0c2d014e1bd805307be0f846bc85091a85014e1ab837b1af2014c2dc85891c7a44246e38521075a41344088d3f22e22e4a2dcc0531af20ddc1d685b906ae014c8848d790b1200dc3158dcb03063472029c3570c7a014c31183ad1c8e34bc913839a80a7188c1ab863d06f6014c6af462183da158c31043979af21422029c053072d0d5e6bc83570d3a1424725469d8d3a0d5c1bd80371af20eb429083df1a4200b48f8880322e247b442786ab0c8a3982355cd2106ee1c7471f83c50a8e060c9258c3f270a37c46e786e70d561b7472e469d86ae0dec6bc85891c960f7c29083ad0e3635140198b93100e1eac6ad806918ea31e42e180728b730f1461d45898e421c6ca1a43579af214241ab4525903a10121abcd7906f60d5c1bd8d7906ee0eb42c483df0a49164e40f84048b130dec6bc8377075a350c1f08525878a30da1abc7210e3e049c29883570a26242c1ef83e10b261c8438d85ef1a850d5e29883ad0e421c7c38d855d0b1217bc2dc8dcb209a20448b88d4300660f841ab8c3723e2162c21085250d3a39322dcc3df0c4e31d22c4c531075a1c8438f81270c4616241ef83e10b2747cc6a1437b9af21c8438d85b91c0a14c41bd8e090bde18fc709437b8b72381470187210e3a0dec3118627271a38322c4cc75186e242c2c4851286f716e470285311c060eb46aa837b1026207c2c9437b80a61c8438f871d209a48541bd91551b7a15042a884451c1a482c707861711ee165436d45b99c0635e41d68d550736204c40f85091c1218ac2c9cd3b0a6f0f8c20245098e421c6c284439b80a646f201bc0371af21c8438d839b1c12142629b9266873700dc7018d79075a063c1cd88b315110e6e8e280371af20eb40c787210e3e1c6c0938531151616e41cd8e0f0ab2144c46088b50b8222f21cdc531006e380c0c787210e3e049c2dc839b0b26189c70685570a12144a1cdc18f006e380c6bc8377073622ce1f18d3a8b731c8438f85891172144a2c9c593117a360456845938b2a162445f851287371a9424e871d0946115c54f40379af20d0c1d6818f0e421c7c38d871d024e)) (q (ReplayFast.packedGroup 6 0x1c0437d826486e7000c28e85191b5d0996001871d06e633a430e81d704ca0e2c6888d011a0a060444a437380061c8438e85610c32075c1bf8265071634a46808cf91a0a151428e805103020dca1c5c38b0a3a00ac0c28423109a0fd43e683f71b85108e1c085810a8a375a1fac84d10a61f3414883f7072e353a1c5c0031b2236bc6d9818307ee480405942658006368c6e38e431aae154c0288d1902fe09921bfc2cf1c560ee468c42cf877a2e5a0c7c037031e18f4884418f86fe188c01b8039059e127438d871d09460cec8c5877b0df6115c0c78e171c6a1124621418f8946127422b871b0e3a31346258c0518861c940c786290892386a1bfc03700720cec167803700060b6425382c7092a1c6c38e8c4d1896311c602864324362bf418283f315ea0cac61b94790ff10b3e8c58c53199d0996969806e807300e401b410d994e2d943028ca080a740a45aa40398e0a067c90b403792ae00e401b8e291a5a0e8c71c40398072391c6ff819f151500e601b8e29000636dc28e83a500a639a422486ed00720de2029c0031b6e16e40298e61006e38a46ff810d0dba376c01b8e2900a639841d288791abd04361d28547000636dc28e86e70b0221348f691551abd014e01b8e29074a151c6ff80031b6e1c7c24e871d0946014c6ed8563021a21ec13c86f70dca34b47328445030a4e1492e8848821b0d2438f8721006e38a40298ddb2416158c09483a50ada37fc24e871b094639a422b84490dda317c62e87070d26197c3408539171e313c7098423085216941078957179e0a745474053874a000c6db851d030201640298e6926fe4974939405380b2000c6db8181074a151c28e855f09e61b9c1c08165109a09748f6837e8073000c2dc8db6806f255c42e8e69093a0b3c16a84a3021a384c01b8d8d08b611344408ddb052609945e783b31a5900de086885d1cd200dc96c8e46806f000c6db8e130a5200e46ff871f0e36151437683b100a60e2c8f08e651aea213c1249171006e1084a2b83f4821b1d642ad8e4714f221743ac85690ab6219c02e8ddb021a34b2433ce691c8e1bb46ed849d059e0b542518d8d08b60a4c226826517ea038c43387068eb3217473480031b6e127425189611c8e1474546937f109a1f343ac8d8d08b649544408dda8eb321744b08a8d1bfe0174696810d0eb2376a086c0031b6e39a4723851d26fe213c8cc802b0286089c42687cd0a8a37fc02580e7256235d412e92f1007e17e48c28707021a0aa2546c9611c8e29e61de8d2c92c31c8438f852f0036464242ecd2d10ba03946c64867a5e235d21bfc55f0e3e1c7443386e5088a0dfc1d283bf1c8d255e1a480031b6e1c8438f8d2d030a05fc7238ddb025215746a085130a5e384c71c83af07eb384c72a80031b6e0b6425382c7092a352c0ea83f5037e5212486c2d105860942485c5a30ab2029c2cf48fb8bea14d41f741c58262071247bced51db20e8476b48f191e22ae42368ab691e311dc2338ac2918330944604357801e49121aac35506ae30ea477c3d707f20d5c62348c1984e119c6154589a26a44c48948589263522fe26d875484db083c13648bb862622ea45ec4cf1b052036187880c869702f41a548bb852a4baa45cc311171522d695b817f030a4252459cf0502fe4232449c4c90d1a1bba43ac303278921a69ab90e890b30bcc98f485785c636a2409d13726e9203e14e934c900712cc4014809a5021fe2401c2e310112006191934e8f77349c321873e8e8b17946b947438bc635ca393c2f70bca1cda1d4c3a921523b6215ac5a511220ad440046ef816203ea357c575218d1aae89f93748c430c14310469f85c647da34ec2f901f51986262939a84ab1a3c17982548caf086418e93ae875352dc1d483b5214d1896333930e8c430b7ca364617841e1abc98245d185ce454c6b745cf85c64582144c219052a0c4c14445b9830a34b22c4c0b70d4a1172284c31d26dd0d2628483488af712f426d876309d50d261a488f68ae71a8c3884555897a14ee26c84ea80af154402b4441874e0ef41d990e287330e641d28ee88697134418487ba869311041a583490a6e3b941cf8ee68a6f0eac1cc8ef088830ecc2204521824604943c6450986920d2c1e1444186960d241dc83a721c110b62af863925290f961dd851b005a47c4901839687bf13ec28285f287bb15742979189236d0eb604d895a872f011c1dd806686fb013403ec02b00f90dee28e857e86ef01a46c2435b85d2170c259872c86af0ff461b435587f20ffc63a434186822b2c670857718c50d061a08ac90ae62a421a0c5750af2318201bc03906b5000e00180371bc50b6e363845683230a648d8418f9c42112472e40138c9649cc910867a8007004c001818f1a9237b401bc00318ae064493840138006063c6958203000623ec6428c5724e20644009862705b60f242b0803685b7155c6f840138006315c9388191190a0b6c47d849d092a1c6c38e8de70b16004c8d484ea85b7063c00192b50a7a0d2439084a705b6127424a871b0e3a049c2b6835507920d0432b84eb18ae0cfc938877b032246c21aacc8500050d0624e80030692049c29e84950e42129c16d856d0792195c2db818f256a1c6c38e83f324e206448d887791bfd0646001853d0082063c24a84a31c9d017e1018d2a806f18ac3138e3e8027) (ReplayFast.packedGroup 6 0x14de8018fe301c23b5a220c51f00250e66220853707323b9236dce1102011b260da92ee8d6f12c418186b18b9a1a42354cd1f0fed032620d80c908b51a8e36986cd02c91a46171930a8d030be42648d0e8ceb4ffc3fb4673887a4e2421c463f89ba1d5230cc4c920aa349c2d09466875f136c25e873b016a0f52037c3af00dd16e62ac865902c916a626d861c8b4b1ce424784970e76455c1674401874210048ff91bc805b00b41d7804b25cd057e034815f25a10a8e28282990432141c27d82a28b430bdca1c942522e6176c0b240b58abe45cc2d580b48b031b1467d457f8ca610bc351457d87e215c669180828ad31f14a6982c1057e47243ab860f04c5154e17193748a8b0d841f7451989b23cd228bc4d908260b6a289c845089e49a2279c6e124a21b6a1a4c3492829134e1a487ae89470d2470e449d8692525222fc34924f910a61a4903e88470d2490243f786921a02063c349018d0fb61a492aa87bb0d249e9437f869237721bdc3490d210de61a48e5a86e70d248e8433d8692168219dc349102d0b561a48dd4859f0d2435b42c7869215f2151c3491b3909b61a486c884d70d249b1426586924db2131c34926c109861a4935e84bf0d248c041ff86921ed20f9c349243d06561a4920a831f0d248e940b5869202d20b2c3490a25008e1a4802282871374361875481670e848d3839a806f0a648d74007806e02cc003800303fe36520a0d29d051a05ca01bc0372316001c0c78349016614740038037032a050c38f8721025205940a085390a26159c6fc8de108920de20a0c349016614740038037032a05940a1812902b215b400187210e3e0b1c24e871d05aa128c12981410a6a144c2a085670b02115c386884d18ba2a546358b9523da134c0b58de1254a2f4c224830b04d905060038ded000e02cc28e8037032a050c6f0923b109e46640a08d3882cb02cc0038165031e377c6f081f303ff061468441f38ae234220cac71f093a1c7425186e710f629aa0b2d18b006d050e0598037077a0e948c58d10806f02cc16780b3000e000c0a1803702ca188c31e8d951b7606546a94165806e1c6c38e90df006e0cfc059856d000e000c0d0871d02861c6c01b877b14fe1b9c38d80070166050c2b6800303422a5c171871d153225546ca8d091b7614740258165021e4fac4f841ab89664c3a0cac51d085237c20a1c0031b2a06046dd40b3800e342400380031b2a02cc01b8007035606540be81f303fe097c2ad802b0c8a37d46dd804b24260d2429387210e3e1c6c8b8919908be47a46ef81bb0a5e050c2898ded11fe170c480425f805637846dd8a610cea019a0ffc0b3006e191438d871d0dfe46a20f9c0070772378a0d5c6450b46242c37f8de3031e0ee400182d5058e094c2538495094606ac20787b308720fb40f9817f231636ea0f9c71b15262a5c3398a890b8239320d5c4a3093a115c0d584951bf237842248a8f189e03940bf84391afa36ec02d83dc835710846fa842b084e35ac6ef803f2931063e0018d94828714ac31f85f08167001c6f3406f9afe480c97c4039809601ba003c03700061c7421180070a3a145c1b98d4d1b4d001e2a28037031e00e4132837f084613cc059800704ba000c38981ab03e6213c42691990f9a47b41fb8307067a07fc6d98cf10056050c41e820f287a1fa4072826a83ff000c38e86fb0a321b7c222825f1b3600ac8cb41f38a921c6c38e81f28357108c01b818f007209941bf854509e602cc00385490e361c740d5884f03e715fc2a98380835707fc0f98423006e063c01c826506fe151427980b3000e1524090919903564a8a0ffc37f11e907ce01b818f007209941bf84230a8a13cc059800704c2098c2a487130e361c7432586a90d6216046358c6d1532213438082a30f9a33bc72c8c0f07ee076c17181e5a3ea0caa0d5c037031e00e4132837f0846151427980b3000e098413187130e361c740f28c6d15320cec60782e306561fdc3fc888906f62bfc0f981ff16b631a40d585ff19da1f421bdc1a90b7a50ec3e841e58a92000c38986ad0b02213442987cd05220fdc30381ab1c6236ac676802b028620f41cb82e503c9001e12e84f300061c6c38e8d911b86373c08f851d005618a42d2854306760dec003804d109e21446e09199103e146441e8dd7037615a495185a91b96190c2fa877f07ae138c20045698e3a192c35486b11ba61c0463544f38006060c0c28d9081671514211837f006e00e40c7826500061c6c38e80b31b56373c19d851d0a92012c0b292b10dce1f343bd884d0c460dea059c54508460dfc01b80030e361c742a184f3009602cc95885690f9a020c6d9884d067618a437d8d890ef6190c6d344f38846150c2a2837f031e00dc0018721094e125438d8d911b8600ac314837b109e466441e81bb1a6a05042798dca8b4b000c6c8802b0a8618a480940b38a86000c38e804b25621f3442680b30ad2020c6d786291a9a36246d345698a864ac43e6884d0e361c7428e837b02ca154e31186e717651516211837f006e00e40c78265000634546828d211a0218a428e8181085233e228cc6fb176113ce32188fb0be110a60ef80510f45108e01c8d19007200dc0c782651c7e000c6d18dc702fe0dfc01592dd1aad0fd62fe92a286ff00e41bf438ba87a1fe2132c71b0e3a0cec31e877b0dce))) (q (q (ReplayFast.packedGroup 6 0x18ec08e817f1d16142c787411d8252049c8108f870a164172010c011003f04a409380199d720064847817f1e0d00660c281811d910046281801105da082409481270c8a1dcc4f8906b10f2046a008c2ed0a0616dc10180190022139c93c8511003e24b448386b7118d007e1768209040621244614019824e0bb42818645025241ac31e8209040e0064454811318c1006617685030c7a07ec3b2877711a2228419887f911121fdc89882ed0406233c2db8623023a227c49688c7123a24c444a85bd0b92173419a84cf27b2182498d864b08fa4a8c29240118a0616dc176820908d6238417686450252049c83587650eee1d6437d80eb01fa08241018011004204b4467833106061b6c3ff891d016e24b438a84b30236006414c8293003e03dc058925b02560fcc1e687ef088e2462095c2ed0406220200fc2bf05da08241018e6701f6124413a401985da1914104820703f6004409580190042007c19282a505e210a48288c4f094e001c1f9938088d7140c176820908d6255c3be446b85da140c3228127025241ac31e8209040e1dac23592ed055911ae48e892708d62462450c2ed04122382424c8eb0b9a2372288c93f119a1734488450385da140c62e863b115d140e09481270a06409c7c6850b85da07ec46d450385da080c4638129037e39ec0bf8f4685db144428585030252049c42481f90402186c49088a111d20bb462e85f1115a189c459808291d3212410288b691b7077c46848a1867e212219ac129024e020c19a81bf1e423d640ef8f42866b441c84381df1f650bb642482ed06692126424892090f709ec153484991c2212443d8957123a22a418188a1125a361c63585b711d1212643d88a9109221ec2bd891d09a2046c07682f918a6236c4b0d1d5226e449a43dc84912c221ec17c88a092c32584089891c92c324b442484b312c2231c5adc5c316b531ae2599309118d258643d82f51141212649888e1060a50a4094812b12c2181446881f518d6231c45482e1278a4fac42487f692c322844708931022e0c1448e84cf0e96226c44e87f50f36344c9da93c5120e24b44b088c698d704a40958db49093212446d4a7985be29e2634c2cd093e0f5243cc209040e1eec17c869d049221e4157406f9f823c4c7b190ed00a201ba615cf4d21860f8c86a493580d2148c544486980d22a221dad0e910d244141da8f0491d304ac0938c2a91cf0bfc9844469a0ea11a481c48af8252049c45a48ad8252049c84d906102fe3c4a13ac27508b622bc45688e71103233c19887f9111247dc44048af91d222bc49a88cf23ed31863be93e9055927c638d8209040e04a409581270c8a1db44f8906a98bf12dc3484c5d8252049c84f906302fe3c5262bc2e91076173497d48b5916a4adc813818320b5314e38e831d22ad313e24a849722ad30fe25c84ea984f44c489a84d7184e040261ec2ef24a130ee182869098570bd40ea4c27a61a340a19ac71b067e0cd2612c3f7181f130c12f913897a7131439f4bcfa6064d143aa445f8eee14ea141c14908bd09f6141827d05b9021e043804f0f09002602780690011024e10f80928187030c0394bb3874647f25d8c6950e152e5e260868d0eda534c2ef85d50e721c1c1608587209e05925cac70b077e1c425c9c68d25bd2e3e17c94a496cb091c96140db801e002c06d419da4da0672298c5570a62066c8974b5b85d251f439647af86064f143d793089637133c9ec4b0589ba1b0c3af83210e751c961718e108ad31d7c392868d0ad12bfe2f68fd3086e0fc2579c5e307e10f7614c83dc8a8b131c2a248ef85be47da1aac8ef06a92b46077933092c30bdc4b047138ec21c4a2dcc12d0b7118d631a944a902f130440b40c989be032236fc3210dbd195e14c865687370e841cd4529898a534209ac5290269174e11585d285b30b2c16c45818ece16020ccc12903312afe2ee8dd09577000c680422985ca08a20f0c30703c12ade38d914c955303c4a3043dd86320f72553d48729690d3e169834e954b0744a4e4aa385be44f254fc30928812a760018e0695330ba4931433b85320cea1b9c30926310b6616c8372867b1d9419e4a9789ba470c36486a2952b1374351873a9527088432e4a8f8ebe1f123b4c76125190c5e18b8769269d0ebe3b183ae951b1c6ca1b42698d5a09a2544c0310a0247a253fc529005929e61818e111b61187e30f933a94d7083ca2349618256049c4b0473d8e7a1cfc37f878094c31d8431d83d48f770be426487ba922f245c3229054866b0cd49a0915693e30abc15682f31b7d25862f681d492af045c450493b9f2e05fc7c4490f9d86060477944f98ce2199427c4901a67e13aa47fc767269d05a614b816891f70c9c95448318eee33da355c2e30d5620c2465c4d123a9225625992f290f703bc43d4893898a535a440c93b121e20ec465487b8e3a0c8c8ab469d89921a7243cc0110042224a433c74b0c4e139242ec76710010c2e185943f2625214e1079426909f0a742cc870c90930c64a094845897214ea40bc68d22711fa6448879b28b91ed626e94328f5f1fdc24291be8f471e048b9475989a2135c65747258d821aec13194d28e27175438983d5091e126c8b982c30b691c4e15f82cb22e6124c2da46f785aa10ca376c6d30c7d1b7e308875c8dbb1b5c26e904f06fe470a0b4c169235d) (ReplayFast.packedGroup 6 0x248c43684cf0e2e235415c8908868b1a34a2484c320a20d1215cc4b10572344a1a2c34511ea0d1e1ae92d707dd0d1618880eb099e1c5c1a3834511c62354484945d0962123243cc879114a11b449e48a5a782236423e890308260c4407584cf0e2e0d1c1a2811511da51743fb87f11a3e12c424d91d91225225623f892885730d1c1a282b890e721cc45242b9906a20fc3f8879b0572517215ac2e309660ad444a487389661c541a3834501d613443f887f70aa621ca458d3e507d922be3b090551a4e175409688ad8c1e1bb2455c4dd064622a6132810889e313c448f48a5821622aa450d4551075227e30781429103103c21c4879821622c2439c11511c5065e34e803f032e0dd429a8b8e90db042c4524841879e04aa40ac69b1fa51d1e3b787ce8d6b16dc32f8b8e8d47030455145fd84324c8a2d0c65f0e5a16dc6d6458d8f3621d2278c1171145112e2e0869088831b5c92d443f89b61d9c275443385e61a3c95743f588fe307a0f2c3050e2e069417081e486b325cc4f0883b13650d0e2f2876120a908d62ca83ca83c313242f1819d83920fca087c2e30e2a0c0c0f08840818b37ac18e93d706ad016621985a080934ad434a92f48027004c37f870500923fa40738ede8093004c0878705046a162c2c685590aba1b9c02480c51fae3fac74a805902fe3f3c95a8d4925ea089c7f28421088103160248013021e1c142ac855d1fae01647ef8feb1d2a49cc9368d668093043c02480590dce150421583430dfe1c1411a858b0b1a161c2ac8557033a0314224864b24e6204440a80e7105620bc24183f50d6a0cfc2718eaf0e823ff46958fd30efd03162ab85590e0a08d486c80c50d45067602c80e71dc23b4c0ce927280931c142ae80e71d81004e08783430dfe1c142ac855d0aae1504373801320de012483990711d82405c22483588093155c2ae8705002641bc2c685fc8027043c37f8705046a16342ac855709f6150437384f122d2004c02490d88027043c373854109f6155c2ac858d046a1c1437f84f122d210fc225801321a2435c31390c08027043c02c9273102221b411387050b16155c373864b11f2012486790ad0a3e4bd4210801289e301641a186a324e611244088815105e0fd481990350c961ad430284f08d473b840bf903689e301641a192730892204440a882f07ea40cc79783771ef90fd6090817f1dba3b7c325852707ea1ad21acc64b09e2047c2938811102a4a8c4178358887f00f40aa410f8ab615743829067087e156c11a8705021e16342ab90b502fe40ac2fec03d00924aea21fc55b0e0a3b52087c7050aba156c833855b0aae162c11a8705216a1bfc76a90b71fc205fc215902b018a10fc62040c58b1a34ac024c33f0b16161c0fa80490ebe014a024c2350b1615742ab855b0a821b9c2b680c50d4601240878305065e1fdc3fc87fd226222243cc85fd09c62d5418286051b064d543a38631090a312c6d492f30806192c40d91ed10e647bc35c815b20fd17f6182832f0fee44c42fe8c4510cf1ffc3fa87f722620c1426784b310ce361a2fecb59117a3192087c2e31895012606286a30b16161c28284fb03ea2bf42f88c4b060a0cbc3fe87990ff222240fa858b1b522bd42c585590a8215b42e1835b0e52012431686330806192c2fe881b11e623d4087878706320a8c3388b8c8d47162c60240c58b16301406286a30b16312c2ab85590dee37ac2c58a3110063112351c58b189903162c58c050b16312c2c585590aae031437b8c4c818b162c626858b188a15642ab8deb0b16161c2ad835514620c0c3928d87225216dc05b845d24f2310c3ae80c5063a1a8a37bc767117d08d62c6858b1515043e2ab85590d46043ca6a82ff0b16156c6268331000e1fdc3fc913522621f8c4448cfd188621e462582e31b5230dc37b8a3109be115c2098c41096a17449879309171a269c32f8af515a2514c11a870a90f30c9c351858d0b16310c43c85590aae156c37b8a3109be115c248841310b21d6c6208b8d054a42bc04d820f084e511a43cc58d0b162a2c3e784c515ea21647888b8d026221261529038821f162c2c385590aae156c087876f0ebe311462683310fee44d48988cfd1886212437b8a309093137c22b8413108f11dc620410f908e0c9c5188deb0efe043c4d3484786621fdc89a8db10def310c22e8435016e4fcc62646dda2ce2e3a35bc5c118bd1a8e2c58bcc8c334004224900a8b4337ac31f80d88023004461245698022303a2b2c011172d149600885688a23004454a450b80222a5a281c0110db9134e00886f6893b004435140b5802202d2235c0110b41111e0088618875f00441d742a380220a8a1a4c011069110a600884d28847004424e43f78022528a1f6c01108450f760088ab686ff00441fb437b80221592063c011018d0cf600883ec867700441ee433580220dfa176c01106f50b56008833c859f004419d427580220b52136c011059d09ae008826c84cb0044135426380220992130c01104c5097e008826083ff004412f418f802207fa0b2c011108d04b6008818e825700440b240238022008a020c04116c904a6190831d02e9049e28e886880431b0c6f5401185da081c00888b6803f3b2c0c2909080230bb400886430c8222ba008c01105da04a400f80210c8a426a08ec6452805007e00882ed003e)) (q (ReplayFast.packedGroup 6 0xd0e60884dd09c6296c1a18d5f25da32f42588d5309ca20e43cc85fb03fa307c60e86310aea2a021a1c343023533c633f8cf09abf304452d8d530962355e2728835226a2f1c8ea8a289aa713445144d43840e0a9252dca5b021626ba52dcd491aa6042c6a189c514b6271a6a1cd4312fa12c4180847f138631b401085fb1aae27146add3091381355e5898697161d350e6a18c6d004217ec4e286971381350e10184e30f0611fc658902d1a8632da6a9c10b1aa5355645f8c6e9aa726bc6a98d491aaa12c44b689c705c252aa6aac4b11aa625f410189c1101a271a6a9c10b18d6353e23f89c29a971e544164d498216266a6a3cc1d101a308a6a2c2f30d321cda317c5c50c5d22fe45f94d29a8717ec34b4d3f85c221fa450c2e31141214e6108c17178e214c5c2426788ee305a0edc1db04cd34f623f89a294b712cc52d4b2f965e17045984d3b9692308c69cc605183934d623f8c76991f12cc258847f191d10ee261843908760dfc1e981fe9a634e1c349812a87a70f4ca5c445189be0e0c2288455095637ac2d8861a82af0fb434e403d82ae00f434e4d2f89ba40ec5e74d2d9cbe201413b845c8d8f0e0c2c586c686fb14741be4d09a4ee087c68446c78d8e15aa4abc957201934a6035828303a9349622e8457248e104c20d4abd88fe11dc55e4d2189ba4bb268ec4191a3911660bd84588127032c0494d1d8da22a4a68ac477139929be1bf870685b7124424782da8f23020c76b817f20d1109e3c8842702fe29ba213d071084e4192688d0cd1dc6060c83a4d0f89f649d2686c0f1232515ce8ce85729a1306c401183d319f534161c486f3298e1172680c491184a4bf422b4cff82da034c8dc4cfb80d6008a5b0c4b309622d8267cce5f0aba48649454cf5a03a1be42ae918708b9269617389a487630ef41d88ee699e3227c451812a990b0dfc6424aa781a6032c36c436d86da14e45534cef8826115c02e925a990b1b0c3b287070b2a3212645d38708264fc4645891f07060b6a676cc7708ea31ba675c30506022dba48ecc9d16c6247464b4ce982961a4c2c88da099c313142114cd5937611d44e14ccf816e1ed2289c5510a2532fe19a850a997b13743af932a89e313742784c8b8826130417b868d102e472c7e9905e990b104c26e86c30f6a1d9431f914b08ad32061b483f098db1d944004c6b8ebe2002630c0f1278d317617b858b0dfe247c39f4c5389a251da57ecc5315fa4932629c5070a1a49320d6c75d151a158c0d6861a8d7b034c065802288d7132436386bd08d517f614c85fc989f0c1426782e30db5309624892be981f16d40954bf985a2365a5cbc21905252a8e2f585dd02551b66551802280371b64368801a96cb1a3c7e94b5984762a3211cc00304712a5e03581c907a622da377c0cf04ca07cc035441b8922106c37746f38b16164409546bd8d7a1bcc54b4afd844a49da55bd369157d2a8e0f991da952f247c5c7434d8832197200ec01d08360d3254ac47f08ee32622f2cd27171e17943c04a5b85c652aa511c15b04cd27c61c283c29323005c00580b092af03847f6493f88ee2c5a49ec477198924ce23b8cbe811b00740468e50926351cc65e8cd4925f0abc7b0492d85ee1f12389c16d22b11aee30887132692123c37486c10d7624a4130940e925309b4a6a4927826e04e43c746dd8ada1bfc36e49238ebe11aa490c6bb0669247e2f485db0255247626788dc92370b7c46e466d8cda026ca23491989fe45e2279c4f305a213da48ac4d114811e3e3c7882c922712cc272916b107524464eb899113b524260e581cf05b9241e37f825691c3238452d4903896a506247cc30505fe2fe247ac64b05731ae44178826810f0ae404340098572002227cc2b909f1198e15c86628f270ae43c9478585721e12412c2b9104920b615c882c91e70ae495148278572209a3c3c2b90f0d1e3e15c878e8f130ae43c448ed86060c0450848eb897610fa394c5771e1908d61ae82348453222438a941904521ca2243c2e306020ca43fc87152612170c0d28d610453121c11448b185e2086414c931527ba22c2279c86109e523a617380de91c718449248bde8b431684395418b8faa062a470ca570d5a288a319c5750c652376182912d1b05236e157828e90cf219c8d548d98602473a421c14b04a50a5e10c829719fd1d2e15c84d706220b7c19787f722621d2c3a4854b0356361c43386650ce2210a432c86727691a5e17188648a23229409542c589ba104c260871b083e45cc34b82bf058a14449b383d491771b2c45d48d58d2a4f42468c4c1025a107a467c3930b092336362932b0932231c06e92430c1e1834130940f0255231e110939291871c6c9cd8aad05e61a3c248848f0bbe17542d2826d059219743aa860f04c122fe2b285df0baa22de36386bd025522a61ef9294914f0c74367875c914b10648cf48a38c1a1c4a36fcb3f0c7a37aa278c6d70dbd0ae615c84f0912b0bd407d487989be22a23f4c7e9283121ce8a78a6a80bf017c83542b991460ae423b891490db1d7c0a190550ac2111e17c875f02860cf413185ab088d123624e85110c7e0c841a2c5610c3502d63a680b4857321cc44a82b9125e0be4547893285732254439887908da11f41a282f923961a34a248b930e36130c076891b08264f0421c82b907d60d7426f88a68573) (ReplayFast.packedGroup 6 0x31ba09dcad5197a187c63d409980760fd451b84d103b62d741808905072a037c2718c7707b631d41598c7b135e33b48288b9905be517436d93d90fee1fe420280bb01721824303913522621f8c40e881b020652bc03c86a70f121e1c04c813b0cd608c21edc61f15aa0cc463d86d70fee137489a912908ea0d4e05b925b18dd0ace3b083dd1006046a044c76111461f9201dc2b303b60fd406f8089088a15ac31885950e8a213c210803b06a60b8c38a830309a203ac25893d90aa6361c36d87f70b8e0f642dd85cd017244c43f894af0c9a080c2a58795118a20b21a9cb6f1666244a01dcb6d197600ec16f8bab2782271201dc7171256108418184d101d61b9c258844527d62f9c3658191175651749ec86db0fee1fec3ff86090c0e02ec05c80e501c644d48988103295e01e40ee87d10c9e1ae443b88f30f1210441a9813b0fde0f6c01d484f8fd611dc5b18b3304062c223f5c47719351d162ca84dd0d861d943aa87070e1e40ec44f860d1a62350a318c4b107fa138c5b48cb305c618c465a877f1a0e4fac979847717c6197c48e86cb109e104c6278707016e4a2c61288808c630b8c18184d107fa04e43da80b70db515ae1fe8a0d1492291459987448567037c0ed808905661faa235c47f196d0ace23f8cb716d62ccc5a140898112037c1fe83f503b618c415988bf0b2a236493742b3948a32d45b484d11382132417c82b3161e0b8469f87f708ee44d42c4891d22520e1420988172396029404f80b700464dc454b81b70be50ace17c84c908d615ac16f8ba720a24e1ca6d8859032e247c62e82b28ad732d430e93eb08ee2f8c48e84130d1a24b48e588c7109e317448f870d070634b42b5463187fa1374361875f0e760afc5478631027311dc64b408990c6076c06f83f510a633ac3f58d4f0406299c04482e108fe2c42044c717088a11fc5238925162203ac9f581a51a7e2a543fb87fb20a244d489887d1175244a49659339295e022432780bb01ca038c03c86090c0e1ae443b88f30f1204e41a9806d0075218e23f8b6a90a7037c271926f0fd60f743b088038c7241523f5c47f22491f96179873904be124439b85df04c212748cf43f5821626bc08587e501be076c1fa89c512fa2ccc101896c8fcb1e3406f810b07fa270445f87bf88ee26ea3c6c10b1a9d0fd61fe89c083b7037c0ed8c1107f230120edc86301be35241fa81db182118be3b2862f0285076e345899b1aa628a45a4830d01d6308438a88df0b2a1b9c2228853184611dc60b93c1170a0b9c0ed8803110e223489a91310fca040496593391a0602ec05c80e300f2077430386090fa2084c35c887711e61e24338813b0461076e18680eb262602f410787bd0f7e44cc3c687eb03b5214e3b286c30286227c81d87070c1a34c41bf8852900720ec401486390c6304247ac7070d960a92431c0df07f235244318c0524de0fd445f859511b3098c0cb82b28e730bcc12f873890c7037c345cc1d07fa3042318c5950e0e1a2c678462f913e183464243438b76171c47a40df8686037c317863109622d72317c0df14b628321a1cb4901bf037c59d83430c5e12cc2588c79095e12c446c8d55095e12c424284ad12860be44a38c7511ba218c16f85b723962e6a4a3d4db278216dc4318c7e928712c44d748d9896231ea317c343167a18ba3a2c20313f118be3a2834301be296c31788d909a2139441f879b1a7e244e1018b1491b329a451e8b330406280a317c631060229a451e862f14c91d161a18a5b01be2cec3a2863189a218c23a2c3011496133c40684e5107e1e6c69f945d148a23644fa8745128d236695c92e912850d0e4898343168e296c06f8a2f11b12d1e06f8b3b1a8e22fc1334b3b967612c469a4b3b87ea2cf459d4b4384062c4259ec4cf0c612cee06f8a6788fe32e2489c4b1182123666108c111226200e1018aec8687351c06fc0df068613441818a6711b22d842728835107e44d43cd8101016e33cca2e8b3d10062d0c32b8b3a967b154c26e84e3168640ec976863d0f052366533834301be236459e8b47096631e25a3c30309a2139441a883f226a1e6c0808cf328ba02dc4018bd90cae2e7a59eca67191e037c1a184d109ca20d489a8a6709ba33cc59e8b47207618f49764b4789a2139441a913519e620fc3cd855317cd2cf6272883f0f36138c3c1903b235611fc6014a6791b20d0c06f8a67197a2b56268896117a9299e46c8d3493ff13444b048d981be0d0c2688ad48687296c51b8a5b141a037c52d834311b227fc3b28143113e183464282b093ff236410189ff166611fc53349ff88fe27fa599c30128e123665228301149218be2e08d868687037c52d862f06850f76451876109ba18fc1ee945e868712c446c875f269e0afc1a148d988fe0ccc4ff82e111b118be52d862e95ab12c4318d1cd09c918be17b834388fe291c54782b188ee28fa06fca5b068630543178b4716a2281c26884e5122620d456a913523aa2cf481d820309a22d442718b4f0f06037c47482b11666040405b86568c5f0d0c60a8a5b1aa6139441a8837226a2224317903b14520c340808c21182202dc41d8aed040630842718c1d0f0623a432b8b848c5f0d0c60a8a5b1aa6355a1eec6ed057e0f7408d434389ba296c1a18d5f20764bb43b085fb1822354c25884e510721e6460e862f15d9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c15d868a80130ff426784b1145623941888bff1a2620346298d8b0d4a20d441b8839169617ec89a87d90f3207d49f98aef016e02e42e29407150618cc617888100122e1a21cc46d18590bb608a82d985b20bb21b8c2990d1e49949fa826b018e4baa176c01d08da276a16cc06d003a266c23684b113aa0ff440681f913010ace585883b194901b6036801d022a05be2368c18814b20ec591934315bd01b600e820908da267a035c46d186100ee387828d0516165c2c39218803b1dc4339806b0076042c03684350c26029415986c309ba1c7407684c30039029615986c3086a137420984c30f6a0bb421e845719de10e405288fd06e20d8c38682710a0501b6036803b0ce6042c3b886970f2a01ac44f816f05b22c1c170882c85b301ac33986970ee201b416c82e10fe24f0423b8b0085b301ac33986970076042c036889f0f2a1dc40b78bd527d628da0b7c16f05660be4264871b063203b4209868d239615ac1ef93710be60b642d581f102da09f454b856882df042c40b816f19222c1c646843b89664c220b7c4e30efe17d405187f10d96042c40b8a37065e1fdc89a913122524ce423b80b70bf645640b6816f03ce31bc89a9129016e104c1ee81c90876462c2da836506e229ba416c817147a2f6c2688e0a902f0c141818a3c81471b2c18c80ed05e20a641518219270e220467f92830256032c19d923d0146008c12981b3047113c681d84f10f051fc617082df15b5026604c91608f1b0c0c705477180d634d234bc79500d63042339c06b135d11563b8885881bf1154383406b913e037c035803b274a042c431867318d607d44bc898f05fe45843fc8889105a1a5c6c38b128ce71e34035440d881a1fc206fc06b00760c7c9d293b10216227c40b886303ea21dc1fe80df111a19cc68a488d87fa25d435d8d8713cd21de01d806b113e218c0fa881702160c7c9d893a510ee2234a4b86738e36137c077841309821a3425586730872536c29a85ad0be52236258888d132e27a447389ee911b2cbc57594cf166121de08593a50962133c18284e5107e1e6c89393c512d1218e0358853821604444cd4817913e01ac08581111a7a01b440b83fd08fe2792416c83b1389205e40b882d08fe27b2416c2e1096252aa40bc47f12ed1b7618293c48d2f2c4c2e08b0e82770c64907406b911a12c401d806b0d2e04ec36e885308ee20b45828a2103ea0bfc40b485383f621da3a0c2e113f100763da8cef003a035234bc06b00761b7409d874103f621dc21a85fb148a0ff465e8a450d2e292240bca4913f228fc2e693c10fd228723a0c06b105905a60b493f68dbb473409d468ba85a1a7209dc06b0f2a28a2035c88d0f2a134444f806b0d16344c23f8be323aa0c2489a87f7183a517409d813927822e9a09dc30902751a2e03584d1007620d441f91350f364754345887503ea2b92345c06b09a220d489a91d50f2a2f1a036c1f5007501ae44f84d1111a03b4258803b063201ac181806d08ee344c43181f5192e2c3c345841320a2130c346881703ee0b8438d82f90ad62e9c5c780951562517409883df26e21fe41bc87e3041a08b2345ccb3192e2c3c9e085cd0fd22e9a036d1cd00d7227c2688795118e00ec44688c303ea1e5444f806b197a1b2c0368c2282f31b74386406d906e1f6441a913503ae4fcc96580b70172203c4408aed183a237c5c28a810b8a00260e2806d001101ae268885309c600ec41a806b10721e640fa868b18462bb460e8d210b8a45da035d131226a0be438d831901da1d040fa93f32672340c3c081f7016e17ec35290551a4e45641ef853302da05e40f385f3258216b487c806b03fe2312461c89f111a1e54461826709a24f0460e8c2111d22e12463cd131839230e44f879510c620dc444803b03ea230a462c4c301f64144160892e91873074610835b15d9227e0fd803a911b1e54937488185324b0243bc84710d7344c522486389a2214e689847f19611e560fc803a8e8b0c1c99e46bb8b8a4ab201dc6bb007604544d746bb8f2a1d1435d42db87060b6a427c47708fe2dca423c4cf1495110626e8440905b11fc523480388fa28223f2c47d14611e56104803a8db711fc23e8a348d7700ec35d86da8f13158c90c47878b821714500445988b2115a3a2c3fd007604544e046db8672430a35dc33f00751a9e67c8cf483e707cc67d4347897e0d1a335c17f14fd057e013815e849734b497f4239849608e2327c2ef17f10f6e1f183da8c630b7c4d245a58ebe1aea2c4c75f118515fe3b2889e8ad71afc46344758ec223320b4c31902d10a8e18c82a284d30c1c13444118a7215fa202c75f0b490fd618186da87bb133c2c443db8a4621aa1aac3010606282a1a9c3010606285a0edc301060a0c0c50d413b89a2382c23b82df199a41445e240df85fe2f8a04cd12b223500ee04c803b08fa30da04cc1db01be0fe401d8b5506aa02646258b330275026604c80df07f200ec1aa88bf108d04ee1018af48133037c1fc803b08fe312201dc09900760fd41ca81db01be2d744828a3718f212cc171847f18ee04ec63a84050b2a1d1440e8c7b1a0e4fac23b941925e62f54637851f0d9606445cc86651636182430388f282770c0423f8c7710ce2b543928c7b0d9644a423b84dd06a5026601d83f503b62d7451b8099027631d445f82b388ee) (ReplayFast.packedGroup 6 0xe3c5ba47ef86061e4e9e287f7226a1ba65c58c9e86f30de416f8303065a1fdc89a86e90f2a1e4c6544795a3064754574479386060b7c19687f90fc61f640fb87928dd30c0c16f832d0fee44d41bc86e116ce1a5e18182df065a1fdc89a80eb0d2e2f82370cad715d2475405e86e08d2f4754244838a8d0b2dd45f98b1f01b246946bd838a86f31a5c18c82df064e0f5c11383030e361e543c0832d0ff21f8c47d80ed09920be437490551a4e1a141ef865f0a660de410693e1045d1d2666c8cd313a62c7c26b874927e64ce42e286a5016e17ec21e940715851e5634b87951a421b5c3f78ca8807b0be4264932500791fbe18182df065a1fe43f187d9044e0c9c0f681f7055e0a3c05b83f523061e4e4df8793155d1e5618182df065a1fe43f187d911de334c4e98b1f0b8a10f40fb8ac28f27171421e469785be1a5c3c4cb670d731d6465788dd19510e3e66c838f19a51a5e655830328ba1fdc3fe91350f322e2c4df8ca9161a327c07684c90b8a4e9c69086d709ba311423d8c9508264da422b83830c35122e509848b0fee1ae22d2c9e30cfa253a130c8a30ec2234409685df0d2e0982044c761115a02222b2c8a30ec2169406e86d50ac91dc639893be8dd31e04374473f84320bdc36a827504be210a39cc31d28611c9e18e91af25d61e243ae46e9a0aa43e469346e189122062367c2570e623662331c7930cc51ae69ba832d0602284a34bc275253514b69bc852d0b391a2e22686f08247048c09287d08cf30b041494673a75234fa332c7652655196600681b8881b135c0758717081a347a32bc2990649193605b86338f6a46921c5c301041e0e2c69f41e5841e0792308c679284514b617b85e90a5a1cfa2f9d0e507663bea1c7c4d711b90e0628e838100620e3a2e5c0831dfe061487f45c78796156c1e145bfa15e3d341f090c2899b0c3c26645bb8ece4d422dac6c30ded0d2e59f834b0dc116963b088a30e72140e27d85028b2f0c743ae8da5052515aea62948b171515a63b088a320aa349c299863909a51596367827504c23512281c60f09a500ee3b2803a8013002400e846d18e11336302932687f304541fc4405a48614243c48656869740b4306927b167e0c8c077871d0ca2196439382dd0a0606e201dc219063a1b1414c86e900750ace098924e80db003c57e4009803a002420283f900da1334159856502160d2a2b2c33108090ace08585650fee1fe489a888908da29041598cf308ea2f7a2b2c46d0aca15a42d28611164a4924170916117ed15a6476945d0ad24f2c56f8d3f166d15a65928d3f16ed15962e788e305c623b419644cd87f2042c202801d04060cc41a5c7f70ffe44d43fa834b099a5314435434b922a0d2a036c01d00d9152e23e8c428a0737f42c244b1801a002c0ab4439852a4a7a20ec39525411016236801d07f20ff608a8c1887f300741ecc46d13790efe4c4809b13910dc61838a228687072c48642ed877e22d215cc2ef0e3a1d7c3478aad284a176c20240a984321a6c12c80a905710b6638e82ef1b7e06bc0a482b9818e1612035c1db28b90026004801d00d5029610c831b01de2a340d782ef24ee0dc2035c46d194d0026236834300d60024267801d014a0ae416c83d9060a4f142678b2115ce344c41a810b226a47544fd42d98572133c16c87f70ff244d48988889295e11fc17692e905650bb65fa91d50216238216cc6dd15ce173c59292e929950ae626784b10ffe1fd468989d509621fdc89894af0d4a11dc3fc83f907fa2442052c06b00120c9c00e84e3014a0b6421c87ff05721fd43c0841d05d910e60358009060a007421c42d9814a138c28187f9111211dc23f82d91076152c97490511261152e661841d19bd140e0528305087311dc23f93c505b32c8c20e8b16814b133c05282d90961029605284b10fee44c4a5784770d4a11fc21c44b1860a4f144b8443993ae0ff62b289c8814b02943fc83f991120aca1ecc7ff0fea0d2e6898ca0868701ac004801d08da080c1a19051239a0bb626782ec8687080c26782d906610bb6689893285b31ffc3fa8d1313a90ae626787f70ffe44c43fa94af1a261a9466d893305322ec2052c305065a0b8c4ec406b80120074035846d1746133ca1187ff08da1fd46898ca128461fdc89894af0d4a11dc236806d0aca324a036c46d08fe328a035c009003a11b418284cf096201ac03680a507fa337449b8bb705c611fc3f494230b76171c9ec87f70ff244c4444810b295e1cac52a854b0cca4fac15c40a5814a2e8c03683f900d60c14267871709620b7ca1193d90fee1fe43ff8477226a44c43ec87e3111252bc2a5820305b224e4592810b14b203ac08080b901c60bb415d8207158d0aee16f813127f60aec11642ed8b7e172c1ec87ef0c9a352a16cc6a505be1b9c19387e90e5620ec2dd85c70cbe19944648af9104e1654417870d0d72081c97040a5814a11fc5dc40a5a84611fc3fc8cdf1112080c052406d899e12c467184e52942152c41b883f11121e6ca1188d717760b8c23f85cf0e5a0d0c395406b80d601b41fe89d480db12c4182898913b2080c3f485cd12e101ae26784b109ca20fc3cd94231311002600e82d900120454035400985b201b400e82ed0012042c258843907fa11b4515834b1791002617682d900da0074085843908da002221ec2e50262)) (q (ReplayFast.packedGroup 6 0x2bc44fe80eb0c22185c59682c7115e11ec58c41e5816a042c0fd8ba5038208c4657821f18662dec52f8bfd01d60792118c0b503820aa417c876111461da448b8231115e4f8a118c19707964c5a10fc2e50382087c512848b1459087e0e08a9f08661a5c5e541c1816a082405a81fb18360c6c4b9845d06360984285898b016a11d40e0945d1a7e087a0e0d2c5016a1db43fc87e3038213142f194d9083e508432f823102624e9447841c18ff21f6405a895f02620704a6985b727f606944c141c182621fe43f187d9258a02bca10898313660aec0d281c107c60f9c2b88fee88bb046c18dc2610a16042c05a847528d635cc2db8b9304c61d0c58682e106521fe43ec87e3032e171c34e809506360aec5d7847917210c6e55c84791521098622e85970ad2117405a89e306361b7c27088cf14c21d84451850304c20f2498b45698236117605a87bb0a1615a40858caf28d60abc34e862d15c22ca44fe862128ba11743fb462d812a197c170862d0652453c5df9335159518b617083290ff21f8c3fb80950cbe51bc22e89f3266e287a22ed131226a4fcc6818c27016e1a9472f845d193d165e4ef92c502360c1419687f722624c049d28c9e8a17081c05a44d594f6083c53e448996ce056c55744478c6e52a419a443396822ce454f8b7a883718145b34419802e002ca4943df822a26fa05ac0b5137e045460d40b5816a32a21c7c4c52962338434c8615085102d605a89be82d30a640b44341826227ca163c32705521a145da42ab85e6536c3d14297865621fc10fc30516fd03a627085d90bce03a42148b3f066a1cc494d41c7a532229a0b4c68f043209ac0b4415f82be17642f38cbf093a1a1c452415f898a52c46e48ce10d32185428541578bce108a09bc4d5193d04b66e68c9e82430c843af941102420cf4160812d066a1b24095412d8ebe19fc8e44125a80a264a090c5050c2a24a207fd469170503a62ec85e704e902d65868297016a10cc0858a43021651ac9e287f7226a03a43ac91d517c103a617c810b28d64f143fc87e30fb21fdc89a8e67012a0b8419380e90eb2040c08080b7017602e407f8b6727ca04843c080a30d962e944078aaf087a04c42234121812a415469385b70cbe04845d2821902ae092498e41218fc60b843a48231038e049409b80690f0a01c63d3807081ff1d6417088dd195d03a6085946b0f2502d641682f90866399c04a810b01d2395c17080b50ebe4f2c6938ba50cbe1d241078be0816b10cc17080e901fe048405a832109ba0e3c1ef875c816b03a421982f905c203fc2648e670216395c19481210ffa1e640af850b197e17ec05a86150c26106410f812d17a64f442db862d03ee0d0210fc4dd1322461422d415f8bce2e3c29c83f0824332ac3f88b670d2e2e9207fc10b1cae20da074c82d05f210cc7338095063a042c170830301d21d7c9e58a8f0d8a32f4957905524862e944c8865f0cfe0b1c9188749041a0a4a074c2f90866399c38d87ef01d203fc10c812081ff1b5c690831d01fe32aa090cd210442087c19a85e70a5246b41f840ff81da0b7407f81b301a607fc9ca40ff85ba07bc14940e9904e1fbc69084dd05f210cc733831d099203b414b871b05560b745d28cab041a21d43fd87b90ff21f8c3fb91350dae0c0c04a82e102421d2411680b704e204c407f80e909021bac0af8f4a855703b473185b30956468c0dc800d08350486690831d0e362aa443a87f90fc61b5c26e809502420aac2099369068a1182155cb71016219b4006820d0555048643a87fd0f321fe43f187f70fba44d469085fb0dae137418180eb05c2069491c859703c601ec03c820d02421d24116943d0cbe04dc244871917a604042db80b925aa198a219c29718e50f7e30a861319c2097c2f388a5197d0e3e17c84c90d9a1b4c05a8cbf0d920de62f38ce0852f0e3c4ee838f052e042c52e4297871e2c9c170837907be339414b93eb17f50a5e1bc838f07be339417c84c9164e10cc34794db04320a6414b85b704a62de409786b5834a34fc9d493fa8867339426b8303164e0b845de88ef28ba4f641fa8cd30ff21ff42fd80b70d961f643f187d50866501c8ac8ac918ce05640c380e10576111e35a823088670b8435c8b7887bf0be41eb875f151e415466383df088e119c669438f871e2c3214bc2190d1e0a6414b93f6871f26fc0858433071e505c17093c50fee44d441f941714c630043ac8e0a907f290c9898be0871f26fc085838e8e934544a2e438f871e10cca3582f90b8a0de49e287f90fb21d2410c868f0532028c129812f27f606945b34749948610cca3593c50ff21f8c3ec87f7226a0de41c786cb0b8a0b843ac8101016e1e244078aaf087a2e921c7c43328d60be407685c505c20de438d93c50fee1fe489a87d9071e086434782992786094c18c812f27f606945bf8a1311722dd21c7c43328d64f143fc87e30fb21fdc898913505c2290c5c5838f0e922ed2219c2e106f21d7c219883f108631ac59f86a50ebe1a8c41989d308ce272a351c98b13a61a8c4c9484385c20c9c1bc8433023620fe1bc875f07ae0be408592970f8a395c0a188371073294c2338a4e906f384437444338ebe0f5ca048433197a490c94b8a43106b262c47789d286f30de4417c9bf105b042c521437986f22e944df882799561fc68289394871f) (ReplayFast.packedGroup 6 0x2d412480c0816b07f40fa80b50183225408d40b5863a0bdc96481d503621cfc39392eb1f061374a6140ad807a02940cb811b0d3a1f3c3b082f70bda07d47e983f124f24ad429c8aff03aa1a84165865125321d72054cb3914262d3416f813707e9029601e81f502e20444083803d02e2042c05a80a9014a065c05689931306257c0ad8859091e2ab434780a5044e0bdc0e88259020a0b240604107832e00f405a81710152029408580ad106629b40b98993155a1a3c113898312be056c082c1d10dce06ec39190a31e8e409c2938031028a1f2443886770c960bb485240c1a3ae05ca056c1710216260c01e8171021602d405480a5015a03044c9875f007a02d495c81710216306c89387f72262278c8298cfd020d030626f8c8a815b00f40b8810b032e02d405480a51306257c4c9868f05ee0304a6d848f0292086c0e59271015a08bc3828105203a0f1c1cc89a8820b00f417b80b502e2042c054868f0182536c24781490436065c05289831326257c0e59271015a08bc0778a9d02b604141308fc701ca3a4a117c0b529b6124c247815b02e200f417b825505920424694805b20da419479f83e718e502b693889831326257c0ad80ad048a005c0b9906d20ca3cfc1f389b28437086c8ee8e3a84374a440844149815202d406094db091e124401e81710216029434780ef05ee1c6c0a4948103aa0b4416591c702121c1437d80db0a7e467c22b84a3070608ba106c3311181030601e81d1016a086c36781710216065c05480a50ebe260c4af868f05ee0964106899325721c1416485e9043a247c06083750461098607180e71d41030600581730182036c130836d0085098630e86c68183056c084861d09be230489387f70fce0dc406080e3021a3f7210dc03d03a207342f485db02e2042c0cb80b5015202944c1899312be1a3c07782f70e36086ca56826106ea1c141184261815202d4347803d03a21c6c17b817101de042c0cb80a51306264c4af85db039a086ca568705007e08c61e5822f939611e44d4421b90c2343412080ad241a002c0b9906b0de6109c9b9806518a102a605a80a91066065c0b8810b045e0ab410d821f20ea137c80e934502e6016c230800b1dc6529c4ab422f82e2042c9d2822e815300f410180a8843748744c940a982e21e042708315032e00f408580b501520ab442f821b09824fc429681d10461086e0b887810152217c0cb82ad09c20c5401e810b01de02d410d87330a5a08c40e58b5884371e040b88585062a03bc05a803d04c205240e881cb29622a34249821b0dde087a130c1710f02138418a803d021602d417b825304ae193c39a852d046341ac4af40a98f0205c42c2803d016a0bdc38d8dbf05b203440d780a9043d05c601e8201007a07d405a823102e21a3c69389be82e308c40b88a43007a02d43af92b904c2306c3ac896084c32f2c5a08bfb0c3e3002118c11b104e02d20cbc1fd007905c601e8201023605c401e80b504320a643478b8f05ee0744129417182e208c408d80b51066089c01e81bb0d3a07f42f2819704924b248578f4d207200cc09a87c70f5616fc03b4231807a05c4101878082e3046c05a831d043200f417b80ed0d3a12c45469277013a06bc01181cd09922e3c21182490daa05c47c140b5807a080405a422f93be11c44e941079b06334a05ac03d03ea306c5d2803d040626fc08380b50d3a025416f8e4928ba1fe43f18be114d6197c693875f105a1ae45bf93eb1681087e10f8930820f26fc41680b50d3a0254724945d0fee1fe43f387e317c229ac1b986eb195502d601e8203105e02d460d84d71952106c30f93d905be2ce205ac0b5020e00f417b822f151e502465e8838845f298c08589e2820f02d460d8caf197a20d4362875f01ba00f434e809505ee2a3c3af831d0d8a32f4957932b124626449218c9f0cbe041c2b194c505261ef410687e3288e516a05ac82f183632ac4df8471193e132407680b509ba348436b939508264da430d856108ad02d65e18b7f05be1ae204dc775023500f605a809b007a4ba44df421f88e2481a04dc0b50412026a044c7610aca0bcc81680890c1e0d2a04dc09b03cb042c4df41c18dd2290a07fc1fb16cd026e01e809b0163414408d409ba72a32aa046cd2307e101ee03d80790f1d016693c83f102ca1cea01ec0b504122c345d28059007a268202cc08d007a070405a8059013622fc292899313a6278c35986a2813702d40e0803d1326083ca1080b105ca34fc3fc87e3045a081c098895e80b30aa407f8be100b20c7c33e820f05fe03f44ef85a50136188435687f713a61f9c6f993b080b3083c17282ff13be260c69f87f70fce48944e9805904d2278a02cc76111462cfc02c85df093903fe05794211aca35a44c9838b016307ec4c1409ba846278a046c03d023501663b082c4807b070405a81e504c64b7c5c9865f007a2bc45708ae916320b7c107809b045e1f8489a8467163e042c2bf89fd26262cb201ec0b503f6042c05a81e504c6070401e8b8917062ce450f8d3f017a1fdc89a80ff27e615fc5e1403d83ca02d46b985d517264b7c01e82f9099203b40e0871b00b20c9407d823d011a0b7432c80b080b34b7c1318d730baa14cc3b6826d0afe183c02c91a5040e0a947fc8131155d07960f281fb016907960f281c1016a042c5948ae915c2))) (q (q (ReplayFast.packedGroup 6 0x1e0c14e8b3f0f064504270832301de1c7494c810f0792158402e924d22fa16cc22880c9044a0b7407c82fa837300f48a083930381053e00a800d0b0a0c8c077871d007a4dec10581e902160a9417d859a814b00540068585064603bc38e803d011e17d40e981cd04020b7413882a4801b005408e827b0dbe07ec1038209040616141348287007a029410d9459050e0c8c077871d007a41ac0a8814f09fa00340dc82dd0463042c17d40a584622b345388a8514ee029438a82e9034a0c043b2935909aa233c6f48f49217a42cc8628edb0fae00c42a38bb284f718e4321902c84d300542c286df040e082413d82a484372b3453885cd154102d605a8181030a3b3205ad09302fe3c2a00ac01504020814134821b04123c4401e91410bea02d48184269843600f400a8209040245042fa820503f22abc05a903102a2053c27d800b02ee08c210dc339002902d605a8aae820f086c08341718c4605c2130c2e50262173461a826116f9098e2e68c3484c334fc9d493b284b73ae409881f316562c0c57884b705ce0c0c985425584aa0ec42f9425587560edc1dc8ee88493067c157423d9db642f41d190b28463431476d818320d908be77d83a51de1086e5668aa10b822b220e0c3c9021f043c6224129a2823b6c85e8f49218a04a48368d23030642ac1f08aa0825341ac0948acd14e22a840e08ac883e70d044fe412995e2304c5c48a85026204a20e0c4b716b506fe3c190d4835b431485e83bb1db5065e6328afb16ae30e44508c08802b0054069c0d31749043e08780dd18e5043e77e83bd21f9034e01e80d281bb0fec6544015802a00f4101820703f603740cb86451e22043c052817581f640e461581311605043e0cb863b0406081c788864501ba07ec00a803d0b2a161c9248143021e05d412d8aaf0f222b140d68b0d037e3cfc0bf8e72835b3abc1d1902a832f03740fd8207040600f40cb8d2302a242640a784fb001606b407d803d03820f141d48c651466318c61c8c09096e1aaa0e0c3cb232106b63b287090d861b148be83c50752043a0cbc0dd03f6081c1018623155e2e940b8cf9f20d62c3472f8131002f005c0414149969a30d40d28c56814b29c40528aa081f72f045708b9d167222845c440dd9a86081c06e863b029103766a181fb040e080c0b8863d0c1e0abc5d2903b063a188c362811b01ba065c0a78fbf00160d5c07d81770cf1065e55788b51cbe0f245868131010631140328e7d1d6e02cc759417382622c32094c129010505c66a182070293492415740a5959a173405241299d720f8c7968f37030639ba087ca3301d6027a07bc7650c8e1c0c37e85870b1e1d5c3aa82c90596126424d865d181d005601e8015040603da082ca5d11de334a07bcba501a731cc60d83310ff22224654941f1959005601e808f002a17d431c82af24920a92054c8830105027e6328afb17222f445ab8c090e2a0e2a047c1fd040e17d200ac5b7007a00540fa820303fa074c0e88d0f020a041c087852b0bde16ac2d6808f2486050c0ba91a501b23ffc7fc817f1d45023e0fa81fd0df2023c90c86a71cbe290c64f80bf0c31023e37c803d03ea07f408380d7011e027c716811a813f14340fa811b28a2027c0f98c1b01520cc472b82bd0fee49dc89a875319de0702054c28f01a61ce405b84cb01520c0419887f7226a0404521408f8dfe1be404740c583be0dda047c03d03ea07f408380d7011e046c07d848f0e721d7417e80c5248e0dd409440c5895a30948d2945b11823ffc3f49288811f2644057850d0e3a03dc06282bd24ee1d4c255808f235a04a62138c94818b0c7414780c51a11043e01e801503ea080c0fe81d11a1e04142db8107021e41ac90c8e5f0f6a046c261889507923fcc1d48c6514662e4462c8c0905ce47da087c03d03ea080c0fe81d1020a074c087812902ee05d44c886c5023603ec24792950eb9043e0e8906a820f2b345428aa114ee0c0462f41058b6e1e0c0529261207243340c28ee2802b00f42fa937d040e18e40fd86410c864cb400a9249028605d406c91a51ffe40247958ff9200a4a240c08a71150a27cc53b8a7d037a077c0874015807a16dc103863903f61904321932d0c46029400a906b2432397c29b8f9f002e02d658681311749005e81780b32055005601e85b7014a31a4996871d20d604a40bb81750eae005400b800b015603d42d7827e815b14cc9a985f6814b2b345428a7b14ee2b2c1808d62807b00f410080b5007a02b408580a50bda07d426287cf1fa6080c3c082ab0c3a3ad4a0d8701015e031e7f380e71db902d601e80a50bda02d49f887cf015a0c8c3af81fd0b0a042c0778fd307e2022c06082ad01a2087a060cd9906862d62045c08b241902d601e80a50f9e1d7c0fe80ad055e00f405287cf0ec213143af81fd0b0a0bdc2f681f51fa60fc41f992b507a20f3c0ea82d101824d7464080c704ca02d456184711595030630d81651bd502b601e82f7014a17b426287cf1fa6080c056878105563ad439e8701020a00f405284c50181041601e81fd05ee02942f681f51fa64b240578aaf1b1e0f2472f906a815b00f405287cf0ebe00f405284c5018200f405281fd015a0ab47e992c9047a2abc05ac5ed05ee07540d882d705961f3c3b081f5098a49e4296906b268a06b2056c03d014a17b40568fd3098a) (ReplayFast.packedGroup 6 0xbd404a8be1041e08b409780a513e6284c527864d06e1029610782df06561fdc89a871501d61f440d181d50b6e4c2c24291d4812344d438a8983129e04944c989cb199e2062046ce5705be0cac3fb9135011a1e544fe408d9cae0054006803d011a1e0c15394632072319c09894451595023600680151cae0b7c19587f90fc61f642e8808d13e629740f98a4f0b86358415d865f012a367c152946328ca3aba046ce570ba232a43d780b7017a18cc5f6402d854a4f8a00acba503ca306c1038aaf007a32b41018b0d002a51ac38a81fb007a080c57182970ffa1f543fc87f70fba003431183d7026203fc0d282290b6e16f42e4857d005a290c0758521287a084c203881f104900b60ae81e30a86062200acba5002a024200bc8ef158500560068017002a306a00bc2070406161436f827b023a0a1c04688b520d61d9443d4015807a080c0068015011a005c93c802d0eca18f40558ce7114e0c74690875d19ae1b5423280b51995005e0068203002a023401687650c8a18f40558d21002e27f44778b1e802f348418e800d0406023401e8131002e02941808d3f0ba21fec3cb927907e21d7445392350d4a1b5413c80b5199250bc378902503063af205ac3f123660d9c42040ab8c8a1d940fd820704060a9c0b8402d802a080c0168b0d063a0034101808d026240e493c873b07aa09e431d88b4814b07ec509809f91de2dd2016c015040605cc0068207040602344244015807a080c57181fb001a16dc31c86430bc2175c2698e4906561fe43ec801516560acc5be4015807a080c57181fb001a178432186390bae134c724832b0fee44d42db8d63002a00b404f40158c8607ec00a4091840e2aba047c0b51d7a41640c19024802b2dec00a8a12805b0b9c09881a50ce6070a00ac1fb0c7249245a081fb0c72050c53c8b74801b00f40068015005a023c10081f9040a29c45668a7b154229dc5648acf05ca456c26b811113e500b600a800d007a00b4047820103f22cac5708b0315ae2c9c59682e722b6135c08889fc811f0054069402d802a003401e81bb0bea450404781f9005a02445e08b9d16722ef45e182e9099a20ea048c03d037645042fa8131067e4182016c17d02a248bca0d802c811f00f40dd91410bea05f43bf90d5054a023c830813117822e745c48bc315b212dc890408f82fa3efc7888ff5222a3c4c0708183202a09dc84d402d82fa3c443f991111e1e060c84b40158406082410381fb005a00f400a402d805a07ec1048203001a00f40488b2b15c22bc4173808e812307ec1048203007a03ec01681fb0412080c006803d01220b94047c2970ff222240858358805b07ec1038209040600f400a8203040e00b478886410c8a023c0fd8209007a05d204fc6e113f9005e10381fb20d6397c31180171f3d023e0fd82070412080c01e802d0c8a3c4407d8015055e00f42ca809f032d00b60fd82070412080c006808f0059027e0328ebf1619023e01e80151cbe056401e80fb011e024657881310121023e07d946b15c60cac3fe87d5161a04c40c380650792065a016c1fb0412080c0168d23011d024657881491825023e01e83cb04aa065a016c03d0406082410381fb002a03ec0478623001a00b412d877d01221b9c01e80fb28d62b8c19587f70ff244d44448b0d026201b401e8131014a020c410882b0156027c64440ab8ba220ec241856b147101b604183b900d9029601e81310106102c04fc3e304c1024657882631825023e0fd82070412080c01e864326fa023c72f817700160f240cb918d0769023e01e8203040e4cb432181fb041200b2036c3b71d6d00b645a8015959a29c45428aa1114229da006c03d002a161400680a500da08140fe81f7011e4504016809101a203340df803d2282053c2cc8391047a3112048cedb217a06fc6f485990772027a016c015001a01b4102803d03fa023c0fb80a50b0a00b442f816b02f62cfc3c18deb10be138419180ef0e3a49342d9823104f900b601e914102fa06846918edb218a3d2485e906d2156146c1f0802c80db005408880a5002a00342c284e1064600f408781f5020e02449bc92190252053c03680d1019a02ac95a935b0a6102ae19184690f061be47c1828b05820752036c03d002a0034048814f0b0a043c09481f509c20c8c9bc9219020e0294077871d033e2cfc3c180ab039e01b40aa40ab807a2cfc3c186e7158a1e440e084450192042c0dc8983132602ac057803f02b64dcc2109065202e019424188292759070608580db0bf206e64c1899302b64dcc0738fd6833f00540528585064603bc38e94590e9a2424234414fa05a37ac37c878282530c8c077871d03a6073429582dd0bde51642d58dea812300f400a800d021e07d408380a50b0a0244066812902f6222c6f54129802a161400680a5021e00f40fa810701220334068832301de1c7483592b5121251646f5924107520f14622409183ea161419180ef0e3a00f442f906b12120244a2c92cd167e1c343c1410f802a00340528585007a17d48a0820b021603740948f11158a2b345388a851592342c5ad40dd83da4e0a052c015001a161401e80a503ea08040fe937b020e0abc152935901a2033438280dc81f305fc7ed40dda4820f24622806508de08bc06e8c82814b029400a800d0b0a04440a781f7033e00f49bd81b9167e)) (q (ReplayFast.packedGroup 6 0x344493083f082bf31541b083f1279e0f12060c0c1021626f20a9c1f50b0a138426282f3063e52c46e486990d0e097c1c7833501b637ac8ee856703e20b440fb82ad02a5041e02e81068183042c113808109c600740af80c119a905c620993ee82d70bc47334151a58e2e2a040c46d0101040e22294728103020408181151379040e0408151041204c408a816b003a1efc18684d108fa040c6a7810123aa235405b88bb1799040e23e81710206353a0b8c7c1113611dc4e3933b192d05ae08a83171a9d043e0878a4a82a3020404481151291043e3028a44810300240448081021d04b623b89c8821f04b404f4097834a4ca2048c299283902060878097024a080c9e0815101221b9c3118131016211dc64d8b09010232720a8c12502a2266a0aac47d180905469e08266824b2a548288d4e821f022493740b1a70e1d94361857f02861834698812b0b1e1c1a04bc097137a414404fc4771925025e04b89c102a2025c9e08138812f0544098808902d600740b884e3013e025c23b80b1193a219c64d409789a20c0426e8097021e11dc4b08bdd03fa0412087c15508ee049464d409f89a22d943308477013e414408789c6813f327404f8b0882e305c40b98a4910ce292a0b9c097056105c65b28661108e292c3a088dc82d7022427180b104cd025e26e86c30f6a2354209809719de115c8c2919503210546044815124dd05769cc881082ab12cc2578c9a82a3414454a414989ba1992098cb35029204c408a846d130204541fc847d08ee25ec46a897e82630224098414182820a220a4c84f20a211fc4c24131814a04b6828926e823b131422a4107919e49046f5410585321b1439340898112214a081c8d5134d038645e89c080b31d8402c40d386d222aa02cd02d167e157c19188a31126178c02c40898112042c4c340c185e6034a044c089021625f2052c47716c50226044810b0dce353a044c0e10012040c04480a502160c9c060846d13ad03067e9869b03fa04140528323274a0ab406041058bda042c2c2808b07e103062f68fd301de0302044c103020e0224179868f0ebe1cdc816850f115102262c480888207002409682ef02060c8c38e832701de138c0828783205a2cfc2af84f302160c9c9d2885f03fa0ab44ca937712c504160a8810502160f62082c0ef0e3a138401086c3020a12cc08583010d2216dc08e89bb08e6269a096c103020e0024085814906020544259897923561fe44448131096616840964151821627120a4c4e10e3a0c04077810b0d860084082948f138a042c6ad896c8263345423b930912dd04b6236847d1356316a094c47708da24cc9848b16824b325c9848b08823b00842c283f106c209941e891db036e0fcc16d861a820b468c46a8cef11fa49aa081c2030012041c9b582d50eca217c27f84fb09fa163c2f0810b167e081c46783f707e234ac27788b512a90386070810502060c9c271811d0f021f3c004411d96ca0022082c2030207040c082810b021f133c4e080cd11b9041608281078216270a082c0910011038607081038216271a07fc1af23b50386070810b138a219c07dc20313810386085830112da03fc07080fa81ff188c4e38081138903ee4f7843b13d1038669f87f7226222f40408cb281a71a6c41993bb0f010346259898c819b0b844b6408196660202064c8890b4102ae259930915b9029619182b8813f0b8446e40978d2a4f32048c76d011b131442c4081860234fc3fb87ff0356361c89887f50a3e12cc26794af09ca11dc325847d0cf6164c437407188ee2e82027d2331ec100b639781c2801b0f7c006401783063dea006c00d183500561ae801523b100365d2803d001a32b200ac3cf07e24f6c1a3400d83ca005400681fd03ee0b7c8f1832f0fee44d43fc8b0d19524c242e18d61090e005c242822911a62dfc509810102064f640d481a7009e180404087b709f1005e16f91e3065e1fe44448d6f0fee44d49849445090e12145098b7116f6040405b87b5013d003600b800d03ea005452182df0f11003600a8ca91486003400b946b07ae0b7c38a832f0ff203ac29087f7226a1d640808103155e2c343f187d90b8601c41144017802e07d48f18017001a06ec016871505be00541eb803d065e1fdc3fc87e3011a1e0c4df945305ea02541578ee31f423d346fd8027008e01a403a85210f4e1e1410887d1045a1d240d1812f0a4e2a240c281d508d20a14866408d85be0cbc3fc88891ade00344df8a4311de327c64a9451154e1ed200bc00d002a00b41eb803d011a005c3c1903b020a02444fe944514bd024616f832f0ff61e5c3fb91350ff21c540758137025a1484080809114e22ca458f86690aea1a2a048c7e30fb2170ca228229159601c60d38070811b0b7c15b830313fa29740f983310b86391200bc0151952003452182df065e1fe44448d6f0fee44d400b8b192306040405b88ef0f6a2c7a00bc2df0e2a0cbc3fc80eb0a4222246b787e30fb21fdc89a83d716b61ebc2e18485016e08a408181a700e22ae43da801680e30aec0e2802f010e01c2016c00d011a07d40dd8e5705be0cac3fc87e30e2a00541eb803d01221e0c1538f4d1bf614847718fa1004e01a402380730f4e1e141088097005a1d241168d2f0ce204bc2348a88812300340fa8e5705be0cac3fc87e30fee1f9c2e8809128a6) (ReplayFast.packedGroup 6 0x17e0be805e80eb01dc000807481d3043c50640df90e6458206ec2f9151d036e17c8768819f0c441868b52814f0ffc60240a385fe2e0204ec0cf278502361ff89a6806f1d949a4401d803a089c0fa8080803b023400480e909c6037c0b5809d20a2007491682f101da037409282270102028c08e810917c60c6410c829925060cec06d82530366008c0b6931d0a1200dc05b877f0d4a09ac0538d1122de051c5694109803a037c27180e920a205ac0518109023a027491682f101da03740928227010204b418c821905324a0c19d80db04a606cc011816d263a142401b80b70efe1a9413580a71a2245bc0a38a730f5e2a1a096c46d08ee2faa08ec4e3029e2302084c0a301d2414406e8cc2814703a406f9051003a037409282270102028c3f5810917c6232c89a84770fee173c6144109844e020409280dd01d2007406f905101461fac0848ae506b622442c68bc682130c24465872504cd0076084801d1489042600e80e901be4144092811d021200741138081014627e41ad88910f3628a42e78a20823b037400e8a4881d3007427180e881bb0024262812501ba089c04082f30d1e2f4c2ec8169023a04b4828814d0275053e18184d11c160b84236893e829b099c4ff847717b904ee828801d056104b6092811d003a49ba084c47708da2932074c11b01bf089c0fc808081bb13ec27e837881b7086409d80cf8006094a046c22703f6020200ec009044e0204046801d0d2a033c1a3847d08da310a067c171021102360048227010207ec00e822701020c7c06e808d019e4d6440090dd205a2cfc3098615066a233c34980a70216161406d91dd254e0a1c1fb84ef0e22053445a8a8a819f089c04081f7044e0204077801d01ba033c06f821905324f7415185fd22fa256409680e9044e020400e80dd019e08642fe829901be0a8c9ee917d12b2075c1ca814f08d207b40c8414f803a089c04080ef019e0b3c10c85fd05324f74695935a825b37fc0a98d1103d609345ca40e98b3e1a4c5ca40df84320c7c07782f111624a0c19d40cf82160074074829f01ba02341138081029e037c06784e31182330c236893d10ca24ca067c2a1029a07d418f93b1019e042409682d1058606d412c803f02be0fc206fc14f044e0204271801d01d20a8406e808d01be053447888b5251e054a0a6c1f51a5605340b083f081bf0074113808105420374046831f2762042406f814d12b2054e0eb88b503da054c73d8f3d030a3d7a0a9c1571e1a3a3c77c8f0502a63c520abc15721ee3ef488c910507460dda0abc1851f1a020c823906302a70e841bb414d83ea0c7c0778233047e34ac0a692830be20fc20a7c2270102007407482a101ba0c7c07786930d06090c12382370e064a0c095814f07920e0c081414f800e07ac094c8b512b103a6113808103ee03a2084c31f27ca21e2074c10b01d1041e4ab8ee281d3089c04081f5003a03741138081063e03a409493b10212041c0b982d10586053a084c22701020c7c00e80dd01d204a4084848f0e1205d42b393b9101634ac536825682531c4409480db23ba055a094c08d063e033c9f28879025204b6096880b03e218d40a9911282530b4416193f481d3089c040801d01ba0444046948f063e138c07493b11182330c23688f9025103a60c38197044e020400e80dd011a03a418f80ef08d20934695918f07e24a0c9ed419780b6110a0c3c01d0d06089c04080dd063e138c0c393b111e21c3c37285671a21061e00e80dd030e0a1c38741919f4242e47a6837721b5061e06e81759a2225620b9c1f1025a202c0058a6d02af4aec12b414fa93645ea083d15d0e1503a623b8aaa81bb0074113808109c6044406e80e909c214240f6873881d30a6410c81f50efe0bcc26282ab03ee1dc206ec227010207d4088801d09c603a4330810701ba18d40a740dd844e02049f280e90b0a07dc06e810702160074330871d03ea044418f80ef09c6055c9bd81e9276e48ac12083cb008621e4a664157803a19842c2822701020c7c0ab80db2666477412b890d0d26457c0f841578cc210d49db906b12b1041e113808101d2161400e81f5021607dc1f893e51a56022c0ab8107299a0f24382890682af0c7c9c3843510f20dac19a40e981d2042c08140e989c604443bf84c50556179c2ec801d270e04ac0ab870527ce03a20abc4e302221dfc26282ab0bb2179c00e9387025622dc1138081063e07dc34782f303ea1dc4168870d025b162c889855d03e1040e236812c81d311dc23e8c40803b089c04081fb003a0022060cd11257611a200ec10b003a089c040831f0182042424d818723b203a2060c103018200742228227010207d4419949102ea05ca081c1030039054e1b083f081d31114a4840c18012138c00e8445044e020408881f70f061e0406084c505e60c7c2c280dd02a61a6c9f88529102a111c07481f1055a0b449fb41538b0a037427082f3063e03bc0ab928305ba2b44085815303d2179c3b884290559055e26282d1043a0d3c0f883cf0c2a055c19a418788c626ea060c71d0e361de200ec111044e02040fd810b018200744de417580ba0d748ec83f122fa0f3c27d85f082e70d748ec83f1079e24642f884fb0a560fda0afc52b0be100762718783044e020418f801d274a4f9443c81f502e207dc156815f251e315455e838306c2)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc23e93fd030e303202cc05900d625f202cc05902220234004808100b2022403587bf13360b7ca1187f9111202644e284b30175026623689bd29b2270c04c93a5131d023602c811101020164044806b01c222743cd80da810300444e3806b8216016602c806b128a0164035800908ee283c2368a11030e200a035c06b00b22522035c059010228740048115011a01ac1878059013612cc51487e908fa16dc8f38a308137023403584cf00b20024008809b022a28a204dc2df27b203a40a68a48811b0164158406b80b20044525405980b225f40048059011a026c05284bf026213440088115013e061c064806b0cea05d2064c47d1689027e08a8059013602942368131033e2d2a04dc05912fa016404680a50262134400481150136027c0c380c905be4f64069814d16d9034e008847d00a5032608a8b48813f0454098800900222ddc5a5814d05be04349ec409b826223bc5a4408d80b200445b74059813612cc0408009011a027c02c898705ce08244cd8d070177168423e89a680b3020404d809f08da00240538009022a020404d8059011a027c259830d002211fc05d81870826055403587e902061fda05dc46d001205bc651409f8f7e11b40048115098e01c4268847f05ce11dc64c8c93182e1e340ba86cb17b9023604d805908da02040048477013e02344c380a79746061c0a4408d8136016423b809f0966002417380a713820384406808d0192225a053c4b308da13440408009022a02ec0c380a710ca04e2053cc1d014e203205dc1211831027e4dd8c97022a219460b4059802201644e3409b813e02ec4e2800909c6026a05dc0bb013e1efc4e28081002203844c3889d0f3601ac4cd94491a9d02ee04f80b98022271a04fc30d09a203ac04080090022045402c8717013e034c236814d184232945d5892b08260b7c03587f707ea4f64a3a80bb01721824303807903ba1f4410982031626249c35a81038b6e49e468f40d3813e016426880810012034c0818121030e04ec0a4c47d171904ee26882df11ba04e623e8c468243328448d8ba28207020447780bf226618145d340d3822a002406983fd01bb061c0aa40d3822a02fc69c9132813f0164040800901a6027c3f585e315e60be43a1869d2776264401f935d066e063c0b281e0813f11b404f40d381a60374040807081bb134416f88dd0271034e08a826680b3020402c80ab00120044068818708fa3132068c011194d02ae008847719390166008802111de2eb2010c1151846004600e8011004204ec0108a1d01ba0164008846d004205a426880d304062b643c68ba302922e02051c6bd08b5016602c8011803a00845d3810301ba008400880d1014602aa068c0dd02060084090801101a24e94236816c81a3034450e898d06064c244b3401183ea0042090c0210242042c50e41218042040c00881f501ba0c0c05541038022002409080d281bb05a40108b84802303740408010815702ac5d540118042261c004802108da11dc5d180111741037604080d3804211fc5d4402181a607ec01040d38206002401093e502e2065c06e817308da26f4004841301a505ce0108173001204840cb80dd03ea0672010c0dd02e600240b8847713760f6419184e101de1c740104103820603744e2410382e2002406e817318d60d2408140218d860644010419781ba065a0ced48f138a11dc4e68b5b12dd06468d183cf24d61584926417182e203760048173033a11b406e801102df08d42a540dd81ba11dc0b7800902e611b408584c703210676085816f01ba1c8c0048173033a0044236819f03ea00542a5419f8966002416f88ed28ba1fe423e88890e56197c1a38c42833b05bc06e846d08ee002426381730323324c3618a3f02eb12cc16f84d106060fd43f480b70b6e067206ec00902de05cc0ba80dd021600440c84175821611b43f58227001205cc3af82f9067a1b0404f84dd02e905be0b9800902de067c008c6c309ba03b438e84132346115c1e783d119de00440ff8561291a399a0cfc16904cd05d665e886d1a4905be0b4816e82e7353c0b9847f0012042c17c8e67152a05d416f852901da1c740cf81a114ae13748d183cf07a2127467781fe834311fc0858a9502ea0b7c0cf83330f1a0fd405b8ca308822f920cfd1f7148d05d623f8174832f05a44cd4187a3b20f440c3417382e6042c23f846b02e605a4271819702ea067c18182ff06a613c4513419f801211dc17384b3098e0cb43f487f90b6e222439583330cbe0fcc250819f14a24f4436d419f89ba1e341fa80b708b61b4c36b86cd016a2fba0cbc47f08d611dc1738175096600242368a5729224dd43fc88890b4233020c8ca4911de32920c3d3df06ba27c40ff417382e6270a069c0ef09ba1c748d180d325ae45fc04a865f056905d60b48c1e82e727140b4934311221e6c198899a82e305a4937416d803a2e8a0b4c11508da05a418b89bc82d304546a741619f6a3dd42278fa682bf197c99b4157919e2cfa0a9d1d906ba0f3c1bf92d6829f17b41f8414d8bc62bcc5c784370d3904ee0fd808881b7508c4cd405980121dd402c800909c6036c08d413789c240b439c8782814f029c60e40778a0a01da04bc307012d04b6a39821e824b000c484411d98aa4c5a067c303019d043e26881368103089c0404109891e340203bc5071a09) (ReplayFast.packedGroup 6 0x80407783d702ae062477c80db0042032419887fd0faa06340ca861b1da2155c39481a0831b06c42d581d51e2604bc315818c81df07d410191df036a0034177803d0402090c42a80ef064637bc93b8dd9185606620c4c047001a089c0fe820103760f5c12383a3049a008406481a1103a206c1988063233247b43fe839b242a1f540c484ed0289091e10081f5040606d40ab929923be00340fe8e27048e046c9169051098e09649818195036230f212ccf55004e0f5c0dd806900e61ea43cf820303ea420c12c81d1252622d41cb90f684b33d548ef83f107e64a1c1e783950c364b442ab818321ed091e71381b50e3a003410181f5167e0c8c216855f09ee376485c415782c6158430d85b107e6131c0ab811a83d306d400682ef040607f40fa8201037640b48868f651f8a3c54121811b00d2009c1eb8e6700e61ea440e824d21f6397c84f8247019106d600682ef007a080c0fe81f5040206ec0da861d0efe07a47b28fc51e2a01a401380c903ca090c08d83d71cce01cc3d4881d048e427c72f90fb049b0e8c0cf424782fe436c1229062848700840f3800905c60ca43fc888901b6215c0cc4241811a500437b423fa3be08f692b808d21d508de9b4848c846b060475d423384521dea118c31d04ea2e5c46d422d8c5602ca114c2ad187a0aba112c1852161087e1d19236843718a4059421388920432108c2bf2521083e4ae89650d3e25020ffc283024907e6404855283e739e41d18f5083e3069c053830d02c907b62e391b5079507ae988836f22762f4a0f4c77f036a187488641e7807a03720f2c10b01a5078e150870e83c307e408a80b883bb3a8c0738fc8838b011c0268fae838725ac2e189b883831e1c4fb85c3147506fe4ba86bb1369041e1e4928525e9025604a8106828f051c28841bd80121a420dcc54d009a4852004c00923c506d6004941a83670024244400d8012003201ec009007906be00484008167002405941ab801246920d4c0092281069e0048e568347002472441a1801249620cfc0090805067600489e08333002463941978012321a0c8c0090815063e0048408830f0024241417980122f5a0bac00918f905ce0048a4e82e300245f6416f8012327a0b6c009129d05a60048a2482cb0024516415f8012297a0aac009186505360048ae8829300244fe413b80122bc209cc00913e504c60048a84824300244d041118012278a081c009136503d60048ace81e700244af40e180122a8206ec0091959036e0048ca881a700244df40d180123252064c009155d02ee0048b5e817300244c140ab80122d9a053c009169902960048a4281470024655409f8012311204dc6d7014502667e580e51d31024e38f87210255023608981170af616042c8808d11d6165408c843f095a024c04c8a05143228545058a0705fe112a04ccb6d16920c0c5b4844b16b9024e47585950af610fc08c8949135e27144e0830d095a1704348899a811b1d9c046832105350236490934a811300248dd840a81030024586407180122f82035d2790e75016602c84a52191016632f86eb094a432a027c04f1e160edc780404f877a0ee488040218012306a00ec6bf152500466578009803a002400889868013013c23e847700d600440388021134e0b9c2598009002201642d088910f36508c0fc899a80e300444dd406b80120044236847f08ee11f44ec89eb139e26b41ae815307060f02027c07108da0024008806b0d1a11f402793d1134d01c60088d4e80d700443df404f802226f2010c0b90023002400e8011004211b4053402180220074038401180420044004810b009e061c3f2404f821600442368a40804311dc008810b147d004602c81fb00420b7c9ba87fd0f321fdc89884d107ea02dc3c6832700220024263801d00b2013c035931b0d4a02340c38175011202045f18be7179a07dc17c87c50d1a0ffc15281788113013c008800900420b7c9ba87f722621344035931b0d4a4f642fd805927ca0fd405b878d064e00742718781011211fc5f2408d80420b7c268878d11de2f7c004802105be4dd43fb913109a201ac98d86a527b217ec07583030e2e048c027805927ca0fd405b88ef03ae1c4c0ff869d0e963292044c327280e1c4c15781ff020d01ae027802105be13441fa80b70f1a23bc008800900b201ac0688be90103061c365928b24b6462c8ac80f324f101ae0088009009e008447780d1030e52f2027c4d100420b7c23b878d17ba002401082df26ea1fdc89884d1009e4c6c35293d90bf611dc02c93e507ea02dc47784c706321c4c8ac8c9303ce0f740e4918b0a8a0fcc1f780230a6a024c0cc80f51a19013e02784d100420b7c9ba84770ff21f8c3ec83f5016e1e3447780110012131c02c8bf1198a1b2c4078ac103ea05d458e8cd1087a1a742db809502be2e3a027c4d100420b7c23b878d17ba008426882df01564f642fd8059003a0c9c1fa80b706064dd423b801109c61e043fb913126361a94004871701d60c640fa9407055e518c81c804f1e9a06f45844021822a01640fd80210e46002423e826700d60054602406b83ea0162010c10b04ce01ac2368c210012008406e800914562f24185889908fa1a341a38c0680d711b4004805904ce01ac61093e505f21a04294869d0d1a472c0ff85d904d64a6c0958c190d7a0e24945406b8012)) (q (ReplayFast.packedGroup 6 0x12ec04d85a31cbe0f5c0dd8079015303c409683b9151501e62d18e5f02b2038403c80a90772061402990f4816707d4101806b0976026c089811703fa08044ac815b0166136c2d18e5f02b20f5c0a594891f3e051403c8185016905160418185217502ce10081f503fa080c035801b022e044c4ac815b0b46397c0ac84bb07ae0514273877b05ee053c2f681eb07e6002c250929d02ee11642a0835701c202cc0a5c05900ed038630e85cb01c2014a059c5a31cbe0f5c03c83a3010e02ca0a2c61d09de05140a5805302ae021c886415b9cbe049e09383c882af3ef40c28f8c829715342a39118828b3c147868e8f04363c52093d38b050a04061af923e813735dc2b1861b0b620fca02bd2531eae3ec403380690185006e1eb806b0226080c0fe81f5040206ec08085a30036397c02b8a8b013604b409381379d0e0e847444127824e0e7c77d41278742020c0938e76825b3bcc73a8e85024e3aca04dc09b077203c604190ef1f4e049c7a7409b81360e8c545409b81c22a2a02bce5f0b460f5c0dd809b010603c401581851eae42ec8778fb100d220143d880732206403c3d391ed00ad03c60ac85a31df601dc2bc85771961026e72f81590b4601e404d8f9f100a1ec428c80b31d123a141d08076816706147dd8f771f52113c1d18c428137026c72f81590b460f5c0dd80b30056061405a8f511c3642c470c90f500d20abc156826f04e601cc17782dd0f5a073442d83db21e502d62d183a3010e3124623854d0aa21abc4029116816702a41cf807681533bcc77a86290fbe01da04dd2991aee158c05a40779892301462383310aea01da03cce5f0b4601e47598e7d1d6e0e840598575189101e62d183d70376397c054809b01e2018c0728f7080c709340438a31188e2d5440e856f00c601e43d480731e6d03c672f80e51ff5026e72f87b124323e7c2a0902b010f011c93f824c8037080c0fe806b0202168c07f84bb07ae07d410081bb003641ac6ac82af055a089c40a825d116a139c3bd80870452071c0e681b1016a0fcc64080190a8213ec250809b04620e3403f80f1023a04b480d8f7b045a407a096c1830342410208ecead03423aca078c52301e2043c0c0862b1cfe02cc761410f9d8e068477940f1805605fc0c28145241241f437187c280ff020ca5d807e810f09540368369009e01fc1de908480ff513c762404f80b201b408f825507ae06ec1dc83b71cf23a2476380690062014403987a70f5a1f343c287cb010a051436c84ed0a46149c02e81670032013c75381df02c64bc40438ff080b303841dc83b7073e3bca00dc20303fa01ac08085a301fe12ec1eb81f50402006c93c83f107e63204108836709420f3c02c82f7075e205457f861d055e031c5588053217e189c0d6405983762a2c02c82ad00fe1dec275407f8b4608c404d838d01c202a41dc83b703e63a2449a8f0680b308442d1810f00b201fc1a2875c80ff127496d405991ee038410f83bb2161006e10181fd020216dc545805900fe006c70a40598402080c2f681fd00d604040038a8b0bba17ac2d1811701e20164156810f09b609541f4843107d610bc12b841480b308641578655021e09d402c410f8ef6430c86683bb1dc503c610082030bda07f40358101000e074c0e68113022e0b74078831d0ef62a04422820e81e3074c100820303fa01ac0808007039a0b740fa81131516168c07883250732136c1b483e907d6468c20b810581b2018436c410186ba07b41a340f1840607f454585a301e20fa412a40f180d607d4100811303a6073410185ed000e0b7419284db03fa168c15685dd0bd612ec08b9175273a0dec208805980b2258a00dc5dd0bd60f5c10181fd040206ec16982cd01e212a48f591d9081e0da436c801b055a040200dc05d0526006c96d41019aa234dc6f281271b2503be17181f880ef062c3fe406b83ca0294100806b0bf600f410180ef0f0604dc0da800d05de07d407e8243023603fc55f8e6720a20fb4038802101a2258423c810f013e1b0c9c38ce900ee04aa077c06b0bf606d400682ef040607f40fa8201205a090c08d80ff157e399c82883ed014a03bc08e812d0c7e1bb41c286cd093a1e2c1fb40ef957e40b4202814303e206ac07785eb04da1d542658101226a1fdc10640ef957e49e43aa83d504da052c108406b807a080c100806b0f0604140778137836a08049c8800d007a080c0fa8c3d026e1ce40e69279048503be08281b5007a080c0fe81f5040201c407781b326f6217c8374105840200f4101806b0f0606d400681fd03ea1d3c08281e501df07c401080dd015601c405283310e2a0b8c0d980bd0fee1f746fb81d881c308bc1de83a721dd01ae0da800d05de080c0fa81e923be038471b80ef02ae086418e8c3d24ee07340c9806a82af3c147ad80271f6e01a40dd83d700e61eb43e58e37001a089c0fe81f52606430c0b58083116604f2070c1f50406477c0da800d05de00f40fe82010312357479281570486215459f83230b0a37bc7e0817b24ee0f8c7ce828101c202ec0ad817882af06247478f251aba07d410191df036a00340fe82010376055c0c68f8d02d63e820c6cfaf074607140138227031a4e5c97c418d82fe06147ce8fbd2606101492b416b801a07f41008a9d21e20c8c0b5811a8313080c0fa929923be06d400682ef03fa) (ReplayFast.packedGroup 6 0x126c01980290df213aa014c49b07e24a4c25d83d7078613ac6a086ff25ae00e4014804a80733a1c7468e830756014a017c1f503fa080c035801b000a1b9c1eb852f0066187455f802f1d0e3a14746839f00a606842c586f31cfe192486991b7243209741358045251600e2017c1f5040607f4035801b0402045c08980050a5e00cc30e8abf0e8e03fc25d83d7037600bc023835d0b160d843798649009a1afc37c88b721a60c9406c84eb00c249e401181cd03a650aa026c61d0dce012c86991b724320974022928b00723eb47d58f73089a043201cc61d00723f0c2898f7880731534086803902c1012e025802b00ea020a025cf931f363e442a8804d007349fc0cf402b805605fc01c804b0f3e1e7454091990f9a47a409e84ed0a4e18c41d680df2561011e30e8a8b0b3e014c2ae893a806708f4120402f874e0ee47d34029872a0f5c1f88d4100520e8c1ce8fa480533e047c88fa70cd63e8a013c40f0f660fc2002c3d70376009c0418e871e423ec401581850a3a2a248f480050f960a4403b8066804f12ec1eb81bb0052397c04d802f004e3a2474686290792311a013c027006601f47dc4033809a00cc0c28f890c5206ba019c37d0065009e7d48f811e3e0614013402f805e0eec1d18fa8805f04dc742402980da005c1eb81bb006600a473f8f95004e3c72014c0170dce06ec017802880671b9c7c280890c523e247c687670c3900be1eb81bb005600e43cf9199107a018a014ce7d1cd60e04744401b87ae01ac0898117040607f40fa82010376006c03c802f072a011c0148e871cfe39f4735803100ae005c74480331079015e74383d7015206847424029808e08040fa81fd040601ac08b8113003601e4017839507ae06ec01480831f26015c7904029808e01ac10081f503fa080c08b8113003601e401780c3072a0f5c0dd80290152495c4ac807502fe3e447cb807d81e206e203acf7b03423e02014c01700c600a478e8f1b007200ac2294029804e3dec02592f900521e82013c0270a3a20f454487cb000a4b8a031cf951e463e1402bc0390f3e1ea403a404780d608040fa81fd0406045c089801b00f200bc061839507ae06ec042807d00c6011c1e4859d24ae150404380b50056015c0278f4125ba3d4a05ad043023a406a02bc02b02fe3d0403480e0808f011c041925300ae167492b80b502fe41ec7a1908900d205748aa40b580ce1e7c8cc91e9027a149c113824926ba4302031c07d008e08040fa81fd040601ac08b8113003601e40178085072a0f5c0dd80a900c6015e03f805680c712ec031839507ae06ec06281cd0bda02d40dd8f451b8a013c8358233116903161ca83d7016a423c8488627138102d608e80b39eba415c0bf804e80fb07f4035811712b201ac10081f503fa080c08b8113003601e401780c3072a01f403f8ec51cee02a492b8ef1018a3bfa03ec20103ea07f4101806b022e044c00d8079005e021405a80c3072a0f5c0dd8101021e346473c8ec71a2e41ac034803100a20abc156807304ba01f43d38f090f9a153c0594101840207d40fe820300d6045c089801b00f200bc061839507ae02a492b810103423bd408ec1df12f904067618ecb22aa03c68ff819e818717ac08040a9840607f405440b5840207d40fe820300d6045c089801b00f200bc1ca83d701063adc08e80a98ab6103c2ce85eb07e102161ca84bb07ae06ec2b68001006a41ac6ac807f055e0ab4113811f1d5a2aec08e91471d76477c03ec2190c3a4a642b0831d094500d61eb803501063ab4737811d00d213d475d8063a3be4a640b1856110820fca01ac51d10d239dc01991e9027e00d411380af1cd900ce3e38029903e067a000c39507ae06ec02380330002147403e4001872a0f5c0dd808307ca013c7988f2d06be0d842a48001010e3cca000c1bb07ae013c69984bb00c6000401484f51e4e3ceca5385a92532158455b812a80c70e5c96e87a11e76207c0b181910c563ce2027c04700d2009c06192f8806715b403f8185030603c4796402f87ae06ec2d180630152013c545906b055e089c00b8085005e06140c18f2d00d2009c03987ab100e479407380e520323f340458ff6805f047c7378069016a01cc0128033005e3ac4748928714da4af208fc1811ce201a4018850123f102160428e791d6e01a401880e0810b021479b80f180d2009c070c073016b1ea440e819e810b011c08f817f00563d1403480730f4e1eb43c287cb010a04d40739077241a3f6a00bc0171d123e540bf8f84802f005c73f81811cf9005e0c28016809f02a42d1804f00db0ee41db8e88809f02a42d183d70376256483582af055a0ee41db806d044e097473c8ec7009e01a40188051001601cc8c888fd0f4e150478487cd0167077c0b340a98b460f5c0dd808300fe2a2c12a80770152147443483bd1ced02a61eb81bb1eae21a428a85230a4e4a1c87e9101001617b4a3d919080ef3a1c1de8fb080c70f5c0dd85a30152256403f805900ee02cc031802b02fe3e547a2824d00d24e6440e406380c63e12059c1850306018c7bd4077823a043c0c080768153168c054807f00b202cc487811c816702cc83e817f208102ce0c28183203501e603584bb07ae044c10181fd03ea08040dd8e5f013602cc03c84db2912049c2d180a92056089476a40a98b4602a203cce5f024e))) (q (q (ReplayFast.packedGroup 6 0x1ada002c00300d6044c08b81f5040200143b1899b129225f430f89c6800b01ac25e853b00d6045c100899b00d6045c0898005000e26f41818150800f2544238894c800b01ac0898201022e1e949838005129a119c4a54005800a267c233899c800b26f48fb82df130d000e035811701f5000603584bb0002074493c84eb000e01ac25d800103a20fcc1e784a907e214f40fe92b5039603fc0898117040607d4100800305fa007c002801d00361d444e090bf0026433c31590c680371dec192826b0035007600e86570ef500763b38228800b08040fa81fd040601ac08b8113000207441f884bb07e60f3c00380ff256a000c17e801f0396010412780050ea2031c4e08013a17e004c31490c4800b4ad412780410a7a18743bd80050d060074095401fa56a07447e993f10af63384020824f154a187400ed3e70039000e1e784a9094214f40e781cb000607fc43082dd047204ac11d94b3020e0e1c552401b8ef60c9414c870c8027189c85f4007800e01ac25d800103a20fcc1e784a909420fc429e81fd256a49e4089820303ea080401c840f002616742ac926b00363f4c2bd80410476093c09282fd003b031c0748d3b02a2043200dc06b097600040e8927907e2080c0fe81f502260fcc25083cf000e004c275840f0a7a16742ac926b007212a495a81cb022e08043bd8c3d0452270406c801b003a252405e80bf17bd007680386272011006e80180e51dad004e29e92b50036167c2758013188d006e37984eb043a1a0c442400783fa01ac08b895903fa00040e883f1256a0e5497a881500d612ec1f983cf24f2072c0898117040607d41008007072a128429e85a30a62103c019890b08ae0194022846f0219001e1ca84a9000a001c11480651dae0edc76c40078ef601947828f131e1a18ac4e04005a5ea12a429e92b5009252cc21f824504721c341358324800301ac08b820303fa07d40dd801b000a007400089c1004e25642bb800700ca3bea003c5770c3a0e541eb801f0c4e035c00380651cf23adc7838f0d1db201a40188d4d09ce09540398f0b07d21f4c3d68e9b0f96174a00fd0571e1205fc1d1801f1cbe43d2013c4db0ece16045e789590ece22d2000c01d000a01ac00d8113022e080c0fe81f5040200045458c47004e136c3b38581179e22d2013ca31180a2d5430f8c4c80031d1c37384bb087e0f241e58e5f06ba009c4e0807f20d618741eb81bb000200a40748d3b0c4e033c198819f003222d43fb88211a9a44d4415808f1716061c2128691138900a678480b3212100060008629046a3b2a013c61d09760f5c0dd8ab1008e009c0008034804f3c240278f5c803b0014035801b022e080c0fe81f5004e0e5400e402780720f5c4858027005e00a4015804312b1011e53a86051569010e37b804300ca011a015c59f274200aa023c0470f221c142774047873e11bc23c8ec3021a077c28b8b628087010c0418ebb0746410a021c043008b3bd41cf8efe808705fc83f83a3211100a60148a8a807308fc30e40298dee014c014402f8aba35042cf802b8a5e0fc2014c029005605fc83f9089008e4272015c04b1de900a675d805720850076035801b0e8e12ec08b820303fa07d410081bb011a030c2c5861d02a62afc379801d008a02bc014835122ea0f0c021849b1cbe13ac37c86ff04461b6402e802b01c60772015ce951f9e00ac7eb40298036162c0a9806b022e07d4101808d0c3a2afc379820103fa12ec061801d008a02bc00283d7005200e437a86ff09d6126c26c802e807300a400d858b02a601ac08b81f50406023430e8abf0de608040fe84bb0186007402280af01261d1c08981bb0072139c02682d105a6088432d90d300c20b041f581d480c33f6474b802b1fa1013600d820103ea01ac089808d0186162c04982030c3a2afc0fe84bb0de6007401c86f902a6045c02280af000a0f5c32e834d094200be8ba840f1fc200bc74e82131d3d00be7f1802f1fcd0116177821d0d06094a014c20103fa080c03584bb0036030c0fa808d0c3a2afc379801d0b16054c002874707ae045c0dd8029008a1bd437f84eb093613648ba840f0d06025490c804d1df2411c0159066809b1874026805700560efc224907280af020c0d0802f2045013630e804b04263b3c0d08f0280973b2c0d08efe808b08040fe820300d612ec00d80c303ea023430e8abf0de60074324858b02a6024c00287470dce0f5c0898117037600e427386f90446011412e8a93094245d4207804b2432013485b8057224600bc88740578aa2144c0439010809b3bdc75585131e2d012e0258ef71e020684766404b809600ac04181a12089012e84590a12102011e2a88086808b187455f86f30376434c022840f06c2510c0824045a0f240f40158eec807312ec275870b093e49e42dc826b039a074ca60401d8e060072014c6490dce197c014801d8e0a346c2758499233e007415240298052039c757402f8a9a021a014c5270ba608ac3e48871085619ea002c06b00361d1c37384bb022e080c0fe81f5040206ec00280291cbe103c2ad802707e245d40a98aa3072a128424d864909d61c1437c86ff233e02bc7408039008a00bc7bf802b1f1d01167b3802b1ed100e67c5802b1f3100be6dc822b1ef900a610081f503fa080c0358117003600143a384bb037600bc1f891750bd6) (ReplayFast.packedGroup 6 0x76c0008003022e033425c8207065200f41258051009628fc0208efd009a00dc775875b1e0d01462ca804324e2013e00c8958807b42f476d80e701ca01447f290070b2a022c0214027800613a425c8003002a045c0fd820700123c4c86a80e701ca0abc1258ff5202a091402740158006045c00a841300aa004c013803d0012000402989ba80ab009c00489bb1386266c19887f91ca6271200ac015000200240138003022e26bc4cd83310ff200cc4e24015804e015400181171386000c08b800100ae11ec00a89ba80ab004c001811709b200e40048001129225b44cd89c70d521b72029c96d138a266c4e385c3096a30ea013c00d00a600244cd8003004e104c3b189c700060cc43fb84d90072347c4a440538006009c3b789c308f626ea020c7f7226a03949f989d0804f000c26c803b022e33dc02084bd007200042fa80271e26039407390d5202a3fd4605932f009f022c830909b1e2605fc037910a808314ec001403d801a270201dc845000500ce444883b12d900c67ed8f6d1e522acc7f8402b807227144dd887d060600aa017ce5f025100b60018117138500ae4a8806712890016004800d133600340028001298a03344094005801a0012014c96d0b9a2662013c1bf12da17140e140218eb6008487380511ddd0086026802b1e09007e422802f09b20faca43401b897221f46374011902e21f44d8400d822e000a004c1190005001601c8948800700f406e8061096a006c0018005084200f4000800901b606a42fa805303ca015444787db003e018c00680110532006c00182e1064e086418c811b05e24a0c010401f807a006c0308421000a0004004805311221e6c0f2800305c24dd423d815e8013001403084b50006006c0fd801f004e00240de86250b9a065a013c1fb0006006c002810b0332228405c401f83f6001403084b50006006c008800d007a000401d801f021600ca00fc1bd0b9a066200dc001010200f406e8001000a00f400f81a900c212d4174872d111e1f6c2fa8055001a004410c801b03c2029c09081f706320bc401692830532008619d809c80370004002803d003e06a403084b505d21cb444787db01b607940068011043210840eb8a99025e0084090820505d60a5400d802701e610641869327005201942fd8d212461008608a8020803f082401040118022007c018816502160482018c001003e079c03084b5000a00c406d81fb03461a4402085cd0101010600281988063079c01e81e50382069c348401f8006007c00880050042079c4508198803f000c07e8011000a018400f81fb03ce029c00480bb096a1ac200fc011003e0082016c13101b610840aa87830cce15d488f93ed2229007e0088001000a00f403080dd01fa108401e804080230794008801b822a05b2008c00101020184000803d000a081410481a901ba004408a80f2802307840d280db096a0ba4396888f0fb6212c54c803101d61c5418688870fa21f74091801f264e17fc3018071012e085410b807a800b079c00280db041200840698001001a018400280db0412081c0fd80ab060212d4085922d098e1a442db927907e60f34064801b096a0044180887d0145004618086910b6e004401d8765009e2f3c2fd80f700590046180832f0fee029402e840d0021019e180887c800b00140694065910e44c403293270c0a0442032c139267603d2002c061000204540328021096a0c0c002406583ca018425a800102ca2d6c0a4406380124c22030c00d01a24144069405d82de47dc052405b872a063a02cc3950b0500ae1d9802a80af12040154051877200aa01bc3b7005500a614a8028800f0144003402d82fa0302009c0370ece1374275802d006e16d426e86c3092212ec612845700ba004c47e402d806e23fc16685bb0b6a1d9c26e86c30c5e12e428c841323be08da009c0370ece1b0c04687070e1e21742c08013062e00b492382a529924592026c3ab0055010600d81a722a6014a01bc00d0027137418b804d00260a8414c80410eca00dc63681e7028617ec101801b004207c4027c3290fee1f7403880ab01921d14040404180260a64026804f00824f0401e80dd01b6079402b816902e612d447380010291015e06d81e5034e00f406e82e3065a015c98480010fee44d48c191d50299015e1718485096a0fd405e817080a7036c42b81a9120605d2020c317009a0102027c04d062e0082009c04d062e079408d804d0162036c18b81e5007a004c0108071014a02f44b080dd0f5e00048c1404d89ba1b0c3b3858110ba013408484ea809b1b0c18b87670b7602c447f82c9057e013415081e303360942026c0010415012e23c802a8093032c0504047a45245f4023812b079e318401181b723b5011e68e86d10ca607241e886bc808b026407180e71d49010e12a83cb005501060f2811a8073044c0f2403587920164015403392f20674081811112da342c18285cd261500ae015809e805f124457b402d89b22402015c117134d00a610c83130281009e1758438803f04cc33785c9005900763b9855480370b8c174813a80270bc40768219063a494481d86d71a423e0c3c1828d0ac6004c2d9805b02ee34c40a38252802707bc7c140078a9e4aca002d3090101000e0408001800a000c000806b0226045c0fa8201133626bc00380ef1389001e4a289530602)) (q (ReplayFast.packedGroup 4 0x400887770b2a010c01a8d2b005d00460038003002a045c00e81fb0012000400b8011005627ac2e6896c802300540018117003a00040048007002e26e44db8039002a07ec1aa800309b2045c00d84eb0ed6004200bc0291841002e00b803b0042005400385b7002e191c01d804306de002c47e8034802f005400187770027015c01640078006136400a811703f6081c000800709d6190c3228043006a34ac72f804e801f00cc4b240078006005408b81fb040e188c24a8497097213a400986390c82010c01a801f24e2412c72f800f004a00fc00b800701ce00c400c818503063f3200cc02700321072018c03101f23f52003c0010006005400e8641008614d42fb85a7040e07ec01a8e5f0c72188c0038efb1d8e3c242a781df00b6208c3054007802a081c0fd8641006a397c0219271116a000c00a8641008614d431c8117003a081c31180090002009c016805910a2207c01b8007016e016c02240378ae602b447a402788f6256a003c015040e07ec01a8e5f070a188c01c802d00b2024442680d50f9a3a840038ea8802f005410381fb006a397c00b8e8f01ce3dac0188f691e323dbc97b8f6680331fb402c4013800612e400a811703f6081c0048013133a012c23d89a30b2a010c01a92711cbe00645404013802a07ec01c80270026) (q (ReplayFast.packedGroup 2 0x4d941af93e7070a011c156805f12b1001e00a800309b2000441880128003000c26c8015022e00740fd82070012000400385b70016004425c8c3f08be18f43228043006a4f9c1b183651cbe0e1400b805f15362a04198800f0ff1005e15782ad0092008c1e9812b0da21a22008c00b0006005408b81fb040e) (ReplayFast.packedGroup 1 0xa000400689bc8003002400184d9002a081c0fd8117000212ec67b88310c8619141f983f1006a12a42538e5f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29973 : (runProg 6 (evenMask 217) (s29973,get4 s29973 0) p29973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h44 h64 h72 h76 h80 h88 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29973 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7344 u28 28),(R u1 Z4 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5220,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z2051 u39 39),Z5701,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2792,Z6536,Z2792,Z2792⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3861,Z7602,(R (R Z323 u8 8) u39 39)⟩,⟨Z1402,(R (R Z5365 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5800,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2975,(R (R (R Z6737 u28 28) u68 68) u71 71),Z2975,Z2975⟩⟩,⟨⟨(R Z747 u16 16),Z4582,(R Z7805 u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),Z5474,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z5976 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3091,(R (R Z6860 u68 68) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z993,(R Z5109 u14 14),Z993,Z993⟩,⟨(R Z1791 u39 39),(R (R Z5590 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2652,Z6270,Z2652,Z2652⟩,⟨Z3315,(R Z7086 u71 71),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,Z7496,(R u65 Z31 65)⟩,⟨(R u93 Z1293 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R (R Z5730 u39 39) u103 103),Z2136,Z2136⟩,⟨(R Z2839 u103 103),Z6588,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z495,(R (R (R Z4158 u14 14) u39 39) u103 103),Z7630,Z495⟩,⟨Z1454,Z5385,Z1454,Z1454⟩,⟨(R u109 Z2322 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2996,(R Z6766 u68 68),Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4634 u39 39) u103 103),(R Z7848 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),Z5495,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R Z6016 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1039 u68 68),(R Z5143 u14 14),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1824,(R (R Z5625 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2678,Z6378,Z2678,Z2678⟩,⟨Z3353,(R (R (R Z7127 u28 28) u64 64) u71 71),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,Z7533,(R u65 Z71 65)⟩,⟨Z1345,(R (R Z5286 u39 39) u103 103),Z1345,Z1345⟩,⟨Z2187,(R (R Z5761 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u88 Z2879 88),Z6664,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u12 Z522 12),Z4308,(R (R Z7709 u28 28) u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),Z5402,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z5840,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3030,(R (R Z6807 u28 28) u68 68),Z3030,Z3030⟩⟩,⟨⟨Z906,(R Z5057 u14 14),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5527,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z6082 u70 70),Z2575,Z2575⟩,⟨Z3211,(R Z6962 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z5168 u14 14) u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5645,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2748,Z6416,Z2748,Z2748⟩,⟨Z3465,(R (R Z7166 u64 64) u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3824,(R Z7560 u64 64),(R (R Z139 u68 68) u71 71)⟩,⟨Z1375,Z5305,Z1375,Z1375⟩,⟨Z2241,Z5779,Z2241,Z2241⟩,⟨Z2947,(R Z6700 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4522 u39 39) u103 103),(R Z7733 u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1502 29),Z5438,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),Z5863,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3049,(R (R Z6837 u28 28) u68 68),Z3049,Z3049⟩⟩,⟨⟨Z957,(R Z5084 u14 14),Z957,Z957⟩,⟨Z1751,Z5557,Z1751,Z1751⟩,⟨(R u113 Z2613 113),Z6170,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3292,(R Z7029 u70 70),Z3292,Z3292⟩⟩,⟨⟨(R Z1169 u24 24),(R Z5185 u14 14),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,(R (R Z5682 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2772,(R Z6500 u28 28),Z2772,Z2772⟩,⟨Z3563,(R Z7239 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R Z7349 u28 28),(R u1 Z18 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5225,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5712,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2805,Z6552,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z420 1),Z3874,(R Z7608 u104 104),(R u1 Z420 1)⟩,⟨Z1407,Z5373,Z1407,Z1407⟩,⟨(R u45 Z2304 45),Z5809,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2982,(R (R Z6742 u68 68) u71 71),Z2982,Z2982⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4591 u39 39) u103 103),(R Z7810 u104 104),(R Z776 u71 71)⟩,⟨(R u29 Z1565 29),(R (R Z5481 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R (R Z5988 u28 28) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3100,(R Z6870 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R Z5121 u14 14),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1811,Z5603,Z1811,Z1811⟩,⟨Z2660,Z6286,Z2660,Z2660⟩,⟨Z3319,(R Z7091 u71 71),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R Z7512 u28 28),(R u1 Z37 1)⟩,⟨Z1316,(R (R Z5260 u39 39) u103 103),Z1316,Z1316⟩,⟨(R u44 Z2151 44),Z5734,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2846,(R Z6600 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z505,(R (R Z4222 u39 39) u103 103),(R Z7691 u28 28),Z505⟩,⟨(R Z1462 u76 76),Z5389,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2326 109),(R (R Z5828 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3003,(R Z6775 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4639 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5500,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2532 49),(R Z6024 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3180 u64 64),(R Z6911 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z5152 u14 14),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,(R (R Z5629 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z6386,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3373,(R Z7139 u71 71),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R Z7540 u104 104),(R u1 Z90 1)⟩,⟨Z1349,(R (R Z5290 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u44 Z2197 44),(R (R Z5765 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2893,Z6674,Z2893,Z2893⟩⟩,⟨⟨Z551,Z4345,(R Z7720 u28 28),Z551⟩,⟨(R u93 Z1489 93),Z5408,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z5844,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3034,(R Z6813 u68 68),Z3034,Z3034⟩⟩,⟨⟨Z926,(R (R (R Z5065 u14 14) u39 39) u103 103),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5534 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z6098 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3234 u64 64),(R (R Z6987 u28 28) u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z1121 u24 24),(R Z5172 u14 14),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5657,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2752,Z6430,Z2752,Z2752⟩,⟨Z3493,(R Z7177 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R (R Z7580 u28 28) u104 104),(R u1 Z195 1)⟩,⟨(R Z1382 u28 28),Z5312,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 Z2247 44),Z5785,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2959,(R Z6712 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4534,(R Z7758 u64 64),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1509 29),Z5449,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2477 80),Z5868,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3054,(R Z6842 u68 68),Z3054,Z3054⟩⟩,⟨⟨Z967,(R Z5090 u14 14),Z967,Z967⟩,⟨Z1756,(R (R Z5562 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2617 113),(R Z6191 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3297,(R Z7040 u71 71),Z3297,Z3297⟩⟩,⟨⟨(R u88 Z1178 88),(R Z5189 u14 14),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1956,(R (R Z5686 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2778,(R Z6513 u28 28),Z2778,Z2778⟩,⟨Z3574,(R Z7245 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7374 u104 104),(R u65 Z22 65)⟩,⟨(R u29 Z1260 29),Z5229,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2107,(R (R Z5717 u39 39) u103 103),Z2107,Z2107⟩,⟨Z2822,(R Z6566 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7619,(R u65 Z446 65)⟩,⟨Z1411,Z5377,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z5816,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,(R Z6750 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4602,Z7833,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1569 29),(R (R Z5485 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),(R Z5996 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3104 u108 108),(R Z6876 u68 68),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z1019,(R Z5132 u14 14),Z1019,Z1019⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨Z2668,Z6352,Z2668,Z2668⟩,⟨Z3326,(R Z7098 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R Z7517 u28 28),(R u1 Z41 1)⟩,⟨(R Z1333 u28 28),(R (R Z5269 u39 39) u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2171,Z5742,Z2171,Z2171⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6616 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4247,(R Z7699 u28 28),(R Z509 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5393 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R (R Z5832 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3012,(R Z6796 u68 68),Z3012,Z3012⟩⟩,⟨⟨Z894,(R (R Z4646 u39 39) u103 103),Z894,Z894⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5508,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6036 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3195,(R Z6949 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5158 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1832 44),Z5634,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),Z6394,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3382,(R (R Z7146 u71 71) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3795,(R Z7544 u104 104),(R u1 Z100 1)⟩,⟨Z1354,Z5295,Z1354,Z1354⟩,⟨Z2230,Z5769,Z2230,Z2230⟩,⟨(R u113 Z2921 113),Z6684,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,(R (R Z4390 u39 39) u103 103),(R Z7724 u28 28),Z557⟩,⟨(R u93 Z1493 93),Z5412,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z5852,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3041,(R (R Z6817 u64 64) u68 68),Z3041,Z3041⟩⟩,⟨⟨Z931,(R Z5070 u14 14),Z931,Z931⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R (R Z6126 u28 28) u71 71),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3246,(R Z7003 u70 70),Z3246,Z3246⟩⟩,⟨⟨(R u88 Z1134 88),(R Z5177 u14 14),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1906 109),Z5667,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6438,Z2757,Z2757⟩,⟨Z3505,Z7205,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z3847,(R Z7585 u28 28),(R (R Z269 u8 8) u14 14)⟩,⟨Z1389,Z5322,Z1389,Z1389⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z5790 u39 39) u103 103),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2964,(R (R Z6718 u68 68) u70 70),Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4556,(R (R Z7775 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z5459,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),Z5946,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z6848 u68 68) u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z982,(R Z5096 u14 14),Z982,Z982⟩,⟨Z1761,Z5567,Z1761,Z1761⟩,⟨Z2639,Z6214,Z2639,Z2639⟩,⟨Z3303,(R Z7054 u71 71),Z3303,Z3303⟩⟩,⟨⟨(R Z1200 u71 71),Z5198,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5692,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2782,(R Z6520 u28 28),Z2782,Z2782⟩,⟨Z3594,Z7279,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,Z7491,(R u65 Z26 65)⟩,⟨(R u93 Z1281 93),Z5233,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,Z6578,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z473 12),Z3883,Z7625,(R u12 Z473 12)⟩,⟨Z1443,Z5381,Z1443,Z1443⟩,⟨(R u109 Z2318 109),(R (R Z5820 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,(R (R Z6756 u68 68) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4626 u39 39) u103 103),(R Z7839 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1590 93),Z5489,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z6008 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6884 u70 70) u71 71),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u88 Z1026 88),(R Z5139 u14 14),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u44 Z1820 44),(R (R Z5617 u39 39) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2674,Z6366,Z2674,Z2674⟩,⟨Z3335,(R Z7104 u71 71),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R (R Z7521 u28 28) u64 64),(R u1 Z45 1)⟩,⟨Z1341,Z5280,Z1341,Z1341⟩,⟨(R Z2183 u108 108),Z5756,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u88 Z2870 88),(R (R Z6628 u64 64) u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4284 u39 39) u103 103),(R (R Z7704 u28 28) u64 64),(R u12 Z513 12)⟩,⟨(R u29 Z1475 29),Z5398,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),(R (R Z5836 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3023,(R Z6801 u68 68),Z3023,Z3023⟩⟩,⟨⟨Z901,Z4685,Z901,Z901⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5516,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2556 113),(R (R Z6060 u28 28) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3206,(R Z6954 u70 70),Z3206,Z3206⟩⟩,⟨⟨Z1091,(R Z5163 u14 14),Z1091,Z1091⟩,⟨(R u44 Z1836 44),Z5640,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2736,(R Z6406 u28 28),Z2736,Z2736⟩,⟨Z3434,(R Z7159 u71 71),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,Z7554,(R u1 Z104 1)⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z5774,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2934 113),Z6692,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4463,(R Z7728 u28 28),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z5432,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z5856,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3045,(R (R Z6833 u28 28) u68 68),Z3045,Z3045⟩⟩,⟨⟨Z936,(R (R (R Z5080 u14 14) u39 39) u103 103),Z936,Z936⟩,⟨Z1735,Z5549,Z1735,Z1735⟩,⟨(R u113 Z2603 113),(R Z6150 u71 71),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3260,(R (R Z7012 u70 70) u104 104),Z3260,Z3260⟩⟩,⟨⟨Z1160,(R Z5181 u14 14),Z1160,Z1160⟩,⟨Z1927,Z5678,Z1927,Z1927⟩,⟨Z2768,(R Z6446 u64 64),Z2768,Z2768⟩,⟨Z3528,Z7217,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z314,Z3854,Z7594,Z314⟩,⟨Z1395,Z5342,Z1395,Z1395⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z5794 u39 39) u103 103),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2969,(R (R Z6725 u68 68) u70 70),Z2969,Z2969⟩⟩,⟨⟨(R u80 Z713 80),Z4565,Z7789,(R u80 Z713 80)⟩,⟨(R u93 Z1536 93),Z5467,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R (R Z5960 u68 68) u71 71),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3083,(R (R Z6855 u64 64) u68 68),Z3083,Z3083⟩⟩,⟨⟨Z986,(R Z5100 u14 14),Z986,Z986⟩,⟨(R Z1786 u39 39),Z5577,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2648,(R Z6250 u28 28),Z2648,Z2648⟩,⟨Z3311,(R Z7064 u71 71),Z3311,Z3311⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5214 u39 39) u103 103),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2041,Z5697,Z2041,Z2041⟩,⟨Z2786,(R Z6528 u28 28),Z2786,Z2786⟩,⟨Z3615,(R Z7309 u28 28),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R (R Z7345 u28 28) u104 104),(R u1 Z6 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5221,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5705,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2794,(R Z6540 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3866,(R Z7604 u64 64),(R (R Z325 u8 8) u39 39)⟩,⟨Z1403,Z5367,Z1403,Z1403⟩,⟨(R u44 Z2263 44),Z5802,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2976,(R (R Z6738 u68 68) u71 71),Z2976,Z2976⟩⟩,⟨⟨(R Z748 u16 16),Z4583,(R Z7806 u104 104),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),Z5476,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z5978 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3093,(R (R Z6861 u68 68) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z999,(R Z5110 u14 14),Z999,Z999⟩,⟨Z1799,Z5593,Z1799,Z1799⟩,⟨Z2653,Z6274,Z2653,Z2653⟩,⟨Z3316,(R (R Z7087 u71 71) u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,Z7497,(R u65 Z34 65)⟩,⟨(R u93 Z1299 93),Z5252,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2147 44),(R (R Z5731 u39 39) u103 103),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨Z502,(R (R (R Z4159 u14 14) u39 39) u103 103),(R Z7631 u64 64),Z502⟩,⟨Z1457,Z5386,Z1457,Z1457⟩,⟨(R u109 Z2323 109),(R (R Z5825 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2997,(R (R Z6768 u28 28) u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4635 u39 39) u103 103),Z7849,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1595 93),Z5496,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z6018 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3158,(R (R Z6895 u70 70) u71 71),Z3158,Z3158⟩⟩,⟨⟨Z1042,(R Z5145 u14 14),Z1042,Z1042⟩,⟨Z1825,(R (R Z5626 u39 39) u103 103),Z1825,Z1825⟩,⟨Z2679,Z6380,Z2679,Z2679⟩,⟨Z3357,(R Z7128 u71 71),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3767,Z7535,(R (R Z87 u68 68) u70 70)⟩,⟨Z1346,(R (R Z5287 u39 39) u103 103),Z1346,Z1346⟩,⟨(R Z2188 u108 108),(R (R Z5762 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u88 Z2881 88),Z6668,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z524,Z4326,(R (R (R Z7711 u28 28) u64 64) u104 104),Z524⟩,⟨(R u93 Z1486 93),Z5403,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z5841,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3031,(R Z6809 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z907,(R Z5058 u14 14),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5530,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6084 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3228,(R (R Z6963 u70 70) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R Z1117 u24 24),(R (R (R Z5169 u14 14) u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5646,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2749,(R Z6420 u104 104),Z2749,Z2749⟩,⟨Z3488,(R Z7168 u71 71),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3826,(R Z7563 u64 64),(R u12 Z155 12)⟩,⟨Z1378,Z5306,Z1378,Z1378⟩,⟨(R u44 Z2243 44),Z5780,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2950,(R Z6706 u64 64),Z2950,Z2950⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z4523 u39 39) u103 103),Z7735,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1504 29),Z5441,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z5864,Z2435,Z2435⟩,⟨Z3050,(R (R (R Z6838 u28 28) u64 64) u68 68),Z3050,Z3050⟩⟩,⟨⟨Z959,(R Z5085 u14 14),Z959,Z959⟩,⟨Z1752,(R (R Z5559 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2614 113),Z6182,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3293,(R (R Z7030 u64 64) u70 70),Z3293,Z3293⟩⟩,⟨⟨(R Z1170 u24 24),(R Z5186 u14 14),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1940,(R (R Z5683 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2774,(R (R Z6504 u28 28) u104 104),Z2774,Z2774⟩,⟨Z3564,(R (R Z7240 u28 28) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7351 u28 28),(R u65 Z19 65)⟩,⟨(R u88 Z1249 88),Z5226,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R Z2056 u8 8),Z5713,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2810 u39 39),Z6554,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R Z7609 u104 104),(R u65 Z434 65)⟩,⟨Z1408,(R (R Z5374 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2305 45),Z5811,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2983,(R (R Z6743 u68 68) u71 71),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4592 u39 39) u103 103),(R (R Z7811 u64 64) u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),(R Z5990 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3101 u108 108),(R Z6871 u68 68),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z5122 u14 14),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R Z1812 u103 103),Z5606,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2662,(R Z6290 u64 64),Z2662,Z2662⟩,⟨Z3320,(R Z7092 u71 71),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R Z7513 u28 28),(R u1 Z38 1)⟩,⟨Z1327,Z5262,Z1327,Z1327⟩,⟨(R u44 Z2152 44),Z5738,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2852,(R Z6608 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4223 u39 39) u103 103),(R Z7692 u28 28),(R Z506 u76 76)⟩,⟨(R Z1463 u76 76),(R (R Z5390 u39 39) u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2328 109),(R (R Z5829 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3005,(R Z6776 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4641 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5501,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6026 u64 64) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3181 u64 64),(R (R Z6921 u28 28) u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z5153 u14 14),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1829 44),(R (R Z5630 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),Z6388,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3375,(R Z7141 u71 71),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7541 u104 104),(R u1 Z91 1)⟩,⟨Z1350,(R (R Z5291 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u44 Z2198 44),(R (R Z5766 u39 39) u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u49 Z2895 49),Z6676,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,Z4346,(R Z7721 u28 28),Z554⟩,⟨(R u93 Z1490 93),Z5409,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z5845,Z2382,Z2382⟩,⟨Z3035,(R Z6814 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z927,(R Z5066 u14 14),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z6100 u64 64) u70 70),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3235 u64 64),(R (R Z6990 u28 28) u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1122 88),(R Z5173 u14 14),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5658,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2753,Z6432,Z2753,Z2753⟩,⟨Z3495,(R Z7180 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3842,(R Z7582 u28 28),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1383 u28 28),Z5317,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2248 44),Z5787,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2961,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2961,Z2961⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4546,Z7761,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5453,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5922 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u44 Z3055 44),(R Z6843 u68 68),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z971,(R Z5093 u14 14),Z971,Z971⟩,⟨Z1757,(R (R Z5563 u39 39) u103 103),Z1757,Z1757⟩,⟨Z2626,(R Z6192 u28 28),Z2626,Z2626⟩,⟨Z3298,(R (R Z7045 u71 71) u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u88 Z1179 88),(R Z5190 u14 14),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1967,Z5687,Z1967,Z1967⟩,⟨Z2779,(R Z6514 u28 28),Z2779,Z2779⟩,⟨Z3575,(R Z7246 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7390,(R u65 Z23 65)⟩,⟨(R u29 Z1261 29),Z5230,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),Z5720,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,(R Z6568 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z455,Z3880,Z7620,Z455⟩,⟨Z1412,Z5378,Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,(R Z6751 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4615,Z7835,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1580 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),(R (R Z5998 u68 68) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3105,(R (R Z6877 u64 64) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u88 Z1020 88),(R Z5133 u14 14),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1817 u103 103),Z5613,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2669,(R Z6358 u28 28),Z2669,Z2669⟩,⟨Z3327,(R (R Z7099 u71 71) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7518 u28 28),(R u1 Z42 1)⟩,⟨Z1335,Z5272,Z1335,Z1335⟩,⟨Z2179,Z5744,Z2179,Z2179⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6620 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z510,Z4277,(R Z7700 u28 28),Z510⟩,⟨(R u29 Z1470 29),(R (R Z5395 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),(R (R Z5833 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3018,(R Z6797 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z896,(R (R Z4647 u39 39) u103 103),Z896,Z896⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5510,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6046 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3196,(R Z6950 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5160 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1833 44),Z5635,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),Z6396,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3384,(R (R Z7147 u71 71) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,(R (R Z7545 u64 64) u104 104),(R u1 Z101 1)⟩,⟨Z1355,Z5298,Z1355,Z1355⟩,⟨Z2233,Z5770,Z2233,Z2233⟩,⟨(R u113 Z2927 113),(R Z6686 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,Z4401,(R Z7725 u28 28),Z558⟩,⟨(R u93 Z1494 93),Z5414,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z5853,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,(R (R Z6829 u28 28) u68 68),Z3042,Z3042⟩⟩,⟨⟨Z932,(R Z5071 u14 14),Z932,Z932⟩,⟨Z1731,Z5541,Z1731,Z1731⟩,⟨(R u49 Z2590 49),(R (R Z6128 u28 28) u71 71),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3247,(R Z7005 u70 70),Z3247,Z3247⟩⟩,⟨⟨(R u88 Z1136 88),(R Z5178 u14 14),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1917 109),Z5669,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2759,Z6440,Z2759,Z2759⟩,⟨Z3506,(R Z7207 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3848,(R Z7586 u28 28),(R Z270 u8 8)⟩,⟨Z1391,Z5326,Z1391,Z1391⟩,⟨(R u44 Z2253 44),(R (R Z5791 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2965,(R (R (R Z6720 u28 28) u68 68) u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4557 u39 39) u103 103),Z7782,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),Z5464,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),(R (R Z5954 u68 68) u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3079,(R Z6850 u68 68),Z3079,Z3079⟩⟩,⟨⟨Z983,(R Z5097 u14 14),Z983,Z983⟩,⟨Z1762,Z5569,Z1762,Z1762⟩,⟨Z2645,Z6218,Z2645,Z2645⟩,⟨Z3304,(R Z7059 u71 71),Z3304,Z3304⟩⟩,⟨⟨(R u88 Z1228 88),Z5203,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5693,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2783,(R Z6522 u28 28),Z2783,Z2783⟩,⟨Z3595,Z7285,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,Z7492,(R u65 Z27 65)⟩,⟨(R u93 Z1286 93),Z5234,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z6580,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),Z3885,(R Z7626 u64 64),(R u12 Z475 12)⟩,⟨Z1446,(R (R Z5382 u39 39) u103 103),Z1446,Z1446⟩,⟨(R u109 Z2319 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,(R Z6758 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4627 u39 39) u103 103),Z7844,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1591 93),Z5490,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R Z6010 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6887 u70 70) u71 71),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 Z1028 88),(R (R (R Z5140 u14 14) u39 39) u103 103),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1821,Z5618,Z1821,Z1821⟩,⟨Z2675,Z6368,Z2675,Z2675⟩,⟨Z3339,(R Z7105 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z61,Z3762,(R Z7523 u104 104),Z61⟩,⟨Z1342,Z5283,Z1342,Z1342⟩,⟨(R Z2184 u108 108),Z5757,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u88 Z2873 88),Z6654,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u12 Z517 12),Z4288,(R (R Z7706 u28 28) u104 104),(R u12 Z517 12)⟩,⟨(R u29 Z1477 29),Z5399,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R (R Z5837 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3026,(R Z6802 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z903,Z4686,Z903,Z903⟩,⟨(R u88 Z1650 88),Z5519,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2557 113),(R Z6064 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3207,(R Z6955 u70 70),Z3207,Z3207⟩⟩,⟨⟨Z1095,(R (R (R Z5165 u14 14) u39 39) u103 103),Z1095,Z1095⟩,⟨Z1837,Z5641,Z1837,Z1837⟩,⟨Z2742,(R Z6408 u28 28),Z2742,Z2742⟩,⟨Z3460,(R Z7161 u71 71),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R Z7556 u64 64),(R u65 Z128 65)⟩,⟨Z1359,Z5302,Z1359,Z1359⟩,⟨(R Z2238 u108 108),Z5775,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2939 113),Z6694,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4482 u39 39) u103 103),(R (R Z7729 u28 28) u64 64),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),Z5434,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z5857,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3046,(R (R Z6834 u28 28) u68 68),Z3046,Z3046⟩⟩,⟨⟨Z941,(R Z5081 u14 14),Z941,Z941⟩,⟨Z1736,Z5550,Z1736,Z1736⟩,⟨(R u113 Z2604 113),(R Z6156 u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3261,(R (R (R Z7015 u64 64) u70 70) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z1161,(R Z5182 u14 14),Z1161,Z1161⟩,⟨Z1928,Z5679,Z1928,Z1928⟩,⟨Z2769,(R Z6448 u64 64),Z2769,Z2769⟩,⟨Z3531,Z7221,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z317,Z3855,(R Z7597 u104 104),Z317⟩,⟨Z1396,Z5347,Z1396,Z1396⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z5795 u39 39) u103 103),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2970,(R (R (R Z6730 u64 64) u68 68) u70 70),Z2970,Z2970⟩⟩,⟨⟨(R Z722 u70 70),Z4567,(R Z7793 u64 64),(R Z722 u70 70)⟩,⟨Z1552,Z5468,Z1552,Z1552⟩,⟨(R u113 Z2506 113),(R Z5962 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3085,(R (R Z6857 u68 68) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z988,(R Z5105 u14 14),Z988,Z988⟩,⟨(R Z1787 u39 39),Z5578,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2649,(R Z6251 u28 28),Z2649,Z2649⟩,⟨Z3312,(R Z7082 u71 71),Z3312,Z3312⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5216,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2042,Z5698,Z2042,Z2042⟩,⟨Z2787,(R (R Z6529 u28 28) u64 64),Z2787,Z2787⟩,⟨Z3616,Z7311,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7347 u28 28),(R u1 Z8 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5223,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5709 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2796,Z6548,Z2796,Z2796⟩⟩,⟨⟨Z406,Z3868,(R Z7606 u104 104),Z406⟩,⟨Z1404,Z5368,Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z5807,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2978,(R (R Z6739 u68 68) u71 71),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4589 u39 39) u103 103),(R (R Z7807 u64 64) u104 104),(R u80 Z756 80)⟩,⟨(R u29 Z1557 29),Z5478,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R Z5980 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3096,(R (R (R Z6862 u64 64) u68 68) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z1005,(R Z5112 u14 14),Z1005,Z1005⟩,⟨Z1800,(R (R Z5600 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2654,Z6278,Z2654,Z2654⟩,⟨Z3317,(R Z7089 u71 71),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3699,Z7498,Z35⟩,⟨Z1304,Z5253,Z1304,Z1304⟩,⟨(R u44 Z2148 44),Z5732,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2841,Z6596,Z2841,Z2841⟩⟩,⟨⟨Z503,Z4211,(R Z7632 u64 64),Z503⟩,⟨(R Z1460 u76 76),Z5387,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2324 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,(R (R Z6771 u68 68) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4637 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z5497,Z1604,Z1604⟩,⟨(R u49 Z2530 49),(R Z6020 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3175,(R (R (R Z6900 u64 64) u70 70) u71 71),Z3175,Z3175⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5146 u14 14),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1826 44),(R (R Z5627 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2680,Z6382,Z2680,Z2680⟩,⟨Z3359,(R (R Z7129 u71 71) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3769,Z7536,Z88⟩,⟨Z1347,(R (R Z5288 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2189,(R (R Z5763 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u88 Z2884 88),(R Z6670 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z531,(R (R Z4337 u39 39) u103 103),(R Z7718 u28 28),Z531⟩,⟨(R u93 Z1487 93),Z5404,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),Z5842,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3032,(R (R Z6810 u68 68) u104 104),Z3032,Z3032⟩⟩,⟨⟨Z908,(R Z5059 u14 14),Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5532,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6088 u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3229,(R Z6965 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z5170 u14 14) u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5647,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2750,Z6426,Z2750,Z2750⟩,⟨Z3489,(R (R Z7169 u64 64) u71 71),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3827,(R Z7578 u28 28),(R u12 Z161 12)⟩,⟨Z1380,Z5309,Z1380,Z1380⟩,⟨(R u44 Z2245 44),Z5781,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2953,(R Z6708 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4529,(R Z7742 u104 104),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1505 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5865,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3051,(R Z6839 u68 68),Z3051,Z3051⟩⟩,⟨⟨Z960,(R Z5086 u14 14),Z960,Z960⟩,⟨Z1753,(R (R Z5560 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2615 113),(R Z6189 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3295,(R (R Z7033 u64 64) u70 70),Z3295,Z3295⟩⟩,⟨⟨(R Z1172 u24 24),(R Z5187 u14 14),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1941,(R (R Z5684 u39 39) u103 103),Z1941,Z1941⟩,⟨Z2775,(R Z6510 u28 28),Z2775,Z2775⟩,⟨Z3566,(R Z7243 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R Z7352 u28 28) u64 64),(R u65 Z20 65)⟩,⟨Z1254,(R (R Z5227 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2083,Z5714,Z2083,Z2083⟩,⟨Z2815,Z6556,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R (R Z7611 u64 64) u104 104),(R u65 Z440 65)⟩,⟨Z1409,Z5375,Z1409,Z1409⟩,⟨(R u45 Z2312 45),Z5813,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2984,(R (R Z6744 u68 68) u71 71),Z2984,Z2984⟩⟩,⟨⟨(R u80 Z806 80),Z4593,(R (R Z7814 u64 64) u104 104),(R u80 Z806 80)⟩,⟨(R u29 Z1567 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R Z5992 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3102 u108 108),(R (R Z6873 u64 64) u68 68),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5125 u14 14),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R Z1813 u103 103),(R (R Z5609 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2663,(R Z6292 u64 64),Z2663,Z2663⟩,⟨Z3321,(R (R Z7094 u64 64) u71 71),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R (R Z7514 u28 28) u104 104),(R u1 Z39 1)⟩,⟨(R Z1328 u28 28),Z5263,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2156,Z5739,Z2156,Z2156⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6610 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z507 u76 76),Z4230,(R Z7693 u28 28),(R Z507 u76 76)⟩,⟨(R Z1464 u76 76),(R (R Z5391 u39 39) u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2329,(R (R Z5830 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3006,(R Z6793 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4642 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5502,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3182 u64 64),(R Z6946 u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5155 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,(R (R Z5631 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z6390,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3378,(R Z7143 u71 71),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R Z7542 u104 104),(R u1 Z92 1)⟩,⟨Z1351,Z5292,Z1351,Z1351⟩,⟨(R u44 Z2199 44),(R (R Z5767 u39 39) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u49 Z2907 49),Z6680,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z555,Z4350,(R (R Z7722 u28 28) u64 64),Z555⟩,⟨(R u93 Z1491 93),Z5410,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z5847,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3037,(R Z6815 u68 68),Z3037,Z3037⟩⟩,⟨⟨Z929,(R Z5067 u14 14),Z929,Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5537,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6114 u71 71),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3242,(R (R (R Z6991 u28 28) u64 64) u70 70),Z3242,Z3242⟩⟩,⟨⟨(R u88 Z1125 88),(R Z5174 u14 14),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1871,(R (R Z5664 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2754,Z6434,Z2754,Z2754⟩,⟨Z3498,Z7202,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z266,Z3843,(R Z7583 u28 28),Z266⟩,⟨Z1386,Z5320,Z1386,Z1386⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5788,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2962,(R (R Z6714 u68 68) u70 70),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4547,(R Z7762 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z5938,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u44 Z3060 44),(R Z6845 u68 68),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z979,(R (R (R Z5094 u14 14) u39 39) u103 103),Z979,Z979⟩,⟨Z1759,(R (R Z5564 u39 39) u103 103),Z1759,Z1759⟩,⟨Z2628,(R Z6204 u104 104),Z2628,Z2628⟩,⟨Z3301,(R Z7047 u71 71),Z3301,Z3301⟩⟩,⟨⟨(R u88 Z1181 88),(R Z5191 u14 14),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1971 u104 104),Z5688,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2780,(R Z6516 u28 28),Z2780,Z2780⟩,⟨Z3589,(R (R Z7247 u28 28) u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7391 u64 64),(R u65 Z24 65)⟩,⟨(R u29 Z1266 29),Z5231,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2115 109),Z5723,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,(R Z6570 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z459,Z3881,(R Z7622 u64 64),Z459⟩,⟨Z1440,Z5379,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2988,(R (R Z6753 u28 28) u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4623 u39 39) u103 103),(R Z7836 u64 64),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1582 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R (R Z6000 u68 68) u104 104),Z2522,Z2522⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6880 u64 64) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u88 Z1022 88),(R Z5135 u14 14),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1818,Z5614,Z1818,Z1818⟩,⟨Z2671,(R Z6360 u28 28),Z2671,Z2671⟩,⟨Z3332,(R Z7101 u71 71),Z3332,Z3332⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R Z7519 u28 28),(R u1 Z43 1)⟩,⟨Z1336,Z5274,Z1336,Z1336⟩,⟨Z2180,Z5745,Z2180,Z2180⟩,⟨Z2867,(R Z6624 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z511 u76 76),Z4280,(R Z7701 u28 28),(R Z511 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5396 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),(R (R Z5834 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3020,(R (R Z6798 u68 68) u104 104),Z3020,Z3020⟩⟩,⟨⟨Z897,Z4674,Z897,Z897⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5513 u39 39) u103 103),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2554 113),(R Z6052 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3198,(R (R Z6951 u70 70) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5161 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z5638,Z1834,Z1834⟩,⟨Z2731,(R Z6398 u64 64),Z2731,Z2731⟩,⟨Z3385,(R (R Z7150 u71 71) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3800,Z7552,(R u1 Z102 1)⟩,⟨Z1356,Z5299,Z1356,Z1356⟩,⟨Z2235,Z5771,Z2235,Z2235⟩,⟨(R u113 Z2928 113),(R Z6688 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4439 u39 39) u103 103),(R (R Z7726 u28 28) u64 64),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),Z5420,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z5854,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3043,(R (R Z6830 u28 28) u68 68),Z3043,Z3043⟩⟩,⟨⟨Z933,(R Z5078 u14 14),Z933,Z933⟩,⟨Z1733,(R (R Z5543 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u49 Z2591 49),(R Z6132 u71 71),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3258,(R (R Z7008 u64 64) u70 70),Z3258,Z3258⟩⟩,⟨⟨(R Z1146 u70 70),(R Z5179 u14 14),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1920 u103 103),(R (R Z5672 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2762,Z6442,Z2762,Z2762⟩,⟨Z3512,Z7209,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),Z3850,(R (R Z7587 u28 28) u64 64),(R (R Z271 u8 8) u14 14)⟩,⟨Z1392,(R (R Z5332 u39 39) u103 103),Z1392,Z1392⟩,⟨(R u44 Z2254 44),(R (R Z5792 u39 39) u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2967,(R (R Z6722 u68 68) u70 70),Z2967,Z2967⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4559 u39 39) u103 103),Z7783,(R u80 Z709 80)⟩,⟨(R u93 Z1534 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),(R (R Z5956 u68 68) u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3080,(R Z6852 u68 68),Z3080,Z3080⟩⟩,⟨⟨Z984,(R Z5098 u14 14),Z984,Z984⟩,⟨Z1763,Z5572,Z1763,Z1763⟩,⟨Z2646,(R Z6232 u64 64),Z2646,Z2646⟩,⟨Z3305,(R (R Z7060 u71 71) u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5209,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R Z1975 u70 70),Z5695,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2784,(R Z6524 u28 28),Z2784,Z2784⟩,⟨Z3613,(R Z7286 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,(R Z7493 u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1287 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2837 u103 103),Z6582,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z491,Z3886,Z7628,Z491⟩,⟨Z1448,Z5383,Z1448,Z1448⟩,⟨(R u109 Z2320 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2993,(R Z6760 u68 68),Z2993,Z2993⟩⟩,⟨⟨Z830,(R (R Z4630 u39 39) u103 103),Z7846,Z830⟩,⟨(R u93 Z1592 93),Z5493,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z6012 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6888 u70 70) u71 71),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1030,(R Z5141 u14 14),Z1030,Z1030⟩,⟨Z1822,Z5620,Z1822,Z1822⟩,⟨Z2676,(R Z6370 u104 104),Z2676,Z2676⟩,⟨Z3351,(R (R Z7106 u64 64) u71 71),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7528,(R u65 Z69 65)⟩,⟨Z1343,Z5284,Z1343,Z1343⟩,⟨(R Z2185 u108 108),Z5759,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u88 Z2875 88),Z6656,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u12 Z518 12),Z4300,(R (R Z7707 u28 28) u104 104),(R u12 Z518 12)⟩,⟨(R u29 Z1483 29),Z5400,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),Z5838,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3028,(R Z6803 u68 68),Z3028,Z3028⟩⟩,⟨⟨Z904,Z4687,Z904,Z904⟩,⟨(R u80 Z1651 80),Z5521,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2558 113),(R (R Z6072 u70 70) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3208,(R (R Z6958 u64 64) u70 70),Z3208,Z3208⟩⟩,⟨⟨Z1101,(R (R (R Z5166 u14 14) u39 39) u103 103),Z1101,Z1101⟩,⟨(R u44 Z1838 44),Z5643,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2743,Z6412,Z2743,Z2743⟩,⟨Z3462,(R (R Z7162 u64 64) u71 71),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3820,Z7557,(R u65 Z129 65)⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨(R Z2239 u108 108),Z5776,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2942,Z6696,Z2942,Z2942⟩⟩,⟨⟨(R Z563 u76 76),Z4518,(R Z7730 u28 28),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z5858,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3047,(R (R Z6835 u28 28) u68 68),Z3047,Z3047⟩⟩,⟨⟨Z943,(R Z5082 u14 14),Z943,Z943⟩,⟨Z1749,(R (R Z5551 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2605 113),(R (R Z6166 u64 64) u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3263,(R Z7023 u70 70),Z3263,Z3263⟩⟩,⟨⟨Z1164,(R Z5183 u14 14),Z1164,Z1164⟩,⟨Z1930,(R (R Z5680 u39 39) u103 103),Z1930,Z1930⟩,⟨Z2770,(R Z6494 u28 28),Z2770,Z2770⟩,⟨Z3536,Z7223,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3856,Z7599,(R Z321 u8 8)⟩,⟨Z1400,Z5358,Z1400,Z1400⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5797,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2972,(R (R Z6734 u68 68) u71 71),Z2972,Z2972⟩⟩,⟨⟨Z724,Z4568,(R Z7803 u104 104),Z724⟩,⟨Z1553,Z5471,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z5966 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3087,(R (R Z6858 u68 68) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z989,(R (R (R Z5107 u14 14) u39 39) u103 103),Z989,Z989⟩,⟨(R Z1788 u39 39),Z5579,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2650,(R Z6252 u28 28),Z2650,Z2650⟩,⟨Z3313,(R (R Z7084 u28 28) u71 71),Z3313,Z3313⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5217,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2044,Z5699,Z2044,Z2044⟩,⟨Z2789,(R (R Z6530 u28 28) u64 64),Z2789,Z2789⟩,⟨Z3617,(R Z7312 u104 104),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7348 u28 28),(R u1 Z11 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5224,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5711,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2802,Z6550,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R Z7607 u104 104),(R u1 Z408 1)⟩,⟨Z1406,Z5372,Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z5808,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2979,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4590 u39 39) u103 103),(R Z7808 u104 104),(R u80 Z757 80)⟩,⟨(R u29 Z1564 29),Z5480,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R (R Z5986 u28 28) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3099 u108 108),(R Z6869 u68 68),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R (R Z5119 u14 14) u39 39) u103 103),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1801,Z5602,Z1801,Z1801⟩,⟨Z2659,Z6282,Z2659,Z2659⟩,⟨Z3318,(R Z7090 u71 71),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,(R Z7500 u64 64),(R u1 Z36 1)⟩,⟨Z1307,Z5255,Z1307,Z1307⟩,⟨(R u44 Z2150 44),Z5733,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2843,(R Z6598 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z504,Z4215,(R Z7688 u28 28),Z504⟩,⟨Z1461,Z5388,Z1461,Z1461⟩,⟨(R u109 Z2325 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3000,(R Z6773 u68 68),Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4638 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5499,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z6022 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3176,(R Z6903 u70 70),Z3176,Z3176⟩⟩,⟨⟨(R u29 Z1050 29),(R (R (R Z5149 u14 14) u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1827 44),(R (R Z5628 u39 39) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2681,Z6384,Z2681,Z2681⟩,⟨Z3372,(R (R Z7137 u71 71) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R Z7538 u64 64),(R u1 Z89 1)⟩,⟨Z1348,(R (R Z5289 u39 39) u103 103),Z1348,Z1348⟩,⟨(R u44 Z2193 44),(R (R Z5764 u39 39) u103 103),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z2887 u104 104),(R Z6672 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z550,(R (R Z4338 u39 39) u103 103),(R Z7719 u28 28),Z550⟩,⟨(R u93 Z1488 93),Z5406,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z5843,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3033,(R Z6812 u68 68),Z3033,Z3033⟩⟩,⟨⟨Z924,(R Z5060 u14 14),Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5533,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6092 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3233 u64 64),(R (R Z6970 u64 64) u70 70),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z1119 u24 24),(R (R (R Z5171 u14 14) u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5655 u39 39) u103 103),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2751,Z6428,Z2751,Z2751⟩,⟨Z3491,Z7175,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3829,(R Z7579 u28 28),(R Z164 u8 8)⟩,⟨(R Z1381 u28 28),Z5310,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5784,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2958,(R Z6710 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4530,(R (R Z7747 u64 64) u104 104),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1507 29),Z5448,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2471 80),Z5866,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3052,(R (R Z6840 u68 68) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z962,(R Z5089 u14 14),Z962,Z962⟩,⟨Z1755,(R (R Z5561 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R Z6190 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3296,(R Z7039 u71 71),Z3296,Z3296⟩⟩,⟨⟨(R u88 Z1175 88),(R Z5188 u14 14),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1943,(R (R Z5685 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2777,(R Z6512 u28 28),Z2777,Z2777⟩,⟨Z3572,(R Z7244 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7371 u104 104),(R u65 Z21 65)⟩,⟨(R u29 Z1255 29),Z5228,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5716,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2818,Z6564,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z441 65),Z3877,Z7618,(R u65 Z441 65)⟩,⟨Z1410,Z5376,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z5814,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,(R (R (R Z6747 u64 64) u68 68) u71 71),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z807 80),Z4598,(R Z7815 u104 104),(R u80 Z807 80)⟩,⟨(R u29 Z1568 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R Z5994 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3103 u108 108),(R Z6874 u68 68),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u88 Z1016 88),(R (R (R Z5130 u14 14) u39 39) u103 103),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1814 u103 103),Z5611,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2665,Z6350,Z2665,Z2665⟩,⟨Z3325,(R Z7097 u71 71),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7516 u28 28),(R u1 Z40 1)⟩,⟨(R Z1330 u28 28),Z5267,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2170,Z5740,Z2170,Z2170⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6612 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z508 u76 76),Z4234,(R (R Z7696 u28 28) u64 64),(R Z508 u76 76)⟩,⟨(R Z1465 u76 76),(R (R Z5392 u39 39) u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2330 45),(R (R Z5831 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3009,(R (R Z6795 u28 28) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z883,(R (R Z4643 u39 39) u103 103),Z883,Z883⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5505,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6032 u70 70) u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3183,(R (R Z6948 u28 28) u70 70),Z3183,Z3183⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5157 u14 14) u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5633,Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z6392,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3380,(R (R Z7144 u64 64) u71 71),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3794,(R Z7543 u104 104),(R u1 Z99 1)⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨Z2209,Z5768,Z2209,Z2209⟩,⟨(R u49 Z2908 49),Z6682,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z556,Z4362,(R Z7723 u28 28),Z556⟩,⟨(R u93 Z1492 93),Z5411,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z5848,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3038,(R Z6816 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z930,(R Z5068 u14 14),Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5538,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6120 u71 71),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3245,(R (R Z7001 u70 70) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u88 Z1132 88),(R Z5176 u14 14),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1905 109),Z5666,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2756,Z6436,Z2756,Z2756⟩,⟨Z3501,(R Z7204 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z3845,(R Z7584 u28 28),(R (R Z268 u8 8) u14 14)⟩,⟨Z1388,Z5321,Z1388,Z1388⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5789 u39 39) u103 103),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2963,(R (R Z6717 u68 68) u70 70),Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4553,(R Z7770 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5458,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z5942,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u44 Z3066 44),(R (R Z6847 u64 64) u68 68),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z980,(R Z5095 u14 14),Z980,Z980⟩,⟨Z1760,(R (R Z5565 u39 39) u103 103),Z1760,Z1760⟩,⟨Z2635,Z6210,Z2635,Z2635⟩,⟨Z3302,(R Z7049 u71 71),Z3302,Z3302⟩⟩,⟨⟨Z1187,(R Z5192 u14 14),Z1187,Z1187⟩,⟨(R (R Z1972 u70 70) u104 104),Z5690,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2781,(R Z6518 u28 28),Z2781,Z2781⟩,⟨Z3591,(R Z7249 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7490 u28 28),(R u65 Z25 65)⟩,⟨(R u29 Z1267 29),Z5232,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2834 u103 103),(R Z6572 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z462 12),Z3882,Z7623,(R u12 Z462 12)⟩,⟨Z1441,Z5380,Z1441,Z1441⟩,⟨(R u109 Z2317 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2989,(R Z6754 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4625 u39 39) u103 103),Z7838,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1583 93),Z5488,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R Z6006 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6881 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1024,(R Z5137 u14 14),Z1024,Z1024⟩,⟨Z1819,Z5616,Z1819,Z1819⟩,⟨Z2672,Z6362,Z2672,Z2672⟩,⟨Z3333,(R Z7103 u71 71),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R Z7520 u28 28),(R u1 Z44 1)⟩,⟨Z1337,(R (R Z5277 u39 39) u103 103),Z1337,Z1337⟩,⟨Z2182,(R (R Z5753 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2868,(R (R Z6626 u64 64) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z512,(R (R Z4282 u39 39) u103 103),(R Z7702 u28 28),Z512⟩,⟨(R u29 Z1474 29),Z5397,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),(R (R Z5835 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3021,(R Z6800 u68 68),Z3021,Z3021⟩⟩,⟨⟨Z900,Z4677,Z900,Z900⟩,⟨(R u88 Z1643 88),Z5515,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2555 113),(R (R Z6058 u28 28) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3205,(R Z6953 u70 70),Z3205,Z3205⟩⟩,⟨⟨(R u93 Z1088 93),(R Z5162 u14 14),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1835 44),Z5639,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2734,(R Z6400 u64 64),Z2734,Z2734⟩,⟨Z3390,(R (R (R Z7151 u64 64) u71 71) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,Z7553,(R u1 Z103 1)⟩,⟨Z1357,Z5300,Z1357,Z1357⟩,⟨(R Z2236 u108 108),Z5773,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2933 113),Z6690,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4445,(R Z7727 u28 28),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),Z5426,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),Z5855,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3044,(R (R (R Z6831 u28 28) u68 68) u104 104),Z3044,Z3044⟩⟩,⟨⟨Z934,(R Z5079 u14 14),Z934,Z934⟩,⟨Z1734,Z5546,Z1734,Z1734⟩,⟨(R u113 Z2602 113),(R Z6148 u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3259,(R (R Z7010 u70 70) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z1148,(R Z5180 u14 14),Z1148,Z1148⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,⟨Z2763,Z6444,Z2763,Z2763⟩,⟨Z3527,(R Z7216 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z3852,Z7591,(R (R Z273 u8 8) u14 14)⟩,⟨Z1394,Z5335,Z1394,Z1394⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z5793 u39 39) u103 103),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2968,(R (R (R Z6723 u68 68) u70 70) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4560 u39 39) u103 103),(R Z7786 u64 64),(R u80 Z710 80)⟩,⟨(R u93 Z1535 93),Z5466,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2499 49),(R (R Z5958 u68 68) u71 71),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3082,(R Z6853 u68 68),Z3082,Z3082⟩⟩,⟨⟨Z985,(R Z5099 u14 14),Z985,Z985⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨Z2647,Z6238,Z2647,Z2647⟩,⟨Z3307,(R Z7062 u71 71),Z3307,Z3307⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5213,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5696,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2785,(R Z6526 u28 28),Z2785,Z2785⟩,⟨Z3614,Z7307,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3691,Z7495,(R u65 Z29 65)⟩,⟨(R u93 Z1292 93),Z5242,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,(R (R Z5729 u39 39) u103 103),Z2133,Z2133⟩,⟨(R Z2838 u103 103),Z6584,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z492,(R (R Z3943 u39 39) u103 103),(R Z7629 u64 64),Z492⟩,⟨Z1452,Z5384,Z1452,Z1452⟩,⟨(R u109 Z2321 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2994,(R Z6762 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4631 u39 39) u103 103),(R Z7847 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1593 93),Z5494,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R Z6014 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6892 u70 70) u71 71),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 Z1033 88),(R Z5142 u14 14),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u44 Z1823 44),Z5623,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2677,(R Z6372 u104 104),Z2677,Z2677⟩,⟨Z3352,(R (R Z7122 u28 28) u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7531 u104 104),(R u65 Z70 65)⟩,⟨Z1344,(R (R Z5285 u39 39) u103 103),Z1344,Z1344⟩,⟨(R Z2186 u108 108),Z5760,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2877,Z6660,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z519 12),Z4304,(R (R Z7708 u28 28) u104 104),(R u12 Z519 12)⟩,⟨(R u93 Z1484 93),Z5401,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z5839,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3029,(R (R Z6805 u64 64) u68 68),Z3029,Z3029⟩⟩,⟨⟨Z905,Z4702,Z905,Z905⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z5524 u39 39) u103 103),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2574,(R Z6080 u70 70),Z2574,Z2574⟩,⟨Z3209,(R (R Z6960 u28 28) u70 70),Z3209,Z3209⟩⟩,⟨⟨Z1114,(R (R (R Z5167 u14 14) u39 39) u103 103),Z1114,Z1114⟩,⟨Z1847,Z5644,Z1847,Z1847⟩,⟨Z2744,Z6414,Z2744,Z2744⟩,⟨Z3463,(R Z7165 u71 71),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7559,(R u65 Z130 65)⟩,⟨Z1374,Z5304,Z1374,Z1374⟩,⟨(R Z2240 u108 108),Z5777,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2946,(R Z6698 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z564,(R (R Z4521 u39 39) u103 103),(R (R Z7731 u28 28) u64 64),Z564⟩,⟨(R u29 Z1501 29),Z5437,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z5860,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3048,(R (R Z6836 u28 28) u68 68),Z3048,Z3048⟩⟩,⟨⟨Z954,(R Z5083 u14 14),Z954,Z954⟩,⟨Z1750,Z5554,Z1750,Z1750⟩,⟨(R u113 Z2612 113),(R (R Z6168 u64 64) u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3291,(R (R Z7026 u64 64) u70 70),Z3291,Z3291⟩⟩,⟨⟨Z1167,(R Z5184 u14 14),Z1167,Z1167⟩,⟨Z1936,(R (R Z5681 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2771,(R Z6496 u28 28),Z2771,Z2771⟩,⟨Z3540,(R Z7238 u28 28),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z3860,Z7601,(R (R Z322 u8 8) u39 39)⟩,⟨Z1401,Z5363,Z1401,Z1401⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5798,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2973,(R (R Z6735 u68 68) u71 71),Z2973,Z2973⟩⟩,⟨⟨(R Z745 u16 16),Z4574,(R Z7804 u104 104),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z5472,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z5974 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3089,(R (R Z6859 u68 68) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z992,(R Z5108 u14 14),Z992,Z992⟩,⟨Z1789,Z5580,Z1789,Z1789⟩,⟨Z2651,Z6254,Z2651,Z2651⟩,⟨Z3314,(R Z7085 u71 71),Z3314,Z3314⟩⟩,⟨⟨(R u88 Z1240 88),Z5219,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2047,Z5700,Z2047,Z2047⟩,⟨Z2791,(R (R Z6532 u28 28) u64 64),Z2791,Z2791⟩,⟨Z3618,(R Z7321 u28 28),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29973 ok29973)
