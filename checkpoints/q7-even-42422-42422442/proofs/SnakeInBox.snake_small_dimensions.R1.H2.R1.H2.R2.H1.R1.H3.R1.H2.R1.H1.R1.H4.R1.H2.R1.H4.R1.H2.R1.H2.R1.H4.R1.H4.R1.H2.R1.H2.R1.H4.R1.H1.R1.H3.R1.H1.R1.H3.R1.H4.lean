import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s40273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114718431) (lf 7674674287159932289060) (lf 57349)) (node (lf 88858040197222780681601030) (lf 109963242799139) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 94905178124558540946620442) (lf 117661167321128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843877) (lf 96767426330644) (lf 843877) (lf 843877))) (node (node (lf 1140924421) (lf 3326247) (lf 9076861034940148318264) (lf 1140924421)) (node (lf 11745468587) (lf 1835203) (lf 11745468587) (lf 11745468587)) (node (lf 1441187619047702584) (lf 1008905284254859310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7584161893) (lf 101166881923128) (lf 7584161893) (lf 7584161893))) (node (node (lf 1224988445433233416) (lf 3408241) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010555477762724118670) (lf 139651399532560) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679563) (lf 1080981570527821878) (lf 1679563) (lf 1679563)) (node (lf 69826438324271) (lf 1130538762373087342) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10478164998020038606860) (lf 864780749256523806) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 65424633258023) (lf 92369580261406) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 9372081028500401651824) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 7674674273965792755724) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597587) (lf 1144052859925168320) (lf 1107982276497424422) (lf 1597587)) (node (lf 8486285992611741450374) (lf 117659959320630) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9224227824150015983770) (lf 1144031964371599400) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 96767426347030) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3506487) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 138553498501155) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 614467) (lf 1080981569990950958) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 135251742646390) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 3539325) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320616) (lf 963862689703329820) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 112713566560397) (lf 123159665180736) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452463) (lf 7674584199774221926408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14966579351) (lf 819747502097350696) (lf 14966579351) (lf 14966579351)) (node (lf 135802102669479) (lf 963870386419056670) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 1130504670667014152) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 1044931880103510030) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 1062957276011003972) (lf 13221568645)) (node (lf 10920940896786378424328) (lf 123158188548160) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12685058221) (lf 963870387358580780) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 138000521789476) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000834017453136196747268) (lf 3293509) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 6936768500368374268044) (lf 864783491727163408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1026930679425286276) (lf 1135017069340753972) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792429645) (lf 1062957274601717828) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 100615985488007) (lf 13423370256) (lf 100615985488007) (lf 100615985488007)) (node (lf 1482805) (lf 900819991501651996) (lf 1482805) (lf 1482805)) (node (lf 14027415695) (lf 1135039060915486832) (lf 14027415695) (lf 14027415695)) (node (lf 16175194345) (lf 9076626821371245559816) (lf 16175194345) (lf 16175194345))) (node (node (lf 303139) (lf 878297596391964716) (lf 303139) (lf 303139)) (node (lf 35737953558581) (lf 15033679902) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 96767426265100) (lf 1728715) (lf 1728715)) (node (lf 974905) (lf 1098975076034707476) (lf 974905) (lf 974905)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 1108016362028974190) (lf 2617434119)) (node (lf 128104447385737) (lf 13690830883) (lf 128104447385737) (lf 128104447385737)) (node (lf 8523341871) (lf 9371864818334892130348) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 138000521805862) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204103) (lf 3195235) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318524510375) (lf 918833285130780688) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147973) (lf 900825490804703286) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057627309) (lf 1130537660848177232) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 172041) (lf 109964250284060) (lf 172041) (lf 172041)) (node (lf 101716973625493) (lf 9298077833243826683932) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 1835222) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 8707538819708075819020) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 95119098552453) (lf 810743601377476654) (lf 95119098552453) (lf 95119098552453)) (node (lf 466985) (lf 1008901985317273640) (lf 466985) (lf 466985)) (node (lf 1826911) (lf 96766553710606) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 8781478923887937257494) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138821) (lf 17114833121) (lf 7674737337554715590692) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 117659825102900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548443) (lf 112161460944936) (lf 1548443) (lf 1548443)) (node (lf 843843) (lf 1130511268542185492) (lf 843843) (lf 843843))) (node (node (lf 110512261111941) (lf 3375405) (lf 9076861041537218084932) (lf 110512261111941)) (node (lf 15772016811) (lf 16912769148) (lf 15772016811) (lf 15772016811)) (node (lf 106115691389105) (lf 105564793733166) (lf 106115691389105) (lf 106115691389105)) (node (lf 132506789404841) (lf 108863463579718) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1543675923) (lf 3277175) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 1835024) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663115) (lf 1144037462869262390) (lf 1663115) (lf 1663115)) (node (lf 13503521126143666995246) (lf 792711608869699592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14832345237) (lf 10940039198) (lf 14832345237) (lf 14832345237)) (node (lf 93694038668630720082395158) (lf 94568603549726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1089988771729391762) (lf 1130480481410842632) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 134706416615604) (lf 8707800028486463782924) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 9076861025044543668262) (lf 1409359877)) (node (lf 31338833174565) (lf 123158390030390) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362575901) (lf 9372080988917983051816) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 1130511268676403222) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3506491) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 1135039058432458864) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663171) (lf 1144037462332391470) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1130517868027969592) (lf 16040943819) (lf 16040943819))) (node (node (lf 98966516703378) (lf 3441023) (lf 98966516703378) (lf 98966516703378)) (node (lf 1080969475564863656) (lf 94568469331996) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 130306155323533) (lf 9372026958916594040896) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 7305658325498614562824) (lf 1974385) (lf 1974385))) (node (node (lf 105014031999119) (lf 11275624488) (lf 105014031999119) (lf 105014031999119)) (node (lf 135801968418967) (lf 1008911880250982430) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007711) (lf 1044920334828765192) (lf 1007711) (lf 1007711)) (node (lf 135805189939383) (lf 1107982274886811662) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 1062963873080770640) (lf 11074183301)) (node (lf 128104447402149) (lf 1144019869408149568) (lf 128104447402149) (lf 128104447402149)) (node (lf 16980091053) (lf 963875884916801580) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 1130512369127571492) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3227975) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 117659018788880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1468229558381068294) (lf 1008918478797242420) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 110016382146554406048989228) (lf 1130538759554515012) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 819742003734659206) (lf 548880) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 64324987297813) (lf 105563585773596) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040730767) (lf 15034056780) (lf 16040730767) (lf 16040730767)) (node (lf 16175194289) (lf 9002947931467330224136) (lf 16175194289) (lf 16175194289))) (node (node (lf 1351843) (lf 109962705862691) (lf 1351843) (lf 1351843)) (node (lf 4362543159) (lf 1080981568917209118) (lf 4362543159) (lf 4362543159)) (node (lf 1663131) (lf 1130504670935449612) (lf 1663131) (lf 1663131)) (node (lf 860217) (lf 9076861015148939018260) (lf 860217) (lf 860217)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 8707755016679445807160) (lf 10134560903)) (node (lf 128105521160329) (lf 117661435715660) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953575583) (lf 138550008840236) (lf 12953575583) (lf 12953575583)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3178857) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 12214255632) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147913) (lf 13423263798) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 1130534363923857512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269787) (lf 10469531676) (lf 1269787) (lf 1269787)) (node (lf 134702322458773) (lf 138548935098396) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513271052884082704) (lf 16107962480) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16443662547) (lf 792724803277864972) (lf 16443662547) (lf 16443662547))) (node (node (lf 99517413499013) (lf 11678277678) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115288703145) (lf 98967321215016) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114603743) (lf 1130512367651176462) (lf 17114603743) (lf 17114603743)) (node (lf 16980549853) (lf 6789149506826970382372) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1138823) (lf 17114603713) (lf 9002947946860493013028) (lf 1138823)) (node (lf 100616656707719) (lf 1144013272338382900) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564827) (lf 14362673192) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 1130531059751780372) (lf 1990885) (lf 1990885))) (node (node (lf 900812293645844612) (lf 3359023) (lf 9076861061328427384936) (lf 900812293645844612)) (node (lf 59926403964965) (lf 15034138787) (lf 59926403964965) (lf 59926403964965)) (node (lf 12953559217) (lf 13423198254) (lf 12953559217) (lf 12953559217)) (node (lf 128108474212521) (lf 127555161251944) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 1144052852273938448) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162629) (lf 1144024269400817728) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 6789068426640514777096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8117414155484147122316) (lf 123158389833758) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 93696104730989123407757334) (lf 95668115193886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068439) (lf 1130485978969063432) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800691) (lf 9076870017950147264524) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 1044936280431722552) (lf 2483134469)) (node (lf 57728185999399) (lf 1144014371850010678) (lf 57728185999399) (lf 57728185999399)) (node (lf 8389107765) (lf 1008901985585709100) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 1062934734277804054) (lf 7047258181) (lf 7047258181))) (node (node (lf 42332338626565) (lf 3440961) (lf 42332338626565) (lf 42332338626565)) (node (lf 103915728511141) (lf 711654505045000208) (lf 103915728511141) (lf 103915728511141)) (node (lf 11953940561512599404548) (lf 963870387895451700) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1941613) (lf 1130533261190987832) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 92369915805712) (lf 1237015) (lf 1237015)) (node (lf 7717953587) (lf 9371720694350722990108) (lf 7717953587) (lf 7717953587)) (node (lf 130306960629901) (lf 1144026468960944204) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722695761) (lf 936845488643768328) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15101075615) (lf 123156577935400) (lf 15101075615) (lf 15101075615)) (node (lf 135801968320663) (lf 117661167239198) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130534357481406472) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 6789077440436839301140) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1105927) (lf 3408145) (lf 1062977067220303976) (lf 1105927)) (node (lf 101716168335497) (lf 112163609403468) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362592311) (lf 13423181868) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 1130531060825522212) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3457357) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026049810471) (lf 918828887084204048) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512007) (lf 131953475846196) (lf 13490512007) (lf 13490512007)) (node (lf 139104127639757) (lf 1130533262130511942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870386419851398) (lf 15033720848) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101716973740197) (lf 123158725361692) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966907023) (lf 123159665279052) (lf 14966907023) (lf 14966907023)) (node (lf 132507057856689) (lf 6789041407241773760524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1351717) (lf 11544059948) (lf 1351717) (lf 1351717)) (node (lf 466999) (lf 1135030262003892254) (lf 466999) (lf 466999)) (node (lf 6241755165) (lf 936833944040112140) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 792724803948953622) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 8781587028970692018232) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 1080976073842098252) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 17114325175) (lf 1144031964640034860) (lf 17114325175) (lf 17114325175)) (node (lf 15638257831) (lf 1062940781927301158) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480967) (lf 3342697) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221903) (lf 12885426192) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 112162400469046) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007368015970476) (lf 1130534364192292972) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1286299) (lf 1080953531236483100) (lf 1286299) (lf 1286299)) (node (lf 9002839869819446395028) (lf 1144031963566293020) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 139654083887216) (lf 15101206729) (lf 15101206729)) (node (lf 16309182643) (lf 891809492638416908) (lf 16309182643) (lf 16309182643))) (node (node (lf 8412490009117514285188) (lf 117659421663278) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105565532897448) (lf 7527091329569755938856) (lf 105565532897448) (lf 105565532897448)) (node (lf 14967038111) (lf 1130533258372415502) (lf 14967038111) (lf 14967038111)) (node (lf 2089087) (lf 882802294994272292) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204363) (lf 16175079617) (lf 882802295128490022) (lf 1204363)) (node (lf 127005338427527) (lf 109963377139766) (lf 127005338427527) (lf 127005338427527)) (node (lf 2056371) (lf 139649252048936) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 738675561106538518) (lf 1990887) (lf 1990887))) (node (node (lf 80396297311661228071944203) (lf 3424565) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11068316684945203691532) (lf 138552827732092) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1581241) (lf 1008918478394589230) (lf 1581241) (lf 1581241)) (node (lf 8855486620552901755048) (lf 130853696135278) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 963857192145109020) (lf 106114751766697) (lf 106114751766697)) (node (lf 59928551661581) (lf 15033958464) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 7305586267904576503816) (lf 17114718443) (lf 17114718443))) (node (node (lf 10551960982613777399830) (lf 1144003926154002462) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015777091751) (lf 98966650126366) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 1130494775062216712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975260727) (lf 7674584203072756809742) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1107986675215024184) (lf 4630814725)) (node (lf 57727112224777) (lf 12886237248) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953559221) (lf 8855247897879028072492) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 1130538756467507222) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932933) (lf 3547567) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577741) (lf 109961766223888) (lf 130304007577741) (lf 130304007577741)) (node (lf 125907571875973) (lf 918844287226576948) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129722662989) (lf 1130538758749208632) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 30238650327059) (lf 100066497314832) (lf 30238650327059) (lf 30238650327059)) (node (lf 12282388627) (lf 9371729701549977747484) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 16913072252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792527921232) (lf 1098975075229401096) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 123158188507292) (lf 1080971124227833896) (lf 123158188507292) (lf 123158188507292)) (node (lf 9076626847213796245654) (lf 112160789856286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 1130538755527983112) (lf 1827027) (lf 1827027)) (node (lf 974965) (lf 828759098391986196) (lf 974965) (lf 974965)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 1071986465498316908) (lf 4764803079)) (node (lf 97318121808009) (lf 131954818023491) (lf 97318121808009) (lf 97318121808009)) (node (lf 4228309039) (lf 1144024268058640428) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 1130534359360454692) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328850567594852390) (lf 109962840096784) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430036103) (lf 1144031965176905780) (lf 14430036103) (lf 14430036103)) (node (lf 132507057823949) (lf 1130531063778312272) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825393673) (lf 878288799225069596) (lf 3825393673) (lf 3825393673)) (node (lf 134702322573477) (lf 112160655638556) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071971074081079438) (lf 1135030265090900044) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175145169) (lf 7231790286609372577804) (lf 16175145169) (lf 16175145169))) (node (node (lf 88255274378863047984037892) (lf 123156846370860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 3825639465) (lf 1008900885805629480) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 1130533258238197772) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 891809493309505558) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 9003056044246666379320) (lf 13356032135)) (node (lf 3154485291) (lf 1753155) (lf 3154485291) (lf 3154485291)) (node (lf 9371810785588483047582) (lf 9372026947921477763116) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577781959) (lf 1130537658029604902) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 3244399) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015105872015) (lf 1638416) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044945627757707400) (lf 131953610063926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826572574827) (lf 1130538762238869612) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1286173) (lf 774708756708950046) (lf 1286173) (lf 1286173)) (node (lf 31339772698647) (lf 9298239962830412316700) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 1144046261109768304) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852679221) (lf 1071953477733564428) (lf 7852679221) (lf 7852679221))) (node (node (lf 30239724216359) (lf 1135002774548742190) (lf 30239724216359) (lf 30239724216359)) (node (lf 499755) (lf 105564391079976) (lf 499755) (lf 499755)) (node (lf 15101321425) (lf 738675560972320788) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544365527102) (lf 1062946280089419812) (lf 14093884496544365527102) (lf 14093884496544365527102)))))) (node (node (node (node (node (lf 548871) (lf 17114718399) (lf 8560118002699601379364) (lf 548871)) (node (lf 88859811120685952419553314) (lf 918833290969448500) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564861) (lf 123158725460008) (lf 1564861) (lf 1564861)) (node (lf 942181) (lf 828747553519894548) (lf 942181) (lf 942181))) (node (node (lf 2751602697) (lf 3424553) (lf 9003083065844430651448) (lf 2751602697)) (node (lf 11611234443) (lf 16107462768) (lf 11611234443) (lf 11611234443)) (node (lf 175926223028284) (lf 100067235512366) (lf 175926223028284) (lf 175926223028284)) (node (lf 7584161833) (lf 138001058758712) (lf 7584161833) (lf 7584161833))) (node (node (lf 1225023080250851340) (lf 3457393) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8781505959783715651750) (lf 13690830864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 1144031965311123510) (lf 15772262603) (lf 15772262603)) (node (lf 69826438291503) (lf 1130538762775740532) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85837127663780156267462668) (lf 918823944785068062) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 65424633258007) (lf 963862689837547550) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309215443) (lf 137997836312584) (lf 16309215443) (lf 16309215443)) (node (lf 138554908754148) (lf 8707691942095406694412) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 7158066364012550996100) (lf 139654084690112) (lf 8560118003799113007142) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 117659958534198) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548349) (lf 1080987067146436648) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 138000521674774) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3359035) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865973856010252) (lf 138553498820732) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 680003) (lf 1144031964774252590) (lf 680003) (lf 680003)) (node (lf 7449960491) (lf 138005219508342) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516339626117) (lf 3359103) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026328744) (lf 1008898685977034780) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 130305886871693) (lf 1135030264285593664) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 8560027915313891016712) (lf 16040911023) (lf 16040911023))) (node (node (lf 12819095695) (lf 864783498371137576) (lf 12819095695) (lf 12819095695)) (node (lf 135802102669463) (lf 1008906382692761630) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 1130511267736879112) (lf 1007709) (lf 1007709)) (node (lf 140204310323415) (lf 1062946278613024782) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 936857585956028486) (lf 10000375941)) (node (lf 97318121824421) (lf 123158390112320) (lf 97318121824421) (lf 97318121824421)) (node (lf 12685058205) (lf 1008906383632285740) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 828752501791981604) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3342661) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 109962437394448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1026932878448541828) (lf 1144024268595511348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792429613) (lf 1130533261996294212) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118208171532423) (lf 112161125400592) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638464533) (lf 100066027552796) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966988999) (lf 1144046260170244208) (lf 14966988999) (lf 14966988999)) (node (lf 132507192074449) (lf 7674728314962298044424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 319523) (lf 810742501865848876) (lf 319523) (lf 319523)) (node (lf 3825655861) (lf 131951999451166) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 138000521592844) (lf 2056403) (lf 2056403)) (node (lf 958569) (lf 9002839851673342902292) (lf 958569) (lf 958569)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 7674728341350577111096) (lf 4764917767)) (node (lf 101716705222793) (lf 13691543628) (lf 101716705222793) (lf 101716705222793)) (node (lf 8523341855) (lf 14362705964) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 828753601303609382) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 3228003) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510351) (lf 12080021520) (lf 97318524510351) (lf 97318524510351)) (node (lf 110514274869385) (lf 7527136373262611120182) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127590605) (lf 1130538760359821392) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 466965) (lf 918823944650850332) (lf 466965) (lf 466965)) (node (lf 134702591025317) (lf 14362574876) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 16107880560) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986913395) (lf 792723703766220812) (lf 7986913395) (lf 7986913395))) (node (node (lf 125905692598437) (lf 864786796906020910) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288719541) (lf 9297942731852075089960) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523603999) (lf 138000521609230) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050138345532) (lf 9002839852772854530070) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204357) (lf 17114833089) (lf 8560226089090658467876) (lf 1204357)) (node (lf 100617059377319) (lf 123157383241780) (lf 100617059377319) (lf 100617059377319)) (node (lf 2056381) (lf 963882481718231080) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 1130512368053829652) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92368171745412) (lf 3391789) (lf 9076861042636729712710) (lf 92368171745412)) (node (lf 8633859947400709554314) (lf 16912449603) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953575609) (lf 1008911881324724270) (lf 12953575609) (lf 12953575609)) (node (lf 128108608430249) (lf 138001998282822) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 3309943) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 16107044880) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 9372026953419035902006) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 6789041405042750504968) (lf 16175194347) (lf 16175194347))) (node (node (lf 12684861581) (lf 10603749406) (lf 12684861581) (lf 12684861581)) (node (lf 93696104730989123407855654) (lf 963864888860835870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164807) (lf 1130481580922486792) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 8707908114877520871436) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 882806693846089784) (lf 2483101701)) (node (lf 22542605918217) (lf 1080963977066709046) (lf 22542605918217) (lf 22542605918217)) (node (lf 8389140541) (lf 900815594528817196) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 1130512368188047382) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559947) (lf 3350935) (lf 15944059559947) (lf 15944059559947)) (node (lf 95119232770189) (lf 1144046257687216240) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 9372026949020989390894) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1044936279022436408) (lf 16040943787) (lf 16040943787))) (node (node (lf 98966046916740) (lf 3473791) (lf 98966046916740) (lf 98966046916740)) (node (lf 1466419) (lf 963864888726618140) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 13691846732) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 8560036922513145774088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8191210140077751713934) (lf 11274838056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015642742935) (lf 9298023791147809767454) (lf 105015642742935) (lf 105015642742935)) (node (lf 778267) (lf 1130531058946473992) (lf 778267) (lf 778267)) (node (lf 1144050111280365782) (lf 7674674275065304383502) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 1071971072335528016) (lf 13221666949)) (node (lf 101716705222823) (lf 1144019866924638272) (lf 101716705222823) (lf 101716705222823)) (node (lf 16980091037) (lf 1008911881190506540) (lf 16980091037) (lf 16980091037)) (node (lf 15906676933) (lf 936838892849070116) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3293511) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 1144006672784883728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1468229558381068294) (lf 8855355988668131672116) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 139104396091627) (lf 1130517868967493702) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 963857191810515078) (lf 1597456) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93089501971846011145191444) (lf 1008911880116764700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040681671) (lf 131955086458956) (lf 16040681671) (lf 16040681671)) (node (lf 132507191877809) (lf 9003074032256896827400) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1368227) (lf 109964250415148) (lf 1368227) (lf 1368227)) (node (lf 4362543159) (lf 1135024764445753374) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956932425629850) (lf 882790748511567884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1693418338862825528) (lf 792723704437309462) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 9002902921859335503928) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 117661435002947) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 17114341567) (lf 139649520484396) (lf 17114341567) (lf 17114341567)) (node (lf 16040927463) (lf 1130517866820010022) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 3211625) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221927) (lf 117659958427664) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035269) (lf 123158725574710) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298240007368016167116) (lf 1130537662458789992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 237595) (lf 117658684194844) (lf 237595) (lf 237595)) (node (lf 6936804533563976614036) (lf 139648446742556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 16913268860) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 6789149493632830849036) (lf 16443662515) (lf 16443662515))) (node (node (lf 125906229502117) (lf 11677491246) (lf 125906229502117) (lf 125906229502117)) (node (lf 864792845495992488) (lf 1008905283852206120) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101321375) (lf 1130517865209397262) (lf 15101321375) (lf 15101321375)) (node (lf 16980484317) (lf 7674593222366639472676) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1204359) (lf 16980517089) (lf 9076734923155465437220) (lf 1204359)) (node (lf 127005875314855) (lf 1144013269854871604) (lf 127005875314855) (lf 127005875314855)) (node (lf 2056383) (lf 15033761832) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 1062934734143586324) (lf 1876163) (lf 1876163))) (node (node (lf 109962438189190) (lf 3457327) (lf 9076897090125446414440) (lf 109962438189190)) (node (lf 33538124849165) (lf 15034138819) (lf 33538124849165) (lf 33538124849165)) (node (lf 1581245) (lf 1135017068938100782) (lf 1581245) (lf 1581245)) (node (lf 132506789159081) (lf 138004279984232) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783081) (lf 6198817663272125448220) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535388872717) (lf 112163071557696) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734831) (lf 6124994647185017716744) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302559) (lf 1080953531370700830) (lf 1302559) (lf 1302559)) (node (lf 101717107957927) (lf 963865988372480030) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 738675560167014408) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 792716007318929422) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 1062950678941237304) (lf 4630618117)) (node (lf 57727112241161) (lf 1144014369366499382) (lf 57727112241161) (lf 57727112241161)) (node (lf 4094009373) (lf 900818893063749676) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 1130533258909286422) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957921293) (lf 3473729) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 109961631989776) (lf 97318390243469) (lf 97318390243469)) (node (lf 1459221259480481796) (lf 1008906384169156660) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68726792478797) (lf 1071957876786708536) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080563219) (lf 94568939094032) (lf 2080563219) (lf 2080563219)) (node (lf 12282405043) (lf 95667980976156) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 1753288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792662171752) (lf 1044931879700856840) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15101075613) (lf 123158389915688) (lf 15101075613) (lf 15101075613)) (node (lf 7010591510958326464662) (lf 123158725378078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 1098963530357309448) (lf 1810635) (lf 1810635)) (node (lf 1144050110474928310) (lf 792723704303091732) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 1071984266475061352) (lf 1006706695)) (node (lf 128105521160359) (lf 1638467) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592303) (lf 123158725492780) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 1062939682415673380) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095354028164) (lf 3178833) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 34637770711055) (lf 11543085072) (lf 34637770711055) (lf 34637770711055)) (node (lf 127008023060679) (lf 138550545711156) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639725) (lf 1130534361642156102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675913) (lf 131952334995472) (lf 1543675913) (lf 1543675913)) (node (lf 101716973740181) (lf 1080973872201596956) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040648847) (lf 1080981572004216908) (lf 16040648847) (lf 16040648847)) (node (lf 16175177937) (lf 5534689831825006821388) (lf 16175177937) (lf 16175177937))) (node (node (lf 29140078370853) (lf 11543273516) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362543157) (lf 1144037461258649630) (lf 4362543157) (lf 4362543157)) (node (lf 8389369885) (lf 1130517865075179532) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 7305658333195195957270) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 9002947957855609290808) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 1144026466477916236) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12819226783) (lf 1080987067414872108) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 1130533259983028262) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745222791) (lf 3244397) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 123158187737104) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249747652) (lf 963882482657755190) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298226494919463764140) (lf 1099008061853302892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1302683) (lf 1134996726765027356) (lf 1302683) (lf 1302683)) (node (lf 9002857884217955877012) (lf 1080987066341130268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16174948553) (lf 139654889193596) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 936845488912203788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8412526037914533249156) (lf 123156980588590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105565532881064) (lf 1008906383363850280) (lf 105565532881064) (lf 105565532881064)) (node (lf 2089183) (lf 1130537656418992142) (lf 2089183) (lf 2089183)) (node (lf 69826975227967) (lf 891809494249029668) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1335435) (lf 139654890127584) (lf 936845490657034278) (lf 1335435)) (node (lf 127005875298439) (lf 918834390481076278) (lf 127005875298439) (lf 127005875298439)) (node (lf 1400987) (lf 123159664984104) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 1130493676490096662) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3359031) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 139652339359870) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1581233) (lf 14362722350) (lf 1581233) (lf 1581233)) (node (lf 1049465172316979368) (lf 138004682637422) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1946329107) (lf 3441021) (lf 1946329107) (lf 1946329107)) (node (lf 132503030833321) (lf 1008893188418813980) (lf 132503030833321) (lf 132503030833321)) (node (lf 100344237589254090412032012) (lf 131954281152576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773485231) (lf 6125057697579801018376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10551960982613777399822) (lf 774711505823563816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015777091735) (lf 1008905283181117470) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 96767426232328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798732086116386390070) (lf 792724803412082702) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 891820490170613828) (lf 9463472261)) (node (lf 57728185999369) (lf 12885450816) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953559213) (lf 9297969755648862617644) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 747687708499165220) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3178821) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 10603446288) (lf 103915460010125) (lf 103915460010125)) (node (lf 1026932878649893058) (lf 13423247412) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68727060930637) (lf 1130512371275055172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985488019) (lf 105564055535632) (lf 100615985488019) (lf 100615985488019)) (node (lf 16308953267) (lf 900818891990007836) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 17047289982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107241) (lf 7674674271766769500168) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123158188507292) (lf 1134999476013858856) (lf 123158188507292) (lf 123158188507292)) (node (lf 9076653869361651826838) (lf 963882481047142430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1130484879725854732) (lf 1827019) (lf 1827019)) (node (lf 7986913337) (lf 882802293920530452) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 1099008063262589036) (lf 1543626759)) (node (lf 128104984289445) (lf 138551888470140) (lf 128104984289445) (lf 128104984289445)) (node (lf 4228309023) (lf 112161729380396) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 1130537657895387172) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11142328842320922066958) (lf 11677319184) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15503777927) (lf 1135030263480287284) (lf 15503777927) (lf 15503777927)) (node (lf 132507057823917) (lf 1062963871671484496) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 188425) (lf 756694358065217564) (lf 188425) (lf 188425)) (node (lf 134702322573461) (lf 963882480912924700) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071978771065159822) (lf 1144037464345657420) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175145137) (lf 8707529812508821061644) (lf 16175145137) (lf 16175145137))) (node (node (lf 88255274414891845003001860) (lf 123158389948460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 466997) (lf 6641611585233067819048) (lf 466997) (lf 466997)) (node (lf 16980353229) (lf 1130537656284774412) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 936845489583292438) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 9076843020541638803512) (lf 7305658333200028598407)) (node (lf 7181017131) (lf 1753283) (lf 7181017131) (lf 7181017131)) (node (lf 1581121) (lf 9372080991117006307372) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1130538757541249062) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 3285391) (lf 44531361898509) (lf 44531361898509)) (node (lf 131404458746023) (lf 14362935312) (lf 131404458746023) (lf 131404458746023)) (node (lf 1044949476249747592) (lf 138550679928886) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129856929839) (lf 1099009161364930670) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10478020865789331144716) (lf 783715955963707422) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 65424767508519) (lf 9372026939125384740892) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353741) (lf 1135039062526099568) (lf 132506252353741) (lf 132506252353741)) (node (lf 68727329415221) (lf 1098975075497836556) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 25841275035655) (lf 1144009973803499566) (lf 25841275035655) (lf 25841275035655)) (node (lf 516147) (lf 1008911880922071080) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 1130493676355878932) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 1071953479344177188) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9408965512754617893054) (lf 9002839860469435924516) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 12080930868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548467) (lf 1135017068535447592) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 1130504671472320532) (lf 827459) (lf 827459))) (node (node (lf 9740061023700435124228) (lf 3457321) (lf 9076897063737167347768) (lf 9740061023700435124228)) (node (lf 15772000427) (lf 16107044931) (lf 15772000427) (lf 15772000427)) (node (lf 175926223028280) (lf 963870387492798510) (lf 175926223028280) (lf 175926223028280)) (node (lf 13282160193960349040680) (lf 107763951951940) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1225023080250851336) (lf 3482023) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8781442908838841073806) (lf 1144026463994478608) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1080987068085960758) (lf 13758980235) (lf 13758980235)) (node (lf 13503584177088541573222) (lf 792710509358055432) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10537312397) (lf 918841536971112478) (lf 10537312397) (lf 10537312397)) (node (lf 65425170161703) (lf 1008898686111252510) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134419) (lf 129752774959212) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 9002839847275296391180) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1089541) (lf 138554573062336) (lf 9002839861568947552294) (lf 1089541)) (node (lf 8486322024707295297670) (lf 117660831891510) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362575925) (lf 1135030262674980904) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 828747553654112278) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3391803) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292645) (lf 139653010448510) (lf 97318390292645) (lf 97318390292645)) (node (lf 1614019) (lf 1080987067549089838) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 1130511270958104632) (lf 16040960235) (lf 16040960235))) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1080969475564880044) (lf 9371702679952213475356) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323589) (lf 1144037463540351040) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 792724803009429512) (lf 17114718383) (lf 17114718383))) (node (node (lf 14966579343) (lf 109962437394467) (lf 14966579343) (lf 14966579343)) (node (lf 100617327796375) (lf 900825489194090526) (lf 100617327796375) (lf 100617327796375)) (node (lf 761883) (lf 1130512367248523272) (lf 761883) (lf 761883)) (node (lf 140204310323383) (lf 1071953477867782158) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074117765) (lf 3457291) (lf 1062958375522631750) (lf 11074117765)) (node (lf 101716168335525) (lf 1080969474624847936) (lf 101716168335525) (lf 101716168335525)) (node (lf 16980091061) (lf 900825490133614636) (lf 16980091061) (lf 16980091061)) (node (lf 15638241477) (lf 1130504672546062372) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3162439) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 918826688060915728) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 1130534361507938372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782210711) (lf 112163272884240) (lf 118209782210711) (lf 118209782210711)) (node (lf 64325255864357) (lf 963870386284838940) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040730823) (lf 1144052857240010876) (lf 16040730823) (lf 16040730823)) (node (lf 132507192074417) (lf 8560172030501967134728) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 352291) (lf 819749701120606252) (lf 352291) (lf 352291)) (node (lf 3825655861) (lf 138549069316126) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 828739301008433164) (lf 1728667) (lf 1728667)) (node (lf 7852597305) (lf 9002893894868871446548) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 8707746009480191049784) (lf 4765048839)) (node (lf 128105521225897) (lf 13690830915) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953575607) (lf 15033794604) (lf 12953575607) (lf 12953575607)) (node (lf 7986798663) (lf 1130504672680280102) (lf 7986798663) (lf 7986798663))) (node (node (lf 81604190059559036492267526) (lf 3309923) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221931) (lf 1144013269854748688) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035271) (lf 1008911881861595190) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590573) (lf 1062977065811017832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 466953) (lf 918841536836894748) (lf 466953) (lf 466953)) (node (lf 134702591025301) (lf 15033663516) (lf 134702591025301) (lf 134702591025301)) (node (lf 184725470322764) (lf 16913186940) (lf 184725470322764) (lf 184725470322764)) (node (lf 7986896947) (lf 7674584201973245181964) (lf 7986896947) (lf 7986896947))) (node (node (lf 99517145063557) (lf 109962841055278) (lf 99517145063557) (lf 99517145063557)) (node (lf 101717107974313) (lf 7084360464600666636328) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 1130504671069667342) (lf 15101321431) (lf 15101321431)) (node (lf 114852565098911132447113276) (lf 9076861016248450646038) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 17114734817) (lf 8707800041680603316260) (lf 1335429)) (node (lf 96218610196615) (lf 1080962877555081268) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564851) (lf 1008918477991936040) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 1130517865612050452) (lf 1892581) (lf 1892581))) (node (node (lf 109960357789828) (lf 3457325) (lf 9003074071839315427408) (lf 109960357789828)) (node (lf 1417261) (lf 17046986878) (lf 1417261) (lf 1417261)) (node (lf 12953575601) (lf 9371810776238875213870) (lf 12953575601) (lf 12953575601)) (node (lf 132506789388489) (lf 114361021718608) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526761) (lf 16912449552) (lf 97318524526761) (lf 97318524526761)) (node (lf 59928820162635) (lf 13423345728) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507192090799) (lf 5534689829625983565832) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14832345229) (lf 117658684211230) (lf 14832345229) (lf 14832345229)) (node (lf 93696104730989123407855638) (lf 1008900885134540830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 698139315229851656) (lf 118211661586583) (lf 118211661586583)) (node (lf 138554908639412) (lf 9003074034455920082956) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 891813893100847160) (lf 4630585349)) (node (lf 57727112241189) (lf 1135007172595253302) (lf 57727112241189) (lf 57727112241189)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 1044920335768289302) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559941) (lf 3375425) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125925) (lf 1144052854756982908) (lf 130303739125925) (lf 130303739125925)) (node (lf 1613893) (lf 7084369478396991160372) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 1130531062167699512) (lf 15772246187) (lf 15772246187))) (node (node (lf 810733704834072708) (lf 3506559) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691421747) (lf 1008900885000323100) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 1080976074177642572) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 828759097586679816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12953313437) (lf 13087604776) (lf 12953313437) (lf 12953313437)) (node (lf 135802505322663) (lf 918844285750181918) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 1062934733338279944) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 9076861011850404134926) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 1098992670099800144) (lf 13221798021)) (node (lf 97318121824393) (lf 112163608428579) (lf 97318121824393) (lf 97318121824393)) (node (lf 9298023808193998979228) (lf 9298023798844391161900) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676901) (lf 1130517866685792292) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3342663) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 810742494416699408) (lf 1433647) (lf 1433647)) (node (lf 14430052551) (lf 9298077846437966217268) (lf 14430052551) (lf 14430052551)) (node (lf 132507057873101) (lf 1130531063107223622) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 963870386419851410) (lf 14362632208) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93091568025198314593337380) (lf 918844285615964188) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13624729743) (lf 138552156323916) (lf 13624729743) (lf 13624729743)) (node (lf 16175177961) (lf 9076861008551869251592) (lf 16175177961) (lf 16175177961))) (node (node (lf 1400995) (lf 918828892922937388) (lf 1400995) (lf 1400995)) (node (lf 3825655849) (lf 1144031963700510750) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 1130511268005314572) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 7674584207470803320854) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 8560226100085774745656) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 123158993854540) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819292335) (lf 123159665016876) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 1044926383417786406) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3228009) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155279) (lf 109964048203792) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912455598217) (lf 1135017069474971702) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368016167084) (lf 1130538761970434152) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 253979) (lf 123156242333724) (lf 253979) (lf 253979)) (node (lf 9002857885867424759972) (lf 123159664885788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 17047486590) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 8707610877302113878028) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641602578041397330052) (lf 117659421491235) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 105565532897460) (lf 7084369471799921393704) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827031) (lf 1130531059349127182) (lf 1827031) (lf 1827031)) (node (lf 16980484285) (lf 8560036937906308562980) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1335431) (lf 16980517057) (lf 9076861023945032040484) (lf 1335431)) (node (lf 100617059360903) (lf 864791194952532022) (lf 100617059360903) (lf 100617059360903)) (node (lf 1466539) (lf 131952670539816) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 1130533258775068692) (lf 1876131) (lf 1876131))) (node (node (lf 109962438189188) (lf 3506479) (lf 9076870070726705397868) (lf 109962438189188)) (node (lf 59927477723173) (lf 131955757965424) (lf 59927477723173) (lf 59927477723173)) (node (lf 12953526449) (lf 1144024268192858158) (lf 12953526449) (lf 12953526449)) (node (lf 1080992019110461640) (lf 129754184507500) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161436819) (lf 3375485) (lf 14161436819) (lf 14161436819)) (node (lf 132503030849705) (lf 900806797361922076) (lf 132503030849705) (lf 132503030849705)) (node (lf 59928820162573) (lf 1008918479602548800) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735727) (lf 792716006916276232) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10551816850382935736334) (lf 1134996726899245086) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101717107957911) (lf 1008901984646184990) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 1130493675550572552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523800679) (lf 7674521152677973508110) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 1071957878195994680) (lf 2483200005)) (node (lf 31338833158153) (lf 109964049014848) (lf 31338833158153) (lf 31338833158153)) (node (lf 8389107757) (lf 7527082324569524437036) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 1130534358420930582) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143965709) (lf 3506497) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577765) (lf 10469212176) (lf 130304007577765) (lf 130304007577765)) (node (lf 125907840344261) (lf 105565196386356) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792478765) (lf 1130534360702631992) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2080563207) (lf 95668450738192) (lf 2080563207) (lf 2080563207)) (node (lf 12148170899) (lf 963865988238262300) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 1835208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171728) (lf 1062946278210371592) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12886196380) (lf 1080956280485314600) (lf 12886196380) (lf 12886196380)) (node (lf 9076653869361651925158) (lf 1080973872335814686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1130537656016338952) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 7674584206371291693076) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543577607) (lf 3490065) (lf 1099005864239333480) (lf 1543577607)) (node (lf 128104447402121) (lf 1638595) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362592287) (lf 1080973873275338796) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041038983332) (lf 1130533259848810532) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891447050372) (lf 3244369) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049777679) (lf 123156845395984) (lf 61026049777679) (lf 61026049777679)) (node (lf 118210990497927) (lf 139650057355316) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307900154029) (lf 1130537660177088582) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825393685) (lf 138549404860432) (lf 3825393685) (lf 3825393685)) (node (lf 134702591025331) (lf 1135017067730141212) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071978771065159878) (lf 1144031966787518540) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175177905) (lf 792714907673067532) (lf 16175177905) (lf 16175177905))) (node (node (lf 29140078338053) (lf 117659287257123) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362543157) (lf 900814494748737576) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 1130531059214909452) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 828759098526203926) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 8707908139066776682552) (lf 11208417415)) (node (lf 8560118009301034107016) (lf 1144026468625399884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 17114325167) (lf 1135030262943416364) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 1071947981182058534) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745353871) (lf 3162479) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971431) (lf 1144019866924613648) (lf 131403384971431) (lf 131403384971431)) (node (lf 936859236700815496) (lf 1008918478931460150) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298240007367613317292) (lf 1130537662727225452) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269907) (lf 1144003926019784732) (lf 1269907) (lf 1269907)) (node (lf 9002857885867424645268) (lf 1135030261869674524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16175079633) (lf 138553499238524) (lf 16175079633) (lf 16175079633)) (node (lf 2007157) (lf 1044931879969292300) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113556504708) (lf 123158389964846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516157) (lf 900825489865179176) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 1130538755930636302) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902529086) (lf 936845490522816548) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1597579) (lf 139654890127552) (lf 1044931881714122790) (lf 1597579)) (node (lf 6715398561535624495238) (lf 12215148598) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 2056363) (lf 1080981569588297768) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 747682760361295894) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3408183) (lf 11476770955) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 131956429054064) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 565315) (lf 15033810990) (lf 565315) (lf 565315)) (node (lf 1080992019110232232) (lf 134152231018612) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 900812294920142876) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939109294114947084) (lf 138551351017536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 792723703497785352) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671546511) (lf 783718705078321192) (lf 10671546511) (lf 10671546511)) (node (lf 135802505339063) (lf 900819991635869726) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 138000521560072) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310421719) (lf 828759097989333006) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 936856486444400708) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 117660630409280) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953559197) (lf 9371756731943835041836) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 1130494776941264932) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 1134993975837704208) (lf 130303739076749) (lf 130303739076749)) (node (lf 918844288368394372) (lf 123158725558324) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68727060930605) (lf 1130517868833275972) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118208171532435) (lf 13422059536) (lf 118208171532435) (lf 118208171532435)) (node (lf 16308920467) (lf 98966515908636) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 15034138824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194349) (lf 8560117987306438590472) (lf 16175194349) (lf 16175194349))) (node (node (lf 15033958558) (lf 1135014319756378152) (lf 15033958558) (lf 15033958558)) (node (lf 9076653868811560468630) (lf 1008918477320847390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1130493675819008012) (lf 2056415) (lf 2056415)) (node (lf 974953) (lf 891809493175287828) (lf 974953) (lf 974953)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 1108015262517346412) (lf 2617368583)) (node (lf 101716168319113) (lf 139651399835774) (lf 101716168319113) (lf 101716168319113)) (node (lf 8523341879) (lf 963882481986666540) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 1130538757407031332) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852366) (lf 1144009971319816208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8486466154191170060422) (lf 1144037462735044660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091597) (lf 1130533262801600592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 466967) (lf 774708756574732316) (lf 466967) (lf 466967)) (node (lf 103916265447589) (lf 1008918477186629660) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071978771065127054) (lf 9372026965513663807564) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132506789224625) (lf 792716007184711692) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543145) (lf 900815594260381736) (lf 4362543145) (lf 4362543145)) (node (lf 14832738461) (lf 1130494775464869902) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050675347548) (lf 1098975076168925206) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1122313) (lf 3260711) (lf 8781713129760258621496) (lf 1122313)) (node (lf 7181033515) (lf 1835171) (lf 7181033515) (lf 7181033515)) (node (lf 1441187619047702584) (lf 900818893197967406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15503777959) (lf 101166881374235) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898505) (lf 3309935) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 15034023952) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249731208) (lf 139650191573046) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826572574823) (lf 1130537662861443182) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10478164980977407000588) (lf 810737553727979550) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 65424767508503) (lf 6715371534432717832222) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353737) (lf 1144046261780856944) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566517) (lf 1107982274752593932) (lf 8389566517) (lf 8389566517))) (node (node (lf 30239321546759) (lf 819754099167117364) (lf 30239321546759) (lf 30239321546759)) (node (lf 516139) (lf 918844286421270568) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 747682760227078164) (lf 1843421) (lf 1843421)) (node (lf 17114783983) (lf 1098975077108449316) (lf 17114783983) (lf 17114783983)))))) (node (node (node (node (node (lf 1106053) (lf 17114833137) (lf 7674728330355460833316) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 12080144436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548459) (lf 1144024267790204968) (lf 1548459) (lf 1548459)) (node (lf 827427) (lf 882790749048438804) (lf 827427) (lf 827427))) (node (node (lf 110512261111943) (lf 3195179) (lf 9003074065242245660740) (lf 110512261111943)) (node (lf 11745452171) (lf 16107724912) (lf 11745452171) (lf 11745452171)) (node (lf 175926223011896) (lf 1008906383766503470) (lf 175926223011896) (lf 175926223011896)) (node (lf 132506789404873) (lf 138001864065092) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225023080250834952) (lf 3252619) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8781505959783715651726) (lf 1753104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1925323) (lf 1135030263614505014) (lf 1925323) (lf 1925323)) (node (lf 110621361578709332567834670) (lf 6789032397843495747592) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12684861589) (lf 10603487262) (lf 12684861589) (lf 12684861589)) (node (lf 65424633159703) (lf 900814494077648926) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 138004682096667) (lf 16309182611) (lf 16309182611)) (node (lf 138554908754100) (lf 9076626823570268815372) (lf 138554908754100) (lf 138554908754100)))) (node (node (node (lf 872488965) (lf 3162371) (lf 9076626837863919976486) (lf 872488965)) (node (lf 1384489) (lf 123157517459510) (lf 1384489) (lf 1384489)) (node (lf 4362575917) (lf 1144037461929738280) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 1130504671606538262) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3473723) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 139653010710654) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630403) (lf 1135030263077634094) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 1130512370469748792) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771907383428) (lf 3408255) (lf 85771907383428) (lf 85771907383428)) (node (lf 1080969475564880040) (lf 7527046286976412385308) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 114912724033677) (lf 9298239982621621616704) (lf 114912724033677) (lf 114912724033677)) (node (lf 9372026984762366017710) (lf 6789149491433807593480) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14966841503) (lf 918841537642201128) (lf 14966841503) (lf 14966841503)) (node (lf 135801968418983) (lf 105563719991326) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 1130517864806744072) (lf 778315) (lf 778315)) (node (lf 140204310192311) (lf 1098975075632054286) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 1044949474571255888) (lf 13221601413)) (node (lf 92919941079177) (lf 1135012670153392192) (lf 92919941079177) (lf 92919941079177)) (node (lf 12684992669) (lf 105564659515436) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 882795697320525860) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3211591) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 11274616848) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 179227241013314) (lf 963882482523537460) (lf 179227241013314) (lf 179227241013314)) (node (lf 110016824881924623630630988) (lf 1130537660042870852) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118209782145159) (lf 1335312) (lf 118209782145159) (lf 118209782145159)) (node (lf 64325255864341) (lf 1008906382558543900) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027382927) (lf 14362968140) (lf 14027382927) (lf 14027382927)) (node (lf 16175194321) (lf 8560226073697495678984) (lf 16175194321) (lf 16175194321))) (node (node (lf 417827) (lf 864785697394393132) (lf 417827) (lf 417827)) (node (lf 35737953558569) (lf 139648580960286) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 828739305504964620) (lf 2056395) (lf 2056395)) (node (lf 958521) (lf 8707800032884510294036) (lf 958521) (lf 958521)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9002893914660080746552) (lf 9597689991)) (node (lf 128104984289417) (lf 13691805772) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953575599) (lf 131952938975276) (lf 12953575599) (lf 12953575599)) (node (lf 7986798631) (lf 1130511269750145062) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448974183116652550) (lf 3342691) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 109963377033232) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614601) (lf 918844287360794678) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497500845) (lf 1130533264412213352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1261038683465875464) (lf 10940022812) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 103915996881045) (lf 131951865233436) (lf 103915996881045) (lf 103915996881045)) (node (lf 184723389906960) (lf 17047404670) (lf 184723389906960) (lf 184723389906960)) (node (lf 16577896691) (lf 8707601870102859120652) (lf 16577896691) (lf 16577896691))) (node (node (lf 125906229469349) (lf 918829992434565166) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115288719529) (lf 900818892795314216) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 1130511268139532302) (lf 1843423) (lf 1843423)) (node (lf 16980549869) (lf 792724804888477732) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1597573) (lf 17114734785) (lf 8781587017975575740452) (lf 1597573)) (node (lf 127005338443943) (lf 1135006073083625524) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564843) (lf 8855355982071061905448) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 1044920335634071572) (lf 1925349) (lf 1925349))) (node (node (lf 900812293645844612) (lf 3506477) (lf 9076861048134287851600) (lf 900812293645844612)) (node (lf 24741897609229) (lf 17046683715) (lf 24741897609229) (lf 24741897609229)) (node (lf 1581247) (lf 918844286823923758) (lf 1581247) (lf 1581247)) (node (lf 132506789388457) (lf 138002669371472) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 17046683664) (lf 106114751783085) (lf 106114751783085)) (node (lf 42336231399437) (lf 123158725656640) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194343) (lf 792714907404632072) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832607389) (lf 123156242350110) (lf 14832607389) (lf 14832607389)) (node (lf 93696104703966975552176150) (lf 900815593589293086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 1130484879457419272) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 9076861010750892507148) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 936849889374634040) (lf 1409392645)) (node (lf 31338833174537) (lf 1135014320695902262) (lf 31338833174537) (lf 31338833174537)) (node (lf 4094074909) (lf 963865989312004140) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 1130531059885998102) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740152582149) (lf 3408193) (lf 24740152582149) (lf 24740152582149)) (node (lf 130303739125901) (lf 1144052856904466556) (lf 130303739125901) (lf 130303739125901)) (node (lf 1459208065340948484) (lf 900819993112264756) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 9224444023324234301610) (lf 1062950677531951160) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 98966516703364) (lf 89620801110032) (lf 98966516703364) (lf 98966516703364)) (node (lf 3557187603) (lf 8855211860285916020764) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 1135019269706186828) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 882802293115224072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15100797085) (lf 117659019010088) (lf 15100797085) (lf 15100797085)) (node (lf 135802505322647) (lf 13423067166) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827037) (lf 1130533257969762312) (lf 1827037) (lf 1827037)) (node (lf 1144050111280234678) (lf 792716007721582612) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 7231862348606289805445) (lf 3375377) (lf 1107999869354557520) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 112163609141324) (lf 128104984289447) (lf 128104984289447)) (node (lf 1564735) (lf 918844286689706028) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3391821) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841409253391) (lf 109962705862672) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503794375) (lf 15033860148) (lf 15503794375) (lf 15503794375)) (node (lf 132507057873069) (lf 1062958374113345606) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870385950048390) (lf 14361845776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93091568025198314593337364) (lf 13423050780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040681615) (lf 139651667968076) (lf 16040681615) (lf 16040681615)) (node (lf 132507057856721) (lf 792711609138135052) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1466531) (lf 918841537910636588) (lf 1466531) (lf 1466531)) (node (lf 3825655849) (lf 1080987066475347998) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 1130512367516958732) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 9076536757075279380502) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 8707800052675719594040) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 123158994116684) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12819292319) (lf 1080981569856733228) (lf 12819292319) (lf 12819292319)) (node (lf 15638257863) (lf 1130531060959739942) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911367) (lf 3309929) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 918839882200645648) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595131529) (lf 1144024268729729078) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 1071986464089030764) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 221195) (lf 123158389817372) (lf 221195) (lf 221195)) (node (lf 9002857885867424759956) (lf 1080981568782991388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948557) (lf 138554572243056) (lf 16174948557) (lf 16174948557)) (node (lf 16577880243) (lf 828759097855115276) (lf 16577880243) (lf 16577880243))) (node (node (lf 8412526040113757855906) (lf 117659422449710) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 101717040857256) (lf 900819992306958376) (lf 101717040857256) (lf 101717040857256)) (node (lf 17114587351) (lf 1062934733740933134) (lf 17114587351) (lf 17114587351)) (node (lf 9335178535360133824700) (lf 828759099465728036) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597575) (lf 16980385985) (lf 828759099599945766) (lf 1597575)) (node (lf 127005875364007) (lf 109963377926198) (lf 127005875364007) (lf 127005875364007)) (node (lf 1466523) (lf 138549740404776) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 1130537656821645332) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3391797) (lf 9076897092324469669996) (lf 1006739467)) (node (lf 59926403915789) (lf 131955757547587) (lf 59926403915789) (lf 59926403915789)) (node (lf 12953526449) (lf 963882482120884270) (lf 12953526449) (lf 12953526449)) (node (lf 1080992019110461608) (lf 138004548419692) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 86871887822876) (lf 132504104607919) (lf 132504104607919)) (node (lf 51132458639373) (lf 14362869824) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194287) (lf 6789077433839769534472) (lf 16175194287) (lf 16175194287))) (node (node (lf 10551960965571011592206) (lf 1135014319085289502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135802102669491) (lf 900818892124225566) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 747682759421771784) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523800631) (lf 792723703900438542) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 1098979475960266808) (lf 4630683653)) (node (lf 57728185999397) (lf 918839888039215168) (lf 57728185999397) (lf 57728185999397)) (node (lf 8389107741) (lf 1008905284120641580) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 1130537656955863062) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 3522881) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511117) (lf 1144000075715018768) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713432342661) (lf 1008911881727377460) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930564993069) (lf 1130537659237564472) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3691241495) (lf 98966985670672) (lf 3691241495) (lf 3691241495)) (node (lf 16308936883) (lf 1008901984511967260) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 16107765872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662138960) (lf 1071953477465128968) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 15033680028) (lf 1080956277062393896) (lf 15033680028) (lf 15033680028)) (node (lf 9076653869361651925142) (lf 1135017067864358942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1107970729612066824) (lf 1810587) (lf 1810587)) (node (lf 7986913385) (lf 9002749779680795328532) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 1108013063494090856) (lf 2617319431)) (node (lf 101716705222821) (lf 15034024099) (lf 101716705222821) (lf 101716705222821)) (node (lf 8523358271) (lf 1135017068803883052) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 1071946881670430756) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707914) (lf 3359067) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11142112669538808283150) (lf 1144008871808172048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15503909063) (lf 123159665082420) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091621) (lf 1130538759688732742) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 188437) (lf 139648916504592) (lf 188437) (lf 188437)) (node (lf 99517816152213) (lf 1144024266984898588) (lf 99517816152213) (lf 99517816152213)) (node (lf 999913480043151502) (lf 1080987069562355788) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057660081) (lf 6789068428839538032652) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 55528894341157) (lf 117659288231980) (lf 55528894341157) (lf 55528894341157)) (node (lf 3825639465) (lf 94569274638376) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 1062934733606715404) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 882802294054748182) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 8781695115361749106744) (lf 13355901063)) (node (lf 1400875) (lf 1753123) (lf 1400875) (lf 1400875)) (node (lf 17114325151) (lf 1144037462198173740) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 1130534359494672422) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3211631) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971407) (lf 112163608428560) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560226109437932765320) (lf 15033876534) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 1108015261108060268) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 1144021518205829148) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 1144037461124431900) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 139653010866302) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566579) (lf 1062946278478807052) (lf 8389566579) (lf 8389566579))) (node (node (lf 1368103) (lf 1080959579020197934) (lf 1368103) (lf 1368103)) (node (lf 499763) (lf 7527136365566029725736) (lf 499763) (lf 499763)) (node (lf 17114587295) (lf 1130485979774369812) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902398014) (lf 1044931881579905060) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335443) (lf 139654889996480) (lf 1062946280223637542) (lf 1335443)) (node (lf 8486322024707362447522) (lf 12214362166) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 2056347) (lf 1135024765116842024) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1130494776001740822) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3424567) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 131956429316208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 581699) (lf 123159665033262) (lf 581699) (lf 581699)) (node (lf 1080992018976014504) (lf 138005085290612) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3557007381) (lf 3506557) (lf 3557007381) (lf 3557007381)) (node (lf 864788446912544936) (lf 92369446043676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130305886871749) (lf 139650862661696) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718439) (lf 6789140484234552836104) (lf 17114718439) (lf 17114718439))) (node (node (lf 12819095703) (lf 810740302842593320) (lf 12819095703) (lf 12819095703)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 828747552714588168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 936845489046421518) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 1044942877501489220) (lf 11074084997)) (node (lf 10920940896786378440712) (lf 117660629622848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16980123837) (lf 7084369473998944649260) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 96768030367780) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000833945388945089052676) (lf 3227973) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812884109) (lf 1144001175226662928) (lf 130304812884109) (lf 130304812884109)) (node (lf 8412634141899923931268) (lf 1080973873812209716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722466349) (lf 1130531062973005892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145171) (lf 13423108112) (lf 118209782145171) (lf 118209782145171)) (node (lf 8929043885775664726162) (lf 1008905283046899740) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415751) (lf 139653010751614) (lf 14027415751) (lf 14027415751)) (node (lf 132507192107217) (lf 9002839845076273135624) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15033958556) (lf 783720904101576748) (lf 15033958556) (lf 15033958556)) (node (lf 1515577) (lf 14362591262) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1130494775330652172) (lf 1826971) (lf 1826971)) (node (lf 7986815033) (lf 1062946279015677972) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 1099009162774216814) (lf 4764852231)) (node (lf 128105521160357) (lf 139651399532611) (lf 128105521160357) (lf 128105521160357)) (node (lf 4228243487) (lf 1008918478260371500) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 96768164585510) (lf 7986864231) (lf 7986864231))) (node (node (lf 17043571204107) (lf 3162467) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142328850567594819598) (lf 109963242799120) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912455614661) (lf 9298239976024551850036) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091565) (lf 1130534362313244752) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3825377289) (lf 864780749122306076) (lf 3825377289) (lf 3825377289)) (node (lf 103916265447573) (lf 8855355975473992138780) (lf 103916265447573) (lf 103916265447573)) (node (lf 1071978770662473870) (lf 9372081008709192351820) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16174948529) (lf 6789077436038792790028) (lf 16174948529) (lf 16174948529))) (node (node (lf 99517413531813) (lf 1144008874291871788) (lf 99517413531813) (lf 99517413531813)) (node (lf 532537) (lf 95668786282536) (lf 532537) (lf 532537)) (node (lf 16980353181) (lf 96767426281486) (lf 16980353181) (lf 16980353181)) (node (lf 14020088513050675347516) (lf 1107982275423682582) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1140924423) (lf 3309863) (lf 9003074058645175894072) (lf 1140924423)) (node (lf 90068884478223274941366282) (lf 1835075) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1441187619047702584) (lf 98967723868206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 101166882185272) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 3375473) (lf 44531361882121) (lf 44531361882121)) (node (lf 131404458745999) (lf 138551887888400) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663051) (lf 123159665098806) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 1108016360619688046) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164998020038606868) (lf 819744752982736926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 30239992635415) (lf 900812295054360606) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080987069898653896) (lf 1144052858850623612) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104664576181) (lf 7231952416195958210572) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30239724199943) (lf 864790095440904244) (lf 30239724199943) (lf 30239724199943)) (node (lf 417835) (lf 13423149096) (lf 417835) (lf 417835)) (node (lf 1843409) (lf 1130494775867523092) (lf 1843409) (lf 1843409)) (node (lf 17114783967) (lf 1107982276363206692) (lf 17114783967) (lf 17114783967)))))))
set_option maxRecDepth 524288 in
private def p40273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x484e3b3864f0c5142e625290b8a423010c0c291b4a41f0e1c1ba520d892a06d2905c7c90f8640041b29010a41300ac0138f64a40f1994265520591b621021ddc06901210ee61dc840d0775480e01d91c8a403190c34d5171838245c28ffc783066e1bd21bac1c306e921ee43d884d920e21328fec00b000e05228fdc00702950dd632e8061040d0dc61ba840506e147e62f684cd0b29441e03c9106a3ef10ac21284271875054601d808b002203520a6c151002605328fac1c9008a07b23c6c5010aad1e1e08581248deb1e3430887868de31bd430786f0a3e715dc2ea853ca3e31f3c2e780b722d61b1414f91ef923a2236482888ca3db1df468e51eb8aba155405180f6a3d309e416e51e78ca607d28f2c09b01a1478e3b38784a3c30e741cb8420a3bf1afc2b180b71f11089623784730449477623683b2a3b7189c01151d98216052a8ebc60d23ab183c393506da0da41c4395906ea3a702dc5ae48f1915623c28e8c64b21e9231648888c5234907660e08031052e07628e7c76723794736085812aa397026c07b51c981360352825c7d50fa6207a3d9c7670f111ebe3d786190f65411e824904b0e56411a8e3c1cb238b19ec112412f88ce04ba8e1d04d0f86411a8e0c4a50baa130a8dfc38d1252227e487889ea37b19cc3fe87aca377129430884c2a373129432984c2a36f1eb43d583b10b2d46d604d80d2a36705dc0b880d2a09f413c823516586a6049282bd16520ad46c60e68283004546be3fe87269b671ee46d951ad80b2463a8d5c37b040d46a600a8628a34f19a48d2c49f09910bbe17788030e4d42163e187c92109468e1998420a343012c093519f839619dc314519d90ee20f28cdc5e70aad4666128867700d608828cbc06722dd4656571877d161921c604288712327244c41f519190ee23a2469d17f11a5463e24f84c9010a2314488883ca31b0a04180518b9d6e0d0c70b504fa09a1edc8275189808213028c3c6290fae1db42e551858cd61a5a486c429090120d641a890ca30710ac3ef5181893a12c27acc03100723d62263c49f098d45fe48888c4a2fb16dc2e4853497df0dec5f7517b838207623efc7cf0fbd45e6034808c8fbb1f3c3ee51778f9e10c43ef51738fae45ca8bac49d0c6212c28b9c7690b9545c61a18633006a076a8b7c281014203da06dc10b024d035e06b800901b545b60b6845b026e06628a4c453229145ae21a86c50fc504be140830f060d04a6094800b025d02560e4803f0ca20d8c12e81f2812702540038092905b012c25e482b800a20b441551698032027c0a791678b1e172a42bc90f10ad455e2c99156a0af40c43e09056a2cb1f243de9038a2c711d4402516183960e7c1298222a2bf18cc0ec515d8396092c1cf8222a2b7126c3af8326a2b3072c338824f0441455e1d89136a2ab028417980f6a2a7190c34b5151837a17640da514f867610828a6c3330769452e2ee81baa28b06748a280f6a29310ac2415147809604aa8a2c019029544c60b89130a287042c0a75141893617fc0de48058faa201247ac4a511e944fe2488420a27b12940e4804d004523d6261856b0981150e48888f48a7f14fc2a1858d0b95230646d88c0a27706740a4801901ed42ee3ae90baa273244c43851378ece1ec289ac34107d944ce086842090eb042c0248369025520ce4198874814f05dc05342e185ce0b8421051318b96102c0c8512f8baa14042b68534a25b078401151298a8e44a2895c6f7060d44a62a28306a24f12647ea51258faa089433b867b1009448e33d8222a243072c112511f8222052288ec10b0291446e140830d060d4466140830d222f1c9488ac0f5060d444e07a911185020c1a887c79d0f4618a2886c1cb0cfa0892424c907109123ce48388f2a2171d9c3c15109922622f2883c67d044544164798907117d222e48c888aa207230446d8872a203176c29d50ff8876438a87ec899121e217287dc8bd122623aa87cc77d08621f8287bc68303a63fda87ac6a50dd9248e4918734a1e70a0418150f185021b9c0f182c28d3f18343d6469d8d3a183434f491fa13e247a877c0a90d62438a876c6730f59248e491892511fd240e2318b9c906f20dc48150c988664322875d0ab1229437621790dca1d30ef4873c415061543960e681cf0841438e14082c6a1c314142e550df8fa6112437487eea17b1f3c85e50dd8f9e174c3be87e0a1b722bc42dc91910b5436685f847e90ab22d408188399072215286bc44105020c340ef90d50a520b0a86ac1df08820b02869c8af112f246444b50d1895212ac2e5493f928224fc01150cf819a07a416450cd86a24312859d0b30e71432e35e829ea193174c35e87e2a18f0ccc8624b55885610a45aa50c58502110421050c382d6174c0bf50c18f9e0f543be847f0fbe42fe48b88aea17b174c3f050bb84ca0c9a85cc64f0981237e4378877922221da45bd0a3090920ee41d88b6905320a446f860aa16f0b744958893920a224a448c925112142d60858022a167240448bc919122d42c60b684550906066c857c8ad10cb249443250ad925a21b646e886ca157249449150a981520b1a853c4410585429624190a39246249445650a1885205ac24180b3116a060484fc83910c142760b580b30302040c243c85b12322142242c48707ea121284dc3c908a2121284cc5070aa9) (ReplayFast.packedGroup 6 0x1324790860309d24acc2749001201a0232956c1cb220d497e01e808ca4570194915500d807a058c7da490b88760b02301d009093e1324790900b255a09a49588fcd24aa3fac0328669256613bc803808b004a132c46388cb1226236c45e890b242a12cc80886030c6e403492f83f1092a3fd292fc3770746404c3cd87f109321d3492f52b184d2055c95852b384d2024a260c4a509814ab680092ad02c64ac67da92af807a022a956c2671fe949363348065093e0f4492652ab81ce213446452a98cda1a5a953c5c10b761652943c8bd1226019494352a58076022a8c4c66900ca4622420c03b01191326805884109914a8e0ce92a18aae4a7e2e08594a53b0d7c1f9529b87460fc294bc2cd0e114a5624a82a7030a06d41f983f108de4a3e1af8353084148ae921922b23554a06280855aa357070c8d552718d421b22904c745201d45860c280d29ecb1d6c1934397872e0e7491c4841810601fc42090092502404c8b08feb252a3d9490480f91fea3e640ad8fcd24e221e448988bd02ca05848008fb504ca125494983f3200e0d9494752718cce070c1029271040d4a567268e4b1fea49240b2816120023ed413284950086061408582a707e20fcc8b2839b06be1082923c1850369458642090090cde4a548b09246a52b3f340e58841201219bc7268e4b1fea4564127822302a605647da9001092a0e4c1f9835f05c14a161749158a4cf186c30e802290834a04809805924ce2104320867124663fd2420d00d2502404c02c884124cf3fac9038fcd038619949338f6501f23e648d388cb11b621fc92b820524e30ddc166913aa40f127c1c3920724ae48ae91588caa4cf3fd402c927120020994933524fa49e495a420d2812026199402c84c500fa19c47fa9159049e49041668841201e232c3509284a5033fd40b2900104ca4a5293dc64524f5499e24a926707e149e62c292758bda172a938c15902be3f349228fb4a49f493c44052678cd2496624f8377249b495c90ed21d11012106920900f0c0f19848d24605830a010c06944c9a016132430282270c563fd4303866f25261a5c80387510c6e4032303c8410c0a49347f58ff5045e40041138607201146268c488808c0f404c02b86070c02490c46588db10fe49643ad9296a4b30ddc91652318eb61a72420c6051fea089c315866d24b118d602c92428c0b181c30086350c0a48c480992711fd6015c933884111b621fc103837b250149c631a86050cde49c4923525f8fce2072918c6010c6a181430392791fd6015c933883f1082244c46d88bd10fe081c1bb927524be40042c99230a4f3181433781cb02ca49e2919c24f0f0f1d4434b43ad874e0eb42104605a01201643029233010918d63038601201a18dc803863525264a6c809878700ae4a747f54787a4ce210446d887f253a3fac103837b0f0d4a761299246a53719bc25284e109ba4a4c2c98fcd02b21e1e93590008c6b402402c900d0c6a4044302808502ca056c0b08025241240047e68fb5030a0d943c346058c0a1804421921d9156233426544c9a016132490e529989c21a62264c4c90c82089c94c866f24dd4a66264928b2026089c80480590cca4a443388feb045e40047fa87512486232c46d887f245a070c1bb929784120b3424a832691c3244c470860aa5231904113926ea5171904113866d24dd4a260e582228993132433782272522404c94586970c864a22948c22725223fac11790011fea4a560ad8fcd074648b2948c66f044e072c9488222a52719bc27086450d354a461d09246a51f4854808528b8eb63fd2264d00d09924a2c800528d86ca1e22945c2271fea48b40ad81611f9a3ed41d1849520260fcc1b292898f724042943c8c7234d0a9e0218185013a0a9c06844c9a012016424f822700fa08bc7f58ff5039619c41109241059a403c35086610992232c942c8db11fa1c2439486970d3a191427a5283893606f2940d00124eb1d34337864124e949c63209270a4ff070c02b91ab8cce46aa93ec6a50ddd49ee2708694a4f3400412992778742088a919c15b246549d69358696a4e71904338927184a649be3a68696a42f485c37552698ece492e3f38782a43b402c90e924b1fd6015c0b2900124d2499a936c593249149a641f8913117a49b42709269200d49b63379269200e191434d926b84ca3fd2934c49d24c9499e2538085004a00b480384e10c8a1302932c02d0965492e337924aa4c7216c43352618512108292fc66f094e13743d884e10ece401c92e9010a327464c45e525d805a48523d9c6430f65487690e900aa4b719c412792598eb61a5a92bc1c30cd2081a92ac67122c1494633291aca43b4924804924d1fd60164928921ca467058401292332411494e465922b04094946421924f915623348d3524d8ce2492e92391612493056c7e6524782ca4002922c1850086036a921c49f240d49061759158a47f098c049523d86ee0fc291dc013024d48e615b82a7084148de0b08fb4a46b442446352339f9a3ed40c280daa46305647e6522f8026486a916c49507e148ae46d887ea453231445d52278ce61ff4912d1bd2447187c393521da43a0212910d1a5243f45fc474521d80523ed40859209004a486e0c28126a4331bb490bc61f0f05485624e863b0965462645588cd2349167625384e32311166e2cd85b90b39)) (q (ReplayFast.packedGroup 6 0x1a5297fc25500d6023a002c84d00094bf62808534a5f7093403591baa5f300cc929856725ef22a445f52f584aa1a62979c64b244145a60369168a5e317dc0d552ef8a0a029a874c46d21d13f3e1bc837b1f9d4bb62899180a5d7209c45d52e9a1f64b42973d2d10c6200dc47592e5a2124b3296cc86503314b56284855aa5a318c434252538a2645d2927d1f125bd492632584bea46716e42e08556a42711b41da52078c8a130243dc0e710f608128f8c8cd110208128ddc2eb237319dc11051658b5e45928dbc5e70f1945ae33e84dca2d319bc26e51658b66155a8afc01122d1451686892d4a27719ec8db50078496401a84ec43321394496032924e9f6b010c7da44b1893a12c287cc67325a143c633092528c07019430150cb886a47c2864c00b2375249602691b8923301bc89d491380de4512488c1cb2249243e21a90ca9213129496c490780ce4992482c66b249123ee320923291cf129490948e580ca481a471c10d22c90bbe3a482ee91b707048af48d98f9e45aa0bfc16b02fd06560b68194833705b40cd47e58f9e1f920eec1c103b9076e0e081da830305ac0c0418382d6060a0bdc16b02f505f60b5817c895f1274257419982da06620cbc16d032d08260e182088403070c100420583860812101c1c304051fd63e887f48ff71f443fd47f78fa21fda46bc30d21e122e63e790c891571f3c87c47e18f9e1f823f1c7cf0fc51fe63e887f890c722e443148439156210a418c8db1061232e46d88ca8133241404c48d1920a2342442c9051109214e48288529133243c44c4883921e220a443c919110d20be48c882e919f246446745ad924a16b244dc9251135235647d89089153241c46a427f922609fa423c913108d209e48888268c17239c30548a791ca182a452c8e30c1516b646b85ac910f23642d6440191521002422c8a7080120be452840084ff221c13f4099908a0262002c82f0009209e4138004906320c400252198fce192490c52e38c3e1bb2303c05f0c0d4b8603492a4a4af019492b4225839608928f3c1c923cd076631c81d8a5bf01948d34f59806a3d628b8c23722e120b6252882ca2bb01d48ae515580e2455208bc175022d1dce3eb87728517073414542218396088210fc1cb043d06460b8819083eb07240fa41f3839207ca0f7c1c903dd07c60e481f0843b072c10e44bd894a12f2261c4a509851abe3ec86ae89bb129c26e433f839e0cfa2c4c4ab0b1107b60e481ec835705cc0d547ef8fa61fba85ec437217912fe25284be8977129425d4feb80ea3faa95ac5f3256949ee33c927aa4ab01d492a528580e24a12886c0792219437e2ed90dea5b3149c25f522d882a103c1da520b84a2441a89bc5930cf20e8c89b42cb80d6072c12682e904410b1616284070595404e38b8760a00301042718090857f0afc2104ff5806e12ca7dac185024a132e00c80d08993132c2648fb520021ef480983a324593f3635286ea9f6b1f2426444cb9f9a132c0ab8fb489973fd426584c90f92482c96c9000a4db01ac9365199833e0522863c2270115237623690c690c3218420088dd1151088e128806b0396466433b82f505f6088a96ec04101154b6e03582511f3122064558880a5b3098c24b83f2a59711cc0de52c78a0a14e2111c22324ef0e4c21044b1806602dc258526d849a022a916c4cb1fea098c916526584c6022a910c5010a71487e033808ca32319cc9635123a3221a12808c6730ffa4b427f5c1cb0762448a790d2210d09393690f86849c9720ac46348bd8b82167a265cf21099222f411d90011fea392c726822704663fac26580790cfa401c8838fcd02a64b2a806c1cb074219ec10f50098a021552803c1cb044608841c982e09f33072c93b48bd89963e6479084c90f7a49b480944b3893a18c425944cba01a3c842649009093e196c02c84cb118e244c45e87c3202205847da84c90f7a404c95b90070c62499291bc24b220d403e86d847c9f33403479084c90f7a1f0c80990110ece4b647f5865d00ae056c7e683a3226e46f433c900f2012494c7cc806f246d4b6633d83a1226d4b5e28386eaa5ab45cc2e581130b114b4e24d81bea5a3488c3d552cf83860b5410252cd893a12ca965cfb506bf061c1af8128840f070c10352c9888a1082929c1c30c0e0b5492952c78ffa1eaa962c0f90109471603a81cb07624712934c64924d14b0e32d91a4a583061409251078396441a91bd143246d4afe0768022a57b0d9495dc49907e5441e1cf9106a573196c91052b78ece4a36327928ca4ef19ec93b48f1908623c434252b58e4a458a959c8810c1622ac47345518aa2172a93dc4a700ee164c26e524984ce1d1434c455d8a02172a2acc5590b761572425c911109523e648388f8a43b00f40484f65833a052a451c92511461002264c4c91eca01b479080772491482624a8328a01719bc93d4f65899201448059009093e48747b2806b00ce3fac7cc86691fea132c46588db10fe070c134849507e20ddc10482cd05aa48241934f65a0163d94264526b88820dca7b2d26b243a4acc8048feb0cd2070c24f80511fea12541f883770996232c46d887f04120b347b2526ba4d64872959cf2100ea4922955d2ab0c0d487690e900ca563089c049521da00201a40ae8fcca01b40040b28f208c07127c1178669243a0de492b44c9a016) (q (ReplayFast.packedGroup 6 0x39c7a69255273f0594840539d800e089c0738f4d046608ec11c90292102417480a8049008a3f247c7939d211601649cf8fe5073e087416682e91f5a025c07c92aaa73f039c0a98f4ca73b039c7a6823b210208cc8148227220e4e360a98fe4817b42549c68f8f01ce3d3405e90910912405411582352052420492a815b1fc9122611380e71e9a3be477b864703e607c4220939b1fca4e74814822f210241741528488a73b01d44264489a7363f9477c8ef706a21084244839b07e14e6e0738f4d02b2054c84083611f9102f60738f4d0106009c1138ef91dee08cc11d82392052420482e90152736004c03c807500e2422c7f28fad02a6025c3038fc9118e0d8442381ed024a0a340bc80bca7370ac4803860d03e607c41a882a505c210841cc821c85630ac41ae81eca733138425f53978cfa08829cac1f303e20d749c9c2a508414e3611380e71e9a4e3480a8239045608d4848902920ba42049c8d2551fca4a560738f4d1df23bdc0a992951f914e3e3ad8328a71b089c0738f4d272242049c6902904664e3a9c8c22701ce3d3411d938fa0ba4244159937aa71b089c77c8ef720ba0aee15d82b303e247d4306860f06a2401c1708011043e0a2c1cc8420a717054c7e442bb86ba0aea91ac50b234a48d48c050fba30243ec3425389a63a40a29c3c0370686076a9c2c06106f2081a9c1c65103e54e0622090e2a6f7191c0f85377807218fc9668343118620cc0ed40e781ce41729b2c34321014d8e113932085770aec0f65301830a06da97bc447058548260338840a2b319ac980484d8ce2191c165d289044207cc46e81f084c7194c0f940e7a41240a497d909500d60b2c7d692f72116017c30388c71192442442693631f1e025c131908f01f6039c16691592122494c844804124d9098e904902900d609349b2908904c63f249b18f8f005e0b2c7d692fb212a4bdc8458607118e442425992cd212218ac33884f10eba1a629b2c04109da023a9b1c2cb1f5a482481492fb212a4bdc8458607118e4424126806b04c63f2401d808f26c613c427690911fea42229b1d20920520b2c97d92f70ab14d7e32981f0a5ef4824814824d00d64bdc7c7803b011e13a49b19090a5ef4824814824d25ee139c04952f7a41240a497d9095049a098c7e482cb1f5a423c07d809309c613a484490911fea144c39792f6a6874d0c2cc5209a6ca098c7e4920921224dec0349377211200dc9af84f109d2423c84592df118e442496684af0c5618fc28990151f1e00fc9bfc2b303e14dee9bd8fe4a6fb13a4049537b84c6055c7e45209a6ca098c7e49209045a405401f932102ae3f92725c109012e00bc24f8e4b26a148269b082cb1f5a098c7e493652412405404a87c3212d482632e805d006a18cc9b8917111b64204146920911d221dc10282cd26f3125418f52098d0a1ca490453718cba21bc89c887711d6081434282cd0e521f24193936f892e42029b6c1db20294d7e049923f21020b2c7d6805d04c63f24113826704b2424480a865d22e221bc43b83d1040d4b762f6928084c700f41318fe500d24db291ec5ed0b29098e01e82cb24da40a4131908b00da023427184e909ce4d7c8484263807a49b481482cb1f5a016c33492dd04c612549a888cd110248f413182cb1f5a082416682d5064e1d2484a52dd82ba4202958c4e9011d0b2e033936f044e0b2c96e90888597019c9b8908124ca0b2c81492b126de009401f90150c7e08b49bc9090a6d34a1c96642cba6e24204958936f044e019c94282cb05d2424432b867d043a4da4845839f1f1e3f9403191a5118e1254884832724a615cc8475371a6de4dc480a806726de089c9b9c03f01154ac6958936ea6e308dc1149091250a40a29b7d36500ce4dcc7e4937121224a148149377211200dc9b7803f202a18fc049937989d24b34943908aa6ef0104277808ea6e3019c3e4908126e242240209264a6e34dcc7e493691f1e00bc9b886311fea4dbc97388c3007e1ca4419901522f6125c1468328a6eb019c96e537380ce4aba9b8c6570cba0b2c814536f80ce4db6045936584ce4d94848536b896a17749955323a64642029b4d05d00ce00ec9b1536584c64d829afd08f21124d7c7d69365011200ec7c7853701f64d9e2898ac4a6cb41749b1d26526c31f24840535f845a08c482e9015210200fc932453d8cba08cc10245378a6e16cc29e535d85fa19dc89051b985fa46e29adc023027603da974d2e924a54d6623783b6a6af161c3b78116a6ab0d040945353895e22ec8bf84c6a6a3018c8d2534f855e4ce63539338a69b192c9a5c52f09854d263978ffaa68f19ec1105345851218a22dcc5b9268717042ad53418b7e17242ab533f8c2e1baa99ec5f503554cee3559339813a0a2a917c15700764a949178fb2a66f19ac320873b0d2d4cd63208696a2a306d48a88190a66711bc0de533180da022a997c51122e94bde97b8568a65b1d148c2532b8a0214ca994c47108414c9e46e83f0a64b04dc1045323892e1d24193532180d2022a98fc395029d39368d2872f1c994c768bf92dea6371db42c453198baa14ca929c03324a54c5e3b39190a62b06d418c80d0a62717d423781aaa62309540494005800a039a987c0410c8a12fa986c7170ab14c2e199836ca61309b4049530780824c16036808ca6070de489253018e82) (ReplayFast.packedGroup 6 0x39c7a6816521024f2624a87c307da0d9484b44899f5a039c7a680f9004e4a7402582a720524f248458669235a08ac2449014a7934a74322804b10994f1e2a28538a77701140f85135a26a076a9cad28723014c8e31586330c5e405484b804d27994a5696f908aa46f01249d35141849207ca165c653009a0b2a89fc22111ba4a2284ac075073e4a22478c0490ca20da40f9460f808e12f2153c2a720b90e4e32784c2857718cc47842b185161082153c0bd0cee039c7a68ef91dee0bac15382270442087c008800705761d14848823b0472420480a839907260ac421082a506431aac14542bb817a0bac33b8227043e039c7a682bb0c1e1c9c23883212122191c80a823526450c8605e82eb0cee089c1108007043e039c7a68ef91dee08ec11c9081202a0e4c24b82b127260c8215dc0bd05d619dc1138221000e087c0738f4d1df23bdc15d9091047608e4840901507320e4c9ca42bb844e461405e42a7817a0bac7d682bb2122093c3a282a7107e44e48c284b1817a1d140738f4d0c56191c3219015212e00ac8bd81db068a0a34840849706410aee7d684b1054f02f4175867701ce3d340298ef91dee4b147c782bb202a00ac04280fd211e1d2c9e18fe500ea4574890908107560e940af92391f920c94153913e857702f4175867701ce3d3477c8ef70486011411082bb00ea42040ac8fe48963039c7a68fad00a612c49cf46078c3e183c3c444b1907a45fc05e82eb0cee092c11080792586422a05ec0e71e9a425405e93bb1f1e4f0c7f2905d27a640a42588fad258a4f4441e908122fe48dc30344b18962450482e44b1a12a02f42589091278e40549e486330cb21a14397908f01ce3d34029805925294f269e18fe527763e3c05e80e71e9a23bc90292c51f5a01bc9e4805727ae40a29e4c0e71e9a02f49dd8f8f11de48149628fad11d242542589091278e405431993c52792423a9e9c0e71e9a425405e805727763e3c8038fad2283039c7a69095017a12c484893bb1f1e4f1c80a8633278a423c9e191411fc94f4625887c921214b16013805325894f3e0af9080a78f4f5490288ef212a12c48488659017a41749e890890ca601349e386850c5e1f249e753c781ce3d3484a80bd27a640a402b93bb1f1e401c7d693d5107a12c4848917f278d4f4e9ea883d22fe12c4848909527b24f74397908f27b64f4c7d686078c0e422a9eed3d5240a23bc84a84b12122196405e92d10d0a4224315862f0f92013484b908106c609140f953dba7aa20f48bf84b1212242549e3c72f278e423a9ecd3c31fca12c484880e71e9a01648459361048a441a9ead3c31fca039c7a693d500a2015c02990291f5a4f5e0ce80e71e9a05840b28fc921020e7c88e53d5a7863f940738f4d27763e3c01380bd010a03fc07c908f1f5a41748a0c19d22814f4e9e8908909be4f2a9e8c83f2212039c7a693bb1f1e009c25884b321214f2e32993caa79f420484b93cd84ae0d8c0f953cb809a13029e4d17f278f425425890910cb2151c8d2908aa78b009c32c80ff0e5e23c64788084a777039c7a693c31fca49149dd53c381ce056c7a6538f81ce3d340a9938ea7830b5429e53bf830a042c1b08124a77b1f1484b53bb82c23f22726c6591c9912c6258905ca77318fc8c0917b0a160a348e448c5918a21ba484c64509d624229dbc02b23594ed602590b89213011c484484d89c213022a8c249109915362a68550a76706148f253af808603429d6c0e71e9a00940158029202a3f249d3c25f0c8e4e461b081f291c70d1447152318c861a52258d391096142ee31f9180a00f198c01380f9200d238e31e81da896348c49d3901511c612c484748e381ce3d344718f8f004e42ec05e909501fe021441f910927564eb484453ab8c7e4bb2258d3a7202a039c7a688e31f1e009c85d80bd212a13ac2729089211618fc33093af118a21bc45d84b122f54e9e0738f4d11c63e3c01390bb0c8e4e9c84493ab0cae19bc84588c51176058490a81651f92425c840804906ca07ca9d8c75d0d394eae32393ab211e1d7434b53afa12a19840738f4d11c63e3c01380bd23594eae9d3908901ce3d344718f8f017a1584562c0ff0a2614dc56253a78c8e238c7c780bd212a039c7a693a72756423c07f8ac3275b138484593a58cc24e929d5c75d275313ac34c53a78c8e01344718f8f017a039c7a686570cde422c9d2908f09d613029d2c02701fe46b29d0c5030d5d4da619983b68c7718ec9b45295a742422a85dc0e71e9a015c0299029250a3eb2471d391252a1d740738f4d1df23bdc9d2908102c23f2424a8043030a42ec19481b511c611cc91c53a581ce3d340ac815f1fca49147e4539181ce3d34132939ea52b425494a824f2052039c7a6825b202a00ac1329081211e02f49d18fad262b026c0738f4d02b2057c7f28fc9033a010c0c29314a52b039c7a69295273d4e3e0ce8fe4a52b125494a939120514a560738f4d211e4e3c1599015005602f484a8ef91dee4e8c7d6809b252a3f940ce806f07e20fcc07b839b072a43129d1c66300ae03f4803c2d5010a467410240bda12a401c05e539d844e1a72803d05d273a4244003822701ce3d34803902904564054024929da53a3f229d0c5471f594a7607381611e99401e33880e71e9a3be477b93a11fca05640a990811f92401c24a929ca743)))) (q (q (ReplayFast.packedGroup 6 0x1a0c39c529d886e174c35887e2a533077c94a87e7058548963399224a52b077c1b6528d89ae18a292cc77506dd46e60fc838aa31f0f3c818518982320dc28b4c071004545860718f92a16b1df465d492392461fe284bc8cf0a39424623187f7211f42b40cd508ba2e61e22844c6b1058d421e08f817ea103245c455505d882a0b0a814c5a70a392de63628b78a02b11743cb87f69fa70cb4451451b9fa6146a7f2c671043d3f4e468885e9f9319440f74fad8c963e3e16082850dd53d36098878f076d3ca610583009e33191c0f74f1390a621aa77cc46d24ee0c2a426c84d1df201940318f129df3213479480611e31213602a805700b23f4a31dc647007e07c2258c4e922d10d76322929885ff190c31d42a78c86191484340e780de42d205ec0bd06ba039c7a693ad273d02fe3c4878306664b2205ed05d06ba0bfc1329081017e4a1481482a7017a039c7a685490aa6423c8458669235a03fc98a8f8e86bb02fc05e84b106b914f6086833e896312c429e901490030c84210474b80e24d72355c447025914f682e82ff017e039c7a6825704864204814815902be3f947e4806f109912c635584b0864718cc015883f107a44e443b88db03b614f4216827906451aae05f806f27863f92258c0e71e9a4244258908b0cb60164319802b054e02fc05e8549235a469484788c701fe44e47c7905d11b6076c04d82f1051a0d0407b8fb5271e3f22258c0bf0aa602f2191c65d00ae14f4191820685ff02fc05e855305fd0c8e196845905ba224c42242ff81ce3d3417f9015005602f405f82a70e961aac400886f22f6076c14683410646423c07f8f8f20ba3ed41788fc926f24d92191c74b01ce3d3417f901500560a9c400886f22f60a3405e80bf09620c8a400c80121151aae355908a958b19a49db474b817a02fc0738f4d05fe4054319909120ba0bc43a28327092a4e7a355c2ff202a02f405f82d3205219a40738f4d0056015c153918e8c7719ac3a086968a43158c9ca44b1817a1d2c82e4323a0ba0bc419144898e861a6217fc0bd017e0bfc1aec55321150bfe25880bd017e0b4c81480e71e9a3be477b85212122191c2448fc900523eb417f86ab1fca2b141a8836306ba425c31d81f122c2485484484a5236210840d4839b029145860738f4d0cd2015c914463b81ce3d34014804d0c764222562c5212122191c0f9804d008a3e3c84480bd0cd60a9c0738f4d0d2e1d0c562908e8d57039c7a6848927150bfe7d680e71e9a12247e485212122191c05e866b017e12c40e48ef91dee002c0f9835106c60d749c680210032044c3b986290d56108417f81a901ed3eb60738f4d09124f3c7e444898a42424405e84b1017e0b4c8148049274e1224426c66901ce3d3402b82a7017e0674423d2592239200605e80bf05a64e22290c0e71e9a1484840815f1f9223c49de4521817a02fc16990290cd2039c7a68057054e4aec9cd8fe50a42495c1028377059a2462290c0bd017e0b4c8c49028896302fc039806f21163f94244939b2575122605e80bf05a640a47f282a726064202153c0bf017a039c7a6822705a640a411582a720290b4e03891b8854f089c05e80e71e9a08cc848905d0c8e4cb205fc0e71e9a0a9c814929d017e08ac2908049202902fe05f80e71e9a3eb402982d3211200b42448085107a21dc15390290962081c82e8377100242443188847092a0fb2423c0bf01ce3d347d6805305a642240168489010a20fc89c929d06820d849b64801854e40a40738f4d1f5a014c1699089005a1224042883d10ee12c4103837720ba02fc41f9139253a48dc132901507de18fc1a081da896302fc0738f4d1f5a014c1699089005a1224042883f22724a7415390290c0219748489237202a076c1a084b107de099482e44b181ce3d341699089005a3eb40298489010a20fc89c80bf054e40a432e90910cae20f443b80bd06ee0804166905d0e8a09942588696817f420440080e71e9a3eb402982d3211200b42448085107a45fc41f8847253a0a9c8148179030a3e3c04b80bf0a26423c05e8545252920060738f4d1f5a014c1699089005a1224042883f22724a744008049202a18fc9aa81da9003039c7a6929d02b2036c7f244899f5a039c7a680fd211e17fc0738f4d1f5a417407c8f8f253a06140738f4d02ca4dbc0df42d3a53a012c2908488859f18cc015865d00a620fc41e913910ee236c0ed853d040e0cb421682cf05a614b64518889053d148694e82a72052039c7a6822b045e08cc80a9081274e4242244c4891f1e3eb40738f4d0a5a4244484908f01fa1482296c4891f1e4a7402582a72052039c7a68fad00a619fc296852101fa417484781850a4e458406b8019051a0acc80a802b11b64dc4138812507ca4f32290c52109123e3c94e804b01ce3d347d68053010a056c0b2802b1fca42049df90148a5b12247c7929d009618ac319862f202a425c1b481f50986033c09445218a5a4244290905d26464d82296c83d22fe4a7402582a72052191496f884d2115148690288ef107a21dc2448f8f253a012c153902901ce3d347d68053017a3bdc32e853d0d0a0b343e487c30e52420484b864f251a130c30c861f0a5a1484393880122e5122624490910f924204153902901ce3d347d680530912424432e8233258a20f443b820706ee41749e4929ca79b) (q (ReplayFast.packedGroup 6 0x256c01184a51d0a266c74685350a26299a4cdcdc102ee05d4027895b004612947428033094e3a243108743095a190420d84090e9e266c1608e3f0dde18fc2859181117645fc4e78d9b02ca39fc34b825325be397a4e7c17502e205dc2788961139602cc49f499b933613c46cd869704be059473f499b8d32097c1308e7f02ca366a4adcdc1039238fc018840908360b0431181cb009e1d0c256864112b6089c4e786930dde142c5708e8d22fa50ac2778e891b3601644cd80ff107a0212570c1c91c7e13ac2728e851d1218fc4cd88bb2301273e32089cf0e9e1a524e7c1c90812106c16086230c821d3437784c122f9256e027895b1b36273c9588e88939f256c6cd8dc1039238fc018804f0e8612b4320899b1176273c74293ab242a3a3474e84f12401273e27784c09337072c98e8e5e92b737040e48e3f0396397c204841b058205c411589319336256c05989308e8705d40bb9266809f12b43208dc1083610240278227139e366c570874f0e8634cc30b86ef05820124a164d338e9e4cd23a1c74f0c821d0c2b586988e87106c208866b0ce219bc74c8e5f06063a2402b87431382377c04b82d525552b860278227095a2b84599c64124dd2b862e485bf0cd619bc2aa49cf809e089ca1a84ad1d0a00fc71f863f0812106c1608dc102e22b84746917d0a26273c5ac80b316052b8632085bf0b8a1d3c27886990cde19b42ca8d32809f50d47428025095a19042e4841b081216dc570873b0d4a19ac0278d9b007e00f41608e3f1c021bbc31f850b0a6a460427888c30d3220cc13493871cfd013e570866b095a1904006800f0d4a18a439d94351d0a370402785451d122ccc0b092f51c012cce02c883f107a44248bf925d24863a743b38ea0809f01f47428dc11d1a45f428993a90dde013c0f08c0895c350d47428dc115c2366c5998e8d285a4ea607f802502e6012471f93ab1186210c042816502b6015c73f8e2127a6397a599d4351d0a2b846cd8025095a370420d84090e9e2ccc02482c11c7e18fc97a883f221249748c08e9d0a161f9c37852f582ea16fc2e28173258a377c0b2815b0a8e39fc7108f65223a0e8c2ca4b33a8662b8625686411b82106c204803f05822b843a784f1166619c497a4b339d32106c0b884111cbe0c0c4e08ddf05aa30b459980b315b52b86a1a8e85007a00fc6e08e8d22fa144c6048e3f1c02106c2048411082e05dc0b9825504d20c0c73f836b01ee0d0c6ef80fb15c11d0e0bb817301f24ea2256c743095a3a14a1ac04b1c0201040b08d9a895b370474a8743095a0a5c71f803f009250ce6cd942d82c238029e3c15f1cfd12b62db85c9095a14ec6e08e950a32102420d82c718b5273e71f8171164e009401e8e01023e077443988c12301259628c918091fb232c47e474392ca1d0a4e0c17702e603da3a1c7430812106c16385c902ea10442db817702e63a546e08e991c7e273c14b853b094a008c0e583031cbe270416a93a981ee377a3a1c40908360b1c2e481750b6e05dc74a8dc112ca38fc14b89cf0a7214ec25280230396185472f8743044e4f1c0ec8e8910de19a40328877040a05cc4bc85491bbe038c49947438396397c30e8615133608b474887432751273e71f829702ea05dca1685150a323a3474284a50046072c30a8e5f097e13b42758d9b04de08ac4cd49659b823a54204841b058e17240ba81710b6e05dc0e4913d004614ec7428519139e25940598944a86305d40bb81f10392184c011542f88aa1202a16c17502ee27344e78022a78f17242db942b278e12faa15c4e309c209ba4e0c17502ee27044df8022859719f403c82ca83df0d8c0f7542981760602a13c6cd0db218a2986c573099a03d4986542588a20e24240889f11611aa63ec86a90b95508e0e681cb0601508609e81430045507e1b49402a83b0a1c183541b894a12a429954198efe1e0431454178106041aa0ac6190c1a1e22a09c5010b7614caa08c191276a14da2ddc64f276a13041fcc0cb03210a8e2e085bb0b310a7615183f90539501e18a9406a81f42ac432846327c2066c37b80dd0abd22f62f688bd0abd50362b79280a81710cc0598180a81311a423b8822a4fb140429d473f8e7e49f2a03c20b0609501621393c2a80719440fa54018bda13642af43098e4a0c16184840f06094ffe33f8274a7fb4fd413553fb84160ee29fcc20b27ef48b418153f58c8e07d29f9c47f21461fda9f8c30704960c2a9f7c77d1a713f2681b8fc91fdd4fb637b81f708ce0c0a9f5c67b043d4fa613c90ca822f161408b53e780e208729f2d2ad0ab14f8e37f93e188c6178c3fc53dfa0661f9c81b53dd8a12029a9edc0a905314f6632681f0a4b3046492c52238c32488a9ebc5cf0fc54f5635f8d30a7a70e7c03a911c8a7b1dbc29e512b81ba44aa9e8c2dd279f21b444a509f8dfe1fd2447c7fd0769060e447909f03054f3693d8558a793194432687eea78709e414f53bf8d8a173c3f253bd80fa09c246cc5cf11b14ede1068022a75b136c2ac53a78dee1fe29cfc21523b94e6e3cf87a5272b1b6c3678628a71f115c3fb509792461cd42d3909712014e360ef836aa7171bfc3fc53898d0640c29b8c64b09814dbe86c87e0a6db1e3c09883b8a6cb08441d953618bc640529aec47f26ab42fc3f15323913e21a298ac22b20394b2632681f2a577) (ReplayFast.packedGroup 6 0xb3e0728092857717242df92852482157a0b4c03b011d039620d840902e205dc1308267009e0b0c01d80d0817b17242df85610576155c30080bd1bae011c07284e32609039605e8dd70c02011c25282bb1bde03947298d8502d236b401580fd00a63a5430484bf105639c404293a3059e3bbc7728745201520ae0ba8177039601e40114609857616fc2e485610aad12fe11382bb01ca394c2b085c90b7e08ac74a8e7100f212fa300c5610b6e17242998ec1057637bc0728e53017a375c20d84090b7e04e48d9828d0586001c01d8dad01fa014c1ae8227045639c425fd1bb0ab50d7631f803910e245ea15dc0e51ca602f46eb85610b9216dc0bb81731d2a04e4146835d00e60aec07b8ec10a660b3417882e9007218fc8d98eef1ce200ec3318dad0456015c1bad31d22f50d7674a80e51ca6158419180671b5a01c4738822b1d9e158474a832300de38c40b881732606483475743238b9216fc0bb817301ee0bc42aa42bb817a375c02384a50ac23a5409c80e51ca605d40bb817300e603dc011874305e20ba4188830d1dde39c41ae8ee5045a1cbc4da4201858604e62e481710b6e05dc06b80d1025b011c29940e5817a375c022817102ee3a5415980d0817b158405480bd1bde04b40728e7100e212b4121813881cb03946d68201045e3abc74a82a7892a5112100c12d01ca36b407f80bd1bde15842e485b7015214e40ba817704023b9415384ad227a096c9b38ec0854f009c02b8085107a45fc03991a71d9d08060728dad01fe009c02b8085107a45fc41f9109025a02f46f7817502ee19749298ec1227a01cc8d28ece825b03946d6802701fe02f46c281691ca604b477282390c6608047388057278a0c8c0424201817a37bc054817702e601c425682e901ed04e617480712376513a096c0bd1bde02a40968e71250a01c4027412d9ca604b4760841b0152102416480e51b5a08ac0728dad00ae009c07f85610b9216dc054853902e2021441e917f15ee138496f8ece825b03946d6802701fe02f46f793ab1d2a230c94288431ce2015c115808481cb02f46f785610b9216dc05485390b7e019ca2984ad05e20ba47778e710aaa129c0728ec10a2604b472982011dca099c95881391a550806331872f045a4ba209cc4e901123b941168c08825b05d40bb941e817b02f46d680dd0ac217242db80a90a72106c0ba84090b7e05dc2ab84a700da039476085130272293c0968023007e0b2209cc5610b9216dc0548539017a36b42df80dd0aae0394760851301f613a497c8ee4825b15842e485b7015214e407d817115ed039603680412866138c30a84be817b03742b085c9015216fc05e80e5009e01e42ab40e581ba15842e485bf0ab6039475780bd004e05d40b88139044e090c12792c51ca63b9441f8633221244e40ed93ab22e20d047608e13009604b209cd1bb00ea056471840e5817a03742b085c90b7e156c12580dd0ac217242df82eb272e155a05ec02700a603ec04b85610b9216dc05485391ce2070c1008e31017a08bca2a822b1d5e3a5472992370c8e384c09c8109000a12744928ec0817b4b148ce809701f6014c738884b1dde080471881c3004e15842e485b7015214e42088417258a20fc41e9109227245fc07292df1d9e3a5433a80bd040e0dd43048ee510561d1408486011c263abc1d982a71ca6096c1ae8bf10a263b02153c5610b9216dc05485392756238c76082a700964e6205ec2cd004e15842e485b7015214e41bb8379070e3abc05e86011dca494c76089251ca60aec39492268c0319d43a2826506ba1a5c760862b25d90806738802700a60804962883f107a44248bf92df1d9e180443b820706ee21ea300c6010cba199c7728ef724f613849768ec090f720f48bf817502e64b7c76780770291212e16a866310f5080673880dd0ac217242df822728aa08ac74a8e530c8e4cb42ad4139844e0b549968eee81cb070c4258877040a080407286090272209a15dc22b0cba0aeaa2cc86d28af178c0cd54559ce208cc772545382ee05cc03380f6a8a318b41198684a89f17242df93970aa951362e984370fc5512e8578480a72f01e49cb54498c6608e49e25447911a22caa22c171288705cc0da54419cbe08cc748543f80da155aa1ec5e326c242b48b6543b82e205cc2ff81baa87305c40b981b69bfb17fc2ab4d3382ae37f2292c04f00a2106c20481710b7e10442e281731b8234cc6ef80f901f6366c746806900d601b47108e5f06023a242cb81c30cd206dca1c8b19016602d45c58bbb058e14948975439893e025c07191a5166a231c09980ad105550de72f8e210822105c0b98e7f07660de45d080e3190934ce033806f1a6550d62538554a86705d40bb84a50082008a57bcaf7156602ec567541f839200fc01153d3883610440bb817301ee154c18141b982e205cc0dc53a984921a5a848c5e321214c7646f8204a5eb0124a0f473f8c96149439f52ab87460522937c17502e20124093526786d204b28edc6a5233d013e0278e9123b61f2473f52438bfe06da8edc04f1d2205d40b991db02920e8c3de8ea0a3b73884921899b23b5490e7108d33007a476e0ab8e009a6738840ad8d9a95c318c43198e85009a38fa4e7c227047608e473f93911c7d266e0ba8171024d256e0ba81770c4a476a027cdc10b9205d42db8177009e))) (q (ReplayFast.packedGroup 6 0x38ea421ceab0466398a34ccd97045a364a304c23b045e39b2293c2370476364a25fcda9046a393a1bac64d057a07c2072c0e500d2089c0b8817325c212fc02740e581ca0dd225fc49b03690dd6293860906ea16fc2e288430d3213a42cb84bf02ee05d403581cb14f6008a25fc15d097d1a6611383750c12210c32085c90b7e4bfc047806700da212c34c8e5e909712fc2df85c50b2e0dd420b84110766106c1bc884b0602377ca1b8aea909719042e485bf0d3324142af44bf844e38741148e21097e3862304c3750d3218244214699800e00ec027867111f5182601f860902ba3862304c2291a663872293c3750a4e182434c88439c4a055c7014699807e08dc0b18df88c1338b470781551d55149e1ba82270a4e3aac74884bf1c9e08a49368e6c8a4f0dd411386090a4e397c1188e7e8a4f01ac293460986ea089c25f8609046e08b49368e628c13390c118926d1c75180629491b286eb0dd4153860100d23882300c2a7044e149e952804e897f00fc0b444b38ea21904377437586ea00ec0039445092a013a1bac375218e12b62e485bf00ce50fa1bac2270126022c27884e700a2019c035899b1a660dd4326816903e20af425681571c1d12b60e1865d1bbe37047448e4b1c010dd60ab8e0f045a37e20b4c2b527b1039601e899a817b039405e8edb02d236b42738ecf09e23b9432d817502e60dd445d917f26a21ef47188ef70f9201a49558eae86eb12fc76083751ca618fc1aec0392599093e01e812682d305a4072807d095a12fc27c8ecf00b23b041ba8e5300721a642598ac524a202141ae8e711dee20fc14680751fd644241278601009d12ce072807d095a12fc27c86091bde01bc25985268c1303e43048dd68d330dd4729822b046a39c492a8eae8c13491442144b3895a3b3c02c83751ca64a14738822b0cd212ca293c37501ca02f476d841b081205c4161804f0ad6035a256c17102e60584709815b02ca38c475781b500ee491424a84ac86eb0dd401f8dad0092210a1bac0e5017a3b6c2938ee509e236b4304923706e9182607285271dca02f476d84f11095149e29387c31de5149e2938dad012a3abc30481631c2518260ba817124cd149e0e4817502ee149c76784a7004601dc0b4452781ca01f433f84bf098a13e225fc5271c26012c25f8527817a3b6c07284ed02c236b225fc99b1c2505a60ad8e3081cb3a540b980e500a216fc2e281691b5a019c035806d00d237bc7388ecf1c62165c334935115f62ec446680e311024c920b4c16906eb05947574169817a0dd476d411d8c8e1d7412d869881cb05a46eb80e51dca12b425f8ec10a4e18246f780970c6200cc24e85b70b9214ec20d840902e221ec6d680f915ee2acc49e82c9009207a47098adf023a4b3402992ea90f7149c25f85b70b9205a429d8dd7083610240b8803f059221c65a78d2b01763142304c0bd1db605dc0b9854901ee151c77782e91d9e19647388065096608cc1168dad007e394a293c169095a039477280bd1db605dc0b985270a8e03dc76782e90cb639c403284b3044e08cc0478dac8a4f37bc0b48dd702ea05dc49f80f9011a36b225fc5271b5a12fc046452781ca3b940bb8175227a394c25284bf0046072c738822d0cba05a425680bd1db6015c2938def0a8e12cc767452782ee05d425f81691bae03e449f44bf82d2375c0bb8175227a394c05e8edb008236b42938ecf0a8e12fa293c0e51dca08e40b48dd7095a196c02c84b3097f37bc07c8af8896705dc0b980f7059a0ba48d291f11ce105a60728ee5017a3b6c2938ec102d2009401d80451b5a394c11c84b3017a3b6c2938ec1118620cc25f8eaf1d2a0dd624a943a82d3039477280bd1db605a476785451dde196425385271d8218c40ba817102ee034441580230a8e0a3473881c91bde394c02e82d5007208b41ba42bb91be45ea0b4c0e51dca02f476d85271d8218c40b8817705761824285887101a20a341598e53007242ec461883322f6089c11c81691b5921c601d8043109736b4421c1611c25182632d80bd1db6149c760863102e205dc06980d7004a00ec022828d1b5a394c02c8239118a45ea293c0470a4e46ca15dc0bd1db60b3c2938ec10a16039477282bb108236b215dc6310cb600b415d9180859f106c204817102ee034c06b804505850aee02c922881cb0b3c15d8dad01ca05a215dc0bd1db60b3c4848ec102e600b430482bb1ce2015c421884b1d9e19a496f8b7f235a23344408205059a038c8e58dee909739c442180bd1db6106c0ba84090822105c0bb84a70a8e15143378def1dde0c2c16a899d0046011402192011ca6384c779837306922f6a421c22b1d2a394c02282b328610aee30480bd1db60b3c20d84090822105c33882210576129c894882b0eba011402186991ca6384c3218ef306e60d2465d42bb85763a52304c2cf1d2a089c05e8edb12123b04016817102e6096c1328e531d5e12fc43988c10c020c640af8e13008646cc2b681ba8c0302f476d89091d8200b40b880d70a1642ea25fc63f02e205dc8bd9387051a4ebc70942cf817a3b6c6eb84ad097e3b3c2a385451bde3bbc04b82cf1b5a03e40298601044e093c4258e708c0302f476d93b1095912fe05e8edb095a1d746eb817702e6131415d8e7100ca19a496f88cd1102210c9ce8205059a03dc6f792c51b5a) (q (ReplayFast.packedGroup 6 0x5be088931e813305bc04c427f838a09fa738c3e1249938b61868e2c9c3b10cc70e4e138bc6384a701c5e71c0534ce21b8d3297b717545ed4e6d807242ea25fc673097d07be32881ee9cc700dc90a4e5f80d2476272bc435277d394e32391409c9f10ac8604e4d8f7a42126fcc5f51bf1266e326899a927b193c49e482b894e20aa725c04d26bd18ee130863a9c8f13bc9874e4380f245aa71dc04d23cd38c623188652156178c70981990f1e04c42cc4e2d88ea1c84712c20f21e538860c893b524f938762e894289c3317fc2bf4e1388c61fda707c4370ba6216c48b817f24b242f2703c20b23b9380e280856d0ab53806213847c8b7712ec2ee85ba949f17445274df988e603d40d54def8aaa172c33c858b09b9377e97985349baf019c1824db79b6e18a43eb83372189370619a8d8c9b6f083c38890f29b670f7c2424dad828a4c4a6d4d0ab0ff21fd42d583811145367e28085db21be1ba48808539058a193c02688f4920711744814d9788da3ca26c9c415080a077c1614d8d86060c1c04d91689b0b110482e836c9a67174c0c04bdb8a0215b429c4afb8ac6040a575c13703292b860c08adf90c624843f14ac980e2471a4e7c9cf0ab52b16025937094f715bc9104a4f816a06024e7d1cb00e615524e0c36b136b04848d8499d88ee4bc24cdc045057a07d228fc51f0a56172a49fc64923b50e4632d802d0c6248a4966438f87220fec1c7493d8096130a484c0692285230e7cb8f9b04563c22293c17502ee149a419c649242d18060328e4c895b095c1b740e5a246081205ec56b0f1900a60148d9b121202f40728601009d0396256890901ca02f42df85c500da021c034859715921494300d1b30a5e1802256c5bf0b8a12b4027852500da01a42cb8afa8c0302f44618832895b2424256808c882318fc20844ad921202f430084ac9213001c01d804e920b019c2ab441180721042419ce3f1d0a00e441948fb807218fc8bd48ef8dc2034a462c4d10d29230e0b88177057a034241ec017235120ce07280bd02e205dc06980d10a160a3415e8e3f0c7e10468c0910322f500a6014899b285900a6003804f0086380401480bd082249cc9e3441191863a2400380250052039405e88331cbe3a342088e99274623ba208c66f000e013c20d8411107a154c18048c3800e013c0218e01017a00a4072805902be39fc9398e5f118619ac41e82cd1189230e72f8e99118643c46ef48c58cd2493a461c41b08220c0c4e0483d801a003c32086a50e7618a441e86eb019a1bb2419c66f0c821d3c2728694805300a474845278392011401140518c96011c9a54029805201447468527008650b2293c601017900a602885270052231402388c301ca3a1457088331bbe014c04292e5107d20ce07280bd02e220ca461c0e5017a05c407e8e851bbe20ce2a98e990cb21cbc96888eb221244e4461883301ad23be9e98dde918b014401488c5017a05c40bb80d11066440c46148c5a3660142014c527094e014403e80bd004a00b4015802910564d347238e070c9a0dd415e81f506c209ca293c0510a4e3a22461c50b0a5e45d4742483381ca02f414682bd11b638fa293c059017a05c40bb852701ca02f40b88177118a034c068850b0a5e0a3415e8e8522ea38fc461883311b5231632d80e502e2011471f88c5008e3a14570865b2469231606b828d118a236a293c025005a00ac7428e3f0a5e0af406c405180a2149c744483d897e105c2e287e70ee5149e7488527004e3702293c65b0a4a03948d644bf8d4a1ff439e872680a3013c039807900a2039425f85451d32397c6ef90071b8112fe208804f00e6106c03c830100ee005407280bd1cbe377c7488dc11c423a3432e802727464b1474c883f107a48143528675221221dc4779253241e3a1475088e71d3a18bc3428729235d039605e8227097e149c0729441120a0dd40278079044e149c072890506ea013ca20807111f5241674882391c7d23ee07285c90b7e23ec2af40e581ca366a47dc527044e510433b8843212a149c1138e211d2208e471f864d06ea013c00389cf02a63802421ce91047639fa293d28b2522104433885bf0cd6201429382270c820dd4027800703e603946cd884306c619bc9bd874d0d3a1264411881d21be24942ff84f49087397c1178e7e86eb01141ba452781ca149c33892908a4f397c71f822b1b3512fe05e8527097d1e1e3f38751892e2072293c8430b7e242433785270dee17242aa88fb0f0e03943a8884b082216fc42185270dee201448249098ea2190411386968f0f089c3c349058bfe125c41147878c820ad40b4887b008a1d443c386170dde45f42b5869c8f0f19043c348438ea2190411392a88a4f089c99b88fb0a4e19041138e7510863bfc11782b51d6607bc3dc8efa91f7089c320875111c719c434b48df80ee165243dc04d02d1149e3a885270c82089c34b86192495149e07287510c82089c9548db31b6d12fe05e82a701ca237c29384bf10f5149e6cf85271b51237e072822702d2012446f8d9f02c6363246fc8df02ca3aaa46fc23b02c2380a304c6091b52365c1188d9e9097237c6c98d970452367a421ce750456395a34cc84b0d3236a2304c6091085237e46f8235045e38ea46fce630456390a43dceab0472390a25fc23b097d212e4258e6d0456393a425c2330472) (ReplayFast.packedGroup 6 0x444638981bd08e20ccc3ea81730bee48143d287a70f3e15cc94a9111037e15cc94a817308864394636926d0a0250342ee94270a6603c407585cb096a12dc0118783021e0dba888c5730f4a11c419987d5088243942109111050a172434681eb0ec20dac9c5831b11ce13f4a1484f2a86b1e0c1b75105a20a1b22a19c1210246008a9a6c8251ada11d438a85f3269a4ad22c5c1710be614042ee858b0aa94d360de934d01ea50349555431a15e0652a16d0db090550a626892aea83f42bc24154118d1a1d829ecd0af03354f4e220841506ae0b029e3c0e303294f06220836d06de07ac0c490d10c514efe0718bcea7631af481953af81d6008a488d1c512224eae038899ca73b077c1368275010e24423a5c74b122201d40d5526f86de0db49378420a73333d464c939918194e6e13b8420a73307e41e39016a7271054203841b25d94e2e20a840706d903a60748022a70f03bc106830aa6ff0cdc3b9536786da0dbc02481f0953f27644ed8628953b2a7454f8628a6bf1af462f535988ea48149a6c28101ea37e488d934b9fd60c2a9a2c5070d5d4c7e19a8022a607110486290e5066e18a209cc1391a313bfe3c191e69baf0b5c1bf819495bf01ac6eb46cd886a174c56f8f648a471d9c95a41399ada333c412816f02721d542918eff0d9a1b6438981bf0d6200a40de87d50bee11dc90291a90f463582978c5dd032146a622185dd21ca434431483370eda108498f85ca8a473bfc3aa874d0a4515e61ba83728a4715e438a86d90a4606fa2e4c7a52351148e358802908ea1f5422185dd0b920f940de85f721a222d497881910a4614bc2c584f2a5e3110c8728353024604842109171850e008a45ac20d01de0c122e4c0290faa0fc42e487ff21a24c922e4d24f22c50e5e41c88b4827310ac6b68ccf104a05bc1df85f30ae61c4c1cb8eff0a0204e42aa85c9063e0f94962847d115e216c8a585dd2605452e2f985010aaa133c26687d522d2172c4e78477100a1db43d845c98ec2138424285370a6622bc05485dd10b6172277fc3bf090a22bc48b8efea24717042aa4eff9a92236463243978e2615cc2f992950faa11d41cb940d0a0204e407a8555099e452c3ad82e322463bfc22181baa29714042b9901309c2452c29943978ae645c4389839725e20fc21cbc3bf0ae645c41cb92b50e2617cc94a90130d1a4c941f8532d860649a41835325888605c419992f2a63f140c282828aa63b19e427d530f88ee06f277fd0e51dfe10828afc0d52392457c0d5530398ca3d945b2458b8faa458c2e586790eda162c3d852f9850e0c2a2e4cd3316c904e62db85c9027214e2979c4750faa1e943cf92eca5e30ccc23a83bf0faa0e5c0b8844308420b8c0de85f703564a6c8b152eda1ca4d142104eff86aa0d4419b8eff0c514bae022937aa58b114c96252ab98ca49b68788d48a4d301c4944524ba1b612121cbc42b090a22bc42d839716ba3d9462f4397922e216c46c8a4f165905be1cb924b0eaa05bc0de51118e2617cc238939b100905be3a687130ae617cc5208a43088211dc402911127360fc40ef81bf24d226742ac84cd09a244dc0b7914306e549a607580f1238e49a2888c5f30e2611dc40287d524da4442925c39724964aac0de52e5a6460e3a955c7130be60c6c23b880507e21e9c690524b872e290452185730e261d8434686930d0e06f42f987d502e611dc9554397872e1b84925526984de02240118335024249a41b9524b8d6210ac1df8485115e245c92552c588a2321a936c4410d6200a487286db0d9e433487980ef1f3236dc0df818d21a1444623a9110a34f0cdc2104397a34e1c4c1cb81bc936b173c536465581c6066a1cbc5730be64a5418d842b077e05cc23b88050eb61214457891725364cf407887d524da110487283f1037e0ccc1cb879f0f4a10841428629136a19543ba83650fc217340c849b5850a110447384b9136a0dca958cef306e5469e38991a70d1a1a4c34387590be64a540de85f308821f540b9847721ca4aae90a8805050a18a43cf83f0a52b12a4a1a521588824852948c07512214a2ea25916ca4fb43448d8527383d244f404584f6a4db11041a89392a4cf1db4314525981ba04c499e525180ce2672927c5f703794936035821ca4971f8c920c5cf1a914336140844100524334160523587fe0b6290bc0a1051548561618351084148162fb8477100947c622085dd019e06441b082c4a3cf06141b951ad8e4218a28d4c79f0c51469e2b987609dcb1b14772519d850a4e828bec56b0a6d45ee22890d8a2e31c548b5c693062a1d828b4c56b2441450622380cf058d44a60718aeaa2471c6c9d050f188562364865892107fa431e41d8482a18311bc21050bb808a4dfa859c44103be0c6c6c98372a10f1aec2b190b3200d4216490883b1b6541762e08532a00f1aec9eb4f658ba6502a794c1850a713bfe25a86549df722e42e9891f28153bde1ee84849de710541644eef858a0b2414083269dcb02dc14f4edb85ba22444564ecf830a0daa760c70b0e1e18a2759c33326b13abe2f6855a9d57110418881eb05020b0a388c4cd0b351c3638687110c513a761e4847c9d331774a0847878eaa1e1a74ac65d28a116ee32785ba9d2311849c54ddf8a02377a746c42f210d3a2622092949d0b01bc7b24e7580ae4f0201bc0372599))))) (q (q (q (ReplayFast.packedGroup 6 0x2f84643953f81060f34796553baa762fcca9ec08307c23cb2a9dd52f182554dea8995312a5a01a4033953717c2321c5ca83cd026e3f52a9bd5371f3a54ec1f08bf2aa773e747c983791f3554e63cb9090aa6f51f4071952f174554d626695338bda1552a98d52d299f01a4a67552f83f20f3480b552d88824abc952808b03d20dac20a82c0a987077c220803d0076530a891c5ed224554ae2f887aeaa5307ac321836caa4f10842e380a6aa47019ca91808aaa4b19b43d65523801203daa8dd51b190d548669984870201547e436892d1c2554760fc951b9a0a2e8c684951988be5392a8bc3570841545644d8858aa27126ca8254bd888201a4a5e808aaa230edc33d822100e24cf2a87c1412a1304eca8481bea97b07a4a5e550d843a4f9ca85c075267954260b984412a0e46c401184210186171c0ce80a6aa0f11040f4812306d5541640f91111ad60d043f893d71a1d540e0908123235153b606494ecaa0303d418047fb8f1e1feaa7fc8dd288205dc014852500461ac406682ce9cff39fc7ce94fda2aa1082a7dce7f1f3a1084a7cc06f22dd538e140830121e6037437b94e328ad53dea728d7aa9eb002c0a754f380d64a22a78c281222a206aa77c7d7260553b6220818501864c7c1b55451a1aa030ca2854eb81c63e72980c36b260243526dbc01101a51b3e75586cf1b6d53a606d8df8a9cf09d4136806b238d539637f865529c742b49f054e184260ed29b2c14126c9148601c8520a9bf18fc29054dd8f1e1bdc3fa511188f64442a4dc4752935431e8638920a9b747f499054d986220a0488a4eab8db63aaaa6bc1bd222b11cc88a54d581920b02a69c145076d534609b838ca22344446b554c3a1aa10541b55111a9864442a67c067267953363c78131077944461a091111a6952c62f684710f4e52c2a65c7411e6553262f1916ca98f173c28a87e2a98b033c2ee9220a9871fc440f54c1a5c2165aa5fd2330b2d300e0418c029d3b114474e54bd807a0daaa5dc3dd07922fcaa5cc5f708ee1d2aa5bc33502160daaa5ac42b0fc152ce3d38804a9631c4c40253d18dfe4f42a57c5ab0fed52b65c68655186152ae0b88ecf0841445638b9114a953405c3cb93eb2071529e807817aa94b1e5c84f545d8dbe5172a2ad4550fe9528e2f68e42a69b4d3414c54a188823bcc1b5549f83be0c6c162549d8e42458aa4dc7210e364c0aa4cc5010a7645a49e55405a80a109c445946ca92f133c27a53ad8e46008c95f93aca92b0dac21081d104ee0a62a49c7ef28320a261449344a247448c2cb54919c02511ca024dd7899a13d22d4c86501c6375c2d4819aa85b50b4527548f8eea1f2aa46d2b5265a19ec181548b83ca0daaa44c1e506e1521e22290330fde50643909035240a1cac3369030a90b11d439083030cf64812488c4750bee434431480e90e420c2a3a5c9110e964812a41c7e706e152062f9940ca8ff10a4527547d97c2038c5c2547b899a15629b0d3611885370620684151b8151e62ac92ad061551de38a856f0b1551d67099473a15a06627a6ce131e9a0662a35c5f50e2e51aaa38c5b10b8214eaa37c1d106e151b64578482a8d703d4a065469839e4c7a895d3e12256515a831c51920c5519e0548ae0a6b31c949ac54658fb20a142104dd782da21944488dd71145518e2f6940ca6c34d845c646558bc619526d4cda905b151861cb8104811f019c04753bfa77e3292978c0cf25e14f6e220842106d607a48d853af88861f3c445882f1dca0cac67a836b0bba07449ed8190a35303c49d743c7913622440fc83c72351517e033826a9bdf15bca06850101e237baa2ec31b1b25516e19588a2a8ab0ffc168838aa8a7117c0cd544f922e1f8a95fc0f3257d51060ba8335218903be2e98437263a05fa074c0ef01d150463d383b6a7af444468c43f982460fe29cecf9d27ce405a9a6c1d106d54c7648f90bca4e75014920c88d10bd46a68dc83ff05ad444688881bca297472c00391c8a2234d346b68ccf0272209488881bf0e2648142b984770bee05cc3ea84432296490421092730cf213348d487b0a4e742642ac80eb051549061ef847702e61f5422190e5258a10ac24088ad0bee1c4c90289110ae64a543e7832b066e0cd492087b1193e1a1c26794410ab20c7c07880eb263a008c936c08904e1490626685550a024aaa8a5c443258a10ac1ef8481115e245c45684770bee1c4c90289110ae64a540b987cf0faa49b4210914b0c32183434384cf0aaa140492082a5287549062158761273a4e6435893d6a2971f542218421050a4394962842b090222bc48b8573229648e415282a906da1dd447387e10a6e49028a5c28508861c4c2b992730ece0dbc1b682ad055640bc8198f6f0a2a06248a58d48a4e74e54a088628a4db11dc0b987d50886439438992050bee15cc94a8415066a513c18d87550eb649b4267855901e203ac011927301920b22936c335066e10542b992950f62133484c85590c5203c4075926d28a30324011544f865611dc0b987d521ca0f7c2fb8713240a2444962944f0f46510464f544f866e10542b992950f624e5426682c3213207ac31451a98c22187c8d492aaa63b096498e5441a06a39f480b82d1114550fe54f862904f227d2a1dc78306d950de3c193c09d9f11041558ecea8530b243aa82c0a4db110436d81eb0591) (ReplayFast.packedGroup 6 0x51d20bec0b502f9430e21b8a4e8d9f1bdc9f0416f82de1b3c235930e9d5710dc8614d9b8232059a5d4c4cf0ab11b3e367881e948732a464389c1a87a2e524b7d395268a18a2367c48f02df05bc36781bc82df44fc7558ba922221b3c5208a4302de0a042208173278219dc6cd896f1bf218440f5909500ea06fc16182c1138224fc8f353c182de3aac889513fa22235ac0b786cf17523aac9f381bd0faa29045218173227e431410689c127822d2a9f3c6cf037a3aac0b78281222a1b3c4104f4f8e4a0c2a5d4d1110d9e05bc75590f31e9e2ea439290111a493d3e0b78eab1e9d49a623185e328e64f828ecc0f506153aae367816f062220926cdc7d91b351b3e24c86ce9b371a9490a46cfa3b2072c0b7830f050211043678d9b03be082c86a820d058606dca7680cf0c26188451489910dd6203ca1e8aa69b371b3c0b7830f23b2072c0db92d702e249a410a821711ba1f5440d8eab27ce366a934c16f0d9e0c3c8ec92d7050249a4a9e92509b3753fc3eb87d90c51210e4218d9aa31f2f3c5d18683231d49a639292b50cf64cb288cc185058125bea77919e8d9f11040b7830f23b2072c1408d6b02e606b493481df27820b0c4b786cf2232206a9f3c9b301060f846d0526982de0c3c8ec94f1227f05cc14087d5290a237489f926900ea2672928c8ef184d47660b7830f23b243ca918c007002211040f582c305821b9c06951d98e4a1c5c40d501188c6538a7c9c33307653d3e14095009e1316c40c848ef970a50f45f9421d80d249420b7d11111de087440f8d6b104a05bc6874ae1830a42ca4e0c415066a5142477c499043920ce21b85d315c114c61568420843f23bc160421daa264444220853114862904419821d03be087c199821106d606fc09189c0843f14c40de91110a62544c419821d03be3d3c784421da5ae08740de94b70666290452182210cf654241db421d99162fec10f821d27ce19c403a859101c64cf45d44833a22214c44198ce5037a0ccc1d98a411486543a419c5312a2620cc0ef826b037a3d3ea6191111482290c0df94cf1383077c22089c0906744442988c8b2a2654bc5fd47ffa3524cf2298d513088214c43ff81df1e9e20cc199821106d606dca8381850242435454091b09067077c220910d1f2609d4338912100e206dc0b888331d120daca659465030a0b143a686eb2462206c2f9856b23b120ce0ef8f9304ea06dc20a8d9321aa1d34067818510660dc27c9c1df0396110403594c32242186c0db89c1a9da435420a89c09e9f35aca8987ff278206b45b24f0984ea19c4a5b91208fff14c4a899397286e4b5c4b683330ffe19c4a65822100e2542a489cf091e9e03fc7cf47ffa86e544c29892d7202206dc96b896d0666244c03a83b72a7a1ffa489c1b708824b5c4b683332a0e05c49cb82210c3619ec33b83b712264e74a55842122aa46c409081910b5e16cc2af4913826206dc0b881f728fa2e1422f819510d6224c4898de327360b5a489cb85044219dc0db8171272e4554489916f084217b48f587530faa308ca8c8c2692db07dc10f93eb043a4f9c338807512da2f846438b9501060f3409b8f1692db3e4c4b680e32a7e2e8aa86d4cb0d2d542e34b94fb8eb21d042ac54cb888254a22c8cf090b223e729cecd9d1d0608ec7494f9397e651f47c9939d06fa3ea2a5bc0712a153cc67848f0501f63cc2a1bc5312a1a0ccca888531088254341998173272e01d40ce81a10276088430c861b0c1a19dca1b8421236207a4a1d54678a02157aa1bc5c70abd4b5e035952c9f43020c796496d9e124e742c8c23b1f4114c622095131ad616440ef826b04da4b5c0db8173278225bc4b68b370a620ccc1da8e8928ca19b43b386430c514f060ef8441086e4f04744836b0eea046485e891f21854f062e98437082a364c86a86b128cd4b5ea6181df08824f04744836b0c86061409090d5058a1e0c0e682830e9a186431292d6a783530c0e78415066a364c86a86410e9a033c06186eb0c42185c96bc023010e1a523eec069029114c6a89859103be09aca61826d088206b496b85311d120dac91d86430eea11040b995130a6219fc03e81df1ad60234349881b0faa17dc4ce84210f06037413b87670ed2201437b854f0b9617343ee86b1058a02a4a908b648fbb1f7448a891d112220dc16e873308b23412298c173039e105420c83351b2643543a6881b0bee2674033809b236a008c29890d0a5af544c0ef826b298609b42208069033a068404684f109d21a4434992d701b60daa96bcd9323b3155c3c692d68b23544ca9b8333076652f42c89011aa7a2f822c8d53706660ecca5e83b50882544caa381b70ffe4764a55859100de051ca1b90111e5a53ec07c8f6ea023552c9e09010a86f3c947cd80f91ed14f0611782312996552a8ecd5491d051646220833302e25194a8390e5084247643d087a9027e16448d88613286d4766220814b23b252dc1b781eb22151ffe220833302e251943c789b3136251f45c29091184e1f542e487a50f3e1ffca5581eb2a764f02aa5c22f1e120b5479b55499cc208bc6ce554786660ecc0b9819d028a52f460d833308820f847968e83202e3e7411580f908423fbc1558f6eaa7719241625537aa2654dca9d5545826e0f447ce89191fa9550e8c286972a8319b4402516fa2de472c163553baa76)) (q (ReplayFast.packedGroup 6 0xec6db40bf817e00840b787d328724c9c0b78021037e177c0de9439017e1f4c220821b064e1b7c3f783f106ca0d5423792390321086e0b78021037e177c0de9439017e1f4c220821b0dca1b7c36983f1066611bc21090e50a621f9c41183730bee048c09090d1044217248d893ab07790a963048ff7262a3cca10dc02102de069c0df85df037a50e405f87d308821fbc8f883690eea1e041b1835501920fc4161822118260efc24288b1106a22cc442885308de130c152867f078e4e5c806821b0b36244627c8d3c878f19fc1e386098c1208cc11c8fe6878f02a403e8093254a01b4083856109e50a963e5878f077a07dc11ec083047d08860d08141027649f210dd321254a01ac1de41a78042346205fc23d004205bc3e98441287206fc0de85df034e439405f8281062251048628337104617dc868821b0fde1b9436982b5293618a41b892050cf6048c488421b8fa6177c2fb90d1218a5104140844121ca1e041ad949b0322481406480e92696267205fc16f0fa61104a1c81a721ca00840df85df037a08f419386df0fde1dfc3c083c7066602fc15294652a0e0a0c090821b002e186c868822103423e4a10dd4190046086c0a08f92878f05bc010823d064e201c0d381bd1a3252ec9628cf7182612144568c9d1ada07e444d8797078e49641c741a782de00840df85df037a50e411e87d30882103c23784730346069c19390d10dbe1fbc3a4915b0efe1e0452b89f51825295e5138d2519fd27d60b78021037e177c220823d037a11cc19386df08de11dc0d1840d2a0e1d248ad89f529761fbc3c0877f0eb61f4ca1c81a721a2103c64e8d6d03f21e5ca068f410986072400a8a5709fa4a94a144f4192de15648868679204d34964b784d70ab127d65fd8ce5191634941f0808303f21e5c4fa808b153b01b42ac49f59e824fac793459180ce01ac180423d847a00840b787d308822a74a1c81bf037a431487285df0b220d6c1ac819113ea36162fa90d093eb1f4c2ef89f50da60a047d2944101d253b4a0c821906012a7611e8021259508f611e802102de1f4ca1c81bf0bbe16443f389f588820da4a5588ef882a0d64161436988820b141b481908b23177c3e984410fde23bc20a859122320dc22c8c44106ae1642477c44108420ab41b6423d80424ccc2078021037a08f4a0445b781f23cb211ec02102de06fc22086df11de0b0c163914107be07440f580a9206616dc8158c13090a22cc44289f503ee020c11e49f5890a22cc42990172732144481781070eb208cc81848ef97f6339464581f9100e34941e794a88b230af40c8402182de11042c8831907d2077c010846705024a6486a82c3066e1b9437487e706e248443028307060200748ed4021888205bc2c8831907d2077c40a87d311de202c01083331d120dac94c877f0f021fa43f3841b039a0a1416292451f260edc1098629153a1eac4fa8aa721a211842f894e5132100860b784410b220c641f488ef03be1f4ca1c90e500421b9436986e90fce3a249c58371066e43540218605002200743148f79238e19c482b402182de1f4c220859111de0c641f4943921ca202c0ef88151b260b0c6c282c506d651943bf87811d9e010c0938021002618a47bc924d238e19c487c8c871a12341437f903520c21efc82950f99ad20f4481a90330e5640c27bcc26d04d61a2c04648ef83be0fa418c8441081a103c23493008b2312642c8474388b25292298c44106a214c2304cf1d045a3c922dbc4c3124a011c160459182de1f4c220859108ce202ca1c90c521ca237419585b7184e2fcc3cb83d108ba23bc7bc86f70fea24a444f838d026237e22dbc16f08821644233830f1016205414087d30b6e073c19b86090e8606b47bc82fd0cee4a2400b8075246206ac8ed85af21f20b0a7bcc44108ce0c3c3e99441050204bc996861b1ef11d0e2c88467061e05bc2208815101618243e985b7066e073ca208281036e177c7d287430cee4a2400b90f905861b948ed50f9866e11040f5835923b61fba7d2c44103d25352304c281060203d43044f7981d207a416082c3019a4844a414743861e0a04233812f265a186c95f4609850243cc3048743231e40449c48d7c8e8711048c2933703d60b0a304c60920220f3c5d14609879e34222dbd4410502110421080290a4a1ac416782c3019a07240f585b70c12479c4214609a1e6461430445b78b6e01ac3a192888b6f00a435885b702ee0a0487983010a92019ca0d80228b2305bc40585909e6f0f445f9459182de16445f08c2708c2205461194e5170a11a424d8c2717c2118461194e5170a05cc37f89b302de1f4c220923b06661084a32827725ae3cdc0fb924d23ce0b64829889312561fd43df90349e6f11040b9833308420ed47c9819d027605140a093db21f246c479b8fa5008603e47bc52d786664b5ca5e8f92a477309c5f08c230dfe2fcc3cb83d1244b40e491290348b23126c2c842a588821084152836a92db4abc01e923a8b231644234896ca49b19dc39349c1a02e0b5481a496d81060f84a988f2c8b2305bc3e98441091e20540db817112da0ccc21089c125ae45548f38591277e1a0c1f0903093830ccc7c994bd2a7925b6a8d83cd138254744b6901693832704654496da49a25b2987c71f2831479e338950ca27f178c2318333076a3e4c888c78f0262) (q (ReplayFast.packedGroup 6 0x432c2e685010ade14c42ee8443275629ec0c892fd0e7a1d3409193712a6a1ebc82b53ab94ae14c40c28d6d275650f45e053ab84f210d45d1816d0caa4ebc4334f4d90ca42ac7a6539986d619441b753898f1e167a9b2c46f07694d862fa85590aaa068c158534d88de42da9a2c077029d1c2e22180a9030a4d320d3c5010ade156c38581a6a53311bc9b250c18666430285bc36d0842074413b829aa04f038c81347e58b9e1aec3f25027a7a21952618cf2b1861100643684009e270db4326936696bb215c0b34b1b81063092487c083020117366ad8cf5287a2ef22d1cf13020114c60df85a3166e0084596890f088a1f4c813881510162dcc5bb9519163614c43f785cd016e2d7424d85f502e614042e58b370dfe4e645a3833306da0dbc0248889821e049a2e6c6b108d22cdc37f8461165a09e42e68333168e5294493892b1116224c41b829d05b21ccc0e881f703f219fc591849b04d917363588173166e2cb41b6842103a21a9c145829d0142222485590b68a6317342ed8b5d016e1afc298526f86da49bc0f386a70ddd49f62ed927c8b47168c0df527d8dba1fba2d1c16b121e11148139345193a202c9b08433016609e493e929906560ccc84b88a30fa2168c6be940b10be22349e186b10d7e1fbc2ed8d5aa6c3243c4058021268a327422287d3204e31cc63b9519171a4e243f786b126c2317c37186d1093611a40b986ff2732310c199836d06de10849b381e505164e6e00c8126a7331e5c1e89039097e40d29b0c5d126c14e262ed80d718be02d424d8f6f0f8e3dea9b0c0b50a614d2e9cd9298a68b20544875241a4820a7a993c1f70769479e35e888911fe479a6d4c461112236a2487c90f16c94c3e23d81bea3e3115c241490f837e05ac8138021087232748f88c9d261e10e481390ad016609e4487833325314c7624d8fb8a62b01bc0a4530f993a10e40b5902700424c3c8f8cc75078e10cc13c9299065649f48f88c7504f211641e888a309363a0293ec43310b222240bd927d05314a66219836d06de074408c9298a61f327421c816b204e1f3c21b90ad016609e47b2885910be223414c81d106da0cac19988a3101e425a980c4592156226ca2a88a2921f09e4059843302d61f3c7b2885910be223414c890f03a234141b6845928b54b5e3c787f4a53336140bd527d823251ba92cc0670115493e02391e4a477020c0b35027a04e06fa87cd0bf2179409e813880b21f1409e8138b64a4230ccca6950b78e862d1c6d68b6ca04f43e48138021193a48446328279102a48eca058d691ada168437f8461216e3a4291dc27910b222446b492311ad948e62888e6ca463118437f82dca42311a421c802101ba319440a80b3086609e40b581730fa64844a058d6902f635b42d085a30dfe046423087f9124e222c417832b2929484642c90ab1ad235b43a18cf71b5a35828f8c3331a0d479e48780fb0e6943e687c8b64a31f16843fc4e57886a395c8f78ee4a2b717c40a281aaa1f343e485651198cf21eb287cc7751e4e35aa856c02118c9425e22c84611a11409e64e8815178235a4a8c8d6ca01b19ec3d64fa59afe53dc5e84f2b98ee2e34a8c8c728e9744fc32a81f70e953c9e98e8f649e3735fca9c8bd09d1331dca5690ad26c1361692082989a4b02cca904a5788be11845e942b18b8e028c28382b08e974f3c16b43c798ea02cc5ba42a99e4e3c6c11b8f2a834f15bc2ad870f0c52509c327853282df03fc78540bf88c2219432a4021888205bc3e98021017e34940b885df078e1fbc37286df0da6069c41184751c5a1d2c98141a782de110469285df078e1fbc36986df0dca1ac486f8171017e077c01087d314ae0efc1f28823034e121445988371b0a17dca5c940921a2439474483730842048c09082a923620874137867f1ad21ce42b18d489d1317dc0ef8441066e0cd41a98629032236dc06480c3057209bc10e80229b0b00840de4a5782de110469285df078e1fbc36986df0dca05c405f81df00421f4c7448371039e103419b8333066a04640918823034e0f7c24288b110ae06f42fb94b921a218a46db827100fa059c09887fe878f02fc0ef816f08820f1c3f389f4878f05bc3c0877f1a4a177c0b880210fa611041e3836506aa06440de80c90186295c23b85f721ca519486886291a6a3584a1087a309a6166a52bcd850042208a1e3cd8500420f1c411816f1a4a177c0b880bf00421f4c220847121ca295c3a5d24f21a10f1e0b787e7034e05bc1ef8d851a4a177c0b880bf00421f4c4118485116220d40de83c70bee43421e3c82307be1e043bf877502e2077c3e98441037a50242fb874b21ca3e9420a82c929da0874138867f0f961e3c1e3920494af0ccc2208a5708e251927d2c5f708ee05c40ef844106d6541c2109465024218a48d88f41843a09c46dbc66b2a8136160b787810efe34942ef8171017e077c01087d308821b7c18d949f058602a4403840f039a0a140d38db7077e0f940de8485115a22cc44d885319ee361431486890e1e1d842b085730206041c06e807d267a09bc69f813103ee3b3e3cb838e9b6f02fc0ef816f0dbe110418d82c3293e51747678d25804206fa52bc47106661e04a0c85c929c127d6140830d05851826335826c8a63158c23086ff212d0f1e38c930e86d3121c0834221a396001c8da421ba54a) (ReplayFast.packedGroup 6 0x177c2fb90d106c61dfc3c08355180609bc210899d1b6e1a5499d80dd2832201408186ad0f621584a9a4c1b81520ac41df8139088a16a46a881bd053605c43e9847700422b2424288b3106e214c456889b193a114c40385f70bbe040406e899d0262300c3f786b1267252442108c4318e60cac1c683890f7a0b543994c03888a1f4c3bf83550842027499d828b100a185c35691670f612b266a88d188e0711dc2fb8805133a164c2ac429b9aa206f409c85a90bbe05c401084450fa60ac414d833307ca11bc18f842110461c0c3f7875326721a9c0c8828b0022028495789139e62244c07c80fd1ee51c0e158829b1aa2008409c85a90fa60ccc2228171037a11bc210882307ca177c1df8365032202a404e933b05161ab468c87030106300c2b9953518351c0e24288b310a611bc08080dd22b6358214dcd5110463d3403e8c9d215a09e41588d5107e2425c09c85a90bbe11141df8d19084e3804457888b0e061fbc35887550ea61d34a02829b01fe03e40e8904f1f3e2b241374703a15a327484b82b1077e008409c8d510b523d3468c8e01115e222c213827907e2089c0de85df02e211143e983410eea1dfc3c0836506aa06440549405053218e401581db227223ac6b68e01116220d445684270e5209e42fa90d10e06289c6758ec10ae6327c67f47038fa236a438186850f2e1f2a7a6d0ad193a425c6a881390b52177c22288231a323d343f7927d0d62501405b8d489e9b42b464e909705620efc09c8d51004216a40de8d191c0222cc42988ad084e208c13c85df02e211141b281910152041c08085611ada03743c0877f0fa617d48688f4d144e3b047d28cfe9e9b1f4406e87810efe36a437b940d0ab6141c28480d5001a3e94a0c8ba91a79354624c82b08e9702cc8e941399ad60ac42d4874b035a35443f88341027234d2795c77710510fe62ee844307f135462d48c310e95327e26693608fff4abc95281908e970ac424c81bc8b530ac424c81be8a633c9c59142b19e5600842d482b1100e0c943a584770a62177c3e9844302e21ffc199842104ee31b46328ca51a42109c24288af1116327c2298fa30fde1ac485b4ca587be3462636c477028a50423ffc5310e9605c422185a90fa60ac423b90e51e56008440383250bee177c63287ff0fde1ac468c8427258a38841ef88af116639f474093df1116214c41b90b706560cdc4178279194a31b464c86e30da250fc6db90310f6e40e43d18c9e8fff008429885a91e560ac440383250e96319423b87d3088605c43ba87ff084e4b1471083df115e4f7c7d18277052210841ac8fee8fff3cac68c42b19e561d2c29885a90bbe1f4c2218171193a42b46a882b10fde1ac468c8453084e3884a238f4c856314c40b884430b521f4c3a58d51066632742ef8f2b004242b413c8d1908a6109c71088af11161c2c0c8812302420f7c7d1831f253211bc87284210bea434401182b10ffe02948a242b18bea11bc872915b056246a4946c5850b95479e22181232915354629884430b52177c79588231a320f7c6a887ef0eaa1d3481b87c3206135466a88d6c9f473a047d14d518b521e043bf80211e56327484b85310886177c3a590ad1a3238844598853115e222c456889107be109c13c88230fa23e8c18f875f0eb61d246a88a27145217d48f38cfe9aa33cac41180210a6216a422185df0e9632748568279212e346421383df1c4222bc3e88fa30e921d6c3af831f0fce222c45690ab02e21e5c3fb85ab105e0cac385936103224884886812325ea09c4036808d099a1ebc6a880b71f0d479e7d280dd05ae07dc8f395030321479e054870b02020d649de4fa38eea222c2ef84431cfa4f7c417832b0e1606447b792f5052e3fba7a6c33326993cae7a6874b8e9606f2710c42709051d2e64e85a91016295c247874b178253946b64bcf83ee0eca3a5cc9d004216a440a880b1e5609e452b8d7d179e4efc3a590910f2e546a6f7c56b1c8531b605b86bf0ac60a74a0b81070e7207445f0807d27fd16a66f788250b5235aa521c5dd088652648b48e2106d916a629881ad148611ac64e87d518da3e8c5e086bd086a09e4221817101c6117c8f3891510ca22442d4819505ae04c40fb8f9319ed479e0b684350f9e1f8c3ef85a10eea066c433888b105e0cac85b4fa39bde35a2636c531093606b4521846b004237bc64e87d5088605c45c680e308be3e8c62f85dd23ce0ccc2108277251a21ac44982dd05ae1bdc0fb8f930faa17cc28085cb100a163c636528d88be038c0ca8c6d026250428f3d54518853e8e639850b0ac61aec378904920663e8c2a383d107c241146219125066653f480f4def9ad63274521880f0fe214c41a093d723ce42b413c90cb0bee1f540b88713240a35242ee8deea3cf203c0de4fa58ab61564283928c94df05c486885dd14dd3d360d685309e374e649dd836a948714c45218c31835a207a521c021148620846188c9d1e9a3c6c2328d6d1e3609e452b874b17813c6e78d951a9e9b295c7d24f1b94ae35b421a87cf04f23c6c5e786bd0dfe36a48f3891505ba1f8c44985a112563a4278dc16d01c61954848886710d620bc449838105ad290e0de8a43193a295c23290ad04f22f046b6874b81c61d2a744c5e308c63d32521ca43194e2f4468380e31e35290e24d80211486295c7448a4304f2)))) (q (q (ReplayFast.packedGroup 6 0x119c06d81ad00422e34621813707a2116c291832b082a0c1c18180dd03ee065499183888a470084052846701b6110c150881b035a310c29183d1078e276c0b887d521ca10843c1828723ce110c9cc865102423d3401143c7971a310c09b81390a610a8605280db05421c5c0d6880f1aa202942338f5b039e105419b83c70606494499683e10ce219ec7934f5b835a110c4078d51014a119c0b8874b06de0db4091812103923d6c0f38c6d050e008c1068f61a57e0c127adc36d00424d9c928937b0c2218341f087ad1e4f40dc81c87b720610a860528717054117369f084630bc6423a150c0db035a110c4078d5100422d7405284670542073c20a8337066a0d6c1ac830706063c9c038911f1efa17347b991ff0c923e0c7ad81551ec13dce6c6803b04ea1a3c3c145cd882a0c1c1818071066a073c6a886b10d8a17342ee83f9274237047b94f7d860e0c0c0389251265a0f843388f6f1fde40c49528e7f84723cb2150c0db035a203c6a8802116ba02942338e7f23ce0a840908189030a4bd47a68f7d1f0e189c30a87829f0f110c0b8874b00460a1c2108c6d0c923a5a7bec6b10d8a29ec2e64f7380460a1c2828c6d0c9e14ea7a6c20d28be0c1273fc021035a110c4078b5d014a119c0b8925107c23a0c2108277219617341fc8f31030a4bd47b78fef052e40cc3a9874d205e40c407d822d1cfe405a798c36b273207c26a8c991154e50f451442a181b6110c0d6880f00422d74793836b03a207249cc80a508ce05c43a58775086a31b46a882770fbe47bc1504f27815202dc0c885dd0b99354605280db08ce110c0b8874b27320dac0e48c6d050e479c01081ad101e2d7435886c50b9a17740c88443031a03542b7916b282531b622181710e7e0c0c107862896bb2e34621943d18ed2c6e95f830127ba4eda353c64d0dd914c679694db1fa90f1e1e38415066a0c1c95f812329110f1e221817123ce1d2c1b7836d0242079c95f86290537083c18240db837e0294010843908ce42b43538333036e05cc06d83c716ea0a6c58d8531184a4d2c1058e070fae0ed40a291908a631dd42988b5d0416223c40d4b1b844e2c6a14dc6a7066606dc06d829b10362b266368d748537036c05284670d4e10e419981b702e600848568b7505362b245ae8b1b87c22c6a3a5c7d924c1036e0db81730d4e0ccc05284670872036c3a5891190361f543fe84210f770bd41da474b81b606dc0b986a7066642b405284670872008440d8c6d0e960a6c5b6474b8eea3c9c5b6429b86de0db402480b3269610746e191e5060d036e85686a701b6089c05281b70042020c1f08f2d05361d2c7b746a7814a00840db87bb1222341c1e3881b07a23dbc58d872508721a9c2338f4d060e010c01d819d263a3cb40a9c1531fa92c6e1e38f6f16360a6c7964c0d8e3a1c8c31449118f7642b45b28efb1ad11eee0db80a500421eec68383c707a23dbca3580d68f77029438b90ad036e30346a88b650872203c0528467004202cc793891101ba1eec35691e49223089c21c880f08ce05cc79889109aa33dcc8564c0da15a029423381b700423dcc6a88b6501661b347b786c507c251ac6064f738eea3c9c5b246178c2e1bb27a6c46708724794798c6a7060d1eee29287750166174c3668f6f1b864274358934b0ac20cdc3b086890f5a1eec7be4d518d5a16a264fd00d0609314e1b7836d009253a2611c1410276008a60dc41501ea37e41aa80750601036e21c80a508ce0ccc0db8b5d06de0db402480db1825300e182941d042a008a06dc0db1c0d2d763ba85310416381c56483b5028a4c5a596c20b227d2b26703819d280d0e0e22e85e31c260e0c0cc491188ce10e4a118307060a507420a841d27160dbc0248911116a083c0f38ac90c4a2a9c51487ad07a21e5c7c34ac980464bb4085810f035654ac3b94911984e2fcc9b3879707a2184430687ad1f0d1d2ea3583508e7f1f5c8d346ad808601141b846a7882a0a1c0688043291514c62988c2486ab0d5418345a9a3ca03440088287283a0d5618083538cee4a221a8c74b165a02d462f432181420c82158c08316450a6e952803b0022034209cc08317b10296158802102721f4c2228d510b5205c42ef81bd053617dc23b8807064a029419983e508420d440c883650fde1a9c145801101424abc8ad899d12264a6c40293370e7e1514488435182721f4c6a881bd053611dc22285a902e20294199842104ee0ac41f28021100e0c942fb8c9d0bbe0efc0549339013a4cec3f7828b100a0d8c3bf87810d5a0e841d187a72552172c4ce858901ba34640098453090a4a9445688b3054a22444298bd918460b74081872d2809029609c829b088a16a46a881bd02e21f4c23b88070bee32742ef802105620efc5648453090a22b44598891106e0d440c8811906ca0d4c3f784210d6209dc353828b00220284052899d0b9604c48a1858f100a1bdc16e835501f203f4a48873518e50d562428b5d11610d4615883bf027211142d48d51037a0a6c0b887d308ee00845648485116620dc64e845307e252e440383250bee177c0548c1b00fa0d543f786b1267252442108c73066e0d441378c530cfe1a446db8739153e158c3688c5e86ab306c03e80a905620efc09c84450b5235440de829b02e21f4c23b90e500422b2424288b310a60fc4a5c8807064a) (q (ReplayFast.packedGroup 6 0xd442ef82910fde1ac401081ad16ba04e424d80a508ce1f4ca1c90e51f4a10841b7836d23ce49bc14381850242074414a8d351ede14042b58535205e129489e80fb01fe4afc0438f0a852b0f1c3f48023041a0a5437b8f60852b0a541e88ba31a12178c23193e1124624b407d9458852b3dec14e888b12021f1439942918042036c1a881ad16ba177c09c849b014a119c22287d3287243947d2877f0f021f9c14d832b06b228a46b490331d0239f469a8fef0d7e0a5414887eb080128a606d85df082a1f9c05287e922850a6e06d87e70f021dfc0108351035a2d742ef81390936029423384450fa650e48728fa50e9610848f38287053635a42d480d51a6a1fae819856b283640bc606872d20690a6e06d87810bbe111405280210fd25064107829b03224bd47bc826d04d63d3404391588537036c01085df2872035428080db0f021dfc05287e9181a029406d87e90fa60a6c1e8927919fd1fa61e88a288537506495f829a86a304e424d80db28723e940528467004206dc3f48c53082a0cdc19a83510fd6310a0d2c1a521a203a2621c4450fa6439407a85f506020c1c86891db0dc6079c32080d706e209d401e8b1a86a311143f785db01ae0d447b783c718863ddc35f83d119e9314e3f480db014a111462947e981b6029423387e70fd2354420a84450fa643942fa90d12285354606d87e90f021dfc22287d302a60292621c3d118850f1e1e88d0482a7439407a85f521a2425c97641398936036c0528467088a1f4ca1c90e5004235447408e7d0272177c0d683c702a61fbc789832b082a0cdc19a8f9f03223dbc1ab8123016e3fbc149828f08021b8c78d4401977a33d46ad845b080253227cfc18506ea0dc20a9c02101b6354424d8139035a0f1c2ef80a508ce11143e9943921ca1dfc3c087e70b520614158931d082a0cd40a983f91e372a4c1838355002e30320a9c15122ce3cb40a481528b53064497a8a428563061478d4139836e126c01080db1aa20294233844518363e7c7968139056202cc7b785a900863c6a549ca93257d459e008800701a93e7e4b68f9e918b2a4c01192bf041a01ec18282730cea23128adc415228711143f787810efe3034181910f841e524a865c5db0a0245a42609100a12f303414d508f8bc6118c0cc504f88c6515a7d2c81501b53e8e1e883df19c93e7e798803f06d5162e392858a9f0f120485794c89efb52ec67283cd17f52a4e54985ed21a13dce1da819d028a04ec7b986270c3a1eaa7b9cf730f5618948b8873e9ee7186c33992f90045355e3628d5681b7036ca824e578bee03d46fc85010e4a4ad42ad94670ad649ea625c287018a4bba601c7752311036e24d80da959309dc1854a6f899a1c562f694be81b7036c53783e3037a029456488250e2a48141d085309593036c53783e3103d29be6b58a6f103e029441281bf00422b24052802128ee4aaa564c1bd037e312ca3b91151a2a09dc865453181ea14c2537c49901b5276e37b80dd060914c638b830485434f9418240db854214c419980db037a2b2440f40db81b60a8429880a508da0ccc2218171004206f47938775103e1f542fb842104ee300c4ed8e5714dd300e0de882508da3c9c38a8c029e4f3c9c199891108da110c0b8836f024604840c481851e6e184c9b38e07033a06846cb841d21a13cde01180e9050e549a793c46d0396508c0ce8f92922305049cf45318a620a84412488f8c921bb2298c531082a0a84a6b80a48f7719ec3d845318a620a8406d844302e202943dd87d50e2a43942108287037a17dc447836f024604840c490d101d2008c4ce80750609223e0528715240a17dc22181710faa108414390e50ece442c309860d27321ec40918121284203a40d547bb8542207a10ccf5b02460484074941d060a0864011453185424b2c0524523850e4f72150c0a501b6110c233817105420ccc3dd836f06da048c09081c90a46206c3ea8421050e2a040118215111e2cb2291c44306660db40e4836f030a048409180a508ce06b40b88021101e14c429187470e8224441058e0703ce0ed4139870d0f42397a488cc1312224abc990939e9223244c9ce82f70841148e199836d0392148a3ddc2a10666029423380db088605c47938911014a036c0b8844308ce0a8479387bb0e8e1d043c18333088602949cc86510246061479b820b04d93cde0528c131e6e085417e808b12253cde7c9932105491eee19987670f761cfa793c2a1014a119c06d80211e4e3cdc40d8c039eb60ccc22192b5264a4e640918c029e4f02942338f5b1e6e3c9a7adc1cd03960c0a79bc6250c261e0a793c0db014a0a842338333088605c405280211806048c9cc836b0f0601143b3873f03220ed417985af0b66156c3ac905698070ccc221852302424e64798878304161d9c1da4b2d842a4e7c03783048a630ccc3098991154e2cb49b34523a57e300a150cd6b014a0a8440d872501b6029423381ad0a461054183830300e2447c67b83d11faa04dc5e0452381b605c422180a508ce0a8440d87d50a4642b487280210e960dbc1b68189030a14c40f386ed1e6e17bc8b190d1221d14c622181710faa108413b80211e26432c2984523814a0a8440d87250542148c01092191e4e33da79bccff1e4f0f449d88d689aa30f8479b4a43a0663fbc14b8f6e8a63290c6a44523814a) (ReplayFast.packedGroup 6 0xc020f9c64703e50d6e432904e86b308e481842df90ca42ac744841505c508661408219124e219c17142db85be0ff416d43578c8e0b121a8c863124243721a6c5d31d190cd62288480843310dc2e9885b122e0862171c46322550b8619689271252225c44f834f02ae0e3214dc77d04c71bd481b421da186247c80342199a6643bc3f141e58f1e4e3a0d2c04d04c5068623e90d30699065e321878482a743e423e413b8016004c0454139858e0b0c090c0452705036e00d800d01a502be022804306d5029667f87971aed008606d84450fa60294057819702e2177c0de847321ca0864010833307ca4a64703842123ce068409d828702a5008610c819702e2036c22287d3014a02bc0de847321ca177c09c821d0322048c09081a500421054411872508e64e1c0f242939f023cec07c8faa83cb17d49ee8153a1a2008a010c0a501b61f4c0cb8171088a02bc0de847321ca177c10e81910242048c0d281e502a61fbc09c80210e96108414382e5104617dc4ce90d128424d144848e570ab212cc3778e190c9613e210ec1e501b611140cb85df02a604e410c81710fa6029405781bd00420614411821d082a17dc23980f5256a1c9472b93f10d5a457a10ec4ad06e5079606d8445032e177c0a987ef0d6202bc09c821902e21f4c05281bd08e643940f28191024604840d288230bee434410e8f37004610549ee421d904626747d1821d116a050c48986f70ac2348424288b3106e1cd46b4428f9ede16dc7ce41e581b6065c0a98021015e04e410c80a5037a208c0f2841508e6445a0f2c7d3088a11cc72b81e482a704e410c819702e2036c22287d3014a02bc0de847321ca177c010877f0f021f9c41185f721a2054c147819106ca0d6c091812125ea4bb41708f411e6d0a3e0b884450fa611cc872877f0f02177c2fb90d1051e105414942958e3646b2149c473088a03d4392910f06150a3e2fb90d108e61084976828705ca0b8c902899d0f46395c8b394f501a9054e0cb817101b61f4c2ef80af037a208c2fb90d10fce1e043bf8219088a029423990e502a611cc8ad4153832e05c406d87d30bbe02bc0de8219014a11cc2228152827308640cb817101b611143e980a5015e06f423990e50bbe008418a828f24fa1fbc36b86cb0e7a22d414981e50322048c0908f370c4a04e20f2c171030a0792149c47302e2105419a830718da003c0d241e588420dcc14381e501a90a3e05780db014a08640cb81710fa606f42ef877f0f0204e210cc19702e2036c22287d3014a02bc0de847321ca177c10c828f0666208c2fb90d1052a1fbc1498191024604840d28f370282267214ac1710fa6177c2fb90d1088a11cc199874b21ca1e04a0c93250e424812147c0af00420864194819702e2036c22287d3014a06f423990e50bbe3df41478191024604840d2882307e226747b78f9d264216da147c4450bbe0a3c3f78329037a11cc60d8292851f3df41948171088a1f4c0de847321ca177c3f3882307e217dc868828f032216a41ad8c730e96521a147c1710fa6177c2fb90d10652111423990e5051d0a4e0c28578843302bc0de80db032e177c22280a5004203d46fc871704321fbc3aa8753060a0a841cf8f268433065c0b880db0fa6177c05781bd0bea4344052871701ea0084222847321ca1f9ca498219042e14c43af8ba91a69086638b847307e20a4c20a828705620644091812104321d7c9d642938e2e03d423991150ebe51e2148c55f099a15fa09cc5f521a204e2147c5df088a0ac41478f9f0fdd0a3e19b8415081a1e044118c0d2919065e05781be82730c5423991150a62083c9c940af8932036c40580a508ce036c22287d3287243947d28021015e0ccc3a58421050e04e42ef81ad051e0c4c703820b23ce0ed4148819703220484149802306da1fbc596806f00d2079c937827322b215ac4894197814a082c1488333076a1e3c703813123ce50e406d84450fa6108414382770e96439401080a9030a03541b790ad28320a4c33686790ce6004c139830500fa023406e856b0a0215542f08101109e214443290ab1116065c3858bd307ea1fda149c333004650643398b2c851f02bc19980db0042029409c8467287211143e98421050e1d2c87282b109360a3a148c991227e2a9a147c0db00420ccc2ef8291014a119c1474291888a3c4c3f7428f81b611142ef81910242048c19980a500421f9c97a90ad14860a3c0119419042a2cb433983b4851f0f844d9413989360ccc0db8911088a119ca1c874b0fa6439414782910272381c1058f7285231114007941906de01241b6428f8666085c7c983b5033a19cc1824139888a0ccca748f30815f029423380db088a1f4ca1c90e500420d0424d8139044e0d442ef81ad16ba0a443f786b1052a0cac20a833705360d640c883571d0239f49ef8f6f1fde02dc057863d05260a3c0ed840110e61b8c36888c1230240ac252862918da083c3044359852a0cd419b80db088a0d442ef8291035a04e424d80a508ce1f4ca1c90e51f4a0614356837103ce10545498301060e08341238c0d223e0074462429b852a0cd420a835101b6177c09c849b014a119c22287d3287243943f4829b0322048c58d429b81b60d443f48295066a0cdc20a8445052204e424d80a508ce1f4ca1c90e5030a1ab46c6837103ce303214ac0db088a))) (q (ReplayFast.packedGroup 6 0x39ec1be8a24a457129c2de85c30b3e507471c922b1c5550761bc8a24a8331f5c3ea9524a8271ef43e48eb8a82324646f2510b84ba096413087d31d263a0c3e28e9f0ca21efc8858ea2a81f3a6c3978e8ea8071f643eb81c9094a194c31453ff8bfe206a9fbc6310c5e3b1a791c36123e9039632e80e483bb11b47914035806a18f40ee412186c6048290ec06924394fae1598e4aa5d70acc97553e7807207729f2c85b1d554f6e0e983d71fdd4ac62ec8190a4c711040ef92b09b833aac931819886b70d6c2424337866e30346e053d988561af49aa8e20a7571c7c2f9855499ff4eac2ac417d8ba205f21c8c059072131362148c4c8a4703b4291471d867a33fa144c71d05114ee620d80290d6210241634f5b80724ee26c6cf5b1b194f5e2f1940ea6b701bc9ad53d1888650cca348372a01f10a48074c5382ea314a7f4c5ed1fd131362198c4ca79f10aca27500fa01e06029e1c5bd0aad4f0648f88d8a153383c69984152151243622a890ca77f038ca29469b9fda1a6a9dec5bd2777171c2ad53b78bda165a9d8c07709b94ebe008800701a14eb633e8628a7573abc26e4ac187be2b027f5cfeb0b2925be314828512dd4e9e2848556a53f4a7c2af539f8032002c06a536183924d829c3c5df0fdd4e0e2de85c70aa9313621b8c4ca18305cc8605367885206029b0c1cd058547c621591f0a6bf1934379534d82b6388a9a5c6b100514ce6321864706d94cb622b90c691df110447745b38bea06f22d7c5af0b654ca62ed8532a64f177429951c5a38a16527f6c1c91fd9036605780d897972e2c5e586c517754c96199847107654c8e22a8482a0c7002400380f6a047192c3b05003a0c641ba7f6c1cb04d53fa694f85548977192c25d48fd807a0dca3cfc4710f3e35da382c8fd0e093cf622a93d89e4717244024f1f8faa0ccc99442a99e463cf478f822d04720aa279ecf23047608c41544f1f9e3e08cc7f44f239e463cf4114823505513cf6811822b1e793c8e8018fed045e3c8a98fc64f0f054c7620a840706e5407698e9017203a08ec792531da63a3ccc1188f2ca63b08cc1179030a62f01bc0388f92a603109c21589dca5f3110c0b890e5263e108297ad0bf09094b160e481cf25894bc6370856f298916ce2d98554a18f10ac86394b4a58b189c30a943aa567245c46c52ab8eb2155293cc36f0ece49e294ccf2d02c23ee293ed461090949e69cc9434a4df387486d8e20871311cc1c451ff82e647fc0d551d5a30a19ac8ea52679d2243ac803508988b6422287ac64121e9498621590b0a4a319443c252359ad61df4667483d9e8220f431452198c9a07d28ffd189084147be8d693149003006419c8800a3cf0784a6a51d387460fb28c4c3a9231146e601d91b4a35b006400980f6a34f434493385ca907b20f400e80f6a323154c2a484f2a31304441e7c76f067d07e60fc83cf246a46e28c3c44725e145c605a8369149d45ae03a911e8cab118432a515f823e2d9216fc46d05bd3e8e7d192ae9fa71af47e9515b80920b028a1c5a1274d44fe2128427186d44ae23d81bca22f05146fc51118cc6199c3fa510f83864acc10150fda1561f44a579300a1f3109424150ef88561f8a869c047239121ce85588730b564052856c5830b95425e33c9186a11321a444f8fa4a06b09e4216882ea04f173c4554fd38efa1f7a7d5c6e122813e9619683c329a13e8e009812a852317b41488eae869f0f0c1a74f9f819206427c3d2230f113df6236820b08c6178c7039111076916962d287e2920343d435289009aaf219c435882f11260cac99382d698e731cc6ac8c750d7e35ea639cc730d764d7a639cd5718e53de61e9924b1d193dde22484209ee7193c3c44f6185821a947a6c64d0dd53d0600d801501ed3c4e23885f31e261c644024bcf87fe0cac5e782d6916b22d41dc4f3b8e4a348279bc3c307193cc637a8499206d3c9e22c8fd29e3743f47464f138be618a42e4871f1009087621b821c9e17010c0924389866a0e244564e898ee2161419f4219861e119c21d82189bdf118c7c34d7786760ed26a8c30d041611b48084d21861a082c23690f299ff161c3b94c6d865a0f04a124c538fae0cf42104c438032002c0694c1b8032034a171c86521560b8a1a5c3c306952ea607a8d9696bb109442a4b2d8852120a58dc277211121ce1968872954f133427d4a93885250b20d0c32d07820682514c3d3201e3a3245ac0dd11691dee3bd88e0936707240e5826c932312649124911893240d2484c03b01a524063068726918b02a4a1448b583ee0b6a439c7d10f2e4c021adc35b1159215622b83d509011e0643290ab209e4f8406e87808fd7215424247e98a020baca338def0ab51006136840104e51e0637b830a8ea712647b7471b8ece1eb2385d0fd02f51bbe23894b28daf117c81346cb8cde18a2356c5a11d2118962ed86dd14f5182606e8dac8b53047c1ed85a88bef047c1ed81291f7116de3b394150f5916a60948f568af3082c87445318e4a0c0a256c46d04160c4c1f384ad10da24b470993e10f1e1bdc9fb44ad87ce0c4c23185e3209e066406e8131095a365a259d149216222bc2d0944e895b1054703432188a2380217bc2f70641098e1ed8262880300fca0143f583ee0b621a8c35106990e2644d88a304ee37e407a8131060207dc1c443c7842a) (q (ReplayFast.packedGroup 6 0x1f4c0e48647135a1ed4764866d0c5226f44d386bb13711ed60af803702b2191c75e91ab098a1ed428a8dcd182342ec74349ad898a1d049c147b58f1e16f42e18595181505660ac8647182200dc8d5815f03921f643eb87d317fe302460b89ad0d7618a43438c1482b330440ac80372356057c3e987b50cb6305c60486bb25cd1ed63da8ed89823056401b91ab0fb21f4c6088edd0c9a1bac394874d1db2196c9734c11806e46ac0af8c111bb62ffc4d68eed1c663b9a776c15f0fb21f5c3e981c906ea19346ea86290d0e1baa6edc15f0a263022608c159006e46ac32d815f18124b9c2b18ac682d3126c40e415982be30440248037235613140ac8ddb1f46374c77684f717fa14640b48edc9ddb057c8858eed1db9442e32387d90fa61d343754fa382be00dc1ba8edd1d1e00dc8d584c502be1f4c85d82b30c8e13dc6028bfd0d8a2f526edc159006e46ac0af8e8f1bb6374c15981509bb7056401b91ab1822376c76e815f1ddb14646044965806625926edc15f009205a60b48e8e82b3304477685110a26376c0ac4eeb8dd61cec9c14e338c8e057c7198dd89bb701240af86471bb60dd4719d0bb1d2d376e0af8dd902d2370a0acc5130a22057c4788eeb1f46442c6ed815f06ea3ac46d78159248a38ca7d1ceeb02be012401b84c509ee3e8c09d81269f47144c0af88f1030a376e6e48ddb0f8a3752775c15f006e13147758bfe9ddb00dc8d5815f18113bae7d184f69c2f171c2de8905011538362629382982300dc8d5815f1c1a30240af85110a2638541ba8dba8f6b14446044037806e1ed4262815f0b7a170c5ff84f9283a165c60840378f6a385c262803709f21f4c6818eeb27de1f1c3dc8cbb1d5a3bb41b093fe9c2f00dc26287d70b7a1f542e187c30f7a340c6da8f03046644ec73c40379a061ed401b8e171c6e50747174e3782ba3ab270bd4231c2250740ab8e2e806f00fc0af865b27ee1f0c763803726a24c8471b4037918e442401b8e17284650963e48eb6a847057c7d1541d807e057c99054118fae1f5433d83a10f594ffe75f8e111cc622ec8bf94110cf64ffaa08c7d70faa1eb41d093ffa5be39ba7d1c03f06c23e8a3ccc79911c14eb63e987d5093217fc4104bef876a08bc5f742eb8fb21f54175924ca72301249c852eb9dce1a9c749522b893620823dac64724564bac3da932f8f723a7a975c6472456057c751866d25731d6434b522b8eba48aa93fc22f24fd48ae3e987d527fd122633584888a7746ac0af85c70b6a1a9c975853aa357057c2e385b50a6a0dd4299510b82be024a704c1e71d2521ee0af85c70b6a21ec9f585388f6f1efc3db8ea50c063b1a364c6a10e561b22048c15f0121079e0e486470d95057e0af81e71c1137ce2a38df283cf07240f383910ca2091412182491d263a0c3e28e9e9c13079c1218e8a90ff00b499743918fb21f5c25393ac82bf079c121910b1b3a079c12182491d26079c0af94030cf60e443e287bf10fe3c0a43ac72f1d350e460f3824504863a0a0afc1e7048a090c741839123563b1c0af81591c1221d471451ab83ce09141c887c51d4944663eb87d50cf61eaa71cc7d70faa4462715c7c31d8d097e76a87b71dad095e3db8ea283cf079c12b825f1c47180c3e18e9e8c071f5c3e986029c3f0d8c3c5460386c6494212fc1e704be095c74941e78c06079c8858dab04b63672365c7d90fae129c3654757808a0acc8e446a78eae1a9a681c6510f6932162539096919705846ff487f8ca61ed63eb87d30f05079e3e481e68c0705940f3c6032216089c20984191b4239940f38ea52806232c753887f0cde19d41da82731d5a3ad464294030cea3ad43378ead0cae015c3da94030cde387c75648cb9a06232c7564d0383ce3a94a01910b1b42399402b867f04e6340c95c8e1f9d2a3ac43aa86a69a071ca43538eb10e563ad433987bd1d71079e0f38ea711963ab488583911b41232e12d8e8283cf1f643eb81c9094e079c75686470d95079e73286032216368443f8eb90cce106420983b5094e089c33f827303ce19d475a88cb25a23216394872b0d4e3ac2465c0570f6b23a443b82051cea0b34a0841e78fb21f5c0e4862903ce1ed243fc7d70faa164c33c87aa8c07442c301922a8f6b1f5c3e987b724a23ada301c60304b61ed443f88cb0f7e1ed2512c7491ced1a9e3ec87d30d4d21fe12d910b0f7e36aa353c2b50d4d21362a28db08f6b180c12d841908260ecc88587d70faa21343da91191b711ed63da867910fd1ed625387d90fae1f540e486290ca2232c6428a250f6932163e28f02944b1f5c2de87d50b861eb42cc48cb82b238ba426c41908260ecc885884d0fae1f5446587ad1b71232e0ac87d70faa1eb471c484da21621346cc81591c3d21fe0ac8e38909b442c426860304b621fc1bc8e2f0c1a1f5c3e987c50f0638da43fc6572216089c103887f1196469471581591b49180e20c84130766442c11385bd0b8609cca0c8a250cae1a24335866f0b3e32146dc8eb91cf638e43018ed6990b2134209841907663a0c745841d08260c0c3ea8e231c3e39dc1be8c851a061bfc6804e23a35621fc46593511c4528960e4841908260ecc88582730c8e50643ec87d7144a18a2472ce651c4e3a9c4728eb8944b106420983b3044e2894915cda102b6389a512c5bd0b86129c2cf922b1c3e) (ReplayFast.packedGroup 6 0x2460af8091018107c68dd811d85d24ef2060c0c1094e1f643eb81c91b5636c433a86290ca21f0c6da40c1811e057c350872d012a36ac6d1862d0cb214446ce80c11b124ba492988bb117e23cc45486c7023a362c0f88d9905d24e5a0f8cda3093a070c11888291b421ddc3018db4823b1cb42b440c1811e1bdc2b091ab0eae4ef204ac15f012300fc998408f806e030404a811d011e3b340488daa811f057c32381e71b4a13c4244808f1da5047604a80c103e200dc0af825f1d763b3424e86370c8e047491b86031c163b5473188bb257208be32b866b0cda19c47698ed71cd21a843b181c31051047601b8ea7023a19b43e08ed6823b00dc08e8ea70c8e07c40af87d90fae1f4c0e48629045e26f43ac89b90d7615ac4d3422f82be07243eb87d90c8e18a401b8ebb045e3a2c734853b250a42ec6f48dcf0a3203e44a2411d82be131408e8e8a898b3a9c20984190cda19c476b8bef1cd1097e04a84c504be03043af93ac898b079c24fc1651d59097e0f38e93012b0254060825f006e127c2a284c4893f127c2a2c0911099097e12f8037093e0594753449f806e180c24f425f812a030412f86030a8a1f0c77e441f8466015c072425f812a03042a281651d6904863e19424812b030404a825f024236740b28e828243030412f8121012a07c420f86a722121b240b2815f1d4a3adc7fa88f11c091b2606081f10242097c3958095083e1a9c884815f0d92497475246c984761d7c60a46a78cb21cac350862d02be23ac47b86851d2a08ec3648e64883f1f246d0425f8242025432c81f10e561a84316815f04be23ac474910910ee150c71186030f6a107c6d18db512ca398c6c486a71b1d1ed60af86c9a52e4e5a20fc603221207c4316815f083e39d47338e7912ca398c6df8dff0d4f0acc791441f83e2180c32c815f1be6107c0e1823300ae081c1bb86590e561a8471c862d0d4e1d8c470875f136d1a9e2a38df485633a54730425f8c0607c43de87c31b6a3c0c74a94111cf1048604a81f10e5618b401b8ebb1d1636941588121221223ac74a8e692822180c12f412182be25946e782b3024247d476a83611cc6382a158c02d0cb21cac316815f08161064753823b25a223ac884896522ea373c28582b301ae0ac48fa4095806e024404a84c58f923a9a04ac037012a127e3e18ed4811f00fc37b815f0b8e16f4047855e812300fc03684e70121107e2a38ddc83e300dc0f88ed10d4e3a2a0f8c1e725d607c435387c31a063bd20f8c4a70fb2171c20f85bd0b6a072474b864d212e07be3de8ea2818300dc76581e71db2030401b8ecb03ce3b6425387d90b8e1f5c20f85bd0b6a1f4c0e48651212e387c77187bf1d5105663ec87d326bd03063e18ee0806f00dc8d589070182374c74784c50b8e16f475e40c1806e46ac0ac87b7120e261476c84c503de07c40608edd0cb6127c31889651182146477087d318b629846a686b50eee229a0f8c2b51d1d030614687b7006e241c4c28ed90c623b740608edf0d421cac0f88dd30a3244144b241f1920e00dc0f8406b80d6022a060c907006e03046e981f185663a3a060c907006e3b7414687b7130a3b643188159098a057c20e85c7081616f420980a9006614644b282c7117e26b44248e6b046608c46d38ea9007e1ed46f58097018205e499081ab241907be318815f0b8e16f43288e8f056a42ec76e8dd30a32259445f88f303de0a343648edf135a39ac119823114e907be328815f03e207bc01f8ea90476369a53acda7012a3aa24c2c037098a4e0c4838037098a1d043ec866b0b8e16f43ea87270aae0bc474749078f6e00dc8d584c502be1f642e387d70b7a1f540e48e0d120e191c3358629001e4dec5ff87410e4e155c16982f101ea3a5c20987d50a2229d4808898497ff1f643e9873b0dd5241e3db815f120e14442898bff1dce0dd46ea4bff97fe38343db89070a22144c3a48037235613142e385bd18223b9c6ec8ebd1d8d241e70687b7006e46ac7648d2d1d263044773863705d639bc48387571c663752696cec9006e46ac262815f1dd634b427b803f24b2376a775ce0d1d922ffc1758037235630440ac84c50b8e16f43988e73046608c46d78eb10f6a155a5ffc03717fe3832764ce0d0e923a4c70687491d8f00dc5ffc4c50b8e16f42ab815f05a639840ac815f04662ffa75ec045056647242ab4e33a50e25925ffcbff1b3930463ec87d31e991ede01b91ab098a1f643e987b71d7e191c6088eeb1d8530463db8ebf006e3af426287d90b8e16f43ea8c110e521cb47628e871c5719ac39382f10aad30466088e0d898a00dc9c14c118d621edc75f8647006e3af48d5815f0fb210743eb840b039219ac314800f03e230446e682c70a2a1d145384c1182be1edc75f86471821376e01b8907898a23262e393c28f6f00dc75e81592356057c4838de700be23244548e87056a3b0c39887b71d9215a46e690bb0ca23b1c3e28ea51bb650446d182331ccd15a628a80fb0ad10ad63ec87d30c9a0ad43794ddb812a38aa483ce8702b2057c4838ea50476368c5ffc06726e5241e0ac8037098a057c3da8da30466399c16993828f6b00fc483405f80be4b0a0acc03702b246ac3ec87d30f6a3b0c32686eb0e7a38323dac7b502be2ffa3dac7b5006e131427949ad85a6155a3dac159006e46ac0af87d90fae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5433687aa917718343d5487fa7de42d4660487ba29242bc32a484d801e0b1c161809b225921261408d9708da1084703802900de1ac43df82c2878f003c236828106662374a208177277202bc0119317078d101e20a840706d520fe378864b0a690a760e9829c905f0f6c1ef8be4905301447b987ee8f8b003c32691da8f7f003c293804e8f6f002c8fd47b58ece35da3bbc4571c411d762148e9c873310a41cc46c988ca1b223abc3e322991d3e233830f21e51d167d4902105aa4182364c3e326d1195e24d84991fee3ccc11a90308c43126c24c82748bf310742fc461b88ae0f7c807400f801e2a02309c5df06c5180e22a8e208bf300b416144ab861e195a254c4551659129e2159006894b17cc393855887431d543f743638256064215ad0bf285d097e2258190803b10e400e425788564dba0bfd0db02fd007619983e306dd005e2158e9c801f003c1b18256801f0ad412b84a5001e12a4255801d04be1d742fc874f0af6005c4a08a510b961f4c205841d005a296c16189cb01aa1b1405b8dd884bf095c25287410c05095e1d085710c06179c25384a90aae188430d85fd04be1c9c07a82570fa6205c86881710369095e1d085710c06179c25384a90aae186c310825f0e4e03d437b80dd094a184c3638697103a1b2412b89770b9a2562364c997155e12b4a1e8a2e8d8f06cc40e43a1894a186c3098694802f005c00791b3009d097e12f87d51022510c1d0425f82e2176412f46a7861e43fa252c4a7094a29542b884f2856b175c2ec8a5b056a258233cc5e50b2d195e233918c8c6f17bc2e546038bce4a522b4c3770f590ace1598eaa8acf0ccc220938c8a8b4f0470e453b838a071c417451b86224e0215aca8104af17f40078179003a295412b80d3056a299c4a5851b016a15f46e88dd30bf6434228dc94b043a2a1a1b1c4a7002e003c252857d09ea0d8c27944c5865a3cda244c0b50a35107e08c8eaa84af15dc12b42b5856a2a021ccc45709010ad60078179003a158412b80d3094a252c53380b5056a372c2fd839884af175412b4399894a37341cc43a18bf60e662fe90d086c71a4c04542b58a26144441942b3923e5132158c775023203ba12fc7d50bd2434212bc4a9094a506c29a86b1015220ca117c39924ed07c69cd80d083db4e6c30241e78c661a120afc6490fce478a0acc67911cd00de026802d10560b2a016c03702b200b4492887b1d1d0566016804d0ca623d2060c7c91d61025621b90d92899024673082311d0500de01b80911b3a158404a802d02be013470b408f8b2e1eba01bc07d0ac200b4a0180c10122382401b84fb011d02462b08091005900de3358036818301f42b0802d280619fc04784cf09f5024643d8924811f4f2c01640378ac24e0a016c15f011e158401b802d272e01e40f8803703ce3a4c0e48037005a0e44328815f255a03040f3809100fa023c2b091ab1d0e144474f81ed273a0e8412b402d805a3a1c04780c1012200dc0f3802d1d261cc443f910911d60ac2016c0c1006e079c048808f02b23afc01686370a22460445f88a90ace00dc0f38091011e15848d580fd01fe37b43ab8dd482b30304048808f0ac246ac0af87d90faa1cc431681591cce08cc74a841f11d20b3443b822f0a2a373485d87570c1a379c73a8ec50e921c9a117c03703ce024403e808f0ac246ac0af81ed89fa2ff20acc08f01821cc4048887f221223ac74a81590476399430187c31cf1056604880c1011e1cc443f910911d63a5428885612356057c60792d10cb22892060c03703ce129c048808f0ac246ac0af87d90fae072406081591d863b9c01685131bb201141178ef10cea18a43288ef504be39cc11980571d2e1d5c1598df103da03f4042883f2212398c3e28e1506c23ac212fc159006e08bc778815f00f246ec74b422f82b23a5c0ac808f006e08bc739815f272e1bdc2b0811c845f056404780c11d86144c6ec803703ce3b9c048802d0ac246ac11993a31be21d5c74b41598182023c2b091ab02be0dd415a81590a26370a0acc08f0ac246ac12f40c1812201f401b81e7011e158427e803703ce024404785612356057c2e38bfd01820ad477382331ce64e5c33e807923760ba467f40c1806e079c04881c91d263a5c119864d0722398201bc08f0ac246ac01b80c11da20ad474540c1806e3aec0608ecd0c62023c2b0809100fa13dc24e91ab02be171c2de87d30a2221fc6978a4d17fa22ec11d82331d4e39a430189ad1daa3b4c35086591e55030604880371d7600b404785612356057c0e4864701823b4431b8511230222fc479822f051a0d8c76981590e5246121b1c72d24e108be01b8ebb011e03047688511012200b431b9181117621dc323849d02be1f643eb81c91e324dec00786290cda19c41178ed71cd23b5493f83631d4d05663ec87d70cd618a43a08a708183023c2b091ab2215024601b809103ce3a2c048803703ce369431d828d1d76191c04785612356057c3ec85c70b7a1f540e482b521763b446e786370a22259445f88f301821ca43968e2b1da503063ec87d724e23b4c335874514e218a2048c03702be02446d2803f0116023c2b085c70b7a2412048c09102b2030212fc2b51d0d0566253808f0ac246ac3eb81c91a061f0c3de8ef51e0630440ac867927290306048808f0ac246ac77382b51d25) (ReplayFast.packedGroup 6 0x4b6a0c80690b7a1f4c3ea85c322f2002c00691fd029e06c42ca80930d1e207208ec0010826106408e941926220eca08ec001082610641db811d0ce20954a79411d8b8616f42cc84b1000204740338093011a089c01e8041005a106420983b719d223940968fcf1c7904b6096837906fa39ea096cdf726ee38a208ec4130b7a06ac2e18599000204742e385b5025a44c492181c0825b00f4096808c838312c4464412d802600f4258812b0002171c20585bd08324ce48ac855e823b171c2de84130832170c01d92ff011a01b40348067076606ac2cb9419023a06146fe81b6823b00b408e812d1c4e386c1a18df6825b0574741411d805a1064205836b08260ecc08e8eb91cca389c1c38cb0823b05740b18df681cb0004072849f1b55039600080e51d5a45e401e81631c2103960008e371c5d018612692fb023900c63af85ff2455000e046803d0321000600084990bfe412a000c02d0faa04b400086330c5a18bc72087871ca90006000824b0c7207bc09680610062000c1bb802d01ca070447588e9227245fc24c81ff03b239720ffc02d1c724b7c72481d9805644d20e0c65d0fa61f543428729103a125ca0740e5825a092c31c81ef0002018401880030cba1dec01687d30faa039447586850e521e5c40e8c07092e09ba072c1d9038204b4125863903de00040308031000619740e180e511c10766125812d0002018401887d50f2e297a0e0c24b025a0004030879300610396125863903de04b400080610062000c1c083850ef60efc01687cd0fa61f543cb8d45180e09bc24b8d11085611fc45688af122e039462c830d063632546a1827d0df6361c45140e584f61ad42d288a280070ddc030802d0fa638f47358e771cc20704319802b0e5e039432c81e70006016447588ed1cd244e44548e3911b639ec146879311c21a8473987550de2142c2b24061805a08cc11c8e3c806300040968639049607bc01687d30faa00c474d8e591cee125c32e8057040e21dc40e88e90e52079a018c001025a00b43e987d50cb2018402b8207006221dc72084c911d2125c3978e95103a1d5472a4061825a1964000824b005a1f642e385b50fa638f47358e610c6600ac39781e711d644e40ed88db06820a340308dbf03b220fc73940618496018400040e5805a38f401586590e5e079c475913911b60a3431981db068251246df80619f6a232a018c659040e21dc47487d30faa079c394872f0ea23a3a000c00f0ef604b431c824b03de0efc01687cd1b3a369c6cc8db11b2a360c24b81c30cba1cbc319822d03ce180447588e91b4a442489c88770a860b546c58073006202a404d80e50006000403081db11b63644216828d24f636e40ff820305a214b416691cb064a05143aa84dd1b5e187491c935b008e368a296c7cd0faa33bc67087f30e0211fc47088ad0eca228a0ffc42d0006070c0ff8385065a14b43cc87068a5b1a8c350852c81cb00b46ca822d0cba079c4759139006201cc47488770c66039410382cd06ee38e48e58db9241e06746c84031805a36543ec85c70b6a1f4c6c4803103b2236c6d7828d107f1d5441f86ec8ef704b431c824b03de1dec91f802d1cc23a3c7208e9b1bc621d4319822d05ab0b5402e80e48ef748fc033802d1cc23a3c720865d10ea08b40f3808d11d6010401d91091d0e494c6e1412d8c723a4c096923f1b5504b631c8ed9049639bc0f78ee9005a3944115802b274637b4096806f0ef504b631c8e93092e1f4c3ea881d0c723a4c76c824b03de3ba40168e511cde08ac01593a31bda125c1df85c70b6a1d54773904b11e60c6c18a812d1baa14e407f8515052e2b42096c5c70b6a472c0d791e5025a035a479c7d30faa2fd46028c07158647c41ad80ff115e2dfc42d81af1a662c722b4d035115d07be4798e93005a3904730822d0ad23a2c89288f31d261f5c3ea837721da07ba2b4c02d1c823984116865d0fb210743eb84130faa154c33a83011bc61c9c02e872903ce23a43de88771d4615a410348f38fa61f5424b874910391dee0ad8e2e8c5f00b4319862f1cb5092e31c824b0ef61d24175477b9d261ef4a088ea2849718e43bd824b281e3a4a3bdc6390ef6092e125938291cf4acc457477ba70600b472081c11d363a4c32c86331d1e072c3e9839111ce089c12881e71b3a23ac89c88f30056076c743864f0c963a7c74b87610d42350452c877a91e700b472081e711d644e431987d3007243ec2888e9703b619249f78e9e91cf01e472185bd0b86441c7cc85988497092c08ec11d272d23062e9900e90f31cf44804639801e1f643eb8639039619c412994110c521a7459992010c5619143a087590eb600b47478e411d363a5c7438e9f1d460704350849d0cbe1d8c45388c1247118e63ec841d08261f4c3ea88e710f2241c31c48798cde154c3a08727103a1a7418983008c7319bc2e385b50c724a4c34e8b330a661d6c7478e971d0e144469546398fa61f54479826504d2089c01687d51cc2390474d8d9d1d2e198c02b86a10c724d3493d8ea3128221e43dc87971d3e297432186ca90f3070c1038a1919de21e43c888e0928309943eb87d307ca065c997468f8d1e1b2a48fc02d1cc239041158d9c91cf1f4c3ea891f0e82239a48fc5bd0b8e1554483c7592759241634e87410eb24e0a479c74d11cf126440e48bf8fae)) (q (ReplayFast.packedGroup 6 0x111c2108339067618b406180c90045036605b80b5166100960ec93b9004a119ca2082810872105c05781ff01b20dbc1b581df05fe079c2c8812d03920f1c8e78ea110864e6419b8725239e1bdc0b885bf0b8a05cc11d830118410cde2df85c50b290c068e7817306021e5c5be43018dee16fc2e29269043204c42cf8c1f0efe0a5211dcb25162649a4098859f164107660ec80d904760c0415e94828603119c21c823b03b2009446e90c50502429c6c988ef0fde011486f85df060108ee0ec8467004a431421c90e5050208ec85381eb008a0cda180d1b500220d5211dc0d903b20af41b8864908ce0a0421c873f0f05076601288dd08ce4314140843921aa0b040f481d9068603b41aa41d988720a041608467004a4e04326873f21ca0a5409780710e9d036614080250872119c06c93d327721082096c07300f20c0206cc467004a010ca20921a8183195c06082371cfd030678e823b1fdd009621c84190fa61f5c016836d004a17e43248782804b10e420c802d06da1f5c3e987830fb2106421c802d06da1f4c0128819111e17fc0d9836b02321dd42e385b50c9e14cc06c812d165203bc634402588721064016836b06da1f6420e85c70fae16d43e987d508ce1c7c0c2802501ae0c1c18080c103b2193c299874710351c7e21c8419005a0db43eb87d30f061924096802115a9036606c80af27350046008800701a51c362f684cd01791c1ea2581988e03174405a900e8df71ba48a046cb88aa507c9df469b9c6222b2347c0e302620652344c7150ab204c437b92688ceb1c9409746598f461e74048463988564d5424146338a02112c2ef86e921be033c8b485bb220118be26693b68c5b0a0418090e30f8a0b02315c281018603b49ee417f885205fc1cc462982324f921cbc397020d180622b85c9884a174c51442bb8e3e1c64048402b805608ac02b82bb040d0df6336876f01210de61be837920410dee7ef837b1fa10c8e19193408b7b48cc8fc45a58aca234c96145438136010c007452da496502a293c11f07a6492c0bd44b18d4a19d404841818202121c0c0449f8bc60e1224bc859122a104a1ddc5d3201e0eec04a447f896e032c29a44139a6651341ddc0a907231ac45ed438588c62194855904f0ff2037437b8e02870342fc00b40e7808e0144261864f0fdd003e00780e6866f003c19b41dd801e07721a3c00f27a10d16007896e8687003ca3442eb801e4be216ac00f28650b460078c228597003c7894295801e303213ec00f0529069e00781a684f7003c760424d801e4afa125c00f235103a600780e88487003c9814239801e4bb2119c00f272508c600785c88407003c97941ff801e36320f3c00f0a4d0766007893e8383003c9ca41a9801e1c320b4c00f2841056600794268243003c9ad40e5801e46c2060c00f233d024600786288047003c011405f80ea06a41d5911c8063090c165402580864eca000c0e500021f6401281cb0062504c090815900bd018608592c08063009407280010062017e3eb85bd0faa170c89d941280630094000802d00be39040168e45006205946ca405f804a0394000805f03960e4401887c90c563a946d080390472018404887550ebe1d247588ea91d6a144432c90fa812300e4030862b0fa635041758eb50cb21f0c96890fb1d6e23ac32491391d621b1447d40618e520bac75a872b0f863ac43248eb680631f4c3ea803100c10096012805f81ca000402f408fa1d6384a02fc7c91d0500960728001005a00940ec808f02d21ca43aa875f0e92030431687c91c8a36847328ea91d6a048402f80571d2a4f149da8de511d6372475291092272010c7ad408f81ca19fc000802d004a09c40ec840b08320dac0e08be6804b00b42e385bd0b6a1f4c2e1807d011e02443aa875f01260c6c10180dd00ce497c90491310a7200946de84c91caa145457b8d2f189e34945a64025811e0244101800101ca019c92f92090462197439481d90c66079c47591390b6a171c3af87550a7200b420c840b06d608cc01281db038307fc0e04233805a1064205836b0fa612f47ac81db0dea0702118c7c91cc9080e04782030121017e32e81e711d245fc43b863300ba0b541038eb506f60de402f8f011c6a49ec76942038b7a1d7c3a493ba83b300b410181d91c89080e0168237046238f2048c001005a039433f9308811f0004209841901ca05a410183b3005a19fc1368091046616f43ea85c31c72023a119c5bd0b8616646004203805a19fc13680910816106490e836b040607045f34203a43a00b420c840b06d610743eb87d30f16192416183bb007604b45eb41ff8fa61bd20ecc237045a399208ec11d03b230d435d8c3883b31b1435e8cca823b333461d86bf19bd0396072811d0eb605a63e987d502d10476072811d00021f4c3eb81ff032e076465d41ff801e00b43ec87d70816106499c81ff0d9618a4338820304d61a72101c689120907fe30e869a83df0f246f741d9805a3a0c72083451d3d070601681c11c8a396c1a38dfa8383462c1a283491c0904b60168e411b860a5c74b411d81ca4c44000811d08261f5420c812d076a1e3c93d88bf028a07042ff88c901ba2ebc8488d3a83830474000812d0832104c1da927b0b8e16f43e987d510361d04955412d883a171c2de84130fa61f54096881b0e821d6418189190ab5) (q (ReplayFast.packedGroup 6 0xdb4158836a92b3275c45c8a94920f241c4ef494b88ae10a42e98153180605fa480c9671202189c30e87ab0396252c1df88430771252e54c8a9b08ae10a40e781c90ba6054c0bf87750efa046450483730882275c296894c920f174c29689569203259c21481cf0392241c5568a31120211443ae8153115e1dd43be885b14223aac08c83730882277c7b28956920f10a40e781c908ae241c1cc88af10b6245c54c809502a63aac69990dd0d621dd408c80a914120dcc5ed844114d202ec4eb490787962882480c3cb146123be4568865215621f2469c42b22f61f8215ac42b07aa0ad445546138c260f24477479b82e61e6a43ed04f13b64f8236bc98327c229ca347c49f11590c8622a845112fd08ee09a894683cf20244ab41358dae04d40f3868f10fa274411d83bf11a6073450e8451064222b443290ab12021f549478475131244a44f44901951a23ae3cb8e13131108ee010800d003e08ea45ec70d0b1121f634786d703ce0efc30a8627039e072401089d110fa1214457885b10261e0c1b9844312ce3d94544487d8dae0efc3478485115e245c0f3887d0042188c30a800d0c4e073c0e4801b0ae222f43c186ed06e6110c0688bdb0986235426689d71532236453448bd83ce21f44698135004215c42f3861d0396003400a801f0c4e073c0e4801b0fa6175c222880906e61eb43f388eb035e4ac40a480d50a024cac2e5942b117923ae46987d303ce1114872844f0dae21f43478615001a006c06890cb0986235426689d714d249bc4b548d589ea09a4279487d8c3a18540e5800d002a072443e48bd8b36162243ec08d0d2a09ba42ac44325611e6e3ea847721c91a3e4748a38847706bc09341e7826a1b5c47483ec826b23a451c86d707ca234c11388e9039a073c09a846f03ce1f54210823b037e2024226423b839a234c23781cf0faa108447481af0b7e061c41286150c4e1e143899205074623947ee81571f81079e0f382270dae0f9411d81350d1e11bc46988e9001a073400f81cf0392006c411881d035e1f4c068812508421fb43a78fb31eaa0a5c7df468f826a11bc46988e90c2a003400f862700361a3c0d7881301a204943c2844d21ca24044708e9e8d1f06fc2df881e8477270c212813508de0efc4df845308fa22b485581cb039e08ec4ef89d7028a0ef43c7938f13b216840d7871f12b908ee11d87a713ad0dbe2df81be847711bc0e581cf077a05144eb41e78dae0f941138135039a2ea209ac8e9036a234c1df8615002a189c00d81350b7e47dc3c281e708aa11f4456868f06de08ec07b89bf0ecb038c7d3468f91d206d42df91f711a61854313878503ce115423e88ad10ca1a3c0c5890721c91a3e50284550396073c0e487650ea22a6455687a703fe0ef434789f88ecb1df44758e4e83cf16fc0e681cf039225e44be89950efa121474f88af0842245c0c588eb22ed04d61df80150036113c1cd839d08e211b40f38e0101ee22b44578865215604d47d4866712f621544cc466781c6384c4fd4135802a006c23680f708e204d44fd897b27c227bc37b88bd099a279209ac015003611b407b8471089e0ddc0e58855142226640b680e3129637847cd8135206a199c103876510fa23543cd48558caa26223e6d0a310a91b5e7f689b311d2072c0e6801f039e258451a869309d213c44ac83db07a227fc50a87cd0f1e1b5c6cb91dd01ba3a140ce87a71302424452446d791d2291446989c70396073c4f182790dae11bc1d9814514791b5e49d81cd036a260422186d71e3e29223e6c1cb002a073c00d83b90f9a0ed4421846f01ee16f24b0c3df12b33fb44d981cb001a00540e4808d09de13a4815902d06bb3fbc80b863f0cd20194914835c8caf177c12f43878cae0e1a309c9c7079227121c3c9fd07a628521bdc00d003e184a1bcc95906f20dec7ea4379870e0de480b4959a0720de47ef494b93f6005400d80f722c2255a474c48f11d125163be89fc92831df44be493f8efa280a480c7d3141e25544b980b3023e36ea474c9010c2a189c47487d30f0a241e4728e9e920b1e5c516490191d2102c3e98499258923ee0e581c91d2639041168e6091e71854313878891d3124c47448ef945a1af451548eb9ef60a5c7fe422b839607247b48f0504563d8a474c1cd039e234c21048e5951223863be8a0491b73fbc796822b202d234e0068015003605c4068804e919707340e7843b26c24d2c21048c9941a1df455448bf94161df4551488f8dd211249b0487588d210fc87248498c4618540e681c901b61bac164421f887600340e681c900360c7410f93609087072c00a801f039e052c9b2814e907f1bac9b047f3945a27148788a1a8a7f14fc94f47cd8396073c90947c5a3e21e66457841390b6245c209479392a6038c4fb478b82f206d23c3c19303691dee22a845713311d462f1845507a610940e581cd21f237bc36588ad145a27e423687808e9f259c08f8a048e8f257405b89628e3f10bc514465787860f244ff462d861a21222dfc1710fa6112c87245378c3a072c31381cf07660ee423887aa8a6722b42d092d8878f178c365436f93861df44ee43558af614da1a1c99f0efa26ea19bc78111590c0679e84848477072c0e689d703fe1e044ef41ff8f4e4ad20f3c47108de11b44ef8979137e0766071835a825b11b4140830702e2) (ReplayFast.packedGroup 6 0x15621d7c3e511710e8630e86150d2d0e7646588e886ff0f7ca1e893908da24d41bdc8b727c5097e36f93608457100c3a389e2826b0e743e98135089208ac87281b90936232a115c48f04be11cc237844f073a29040108a0b084a27cc51383c108fa22b4196822b154a0dbe3cb90fc84e3282c5208aa5120a263a115c13508921e6c1ce827108d608aa138c13508921e6c12f4135801a006c09a80d10b7e09c424688e884e309c4006801b026a0354068818b031a1b742b7932b073a189c010882884e30e740de800d003604d406885bf073a502209ac13506f60e74a04839d04e20dba09ac62502690dee12f8271873a18a421f848d045716fc0db4135826a126c115825f873a06f2115c25f045604d40e581c906fe16fc225865708e60c943ad827107420d941bd43a18896177c1d0437f873a06fa12fc39d037e04d418f839d259616fa115c135073a072c0068015003e4994115825f004227645058125016e16fc227848d148206f41e9846f033e11cc7af8f6b1b8e37147008a2713e60dfc2b4425f873a29b2115c1350cae0e749694229885e293a09ac00d002a04d40458135073a08a42ef822a845304d41ce822904be08ae29b822b136108a609a88e9073a072c0e4853f037e06f42df81a3136208ac46180f91e4a3c7411483ae8a7f23a41ce81bf11d20e7499985be873b204c1ce43af802a04d495787ec873b24043d885bf073a11cc00f801508da052431384750c3a1eb41ef844f090a22b443283af0a7e151438885bd0f2e25fa2dec485115a2194a648a168a8b2634a1e8a208a7f189c30e87ad1462266409b81951536037452e857108f313342de43af88ea11b423983df090a22b4432801f002a0524313861d0f5a113c31183af1462266409b81950bce3f7c54d80dd0bfe0bbc9a143af88da11cc1ef8485115a42ac70988eb12fd0e763d881af1012240423d869b0eea1ec42df844f0c461874393847907be1b5c24288ad116242ac41a853f0f1e0e741d787cb0a8a056c3a2856124fa199c4bd909f13311d1633f87e720da1cc4397907c8a8b19fc7f087e70bfe1cbc836453f920211ec3d885bf089e0f7c36b84790c46187439381710bae1f4c0e58545077214fc42146d79556264c2f18793060114fe0988485115a219429f8999278e27ea29fc485115a42ac43285e502623d04847897b0dfe380c29f86d70ac641c22a2c7b10b7e240423d86230c3a1c9c7a0869b0896175c006801b0e8a15141b281910fce4d8470180d48e8b23cc34dc90108f61ec42df844b0bae003400f88090fde1a6c19282b9035e06443a2854502551d16006801f039e07241b6812a8d37188c30e87b110121c9c480844b0b7e072c0e781c9120e11bc7a0869b0f1e0e741b683df0e8a25ec4fd89e11c2610943e6474593823e7234dc7b10b7e241c2378f411202188c30e88090e4e072c2ff85fb0d361d144a5893113261e4c1ef835a9297266407187b91f4d24c637f87b920bd1a6e7a086230c3a1c9c4bd89fb13de0f7c24285b90d35241e3d88809120211ec2df81af08f1241621283c69203205c40488130f6216fc0d78a49089e2604a1e840308da2852470c36507d922e6a1e8a148e8f117c4c045378a6e1d1a43ac445218120ee22b845313f51fb61f8828e8f63205c0da81730bf617fc40488130fa6003400f887510761ec48728423089211143f68125117225c48ef895c9173293c42d88af1b6629144e389ff0ac61afc08f8fc68f6306d4311861d0c4e113c239846f0346067c39387ad0ab60a8c4b580b5152629243d88a150f2e3e4243ac1730fa6188c30e800d039a073c00d80d101a61124447842105de068c701483b902e06d453181731012204c3e986230c3a07340e78bdb0fda108423981a30e4e380a293c4290a4d1ec652289e30dfe292221fc1cd039210fc16088e88c5305cc3e988748a8b11e41f283268807278c49d8a451302539452443bb81c60c021b5c1271545054e0e781c908820daa0a7ca7d024f053c4b3812715120eec2a281cb039e07241ef894b12c6054c20183b50f4e241a0a9c1c91296054c4e28a311172203451541538852114419a862902a5151654488e112cd0eee544896711c22a24093838712cd049e544896711c2259c54483bb08ae0efc4b38615001a007c31381cf0392049c3c1896f06e61ec4406890687770efc214848102a622bc3ba885b1d560464470896f0776298c2a289d08f630efc2208a8311722742309caad120a384a29bc0b3016a27321c3c44112c5053e480896715120e1c3cd83df06a220340a78441141a24dc1a8821d090a1e64501414f92ce2404544838707be20343cd85d3085211ec30e8015003e189c0e4844d090a22bc42d89171d5634cc3f081190eea0dc429b8329064a0f943d8814f240a0bc44ce45378c3a18540e5800d002a072411d869701160a944984387901a007c00a814b08f6184c41d83bf0a6e0e1a41dc5d3085220ec49087e1128211545148a08907710a441d8863285e3aac08f897c8c27184c755811912b21dd484290bc8c27007c00a814b08f6072c4318921289a492c1df932512c61104309495983920dc44b783bf12b211544c9897911734bd445c495988521204457891712b12386470874f01dd25be0e781c924d52596059822a8c531dd4457862906e1258e0e781c912c3)))) (q (q (ReplayFast.packedGroup 6 0x8ac465831b11962ab40a7822b062e232c523845706224c044ee81cb039a3884456836b132a1e040f7846d14590c8607a81cb039a11d47a742a7890a47c41e98a108457126c11588cb104908ae24d88cb103a126c0a788cb0c46187430a87d508ea08ac227812712be291c1908243054e0e1a190c49b1196113c177c127068508ae4658a891196126c0d187d5039e18740a784750c2a189c0b882390316108c0e6801b002a003417581af0652188c37685ff13a22a0c30a862711961e1424d814f001a005435e822b05de0efc93283ed064212444ff877d1f1a3d2c07f908c89230efc35e8475039607340e787cb0a66168409890b1077a03743fe93f0864326044be8485217e199a177c6bd0c2a189c3c2832105de25f44a083d320fd0c864ff83db0efa41fa177c6bd0396073c22a85330c064f6409888ad115e16848ee8865122e1d7c3ef422b927624bc22a88ee8347049c4af89c7148a24ec77d8a46829f126c465814f103a1b1c115814f0346232c190849109360bbc4f144918456068c0e5800d002a072450a849509220c6429f884b13410bbe36381a31196126c177879b088216d2177c8cb0346053c11586c70642126c49d898101c6232c0d1814f04561b1c190849b1302189c30a86230c3a20f449d8a450faa005400f8149036a113c09b85ff05de3e542b18e03146d0c8622683210d9a25544fc8995145a038c410d09b026e50c2366c44d064210ac36685a11312251c36589e88ebf25048b689448d9b10ac24188af122e049c31c90c70d621dd44788185019e25bc4649007127d1b1e0d1849b25061e6c22381be8457126c363822b037d1b1e24d81a3029e05c422386c70456232c410422b829e068c465822b092a0c9c1f285b5036a05c4223881d0d8f1f5423890e48b6b11340d78343948e27fc1a8895e8457068c465822b036211340d7895f148e0e1c138c35113fd08ae0e58015003e073c115847107660ed43d3814a8457053c46586c70c4618740a787270c4e185441e81a31196049c11584911c0621220a7c1a3029e0d0c138444f82e2111c8724343863a2034520414f9196068c138814f063620343ea8171088e439422785f5136a431c31c87750d6223c40c2896f117d0c6e4068aa2829f232c0a74271951a068c18e831b04e20d0c2da81af148116d622389a313c624ec0e681c91302038c32a886b10a6020c462810086870c744658a470686257c21b85d3127607340e48a3701b6293c05a88631066248435882c9088222ac4ff4343863a0c6c370895f1346232c523893b14822f6c05480832a4203743a48e0284e3232c0d1831b04e20d0c4fc89bb154611344ca80e307ba0d6a1a1c8cb03460c7418d883b04e2003400a8a7d089a049c2fa808b0d9a173c99686390eea1ac4478818512de0d0c1f985b48d9b260c43d89e68beb033c37088f08b6b072c0e4875b055109c64658951126a25548a488ad2156188c30e86150c4e11342f38575107a24bc9f086f7129a16e471841a389360c9431386150c4618742da883d1196068c4aa8933127624bc49a8951229222b4457891711b2250c49c849f12ad068e19286270c2a188c30e85b5107a232c006801b0e9217d40d180d50d9a27cc010893904e11b3631386150c46187441e8e028beb188c30e86150c4e271c4ee8937153e20344ef41a3864a1d7c3aa87490b6a232c0d183c78bea189c30a86230c3a20f42ec880d0bf60f1c4f189f921e24a044f343c78d9a291c4ca8aad26020f1a366d3e90d9a241c53d8a72920f4fa443d8a7b13051b369408a368beb06ec09389811276291c4e389e312be3d9442c880d10ca195452445b5801a006c2da85f509360c9449d89c713c629049f481af146e257c06885d50af61b3435892208beb232c24d8a468b6b232c53e844d835e049a1b5c36b035e2a8a0d1c8cb09360c943a487550ebe4a0c0d18907244217740a741a38bea06e449d8a47138e278c9f48a37281a48840d185b50bba4394010844c92731c4ca404937937e21ec4bc49318efa431a2d9c5e70b65241e311861d0c2a189c4a88aa313e62a7c9f48a6c91d742ac43285e311d60662482c4411e3d2406098938891e71aec2e784570c71212e045884a91e307340e48447059123be727893691d74db470948cb826a251a461c4730a6d22e60e581c911b522de0f189f4860b0834079830490874ab47f548298bb61fba04bc273007e09b202dc3ab074a1082002c05b012e0012400c339022d154603c85508fdb194c9c847e98622438a3e6c44b270d1f2e21a92f50fc514ce22a8e210a664f623d8c2d11bf1068621281a088ff177423f4031805a00c22a8c02d0aa10df60e7837c8f271cec87a4757807a4c823a3c4650ead018602180608bf318fc9f34035869200d2119c40f0465102e20585f88e8b1b548ce46df805a39021c4c45107110b861e282e083f311640fc43fb87f62f3a36ec7d11b511b5e0ba8800834311440d0469b88a650121a2c27b0689199e2168fd28c531094636462585d21fa22dfc4351dc9107622d8fa48467107411945bd86761dca2b4c44b21be1ba4067918711e23bba2a2c2811f55097e224825e8a7f07340e787d508d6108229bc7d31eed123605a883288fb02a4067883312bd005e4ca898312fe005c2e793cf115d10fe23a8420880723bca1743c189ba) (q (ReplayFast.packedGroup 6 0x20442ff8a3b0f9e05b425184a108561154365926101ba0f7c24088ad0b5a173c1a387fd0e4a11e44f843478ab2380c2668a6a868b160c0f343438f322992190c6bb28990c6e2668688862f06148ad812a81d303a40d543138502101419c82c30fd2011400a42ef87c220ba176cae1293d0b56746951509890b4625084a3110d0b2e2b691b68577109408f94a6854f175c3f74295808213bc90341ed808607b213fc30d1b2d09f6236831307ce4fe213dc837110a214c3418083282e0f8495d8297048109c62b6878c84bf058c78741f3809207ca12cc2810615093620690e683171aec0c5424b8bce15b4804423b9976047c5a7423184b24dca006c00d0f6108b60068542843f003425841e7801a0aea0eec00d0cb104b6006812c839f0034426400f801a003a0e6c00d03b9072e0068346839300341a241c1801a469a0d4c00d05a9069e0068c8483470034168418f801a0b2a0b4c00d05290566006827c82a700340d3414f801a09ea09ac00d0499049e006824a81d300340744125801a08c2090c00d0381034600681a8812300340b44023801a056200dc00d0241005e0068090802b008c006c017044e07240e5814f001a005404582a50742063c409818f026a005c113812503920fcc30a8627039e03442218eff0035034630e8017044e04d40e481cb029e003400a808b054a2ccc0e6812507e6429c09380d08037003400a8017044e022c0c7861d026a07240e5814f054a2ccc0e6812507e6429c1d087410eb2247c0a9801b035e0bac23689d1078e251a0c7c135002e089c09281cb029e003400a808b07e6247c0a981cd037a06fc22190c082a7005c09a8227024a0fc209ac01707c2003400a8017044e053c04588b881a3003400d80d1002e053c4e3893b12ca257a092c017044e053c30e88e9087604949b08b3311f504960a7848b0739036e0ab81631fa9007e0ab81611e29005e00b814f135208ec0e581cd039e072400f843b26c21ac4014853f091e126429b826d0e9a206a00fc01f002e06fa00fc14f039207344d4823b088e0b049b08017003e0c5c3a689b3093206f43cd881e803f005c09a8950802f053c4d4823b039a073c00b813504be11249b086b1005214dc40b801f035e24ec4a9892f06fe079a00fc14f039207344d4823b002e1124160888f01b5005e0a789a90476063c00b81b3043d005e30a8627002e1e140a789a90476188c30e8153148e27fc13883db1d3e40dc1f6801f035e113c49d898108da278c41e8764803f053c006801f12ce049408f8fc082a7005c0c7814f135208ec093844d088e17d49b086b1101a068c0a98aac8347068c85f82a6834743bc8c185cf127d054e4aa89950ea2283a00bc18f029e26a411d800d039a073c0e4801b214e110486a86b10dc2054c1df83e503460dcc3ba80d3035e08b413f8485002e22b445790ab122e460c309427f93520fa44c083af149108b6406818e834726a40a7823b039a4354006801f2435054e4d481cd029e08ec86a801b0c0a054a0c7c14f135208ec146822d062e063c177843b26c22124297850b04fd063e0e581c91352053c0c7826b047608b418b81270345063e0a789a9047608b418b8127031e0bb40d1c3e903450c5e0a786230c2a111c067883e85db053c4d4822d04760a34006801b01a6049c28581a308764d84297827e845b053c4d4823b039a0724116418f829e26a411d861d0c2a072c0e681c904da1a5427784e909e2063c116c22d21aa0b0422382ee831f18544d4814f039208ec31181cd031e0bb406d86eb25ed0bb60a789a904760a3428580cf04fd063e30e86151352053c0e4823b0c46073431390a702a61bac0c28127034606c4012883d031d09c63be89fe834724ec09a895f04e2291449d8135148e257c0a781cd0392068c10e90d5214e28dc358847c84e309c4523427f8c2a189c3c2800d003e04940e4874f11ca3edc2088fc4845b053c0e681c9121623a2115d16d215e426a0ddc279246106e605d92731c39063e311861d094a1e320c5c5cf0c71053e0e581cd029e08ac18b83110636063c38b83430372260449d89c7149206ec280856f045a0bb43c088591eca257c0c58a3c845b3abc51e41bb829e08ac18b83110372271c18a89a312760c6c46586230c2a072c00681c900361bcc06a8a370d8a02dc7b38f6d0eb608b47c541b9831e053c115871706861dec0dc831b08560c444658483115e216c13f81bb13be3d944ba8a9b031708ac2b78501029e1c5c0c582ed1d5d09fe215871706861dec24188af122e22b40e581cd06420dac3c0846d04fe1fca1b5c9df21e229ca13fc16d2156219438b83430ef610ac3e78729059a413c70993e10706037c32f88a30d461c2447b827f21e2298a1a1c1cb039a11cc8ec4321930623644bc41bb863647c4457885b037208ac0a78717062251ac2b781bb12f23d944b3832105da26340c5c5dd02e2140430e8615001a189c0e79535000208e40c584c125f90c86701898e837708ac2b78501063647c4456814f0e2e072c0e68781093e0bb47578a90837308ac0a78717031e0c6c18881cb039a255c49991f1115a22bc48b88d9128651ac280856f125e1e041768eaf1299063e115814f0eaa0c5c40681b9039e18743ea86150c4e11d411c831b0622188c19081bb031e062c53d8a41153e25448788a6c8637) (ReplayFast.packedGroup 6 0x414617839117261bb42158483115a127c4068ca2872306bc59a85d307be14b2082c5e7101a04142bd85d5229222b43338279160e452445688910a02114c1c889cf0dee0b740718bbe8723114c2158a7b0d62101431c42ed8b7e007408e8d6105da326c58384b3160e4524456889110ca14042b685e70dda31bc5e4827901c64efc16e85a10dee18e44e783908967318c35e84b3177d0bb62df8b071ac20bb46508c2f1df61bca3bdc5a10c3916fe2df8c9a8ebf22bc6d945bf85da358400e811d160e11ec0da9149115e245c2b6842b298a1ac487784058b421b2c5df42ed823a00746b08105820a1e648a441058ebe358200ec11d160e3584202810505da1b2442f885b111a22bc406801d2292325a00ec77b0b7e47c46384005803a00123e5c01d221d1ec600e88268f3700744524785803a229a305c01d0c151a8e00e883085db358408e8405020a2c1c3af86a305da325a3bdd0f1185d1a8e2e786ed08f618e48788bcb101a1a8a3b2cb5b21e22caa082c105160e20346a3947f10b622bc25283831945041664d875f0dda2c1c08282ed977621ec4068d54820b2c1c4068105163221ec5b84105820a21ec5df4105a29222cc42988af122e173c31c86b1218e1dd42158bcd01c624c40828cd901060bb4610475f835e2d8a082c105298e0402202c11d160e3584202874f0eca325c62e86bd09663bec3af8bba896710ac07184b28ebf1d7c3b2c5cf0d7643c431c8453185d1d3e6a990f118dd1016202874f1ac61bb421584830ea322bc48b90071a8d1bb622a84531725101658386ed0ba62c1c23d8751043a45247bc8453115e22cc66390c70c720f7c42d888508821dd4358900f1d5602a408c9263080a302a3a7c74f035e2dba3a7c74f0856120c4578917200e1d7e0d78b5a8e9f114c379c1af16691bb66a984a519410476379811d1a2d132e265814a8ccf2e2c24f8c70823b358408e8b630362204424b839d977e127c6b3421997b64dc4897411d9ac220645838b631ac20e740d8874f10221d6410c86c9287a0d4442d88631242513408e853f0cce3bec680439d960e2d8c6b087510dda0e740d8874e873b1954a8c8867073a354a376cb630dda35823accd79043a3552376cb0703621d3c40886ed016a35523a8cca1043a325a3a7cbc9043a2eea37dc683047d16fe13c85be8de735840d98d168ddb35e46aa85631af2328c6aa85cf0d76038c081884f10a221944679029277d151618885448dd70f7461046cf88a6328a366c45304f23b6c70046c99eca430c62e46c787924a2a351cc71185e21ec624461387c6184a344c46302da1f4432a80e304f242443c78d568ccf50f4620431382420c4a0dcc6c503711966844916c8c4f176c86f85010dd2172c3b494712442193c47a800b0b11188e22081df0666258230ec457214a3a4230ac4732225184e21c83331c1e14fa2fac33307ca3df22ddd01521463a722dac2810ad20c3437d44dd89ba004c2c44543819e2f6a29fc867124e384c847878f02621b221c3c4710f4e0e1a262c64503cd12c62c1937e894b114c549401d803a29fa251c4cd0a0215aca9943878be60e1a250c5f102e215ac280870d0b9611fc2c28126893b17c404881aa85bf388416f88ac85a313343fc87f70dee1e3c16844918cda113624486968823112c22685bb0822195a062c0c501960052245c1dd09f2122632186410f9911f62ee85010ad61c3423f953500de00540f3809b1bbd113e40a81bc889b012c9da93710f99104602887cc878f15342cf43a188ee1e9c9084387900a1c4c412438581ba1c3216fc2df11d6082c194437f8896177c0738657009624f4261864b0f990dae3708bda868f136404642718a0217540b985e71bf203d470182710e464ec42c680010b950d0e2f1838506d50076529857107420d1c4a4801d1012204c1c38343151e115c1c188ad14f242ac280870d2a6a067437b92d70e210d0e53283431509007600e8a8a8687158c1bf401d87420e1c4a48343003a262c54781730ba611ec3ea83df06a214b450389d308820f1c45788b310b6245c4428eab1a6642f4a26811901521dd4358880d24c62a144d584059dde1a0c04181d104810f1e8a4875d13d6237450f43af899a4edc89187150b0616143a09191029e12e40934343870e0ebc1d0861b070602d41a143a1803a0e821d7c01d0ba60e864b481af13150e7642d90c2870f28ec0d883479316007600e8809068d0dfe24e84a128fe17442444347951e0dfc2b88347129d0e0e1ef839886ff178c00e8571102e204c1a3837f147e0f7c180437f8bc6118c06e80e313e228fc54b83df287a36cc51188ad11662194855888503321fe470981310dee1e3c2bc90e9135e08f60fb868304790d1e2f1846306370c6c06e819b212221b43c7892d0d9e15c426682d1a54e54d200eca8b068e00742f18a8e803b0d1c16881b3003a25a2168c34705a10dae45691f085a328ec0b687cf06fe0b442e783df06d50dfe22a842b28d90dae215942f115a2a3c1c28a6482ab10aca17401d8f9e05b425184a10ba610dc2d6888710b222b448a88671d563a343f0916d0eea00741b58155285e28ea1b5d08f03321154525401d8232055c8478a13003a28ca1a3c3470b420dac4088193036a15c422a880d150a4f644e986390d621aeca628a6486d7204451d43479292))) (q (ReplayFast.packedGroup 6 0x2b1429c475f89a61a2c2794759805a545a3a8c0e50a6d1d3e0a1809101ca029a384c1270b0a15349db43638b6216141b146f3a28e00f427c40e988e603a2376c0e525dd199e140830d0ccd00ae31f802a8dd700f432b46c98256005406186568d5b0a141644667888e479a2dac5450b69189e2c191f883ab030c0ea45f7867214da2f5c28106220b020fcc79703f1072609088b70391156e0728420880b15cc16843af8ae60eba1c8c0b10932126c00e881705c62c1c0108cd70bee2db2180c013000e04aa171c0b103663582058c01d1ac2204c058423da49e4caa05fc8ad1b6502c66b180bf016206d20d5c77b281502c668b8b07003a358405880bf1012359c22b823d03560b8c37b8db3115a22bc855885b0ff21684631940b16c506ae5838d17017e00746b080b1101208f46b385010bce175c3e981730b9636cc45688af2156224442d8c63084e06aca05877b193506ae2f38b3504f21d0c9188b4501ba11bc70181ab2446199a11ec5010bce175c3e9817321be189c05491451bf2359c6d988ad21562d8c64d86ad0c35041622590df019e1ba42ff8e98817f345c6b0801d016220240d783911b6502c668b8d61003a2c1c40480b11af2354c22b86c9016200746b080bf035e2f2468b8b0707be20246bc8485115a42ac709855b07be06bc5e488091af20d6c06e8485115a42ac709878f10ca423c09893e10dee15e460e90e903ee22cc44280830bd502c66a38b07003a358468b80bf01622c1c00e8d61020a115c5498b62820b20240828b70816306bc37580b11776178ca1e83df1b660c0467988ad1166037443290ab110a423c9f08e1302621bdc3c790e90af208f2058c6eb101206bc2028bbf14ee02c2375c8091acd07be13b868e817f345c6b0801d160e07bc6a98ca108a602fc364ca9316dd02fe1ef8809090a35e40d788ad017e2f220f7cd47160e345c00e8d610d9220240f78a9316e22cd437f86ea8d93345c6b0801d160e20240f786c90dda54644f680b18bc6158c1ef8db306b622b445980e101be21948558853106e423c3fc8e130b7e04cc37e86f90f221e1435180810162041a376c809035e2e4c37f81ef0dd7158c6d988ad116642ac41b86cf8fea1ef439b46c9803a20240f78ca3160e007440481af179a038c2b183df0d83121493e88ad10ca1ae60ad819482a714048b981528d671d1400b41d987be07621ddc3df0775075e291801483ab032400a41cd83aa075c0e6468f816e1afc14f46818eda199e08985888cbf1b9436980168b7f1a0435c87388ab735e43cb8d0089670eb43b787ba873b184497142ed8d1e120a0f7c4570d9d0736351878482b3216c854411d88aa2082082c15928fd007600e8d64817b178c22a818b0b9e10ac31c90c709061b0435988ad21564e3c9f0865f0ec612ca00ecd61023a007405e8105039a07bc17684051c420e461ce88ac85db31c48f88667115907be6318db3115e245c40685e90ada1404392855b01ba358c21586bd21de16848588bbe839b358408280bd003a04745838e57039a06bc6d988ad115e42ac42d8f6528d62dc422b8b6f27b2450c17141cd98e206bc3e28b2a820b2c1c08e80bd1ac2007408282ed039a07bc22b82cd0856120c45688b310ca42ac44283910e521c5c2df90f11776413c709908f01ba1e3c098940721d2302c0fb808307ba17ae3de823e8b7f115c2158483115a42ac62e89d51716173c9f08e130c72431c350865f0ec61b04259c70911f21e6a1c8c45708562c1c24188b3110a22bc48b88ad215621940f7847b0de21d3c8038c5d17761af4299904f27c2384c09880dd0dee1e3c2bc90e90652302c0fb808307ba08fc2ff872f209107be215839121e233cc0f78bba872331040f78b8a839b2c1c0d781cd0ec90bb66aa90f118e10736364815990b61d7a082cb07085620343a787511b6502f66b0811d003a04140ac81cd08f602f40da81cd050203d413f8b63082622bc24291f10dd502f66b0811d003a04140ac81cd08f606d41768d61003a04142f581730baa15b4280827101ea37e405e93450226172c3eb81690dce12d499542ed823a358400e810502b2073423d81b51ac2007408282e381ea380a124c7d7229d07360d784050856120c45688af10ca42ac48b856d298a073435886f721de16843fc8d66839b06bc2b694c51c061ac406e90ef0b42066c5df415988f6395c0da84750bd21f541408171088e033c8c38421021a0924482833b05c605640e642e38dce0b24024812a839b1d140e642498bfe162a082c11d020a358400e8391160e11ec17681b507222c1c1888405050210ac24188ad049235545dd81ef05c611b467942498e2e15d4202842b090622cc44288ad2156219422383110502173c31c86b105861d840e884b31ace0b8c827887d08da037412482a0896719fc5d883df0d262e0c041824085db1014140842b090622b44598865215622141768d531aaa2eec0f793e107be413c67986f701ba11b46a8830b047b08f460542ed880a10ac24188af122e0bb2202c45708aa2f321c8cb070e4a2034215839108aa11445e48bbb1742421c690868317050e466a3842b090622bc48b880d05db401c6b14105803a0a040828311222904166b0801d023a2c1c0d79359020a1d6422b8a931a8d04165ad8b6f11e62dc200ec11d160e358400e85bf05da) (q (ReplayFast.packedGroup 6 0x1ceca0049a381ae148a4a6c94d18c1268638b95348cef4a9c33b9532933f221c38649998ad613ea443c5ed0a02221a1b6c02d06d923f601f88fc85d70fe417549978d161a4400b49958faa1f4c40d4993841e1a2c1394933914a49622cbc9330b2d17ce14392ee8abb1f542f9855c931f126c893498d915a3bda4c5c5010ade17b441f89cf09ae26260118a7a930b126c8174805899a375c40284fa867f1dc419f409784da025c90c43a188ee36b449d83a10f4e05141de83e505a5260e37b84a287f703741fd497380ee052a39acb8d0e6a2e6a3cac10b2341007e00f8faf02b63c3a3c2c7950f091d1e3cb92248cdb0f8c19993390d2e238c3368746929312248c242e185c21fda495d4dd08f123a609488e88eff45b432c88670f721dfa474c4991f71225e1ed8fb88eff225c1a7473b8b96160c0b4473583a62e12258c77f096114ee4b9873487330f7c1bd41f98896177c9e4894882131bfc0fc8742800b05b421484570fa20e64457853b000902e639d869c800b178c21485d108ae0e64807870702fe22b405c810910ca00140cd4581a82a454a1fac27707ea48b20e3c04b001d07160e281c7114507e649588931252227c0fc44078bc605b43e885811c610ac60ef90d511d20ac420349818ba642823fdc5e30ff502ee05d8d851c3922d66d68145116925fe199837292fb15c46eb497b8b2e166c2c191bd193d190e22486e50c861fba4bcc4490dca22da4b5c3f312d60fc22fbc28108da17da1ecc77d07b240da475c0b515f6121c114464991d61054324497782e2111c21f497584fe199c09a42d18ae20b42101c3a9040525ce37b8ac88f8b2d6408f8cc4835306a40c841eb876a0ce40a541e987ca3e4a0d1c1df0faa1104860828308e20ccc0b9946503d607a409281a3240a1f144ce4971884e109461e496f81ea11cc88d46c791de04aa2d6c4550d8d0ff635f83fc8b0316042d6496389361d4a1fec42724de0ff44b144ff8e6a13fc06e86f7052125ae23691a2862700b4189496987c600924b3c5ed099a2584a3d49658d7e2de2362c6c51b01258e70e80bb248121860b588612815258617b9099242d24062668900928b47149db4901a15621942f693d7211e384c2e0890081b3036455b80bb15ad231622388c49263012c49840a781ca029a15dc3d30575030624c80c08eb3488c4a2434f885e0d3a1b3c3670eb10e961d2916a92bf138c98348cb80ce4a9213fc28104fd15464158550804b0c3c012436f88b20dba060c49b01811c1e22a87068817102c90a4673a8f6232c339847892bb114c22b8adc8ff7118c3fd4959823e37023fdc4cd0bda2194855819b03320374098947b24661bdc3fd859e92af0424002495586e61ac4779495387920e620acc44102b12546a7d88a4929f15cca3d494d98f21aec63d494b8dd64c124a4c1f50092011432b46eb80761baa4a3c5ed211524be6db892e928b475c10f431385020c4a453c54f1a4118de45386368f3f44343cf93b682b3245c0ac4943aa4611e22adc0410985056694e8158879f0f3c2ad479fa21a471208bc1d5030a045a377c5ed0f3e1bba465c4cd2682232a3cfc7fd0f3e063a497c4890d29232e26685ed28f624bc91988ca918b461c06788c4926724cc2cd473b927e1a5a352c0e505811a8e352866b0e761c9a324c64906e503860348a6e81bf038406f86a286c7166c2ca91fd06c5153e2f6854f110d0c4e10a83130f7e10824a0c1ff103514962f787fd0b3d04b618784ab042a04b2167c0290a4a1ac416743138676085c18946378faa18da3a7d33d027a1274284874e86af19041ab493f89a619b42cd493b8bde1bba49cc4fb09ea24de3229184926b1cf48b7469f8c221a7a499c5830f5924c692493b50fdd0a1620a8285076e1e8400b46278bda1bbc3d3862703cd16f62c185bc80f708440a3808709aa01ea497c4cd22c9247e27a84fb008e242e34884c2920f07540c28801827e20022abc5ed0ab2155c9538507120d16f63d085bc920f19cc8d748f9a3fa004447c48fb8b36160c8de48f99836052247bc4f309f601041c9488f8daa223a47ac07100ce09ca417c59b0b32134c417425fa532059412f48f38c1a4cfa2e2c5c5114d23c60ae8f1491df05d489948eb9f1e0b12474c1df27164352472d10d238e166a465c6a90e4d23268e5806f09b2166a462c2c10c9a4e42461d1ad20c604aa326c2c70c9a0b0245fd173032d22e612486d4914f170c74484208b8f171ca9a8000814f00540ea80a6868f18bc1a393b6869f0cb408f834e914b13cc02084fa911f11048674887906204d22d8c5b120b921f626691228e8b1ff43a2485188a22a4a3a2c74503b921363d383b890974f2c16248498502230a41fc5010ade155241ec573099a17b41d7809101d64e9a41dc1270dd920c60ba928c905f160c36a48278f121da42ca44b9897213e2376c6ed018e0052410cab5023e2b8a40fc4fb09ea201632284c2887f1f54140843e898b1334a9a8dd7098a13ea29cc539230d12862ee84a08ff301bc88e45398bba033c28085388fe70d142e546078da6181c3e647bb87be1eea3efc147027e00523e2c2d307791eee1e883db19591e6e8f68cb48ef70f445f64619867e1864944476f8c320cfa3b2c19d075d0ef619983bc8dab1b9c36a80168ddb1bb400a476385020c3416045398a6a) (ReplayFast.packedGroup 6 0x1e843d4865f050a078c16291b90c421a4469a4045882a0ce416182c7008a049a05dd3970b350266584807f04062cfc66d8cd1016a158c04c91171b5a06fc40584991902037466e84610dfe040c42790ab11221fd43c788b48133080c65981bf1016337422e83d10f2e02646fc80f5025e1bcc09886f7065646fc3fa4099996633743cb8cd11902042437f8beb0632264203fc20300fe0bdc66d407f9612080c148842f149e217444c807f05ee341c91a834e80ff2c2418e8291222e36b40df94b101ba20542178a4f10b2224442f85d1016a047c5508ca7050e35fc63a846104f2060c8f48181213a218405d82d70d6e198c03f850d06620cbc04c81cc863b0a4408f8203037e0c7417b8129061348d437a8fc085ef20540df4291a61e2d2c40a8b74850f1f443e78d7e815f077c1618d93015e0392119c42711ce1202117c5a10805080e0108b08828314042dc9328801b1ca40068822812f025c819400d816211dc3ea81bf0b662bcc0108729104a112c101933d001a395c95a872513960a442c991ff0f3a1c0c119849d1c32122437584b8801b0a340df8af300421ca465b800d19ca20940fc83ed08ee1f541e1832d0b6610b41928c8b29723a049ed8e7d04f211644228bfb111a05041364203851a06fc57980210e5232dc0068ce5104a07e41f684770faa0f0c19685b3085a067407a8325191652e413c84591d024f6c73e8379108a2fec44694e702831a3c49784a11a29003639488250e52208c14681bf15e600840fc844b0fa611bc2d98cb702e61ca400683250282080c99e822f00b6092421081e7072a12249ed8578845f1c64146933b0516195c00491cc84071f4c394828d15e600840df85b3001a112c23781410dae0c940fc8cb702e60bdc09382490dd6079c24490f717f609d4117826e828324ec058400d83f2112c3e9846f02e637e40ff80f51cae26bc95a872502821e9410183b123fe0f042448309050e0ca4936800c92cb1ac4395948f0f99192622082c50c920b022bcc26d17f5159e1f28566805f10dc2bc802e800b0dec00249558882431c31c877512a900be2f187d1005d255e34b94970d39212e836884b20fa1cc483b484ba0da212c397907490971cb483648298dce12d48f94125824a0ed23bdc3df0ef51c1e220897e8d5b175c32145798bc6499a1e6d06520de144c7c143c987920f741e68ce287932fdc1e48bf0897b112436986ac89774dc425e90b91051100e22b93f287a71614095433783261e2a172c4bb109500be0b586bb005d07ae0c9845708da17d41058c37159a0b9461980dd21220d6c07981cf0f1e0efc0f593fa85cb1c2c0f284551202073c4568021227e120a0f2c46d0bc611545ea85f5041630cc21283d321f20cdc3838403115a0b9409890ab03ca15e2385c47b0161073e2b881ce853f2c8c0d68b84830710cc0c1829e838b047c38581c4890f041c243817a929b158c8b8423d8ada175411e8bda8c2f183430b47bf8baa4caa362c6c502ca058c78646c59e2e05847d8441b929a106c35f89a888371b146ae4409964e1af45b04201965e25945af404f809e1efc014c41b081200a4358820087af089c01081ad17a633741eb89cd0dd649644ab89cf03f231dc24c928327b5273e255849b093253ac65449cd810633741eb849b09323cb24abc6eb00d50d2e3cb8d6c8567356c63b93e91afd0716196811f0695066e35d82b2805f10dc19082b3106624540178865038a06644ab819a863710ac9ae41e18b2e1c3c89141cf8bc60c6a008c0111a420c340f089cd04fe111c4e741218bfa172a008c30d04fe026c0088171088e274c0e788b70241274e79d801113a320740d9881a802309fc00889cf8876230607a81b483c31c5c69040d388ae2302008c27f01360c341408011039e0b0c02280d2839f1ac436d8029024100461868d2104fe082c140809b0022310c8da8909039e07847e6864104dd27361408f6121c520b6416804b0431272e3d1949c8303174405a81808fb31f5c3ec8016938f191c9d449c5aa3e423a4e1cb990efa2f124e0c9c11c9a41e43e0909293831dd43dc8e4d0f8e41ea4dfd3d518b126f6796902f01fe3dba4ddc0fd1f3926e660b877d17d126de22380e503aa0b02245c7c30f8e40c2182c4cd0916166a150c31106261c5c2ba80f3060a0a824dacd2b21e2314219bc455066e120a4c4c5e70b950b7e22b82de90e70f14439460b8a0249d22e3cbbf0adf05c438b856e8b6b033c2da86e90d4d0c4e223817106250486140846d0492034409043138c561c5c090c311050211b41248759042e0c4c09082c28adf17b4a3180f3107e15bc2ee85010b8e20c426b85cb018a160c4c442078c16220410349b38a0217b42e390ad131526c622081df1c5a1b544fa424da56a1c9412649afa56a474c6fc49ad83fe162a45cc281061e10ec35393b911710936259824c929f1c5c4a7484980d2052a3acc31121e519b621c866c817710cc05d44b3a23212ca384c4550eb117de0ba85f68de705cc424433f822a0cfa18bc317025115fe0b98708878f17b41e3440f8de604aa142c40f050912ce20a84b28523142414843c18afe0f024d5c74d154d26a635e8d5e928f14044a341d7818a075a3acc46308be32322dcc5b90eb248ca06cc0d91609269e229845716711abe11986ae86db0db485b473b8bda))))) (q (q (q (ReplayFast.packedGroup 6 0x21a444f8ece8397240c5ce85e3211e219445681cb07d236cc67041cb87da32bc0d98b4112b2205c6764099877e003404c8472829305240e5822f82f20eda0e5c391039617c4951839f00ea11a489081cb044a052406a81f702620efc3c7822f071e227444f885b125222c43c78173036250443ae83ed0f5a1a7c6888aed0c3e090c22e8c450fee1684a05423b82f208ec7558cc0845f0e7c23481cb02924574573839f01aa33bc3c78307077e06740d8891319c202a4214822f0c35072e0a4839f00ea11a494480d5072207dc09883530f1e072c5ce89c519dd072e1df838f1142227c43688b10396116c84781990b420b5466183e9121a34420e5c4990eba2e920a4c39f00ea11a4944824501aa0e440fb8131077e10b48fe814906a600643c7847303962c545ab846b1681072e0d983ed0e36072a239cbb31a7e33ac235c5e325ca45b2216c42d15fa11660d78ab2885b01d423483910be245741cf912124aa07dc0988459085a06bc04880f50f1a1c5c9508b4d16a6473c2b191c2885b00842164459835a1162234c3910cfa19ec33b445983622d42217c45108ae33ba1a9c131077e052408985950bc217945d98ceb22da21a444f8099071d0c1e1cf807504a20d4c905839125b63fa206ac391073e03542f7807529721e7c089814881ab0e442f789cb01aa06748ae92b50b260c1c17a8090860f11d43fe830681ab10bc1cf8075072211648fe911d0292044c3ea8475288205d400c81bd0faa06d442a822901a911662f7839f08d60fa494889cb212910be24c839f07d910b66758d0f0c5232f21fdc80900390f16045809300da13ca1e1c49920610f0609a86ec876f06dc1d8c00d07210e2e0068b6c865b1e5c22e87d1078a0cb4855889b10e6228c3fa838b172a126c13b93ec872b12644c2438788f61ca416f422b8bc608aa1a5c34b19ed0cbe19781e383c606f2197c32f1ad220541bccbd1001a35d21a7cf1b069d0dbe5c681ad16510d165cd81ad167d0cbe0c9832f03790cc6a1e8cdc865f35a440788151afe50f4683431d8dea126c81b43058c2222ea17bcc3711b2332216bc77d22ed0b1e3a0881a85330f6c1f08bea852341443969052850b0a1440c88111b010a166bf880f1af508a62ea85011311078e00680b0839b4a947d041c595f234344da8d38837f198c96740db81b63ebc0ae8fb883073d540ab8f5c830334bc35f8c5682f7334408f8b6682cf2be4084cb4f1a5634dc10e8d3882072d0c3cb8b6a81df1bd40948821232a3f0a048c00d0bfe00342ac819d00ff17fc8914045888e3e7a006c00d035a3294101807f0fe201141c38825246a1bd41f687290e26420c69a84cd20d640dc3aa907f0d42198438284c6808b34d4006804506fe177c225807f08ee080c0b984cd01de051409e81430206024431b84f9081e1bac0c8809d00290246266850901221bac27c4103801a06742ef84890206170428381dd0211040e3ea85f102e6172c1a2855e81df1334006807f008a0dfc40385df161206b468c87d5194a080c2f88df9133a037407880ef020615842a085490fd620c4902893b0152049c3d183ed11ca195c18284f9089a0124303832504d5040e4ce84cd0bbe1f542f8817309ee122408187f30aa9040e3ea85c10a0e07741e340ef801a26742ef87d50dd615fa03fc00d035a208c03f804506fe34d42b984cd001a177c2258dd709e61bac34987ff24b2050c53740999a7e1e5c675407f98620032022c00d035a34d482584a0801b080c667820316ca003408f87db246a03ba006c1bf001a080c59f915f07b6126c474400d808a35240df849b040600340df807f19b6047c0948499112d01fe234820302e61f4c2ed90df0dd2251c32882c5019a031c048857f09390036584800d01663192006cc65008a080c03f80991992035c29381030019026603f8d6b037e080c4058ccf0866047c0bd8859112235b469a870d01ba03d40dd8c9c80ff01fc6b4820305ee336ca35843302d6047c0bd885910be224444681bf08d2203c40a82871afe329c13c846111460a6479381d31a0e30946d6814507ce0fea03fc0451a960bdc6ac40459612080c285807f008a035c04c8167037e12640c081830b5233420c1ce1d10be20dc46885d10a16158c35f909d09fe14720c0cb09008a142c06b809902ce06fc24c82030b5230da0b3cb09008a026428580d704062cfc0df810389360f6c3a94099816a02dc5944045961201fc04c80450206059c06e80f5037e2c2440583db0936126464e81c5030606045b94183865a060a0e2cb4711d634120c1c42f045202d442c885f06de214c57d8d7c82cf2c2403f8099008a040c0b381830452174442f885d106e22640df84691016126c24c933d026207146828d09190e158c37f83db0e6e1ef491241c5869e1ee416a845908ba32a20c1cb47078606fc5a38b3716e6202c24d849903032ddc37f874682cf11243e982030be211cc14085c523fe04268fc8d348207341c5ba8d7b078610bc08f8229016a071442f885d10b607444298857115e3a74691846902064cf424d84990262059c03e8083184a09ac40d86752971040e06e8afa808b026403f8b091b5a03740228b7511d635ea022cdad01e206fc24d8493028a445c237817302060cec022865f09ae1ea42cd41038fa6126424d84930a1610841d983b7268e) (ReplayFast.packedGroup 6 0x11ec3c58121824205060838d388243079422b81af0b922d3a083c1e501f2204c69b41058dd21124090922081f3115c0f2847b0e52041411380f90baa041c0a081e9169e10a424188af10b615b413881ab064e1ba422481211b3d050608380f908ae07940f48b4f16aa120c12188ae820f03e408281e5020e05ac55c4107975e041c5a7814101f207942b6849f044a14e4456860318ad05060f280f9020a05040b5c49f1319041e07c845703ca10a424188ad093e041c22b8429090622bc42d88ad215603e40f2816b26ce463c08284570852120c0f280f9020e05ac2b685e71166214c37b928101ba243a0b5c0a901662f6c3748b86820f115c2148483115e03e40f2810708262eda083c4570852120c45681eb01f3115c57c8107169e10a407c410795f2068408284571dee0f7404188ad116621948558885020e2eb42f1951904560d6c0cc8e1327c2323c67480dd02621e3c37b90e903ee1bea083c10515f2079477b88b3106e214c0418227012617640d0872908ae02042b1816b020e112c054869d0cae1a0c95d89310a323d120d0caf903ca06bc0998b4e820b115c0f28105158606845fe8a9301022d3c0d78b7e8343041422b81e508f606845bf827117ba1bfc0e58bd5084e388413c88ad0dba224467480b10c1206ea0e5c10503ca06845bf827117ba11ec394832708ae06bc5a784290906187445785a110b6104c9b38c050152367a0d0c1050e52079423d849f115a12a430191f1169e2f542b48c04820b072c0828b4f03420e0c457885b03de2ebc0d5c1e504e210a457c8c51035632420f7cb4f070622bc0f281ef0487104c69c41ef83ca1ba40f780cd17b507be0f285ff0dd211242ea84bb265507ae24f81e4834310a422b82ed03c904160e5845703ca07bc0828243028254640d08c2b093e08ac4568ce921f207aa0a0c1e903ca04145c384571c4222b4448872903ca05c42ea80010fe211ec2f3856d045209fc5c781bb01ba10440a0427f8a0205c40008411264e14d437180cb0162221c418873b0189090e0f2810503d22b3c55c81a188ae06840f241ef83ca07bc12181af1571090e0f78aff044b0d0c0f241ef88ae07940f781e9176e08aca8c8ce91926127c6a888ad1c42315a0f7c1e5035e47c445681e5093e2eba0f4c1af03c9072e22b81cb03d233a41e5879703de2d3c214875d080622b42d090ab0266403c3a187f5157221c456c86f712dd07be0f281af03962eba0f4c1cb03d207bc1128b4e8467199c453827e844b07940d78bae83df072c22b81ef15722a4c5d641ef88f6445c05841e995f2115c0f281cb1b6622b485588b3106e04cc5a781af175a2e3c2b186ff0d9d072ea1e8ce903960e6456c8081191d072e6a885e308ae11b42fa820b03d2072c456886521561e040cc8e13082a53320f4c72908f60efc1ea82df1865079669e800d2255071669a87db08ae10ac1ef8481115a0714674943d175d07165d7886502e2000423d904f15f2038c648849f11ba07120e5d42f16ba109c61941a1884e0bb2099c457085205e407cc483115e216c5a7947f1a55037e8af8cce81031ca423d808103422072040c72908f6068441183df090a22b443280f9211e037c049808081bf11545498b4f03420f7c24288ad10ca03e4847904f01ba54644598837115e222c22587d301be324207cc45507be121445688650ac603e406e813281f31ca422a8a93169e068423d882307be121445688b310a602c40f280f903950796394869d0126301c041823283431ca411240f9890a22c442b88b3106e22bc467888b115a219422a8a93169e112c3e9856301be03e435889bf0f9a27d413f877503a2077c67481a11985072e39483df090a22b443284550ac607bc64a80e302671ae493e40df844e04dc67481310ac611b413f820b03d2037c62c89bf12e214ec34740df88aa2a4c5a7817103960792040c729044a158c1ef8485116620dc2df8853115a42ac432845515262d3c23d80b102661a7411980830102301c4d285e3209e4e3c9f086f90f22037c3c242338bca112c2ef8563020e02a432b89310bfe3d0c7a385170a1e1a0c2038c0681f306640ca85a70b42147405480f91b36195a112c1ef032611ec69b81bd08aa2a4c5a7818b08f620241ef8485115a22bc44d888b016207fc95a8ce90f1e04dc1c683ff06560fdc347897718ad07be69b819308f606f42b184550316202464983df01c61b020e5c5e30ac6115414684270d7e180c1c390b1124622bc06e86f7111607bc77c416b976e062c5d641498f32313a090d32b019a12ea04cc30707224954553809881ab115c119409988d245741cf807522420c1c06a839103ee04c41df81492946163404c81cb035e09c4090842f02d62b9c5a0870119cd048613881b101ea05cc576891301ae18542a58001024105ae1cf8075224209c40d7915d060e03d40b594d901ae244c57c416b873e035403a9121036206bc138824308ba0efc0b58b0b16a61c046a5416b873e03541838075224245740d881af04e2090c07a822502e649540fb8131077e18a40b5845916762d34489856301ae20748e182810fce102a0b5c62908ba1f4407a817302d610a41c4832b15f200044898a9301ae431465c424399de34445808b5710a234c20e5c13103ee0e7c1c880d500ea11a49448d3b01320efc0e58baf211e)) (q (ReplayFast.packedGroup 6 0x1f640e0408188b604dc04085a10efd02061a787b905a9017e1f1866d2061013604085a10b561f84196891480630a0421d84670841003e007805f009a194c58480311c06130a01bc5bd0f4245cc15185050fbd00c602f8b090bce194c02691c1105600c401b82450cfa1544050801701d249343fe854b22e62702074c6530142249402f8b090bce01348e0882b001e00dc12285510a96054c0d389c08143249402f8b090bce194c02691c110564f2c0078037048a167430f86a9117a043c089816e8063003c02f802d009a194c01884c3105601e429785f3161200542f3851f0b0e087c701403180be2c24329804d0986179c329804d005a20ac9e584df0aa200c401b800f0416028417d82f50b3a01e40dd8aa702d208a43b8858701f24d1407481b4837700b48a08c4b05d638ea050c4df098607940f7400f801e194c026802d1056017c17e80a105e624949d0867d0376005a0f2d04704320a420ddc1350b0e08a458440a1801e0be4492802d009a20ac329867d0a5603d42a681350b0e045411282391c7610e422181b4801f4f2c266802d009a20ac3298551006200dc9e58245124a003c050854d0b3a01e40dd8019263616243b489c083770054087816e8143137c2ce85d50a56154c3b08d690376212a007d10d009a20ac01b82450ca61674018822b04be0134329802d0216003c050805b06ce1aac0fa416f82de0792115c2f907564432112c5870aa61aca10cd0470e5e1cc482c41ef8ec2380c6b441eba05e26ec796405f809a20ac01b82450ca61674018805f03d6491412f41eb83d601344158037048a194c2ce80311e5a056c7ea41eb80be013441586530b3a00c40b181651e1e49140dd405f809a20ac9e584df006e0914329859d0062244c4de804d105600c4329859d006e091412f81bb033a017c8e6915506cd05be0ae86c481fb0a4c07e816f1ea107a61ef8aee83cb1b140e5c15702b63c420e2c957035106ee0b288f0835709ac95483b8835313f401441a18a2a400a0c0c6d900461f64856416787c21dea07ec0fd01f63c1a0a4c4fb005105061e68f7f0a223e02090c4f7005104761c084a68213110c0d440f9891e124c210408188ba0b82014c081005102f62ba8558810334d40d88d35102e02f404080f9169e08ec04080f9169e0d3469c40bd9a6a205c5d780f9169e34e469a810919d2184c05e4109a87a34d405ec8111a75020669a88110212020442d8d3b175e02f465d4109836234d2040c11d10c6248442f888d10b242ac4328d3501f22d3c408881721ba35046a2810919d206c45db904f1c264f849f180dd0f1e1bdc649812f04fa127c438808118ae0a74602410990ca042469a411d903234d2084d4c903622eda083cc431e1502f6a1e80bc81f334d40d98028817b14fc674402980523432040c1810d761af46274029817a34ec0838d390052114c08380f916aa120c4578b4f03ca104c040810701f21ca40b340f983ca06bc5d78107005211ec0588af907be12144578917115a22440b884530776038c07c85a1023a3144674844712761bdc16e82771e3e21fca5a8d3881f3038c366811d0dee24ec674402980523242040c1e50242203469b4029805207942b68080805303e422a802902122be40a08981169d050623d80b1010226b40904109824207940a48081024211ec08489ad0161042604081e5024200a407c8455084e2d3c3928e03214203742d090b0810304840f2880d021202044048d408103042409080f903ca0504040814990122bfa0a0c10903ca04844048d2e82130794090880d005203e408485cf1a9614cc385813703fe33a2084c1e50242203407c845500524f6458590f11a9503e609080f9175d041e40481e481f303e40f2402998a22be408381e5024220340148b4f175e34dc0f28809021205040408d2e821311544bb832b08f610ac24188ad11364ad43c780b107be07fca688ce8805307940908475101220341408af9020e04245da8bb7043a2eb40a4844103422dfc18690d503be26c486b80290e7d0686084810703ca04844048bb715f220345da821d175a05ae3cc8ef682932edc2e98f79172d04260908af908f602c425481e5101205240bc880d000222bc42d947f02d6104c084416b8bd2272c40482811a5e175439292b51c061e744478886829312a4457891710fe42f469c41418ada14e2083c10726b2048605e8d3a820f079405e8c5901f337e407a8725256a17fc9e640bd817a2ebc0908af90282041c22b81e50ba6428407c8c2b229212940a440f9817a041c0a08af908ae174c8508b8701f23154a358a93189d02f657c81e5028221ec083816b139247c405e88ad093e313a0b5caf903ca050408384571c4222b424f89b482671bdc048412183d22d3a083c1071a7207940998b4f02d6033c09083f9043104860f28133169e05ac0d7842b02422be407c8cbf172e15142f186cb18f905ae0f28133169e10ac0908af902d6280465c81af172e178c36580bc82d707940998b4f035e0712099c16b19d2254c57c8133115e104c0f2416b95f207940b581a108820ccc1c188af10b6245c6998eab289a42f405481190d621dd41b9813327960d520d0c42b0242041c22b8483115e216c11d419987ca188a0b5c0f91a6d0486090816b169e2ebc2128af901f2178c36585ad192233a41898d3682d7) (q (ReplayFast.packedGroup 6 0x1942788ff709da3fc4318865b1e41090e01484e71fe613c47fb865b09da3fc426388c722123fd47d992af04060c02083c185020d08ee9a485a48467196c263421987364a3a103c25104a605220c5c1a9009605ba0b5c819161105661e281a881c31edc9d784ca81ab08bc1a2405d978201745d3829d00bf03545e28bc100ba2e9c0d98b170036017c5c4831906a22e641f48159033200944938b9f17221d0c4088bc681ab01745d388171781017e02e8ba717820a4c02e8ba717820a745e0805d174e0a4455d405d88f6017402f881d1782017402f8bc704fe2c5c2ec8abb17862efc1ef8485116620dc00d87d301c22e7c0b58bb906fe03542b186bf171208cc5c886ff0e6e19fc01481818ae21334279416b8fa6017c5e3827f162e18cc5c4802907be017c5e0856d0a022f1c13f8b170bb22efc251870d08fe1bdc2a780dd0d9a2e42070c7d31782017402f8bc704fe2c5c2ec8bc3177e115c1ef8485115a42ac45888350f2e1d0c3fa8b910dee259406a856d1c06128c443841101964bf206acabb00ba2f0c02f8bc7177e09fc58b83df090a22cc41b8bc117720dfc2b180290e7215c4266867f09e5017e02e8bc307be121445789171782017c5dc84a710122f1202fc05f17820fec066c70d0051017e5e08809178a01745e183df090a22bc48b801b08262c5c0b8802900be460c3ba89c3088603345c480cf1052077c3b180d523de0fec3a2871081ab3c7c1f2938a819b2f044048bc500ba2f0c1ef8485115e104c58b891700be460c4e184430eea05c4215888b0036033423883e506660db2066cbc110122f1406e83df090a22bc2098b17005215b44568891173e162c2288b9123d2260c1fd405f978215b435886bd298a2e2202ecbc1048611ec0da80e108ae017c5dc8db3115a42ac0668b891782204c5e2842b02e222445df857b0baa006c11389871722035413c80a90d3626cc36186b50dee0b6416e87f50dba444402e8791040d038602f85c7177103565e081710bca15ec2ea850114f626cc3878180819b033c13e405f9576115c1ef8701162e142c00d8db3115e245c0b58bc501aa173c31c88ab1712095c3588b990eea527c85980c30c09006e066801b04f6006c37b818b178a08ec5dc85cf00be2e9c5c084571dee4cb445690ab0f721fd200dc0e104762ee40c58bc5019a2aec5c0805f174e08640b8808307ba43c45c4844700360c441408d9d12d63cb200dc0cd17822efc014857d10fa51eca9a906323de028c00d4243901a2f1a070c0e10486062c5e2823b1772173c0668b8100be2e9c5e0809304e20f742be8bc708ae093499689c306362c5c22186b10bb21ffc3b0806d00ce53ea070c23b1772017c5d3818b178a033455d8bc1052a1764049857d21e22e245df8717088e548c07087fe848703343a48242852b062c066805f174e2c5c126827b8e262f1a121c243178e09c65e0880d0199090e11d8bb903162f140668abb00be2e9c5e0824d162e176404990f10afa2e2422383110ffe548c54e423b819a2efc1218093047603345df8243012609c439e84a284e32f04066805f174e20345e38b81177e090c04982711dee22b485584570af61d8437b87f50f1e1c449708bda84e317942bd874d052a13a48f985b12981090e0668bc100be2e9c55d821917022efc2f280831dee22cc44283dd02e215ec2ea818b0052090c79683f107e6110c1fc8333006e09c433f874d0d1a1a1c1208783002e07442818f2906e509c60d48f33096a1f0c3c18f38848703345df802904771d24251421980be06d20c5c0cd02d7204c5e040cd95762e0402f8ba7178609ec5c480cd088e020c1ee8ef71166221441b816b178a15a45dc85630d0608ec95d824101521ac40e88eee82d705ac02f8ba7178203345c08bc3178e3bdc45690ab08ae09ec5c4818b04e22ee43589187019e18e489785a1048620b20b5cbc110122f042f4805f174e2e0455d80cd07ba020c13d8b89088e2f0c5e2842b1dee22bc45988b1122e221442b90071772461c0678119043204c43418029048220a41fd81d10e8a20bc77740cd84f62e245e18abb1702017c5d38bc1162e03342148bc7010625345dc880902d62f1213dc05f036a017c5d38b8107ba2aec041828d06522f0c5e085d91dee22cc44288370d0609ec12085610ac600a40e98bb9173214042f383f9054620245e286bd0e661bdc940855524b2133c7998b331e690a8e02f881d0fa62efc4cf84a3099a1c348ea95231331017e5e082931782017c14ec8191785017e02f8b8915760a445e0405f9782017c149c8171789017e5e081b3162e2e041498bc30d060f841a88b99093612641e1805f004a3f945cf952f17210a4e40c8bc0852306cc77d8b1684ff2aec22b80cd1712388445690ab178242842d0802904870b445df40cd885205e422b8bc1049a112412184830dd222b445785010ada2f6c99490ab10b602a406684bb26ce2efc2d082d084fb0dac5e0424d978a10ac22b8bc1049a2aea138cbc108ae2f0c0c585431771093654984830f322ee2122c8a90ac9090e58b8abb15262ee211dc397090908e6224865f1ddd08ae20b824c84330f7491d412588e204920fac467117107be3fe82c683cb183c17241cb882e12ca0e0c15d039506fe191804e837701740df41a78ce2271a0a9c58f0d0103a640482028143) (ReplayFast.packedGroup 6 0xba121c45b15d507a68138c5e83b715d42b98d3482a704dc5f94125806600a42b884f3114a0b8c388912309861ff434f4065806600a42b888a5264249640ed40398ffa43248764033805206bc72384e9024a089c043826904aa00cc81d902b2032058c0ae866900ca3eec4238fd6806700a40928261004e09a41168087011213a42b881af006640b40b1815d1f7a3f640c2911d021621247b886270fbe26dc12185090a4641143519534806700a409280330071049627481b30ae206bc2f3813b024a204c343868d0e8253ec84c806724b2232c0a98017255e47f442a88490dea16f2092c13b09d206cc2b881af024a122440e81e929b621240ff87a7128507a60a981db8e2a0b8a0a9c06711964abc42a83f301b5049627481af25520b8c2b8871123f211e495393210b06418c0b49534807309a412a826106b900ce01484e91c8e17640d98571035e179c0b883bf006601a401c81db011208b412a82610d161a4c3ec81530296053419c81130b96141c092881d0896195c9cf862d0e4e47aa0a9c7d9077e17640d98571035e179c0b8818f02a6172c28485070fbe005c3dd876706e1063e8fc84790b0a160c04281351192063c32b881c83b701a42ec81b30ffe110c1774033877e00a40d980db007a06140ae8032807300f40348e5f223a1d5c3af83770fbe089c116825504c21f6428480270b9618fc01c83d30b1e0d040ed886f10ee45fc92b84c70cca4082019c3bf09d215c47ed8f5d0a2600cc0f4806b24b20f2438a94fb0ab20ee495487fd060907a612a82610d263f4401381e929be352a083cf6f020e3ee2001c841000509c60d6822f0715037e40a81e3093600840d6812901be0c2212bc28b242e4b52129ce472046156a07dcf6f205e03ec7ce424d85c606bc006424598ee309c0e98cdc8467175496340ff89e241d4276906501fe139c83484f1046641d207fc8c7221203fa121c51904770a5c62d422d8d2200a2111c56d0f7d0866038826a840b13d448581488343179495688430cf105061e681a1028108063dd884a8273080459486bf0811047e5b4811f19a5015e22781bd00a735a464e80530f9a080c24d880b040a015c5cd8cdd095a0a6410c8bea80af1f341028223040607e409c880b00ad088e4058d69040605e41b78c3718ee0f6c2568bd904331a0c2c083c2840b1f34405820309320814104ccb306622e6a102c2030b6e0f6c1a5903880a706f464e87cd089605c4144828104061f4c24d84670062014c3b588b702d2389400b404d8f2e1df4218804c83770a0423688dd0d8d0586280856d2a6a12fc388415f8c96156a09cc1d3004d03fe31880332599021608987dc80ef11b4140859080c723f41e24061830a05ba02cc52f0e9a06a202bcc1300ba12b46b6405599ba1df46bf405388921f9c09c4027805200ec78e816102b605947d98fcb1fde009c7f980531ffe1ef43dc86351fee3ff4466925509320d944408fe711c20fcc1bb822724ad014e013803b1e3a05947f781611f66014c7fb824d09f1014e01d8f1d02ca3fbc0b08fb300a63ff41b287b280a7014c0138ff300763c740ad8fcb02ca3fbc92a8fe70cd246944668881118e44241d181611f6649747f8849909d60fc426482270d26081416692271ff64e940dd8f63045a3e5a013c03b1e3a056c7e581611f66042c0b28fef004e3ffc2c983a32689009e01d8f1d1c7e1b7c02981611f66056c7e581651fde01dc0308f63004e1ef43dc8ff71ffa1384272849906ca3fc426483f30a2603fc11384af23260212029c03b1e3a014c02a805700b23e5c7e58fe71fe6018c7f785470131018e01d8f1d00ae3f9c02c8ff30cfa01547e587c70f823ff48ab8ffe80c3042c0218061002a02749478219233100ee031824502be00a401d84ef1fee1f0c3de8ffd1ffe24f41d18fb302ae3f2a031c253005200ec285824506ee057c2718ff309de3fdc32d824309921b7c71f8fcb00c64d440ab823b119a3ecc440835f04463f9c10482cd0b4a00a401d84ef1fee138c12184c90e623fe425f859b0721094e122837702be00a401d84e31fe613bc7fb865b0082090c04c8fe700ca4694466888126c6495a122c0290076138c7f982451f66055c7e584ef1fee196c26388cd1102090c0af80991fce01943e187bd09323ff47ff83f1239e089c7fd820503760b3448c8f96848b00ec0208245239a09140af80290076138c2778ff702520b8c2cd824d8f864adc7fe424582be0d947fe8029007613bc3e18ff682bf3fbc01d802909de093201dc243099200a47f8803b09d23fdc3e486310f861ef47f78ffd1ffe44dc96d8fcb1fce19740ab8fb306ca057c7fc85110e62094c1138685048a23b2129c029007613a47fb87c31ffa1ef47ff87c91fde44dc7e58157257a3eca01dcff30052090c279803b0cca19843348fff1ff63f9c12a92db1fde1f1c17f8ffc80773fcc01d8ff1048613247b1851300664d4a01dc029048613cc7f9803b04a63f2c99088d504aa3fbc7388fe684a73fcc26388cd110248bc014824309e6089c46a82551fde4e147f3425180da4a92126c7c91fed090e01484f11fee090c3e48fee848717fc01484f11fee13b47f884e71fe6196c121822704a23f9c03287bd1ffe09348d287c3224a231c7fe83772212473c7fa8ffb1f661cac1b2815f1ff1093601484e71fe6)))) (q (q (ReplayFast.packedGroup 6 0x1341d881b700e2119421d849b0caa09e4848886701521e3c48b8d5716360b5a047c00d03c601341d881b700060c4c64e8729050a178c32a82e310da00a44968404810b021424c81e2810b00340f1804d00420a641d881b706263274038849b010a038c79695231f3902160f1849b00420ec40db8003045e035414f837900b71bd41ec404d83c60034407800d00420ec40db820925e20d2c0068729065e00c45d18cf51a12173c04788aa80630034394832f03c600c420e8659113a16848404031809a2f4a006c391001a01740c981b7037a029424c8021093601c400181ad02e2265440d805b012e031409b80cb006206340678f2d131e02143ee860b273d033e95a8021000625dc8c492350dea3f8a018c49b00b6008404b80c5026e032c0528021012e000c40d89950e4a4ad424c8021093601c4001843d035a05c47968963131e01a48fe91890b26447404680310322128c2d786f118e603fa065c499193a038c4c789191f39016e052800310361264010849b00e210f40d6817112761bdc0658c9d01c6016c42681f705b6225441c8101005202a491a86f5099a3e9c29288c31e11016e22f80e3103624ec37b87a7132a1264098819510d6214c449810107ea47a4054805b18ca193437740cb80062502062c0030932008424d80971a0e0a6c659407180e20296001801c812f0f6c1e88cb280e306cc0418c130366008424d8029012e029403e81ad07ce01c406280cb0416418c2f684cd07a62512065c26b04e601249fa40c587ce126c096407180fa029404b80290366126c0108071000610f40d6801120c613340628111028e53e410291cb0c9a15cc313881a818b06b4461407187ce06b403880cf230e230c4c981f480e3177421e81ad02e20f9c08a880103220314065807127fa23d208ac115009200b41e9860a822b0f9c135820b1185025e24d8096814b126c0528097893204540c28165012d04b603e825e814b029408ac49b00fa126412f41118936041a052c0a5005206cc26685ed004201f4001843d035a05c40c281890ff20d8c317853d0b82170c2c28583228e230c207803109ea119c45f85730e9648d463986f1132e126414c907e820f01f400f40a58a0217b406685dd0366008403e8003087a06b401484cd0ad6128c5538dd708fe19ac0f784b50fb20d8c2a788c8812f01f41474057893248d47e44053800606b40bc834517a21cd43be84991f91000e2ef87d3035a05c440b880b020e126c02982cd08ce015c00186e500620a04079809703aa17dc19e8115022205a4181900d078e0e4204bc203087a195c0868316800706b402e8817102a35a4101880b035a088c24d8817040607e40138499035a014c16680570fce1ac408388151ad2177c21e90370c7a029403386eb0006022c0969017012e13bc27884e920560e54290902c825b095424540a5835a205c02982cd00ae1f9c24d8499206e080c0fc810701ba20546b4880b0fa605c479680a505e603e41d2815b131d0296013863d04d6405c46d824517d61734a9c86f90ef21bf43e540538936041c40b88151ad2080c40581ad014a1f9c029812d03f20174013951918ee091424c82231486472c0338218825b205c40a8d69035a202c0838633040604b42b1849b014a1f9c0298223072a152448886ff1ad902962ef843d014a1fba096cbbd1ab6546464c40a5835a205c4058203102a35a40528107235a126c096812f035601c40a9806f09321b9424d8817102a10f40e6826b0171073610182bd055a0c5c32b41538932418c47a8152835746b483186c882a74b2406081aa825f029409681ad102e202c10188151ad212643728107235a126c2ef87d3087a05c4742812f0322472c4cd82af00e203e41358153054a06ae5c28c272a322f820a9c26b089a06ac3b7412f8406230a096c1ad102e080c08391ad20c6019c36440a5835a041c40b8203014a019c8e5812c814b06b40839063102e080c05291c90259029624c8815102e080c0fc81ad020e126c40587d302e21b8c368921701f20294096c8c30cad029628091cb0a5214bc037807300e2048413586a303560df414c9533014a40e2083c49b102e20540d6810700a604b4071820302f20d144058d69059a1f345e986ff07b6244410191d71f0d04b60d688171016080c40a8d69093612641118f9c820f06b402e81070dca202c40b81ad040620546b4822302a604b4071812e82a7126c24c8f9c825f202c40b87d307ae0732096c1ad102e202c10188151ad2041c11186e50c661ac43e995190936054c1138083025e04b464c86830ac60e441e187390d3a240447f412f893609ec1f7812f09563cb439194f2839b05c46548c270c5604bc01884ab04fa0cf40b44153902e10f40e6827b08ce18ac09784ab05021bdc0b4926918a6054c13ec667041a005213dd43d190d073640b87d3025a3272083c817040607e435888151ad2202c0d6849b004e0e440668223039a12649ef8349020e02a407d828f1c3213c424541cd902e126c40a8d690406202c0d68cdd1736082461b8cc92a3202dc640849912c612b48b381cd17d5088e14c83db19ba2e6c1049519095a3202078c1af099a1c3407880f5033a0584134822317b608f4023883a84f3168c82742698b0a19e20b5c175002900be017816b161500be0178b0903620172017cb0308c6) (q (ReplayFast.packedGroup 6 0x14e0c08002805715c40014011801a0834333804d088e0a040b88053002217042e1842105f2029c2c280b08023000c0068281088e014c0b88011041606bc026802b201a1f5c21082f905f6016c2ac85710051016e008800d04161ebc026830d00a60fb410684470b26019403b881d022e016c3b181a7035100ae001802b029a179402a859480cb003c4af900b04e901562668028805700ac001405380060044006820b009a083c1068447050206bc2068419067e0e9402988ef0c5609f2029c003088e4ac40ea833d0f5a00ae05885e50b310046001800d0416111c0d781710faa11d421f833f074a4ad40e5872500e2446a006c0030056004402683ed00aa0a040d780530622003412f8003035e0044150911c801b111c0b78077001a491ca1440538006004402683ed00aa014c22381af02e220742f4843f00ca05bc29e92b480cb0cfc0a6918911be447a015c011009a0fb402a805305020c3401580290d2601944e840778bfe000a038c0030bb205c42a6867880c30f4c2cc40558006014c008804d088e0a040d7805500c2199c03282e300e21f74034810b011a4ac48c38571099a01dc2798693103901de028892513e901c617180610cce0d1c1e98003088e461c95882e30022015419f811700da0492032c4750a610186001801100aa179c22385d901261ffc2b8806700da1e3403240558006013422381af0bb20c3404994db0ffe15c40338a6f0161014e0018055035e00442da880905c6014c186804d00b61f744bc80610f9a042c3758069011a17fc40985b7031d018600187dd02160fb402984472562266c019826c80b7000c0d785b510120b8c029830d0bca1bac02d894b243e25ea02dc6eb010e000c36484cd04d1014e00185e50dd6024ca6d808b00da165c49f837f00a50156001805b002201341f685b510121764058805500c2190c333830d04d601c400185e5088e473495882bd0f9a16dc4134071800609a4095816e80c3000c40985d900f601561bf805480b716d41bf8029009a016c26980b080b7000c0148011009a0fb42238809102606bc02d844d0cce0c3431584d112fa00540a687af00c2438c32f87e70e39016e02d800280570c341394011802200ac2fb89748057000c00885f708da0a042da8813088e17640158077256201140ea932100de0c2c4a4807080ef000c008802b0b6a204c2ec875700ee01ee321837f0bfe071203bc02b0eae00442da807180060dfc02dc5ff035100ae001804d07e6004440983b9092200ac37585ff031500ae00884470fa605c40dd80030022204c02683f3077212442da85f7088e4ac40ea802b012601dc03682b90f9a17fc47b402b8006111c03092b0802311b402d80030056461c026801107e6111c95880c30bb2011440e80710fbe2132038c003088e00ac0b881af009a1764022918700220fcc40e843f00e205bc92c822a80e3000c19c85e9264225cc1d491630bfe1c8449c80310291016e38b875880ab13e401440538bfe0562015c171050211b422382490056004469088d702d100ae0018171050211b4223824906ee013414680550192012401e804b00a60b2489786f507e623cc1779335055226e4812900520ce3cfc83c865d0055015e897800280ab01341f9846d088e05c40dd91cd08320eca029c75901a21b6c3f4404d8366000e0018b0880631a741168694804306a472582a4801b06940f981a88007078c13881b70062013401081e309360a64029803100420a640f18003093600346128beb0efa3cc2006c04d0042078c001849b001a30dc63a849900b50036026802103c60034407803103b60154122829900e2000c24d81d319b610d41048465003a12647968689012632743fd856f122a0bda02ac03100420a640f18003009a126c02b4031818a078c006880f009a008424d803108ca01ec1f38085019e06dc0388097193a1c5c256856f0416501c02a8c7719ba356c04783db016e3e149018f3e812f031400681e3093600c4067808507ce01ec23280a5101e013401082cd01c6025c06a805504c6337206ac4150bda42442e6878f0dee0ed44b3825722aa084c108850719fd025e04280e308be0b34062800d03c600c40db843d2872033c0b6880f00f60a1c232804d0042092404b800101f20cac06a86550b9a219c37b80df01fe31d481a8cda81ff245c026802105ee40d40f440df8bba262a06ac1e3001a203c6b64097810a038c16680c5001a078c24d8031036e033c1f3807b014a203c02680970dee21e40a785cd26d60aca067c0c500f60072042c021018a2e6c042877d03c60f6c01883e700f60c72018c03119ed032e3fd80288063003406281e3101e0084104834b006103160f180df001902960ed800c811f1ed40cb8400810b0ec41bc807b83c6000c0db404d801a078c40781e3009a0ec40db800d0876126c189808507ce023c171807b005215cc349809711ea24d203dc02103c60354006804d07620f6c0db849b07ce00a42b9807b120e03ea047c00d03c601341d881b700420c4c64e80e303b6126c04283e7011e33742e686f705c600a404bc5ed28f6133434988f523d5023e02683b1001a078c0db800300420c4c64e8a57093602141f3808f01c60a1c0388465287210ec04b805507b640dc7968f9d0052022404391ad232e26dc1249250812f10c4071816d03c6) (ReplayFast.packedGroup 6 0x76ca91808b14de025e053801c811704ec04981db00d2212404584cd12a101e655380b0802b0224043801480e700ac1bf8dd700a600cc133832880db118c08a40638fae161c092400d802200342ae4059a69e0afa027c889276d010e31d8e4b008d003e214800e806f24940af82c48047010c0f84021a85e1154a184017816e00da007c4371a4d001e0318079002e001c26884c100c601e400b8073018a089c0369293000e1344010802309b6016426c800f0ca61a640b640238c96087a010c6110981005e113806100c601e428080110052133c25a84b70046008424d83270652005c30f895b014245cc38e83c0802f005c36a8288804301e411380630052133c02c806b009e0494010810f022601b400f402180d601e40318227252600a425b800f00da407424c80211076039446281b48043089c010402380f2018c113929300da003c035809700461b840104023844e01840318079252600a4007806d012e12dc280801100d6013c26784b5004645cc02c81250eda1c7400a80c70549008e0358023029e1d8204bc08d00f2018c11392930052133c02c806b002212dc25a806d001e14043aa8749244203149f5809b288a0aa400a81250b0e0894068937880db01b4800407980c601ac008822725fa094403c806b035101e6113817700c619bc5994063844e03e403c8177266e018a03cc0e3044e4dd403580f9044e05243a0893680c7038c035801125fa232c090400f80d6089c09c807902a2013c11381390cfa018c00780598fb212d4000400f844e04e404b93970cfa016403c8063200212dc00790951bf20494035815102724e5c03c81b503ae043c04c4097801e089c09c807900c619f402c93971f324ad484a8df9012e06ba007c227027201e40319001025e003c0604063844e04e4008806b00f204bc97e92a503510166113813900c64a4c113806300d600440bb92fd0c820634035805911c506369be813880c7089c0078151027201e4035801100c6400495292fc801f04e400781b080c7018c0138235046e3cca0a8c139272e01e403580610c4a46ec17492dc80c7018c013413981c60b4c07c4097836a15bc208881c80c70d64796404789ea00a201dc22707e60fc40db82cf01061ca440e809708e2011c014803b2a861914031807709ea13341c84063816200cc1d081b48077316c39486f1044e0fcc0db808300c605443418f7520a202cc14b813900760d8406f40638d063cca023c22707e21ca440e83f3120a018c1418441044e011c3f686051f5a0b12023c18d0c924c740238392831b11040d140638e52089c1f883f3103a0a0c0dc8441051a0ccc031818d03470aac0d19150831b0a341a08729004e19240c682af207e410403b87312079018e1a0836506c2009c0c68f2f00ee018a0dcc471012e36dcaa191530c8e0d5c3028706836f089c394849507e20c9c19483f305025114482881c8367268448c4099803e026412f41b182ee0dd402b41af9c86038c17e80f882fb158c05a836902f906b65b4877d167906460c88ab48357004c0428643065105061628140806319ac01891850c8a04320a0ca430281069e03085ca834b021c0a441a195e22c0c5698adb161a06e455a419787be0f4461f419195e22c34587860115c5063e0088a7b0e7a03e2016c0850369009621d830f05020b0401686a70d62119c8668024831b39b488185f883170ca412c832683130f8456041418282316a0c0c515047500be55f8abd005e2ac20bbc01100d64caa0b6c0bd024a011c26086110c1a1372097c66f00d614045999293025d05ae1f983bd07e1056647d93b681a3005c06886ae818f392c49280c702b105a618689a282c302dc0b0816b0c150586008817721c103c606b809d214d000e078800282b709a400141598466000a0a9c6ad000500ce0198002826f0584001412fa632000a03fc07f000504ae8cd8002824b08a40014117847a000a08ac1cf000504464148002821b25f400141018826000a07fc2a7000503e6125800281c70b2c00140df90aa000a06ac4970005033e24f800281934ac400140c59c06000a05ecbdb000502de2f28002814f204c00140a5901a000a04bc5e90005023e4048002811b20640014085902e000a03dc811000501d60d8800280e315dc001406b8ada000a032c5fd000501862fd80028093176400140138bae000a008c5d5000500362c381e6801701340588003002200340268447035e176400592b1008a01ac009821500ea0fac02d40138006075448385850341002e180800302e2111c026800d0022002c0ea806506220b9c2f280612376458c00986190676085c095804904722072032c44705020c5a009c2810a6e004c2104061850219ec944846d075a0e9c3d38537002700b4032400b80220034026844702e2002c0098585021a042c4bb8061251206ec2fb802d022e01962f5881c80c3000c2f2867b0cfa167a008c003001a0834105801105c60184406900d00ca199c0958003001a083410581af00220b8c030880d088e4034032911d0b061514333804d219215d41a392470352394c2f540658006111c14092b103aa4d5c629859305f60be405e406180060b8c0088813001a08341058667035e0184032820f088e0722032c003088e4ac403281d480c3000c2f2911d00c101962c3833d0dea1dca02dd24702dd))) (q (ReplayFast.packedGroup 6 0x9e00d943d011e2c3a00dc00900022c2c581811d1619003603980288003000423d801b005200340bb84b50faa02c43138010801b002400d8029011e14040068027073a04845834027804e1b9c000847b003603e40f3944501a6160c583400d800211ec00d802900d6023c28087d5004e038c07c93ab00ce1c9440181bf01a600dc37386d5001a1dc402c8057096e03940938043084100de004879323a203ca013c029099a2c1a00dc027003600045878b0700d62b4c3bb88ad01960172013c0090036000423d81b50c66207200dcb07000600a200cc8d3012a403c45787750d6202a442d841f24c500060008af100f6021424c80190926013403a805d161e14fc58683331c1e2ad200cc01907b62b8a00cc04d01dd0006000801900f62c3a00ccb0700022bd43ea80290023018400885010e1a128c266800310624c540ac400195e21fc403a8391000200640ac80f8803301541c84001a3fa006426684d90b1a000408a4019a3fa03e407191ef262a043c2c28063000243b48fc4009872200243a48029021200243a4802900320674068401980121d2404b8099005100260308009007200a405281db099a078448c81b30e2e1404089400980c2006c0138213007204bc07b80190012028c046944500ca00a403c81db099a00fc029883d013204944a28207048e193c0da8037081e036c2c789c0806f110c9854027807204bc07b809b06ee00a403c801b044e133401f8053031e249401b815f004e04ac7b891251ed104ae00d822703b604ac892904303024112095c1db2036060480f4113805201e40ed84f30226052207bc12b00521d9407b40a3825600a42e080a301ee0674317412f805204bc2c2813f0c5d04be00d820b007204ac09a802900f2006c0ed8009011206a489e826e825700a403c801b03b613540d240398072253c0144039825e093401480790036076c266803f019e014c04c810302561c344528509002a1f7c01c412f825e00a403c803e825f02340da80290036022441e41298fa621d2092c0610fb242b40a74123805619ca090c02b0989046e48f80288063006c018411580220582089c1db04a5043e00888868173006c05c400d82ea0032084c02b10f9040e015847881cf004c07340f389e600a2076c0850509034e008855c81a300aca3d40cf805629ba038c07108fd031e0159534818301ac91040bb80361a5a05bc2e316dd02be00d8c1480c705d403140ad80360ca2022c049008902ae00d8326814f110405740a199aa06646354097862a006a03ed085094d017e02f8d6f0682047c6a68b69012e305c1ed8129093602d40be8fb91eaa01f41f3807511f2007a04bc08302f9017e1a8843106821bd45ac81ad16ce0f6c2b186bb0fca247441b92bb163e017c1f3807720e5017e5b38b59068206b421887e5122a226c5a1807500be107403d810281273d5c0ae8f5280f31a4c00d405b8056031c058405180ee032a023c02b018d00fe0158aa6806b2ba45a18cfb19e2087467c401b803600d404b930d005100d6046801b0e2e00fc188803515be4dcc95285eb0087111c0da403583b600d402189ab0051010e01a801b007e0c44046806103b6029c38b828920260154a7d8555008e448c07692a7036a19140e3837d2536002c2239278806b028401f80350e9a023400d831300160fc40a6805b0a3500d600d8311011a1c5c0ed80350ec206a401484d1036a18ac0058051011500fe0ed8043007e023403c802881170124084403f808600d4046803f012500d600d871703b600d2021c08d00c2076c053801b0e2e1d343ad808b29f616bc41f804301da03cc0da80ab008e434c08480b68157076c4658e4702120fcc1778140811700a4046803f899a02c201ac1490ab224cc049401b803601d401a8bdf0036029405d8035005230645fc83832146033a01ac02907c200fc04180bb01823bdc45788b310b6245c442808b06a234cc7558f65217a02ac056811902361dd43e1823f0482070c0e8803510de1ec40fe81fb190630b43838c7e811700fc06080bb1dee22bc42d947f014e022a060c03f01760344493885b000e03048618d1281a3006c0528d1f1912033e0ed846101620ebc0ce80c7925651ea05dc01b01a211bc06383df090a22b485580a5049a269c5b580b1028a033c3c7859b01764e5c0b540bb81760ee2068c0c700360f7c24288ad2156029412689a701622dac08180cf80521fd42668132818f006c062c24d169103060538d1c8117001c6a6403f95e2006c1268ab5003602944ae802903120934053808b0276093c5878b0d158e06442e980d3016202a400381a112aa00fc41e408b95e22b1c00d824d156a006c052895d03b609340148189014e10a424088af10b62c3c58681910162174c0698eab015204646eb8007124a25540d0401b8036022c97880a1811a06d2045c0a103b6022c3a0801b0e9206a40f280a103b6022c3a080a7154e0072050c0a70052007404cc06103b6133443e947b23d6051c48c401b811a006c18f80a70116026405b81b503b6028405840b783b60fcc37a82ef206e26f48ca40a181be048c402802881330c7c04581db2296491c04c801f04be4a6c23c80288133459c9cf92470296007a00dc0a5014e0264003801b158e02845f181d9185102862158007264622b40678c188133001c5fc408b8126) (q (ReplayFast.packedGroup 6 0x1214457885b021e245c2148d4d0ba63aac3f18119001e00141ef8485115e216c087800702f2047c6a68c090ace174c69981df006a02a42288954801f00bc0008029001e2eac00380b126b200ac2668129033a00da007c00501ee00346894007800a003c00380d31a39003e6238007989a0f7c24288af10b603640038d4d001b000402e80290017000c0584007800a0f7c24288af10b60364069810118b50016002808d07be001c032807d0ba60472003c005000e01541a88064800f0f7c002800f001602bc24288af10b60364003803880170f7c002800f00ca174c0cc807908a2006419a4005811a0014005800102f204d402a83df002601740b9808f01320e0c22b817f00b622b408a82bb0b4242ac01c80a9271e00a486f86e902221e5c8be878900f212dc00b400b800a00041ef801300ba03a404c845700b6045401c800300d60412002c001011a10a41ef800500aa017403e80e9023a02642d085d1080616ec01c805b0f1e01e40a28eb3000e0f940574005821201f2000c01b000200a4015817103260b8c266800d000a00dc008801d0016009c012401d888e00dc266802b008a032440f80c300d21f7c88f8977123204a2008c2e30326003400280370262023c266802b003a0044094914b01ba0324211803307be0082008c08f012a00dc02684cd00564ad439281ff0512077406380d123fa0044284806f103e472409d808b045a474c1004033812a0134266802b008604a48a5906301be207c37a879b0066416c826873120a900de266805f0e2100760b884cd0056061c00e802502b201fa012c10b002100760ff812900c23c7c4614011a3fa1f7440f4005809a00bc00880050dd60114025810c800b01340178097099a00ac1bf881f00a612240198267000a02e2008c04d00e5003602482e3009a025c03684cd005605c4280800d094603340088071005e03742a7844b0c661c2402180611a3e0f7c24288ad10ca06540988711026e4784060818501b5000600080a1003900060008193005201b40da807b16d5008e0a380ba803700040118059004a006c028402580f61e1a011c04d004600dc01483df02aa22bc48b88ad10ca02c43ed8171032600ac01284cd0132003401c85cf11b20ad403e8055004e01e40818242804f00ac0138904806f01340464027899a1e9c91e923329f2166a011c04d0046019404780988047008c01380be804702c401b808f0036028a000c0290002035419b808100f6008c05e8057024a04cc089931f01f2128c06587ab09322702011c08102f2064c04286b102ee045c071870d0936008c4af80e10932041c0e08f14810b02a403d8025106635ca040c07b010202d40bc80d7012a00ac012812b1f1204e405b80ec810300e4012807b1abe034c6304001810a03540148337004a01ec000402580da0072000cd4f01aa000400e807b00da35ca000c0b501aa05e407780f710b22194049801d120200944b4800100a9009603d8179032602940408243004a037447c80ce81270074432802b02f2064c48084cd02520374110906300f6026c22f81950262013c24c8157012503560bc80a1832600b2042c337029a001c03d828d010a03541a88865005202841218385072102160a6807b010a35ca0a6c01b0721020602a80810149052e388819d024505263ca804b009d028660c80a119f904be7c0816502c604ba08fc7c50d76047a084c0b30a4d02e6a6d80b88207037408187fd0ab1025e3ea87d3005d017e3fe807e8013033c08482f1012d0016055800501590006004805f000100d6004803480e700240394147801206aa007c009001d00ee01d8000828300240c540fb81f6000209fc009047104e62468000826b00240bd41338012185a097c487000104b60f580008257002420d406180c22582091c009024504a6004855681fb03f40004127859e0002092c009073904860048eee823b14b400041158e020002089c00923a1043ea3f800081ef087400040f5851e0002079c913000103be861800081b3293c00040d39df60002065c009201502ce0598000816b02d400040b78ac60002052c0091a15028e0048d28813700246554099801235c204bc0090e4d025600486f08107020c000408d8012346a03ec00918cd01e60048cf880cb00246b7406380122d9a02dc0091ac5016600480b680ab0024668405180122dea021c009064900e60048d4a806f0024693402f80122072006c00d0051009e23d80510161002e004800b1186155a006c06102e2034c28087d5009200443d388310b0611f4388400582e200e2000c005000201d4026800d0fe202140178b07003701b4014400d801200045818b0b000a00340428b110d76013424c849b156e20cc1908351033602a406c891b15ca046415888830c922b2c0e8868307c204b4120400d80f60016578800900022c0c585802700120004585847b1606001456983fd156a00340584005801200dc587801b15d21f4c00083df161611ec5818043156a02c42e88005070605fc02e88ad104205cc6d688910252237406e827724622b6a021c009006e2c3c00d8ae90fa60f7c5858171049a01741bd8adb007323740054037811e00240008b0b1606009e03e8b0c8037002400d847b08a200045858b03004e01741268ab50ba21c7c3ae8ae3115a03a48558b0f0e8600a456d80f500b5) (ReplayFast.packedGroup 5 0x100ba01d4000805d0052002c0028003049a001c1ef8b6916b2018c97a84a6800f000c062400580020174126808f000a0f7c001802901622dac22b8485115a42ac266804711820244a6e814a800b2d24001c0b100520024001800702f206d4002800d033e06740a2813d07da0fc40748077001e097400a801d088a049c06b80e7013a03c43af873f0cbd003e0018009000a05e40da800d033a05141f88077002203ca006c009001a003c00f4011899a046a007c00d02f2003a006c179001a00f4266804e801b13340028179036a00240018007276e166c2c1800d07e2086c98987a90306019c0089373027d0036001800502b60024003825d010e0224006818300221124352400d800605e48dc80ce800b05e40048005001a005c06d400d803200160068179036a0024001819d0286051409e801300ee0012009c179036a04f4006801b000600240038015024e1f4c00990570b1e14240d3400d82f206d40048023033a050c0a28167004201dc006402382f20024012401b82f206d4004801b0046009600c896d01b5008e0ce8143028a059c01084f10019008612f924501e9006e0bc81b50006002400d819f033a050c0a2813d004200ac002c007000a05e409680f307be0f443dd80d7014e1f1c0b28ce30fce02dc7a440218d1608b40018009024e001c3e984e904c2022400a802108921d4407282c30da6008c32f837d0961008e07285c5079e48f2010c007011e000c0bc80d7003b148c091401b82f2002400c84e90112013c06d401982f205bc007c10d099a0522004c003000e05e40078019127e008c133826504b605bc0f681b5001237e40214009811e12f40044019807e003c0bc81b50c5e37e406780eb0b0a00540554017807a22241a3400f8006001c0bc800f002e00fc016819d033e04f400c801501121d3c0b4804280334c840208052802f001c0bc802b005a06740cf81450286003c00180170892054c92d80190462099c090933702810066003802b0006003c0bc802d028a067400b815324b6067c00c803102810066001800f0056001c0bc802d028a067400b808f061a048a00bc005015a0044133826501fa0f7c1e8819719c610cc05b812e802302d40598c5a801f01dc003800302f2035c15c82b701fe1f4c009802d02e6039c08689090436027c13381a70b1a23da001c00702f2000c014400da54a0fc40b380fa8007000c0164007801e00141ef8485115e216c08788b3110a245c2148007001a353400885d306a234cc75587e301061a0c01d8241198a02a408c86b103a25282008c00f07be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40273 : (runProg 6 (evenMask 217) (s40273,get4 s40273 0) p40273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h60 h64 h72 h76 h80 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 Z3245 128),Z7514,(R u1 Z3 1)⟩,⟨Z957,(R Z4429 u36 36),Z957,Z957⟩,⟨(R u29 Z1483 29),(R (R Z5376 u36 36) u43 43),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2490 49),(R Z6186 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u12 Z152 12),Z3506,Z7725,(R u12 Z152 12)⟩,⟨(R u93 Z1070 93),(R (R (R Z4656 u42 42) u48 48) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5516 u48 48),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u60 Z2639 60),(R Z6451 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3827,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1195,(R (R Z4867 u36 36) u72 72),Z1195,Z1195⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5694 u43 43),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2802,Z6696,Z2802,Z2802⟩⟩,⟨⟨(R Z695 u16 16),Z4210,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1375,(R (R Z5201 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2083,Z5871,Z2083,Z2083⟩,⟨Z2990,Z6984,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3314 128),(R Z7576 u24 24),(R u65 Z32 65)⟩,⟨Z985,(R Z4490 u43 43),Z985,Z985⟩,⟨(R u93 Z1499 93),(R Z5407 u43 43),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),(R Z6246 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3578,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1120,(R Z4701 u48 48),Z1120,Z1120⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5573 u43 43),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R Z6486 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z3879,Z491,Z491⟩,⟨Z1249,(R Z5082 u43 43),Z1249,Z1249⟩,⟨Z1957,(R (R Z5738 u43 43) u48 48),Z1957,Z1957⟩,⟨Z2831,Z6798,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z757 80),Z4266,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1395,(R Z5252 u43 43),Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z5988,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,(R Z7112 u24 24),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R Z7647 u24 24),(R u65 Z65 65)⟩,⟨(R Z1015 u24 24),(R Z4534 u48 48),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u93 Z1531 93),(R Z5448 u43 43),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),(R Z6356 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z272,Z3639,Z272,Z272⟩,⟨Z1142,(R Z4788 u72 72),Z1142,Z1142⟩,⟨(R Z1762 u106 106),(R Z5615 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2751,Z6550,Z2751,Z2751⟩⟩,⟨⟨Z555,(R (R Z4012 u36 36) u72 72),Z555,Z555⟩,⟨Z1307,(R Z5128 u36 36),Z1307,Z1307⟩,⟨(R u103 Z2007 103),(R Z5784 u36 36),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u128 Z2871 128),Z6837,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4316,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1414,(R (R (R Z5293 u42 42) u48 48) u106 106),Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R Z6054 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7235 u24 24),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R Z7683 u24 24),(R u1 Z102 1)⟩,⟨Z1031,(R (R Z4593 u42 42) u106 106),Z1031,Z1031⟩,⟨(R u29 Z1568 29),Z5480,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),(R Z6404 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z305,Z3767,Z305,Z305⟩,⟨Z1175,(R Z4829 u72 72),Z1175,Z1175⟩,⟨Z1847,(R Z5653 u36 36),Z1847,Z1847⟩,⟨Z2776,Z6620,Z2776,Z2776⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4152 u36 36),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1347,Z5163,Z1347,Z1347⟩,⟨Z2030,(R (R (R (R Z5838 u42 42) u43 43) u48 48) u106 106),Z2030,Z2030⟩,⟨Z2889,Z6927,Z2889,Z2889⟩⟩,⟨⟨Z921,Z4370,Z921,Z921⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5335 u48 48),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2382,(R Z6123 u24 24),Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z7349,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3293 128),Z7531,(R u65 Z20 65)⟩,⟨Z962,(R Z4446 u43 43),Z962,Z962⟩,⟨(R u93 Z1487 93),(R (R Z5383 u42 42) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2497 49),Z6196,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z183,Z3527,Z7761,Z183⟩,⟨(R u93 Z1083 93),(R (R Z4666 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1637,(R (R Z5535 u42 42) u106 106),Z1637,Z1637⟩,⟨Z2661,(R Z6458 u24 24),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z408 1),Z3855,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1199,(R (R (R (R Z4884 u42 42) u48 48) u72 72) u106 106),Z1199,Z1199⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5701 u48 48),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2810 u39 39),(R Z6736 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4226 u42 42) u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1381,(R (R Z5215 u42 42) u106 106),Z1381,Z1381⟩,⟨(R Z2133 u106 106),Z5956,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7011,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,Z7625,(R u1 Z37 1)⟩,⟨Z991,(R Z4496 u48 48),Z991,Z991⟩,⟨(R u29 Z1503 29),Z5417,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2521 113),Z6256,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3595,Z247,Z247⟩,⟨Z1125,Z4714,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5580 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2719 113),Z6504,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3883,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1253 u72 72),(R (R Z5095 u42 42) u106 106),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z1966,Z5749,Z1966,Z1966⟩,⟨Z2840,Z6809,Z2840,Z2840⟩⟩,⟨⟨Z767,(R (R Z4286 u42 42) u106 106),Z767,Z767⟩,⟨Z1402,(R Z5263 u48 48),Z1402,Z1402⟩,⟨(R u45 Z2304 45),Z6006,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3045,(R Z7116 u24 24),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R Z7662 u24 24),(R u65 Z69 65)⟩,⟨Z1019,Z4550,Z1019,Z1019⟩,⟨(R u93 Z1535 93),(R Z5458 u43 43),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),Z6368,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3645,Z290,Z290⟩,⟨Z1146,(R (R Z4793 u43 43) u72 72),Z1146,Z1146⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5620 u48 48),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2757,Z6564,Z2757,Z2757⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4023 u42 42) u72 72) u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1327,(R (R Z5141 u42 42) u106 106),Z1327,Z1327⟩,⟨(R u103 Z2013 103),(R (R (R Z5797 u42 42) u48 48) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u128 Z2875 128),Z6860,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4329 u36 36),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u12 Z1419 12),(R Z5299 u43 43),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2326 109),Z6060,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7285,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7700,(R u65 Z116 65)⟩,⟨Z1035,(R Z4598 u43 43),Z1035,Z1035⟩,⟨(R u93 Z1582 93),(R (R Z5492 u42 42) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3793,Z340,Z340⟩,⟨Z1180,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1180,Z1180⟩,⟨Z1854,(R (R (R Z5665 u36 36) u42 42) u106 106),Z1854,Z1854⟩,⟨Z2780,Z6660,Z2780,Z2780⟩⟩,⟨⟨Z618,(R (R Z4163 u42 42) u106 106),Z618,Z618⟩,⟨Z1353,(R (R Z5176 u42 42) u106 106),Z1353,Z1353⟩,⟨(R (R Z2053 u36 36) u39 39),(R (R (R Z5843 u42 42) u48 48) u106 106),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u113 Z2927 113),(R Z6959 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z926,(R (R Z4394 u42 42) u106 106),Z926,Z926⟩,⟨Z1450,(R (R Z5345 u42 42) u106 106),Z1450,Z1450⟩,⟨(R u109 Z2411 109),Z6136,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3196 128),Z7490,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3300 128),Z7543,(R u65 Z24 65)⟩,⟨Z970,Z4466,Z970,Z970⟩,⟨(R u93 Z1491 93),(R (R (R Z5397 u42 42) u43 43) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z6212,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3536,Z7835,(R Z191 u76 76)⟩,⟨Z1102,(R (R Z4674 u43 43) u48 48),Z1102,Z1102⟩,⟨(R u80 Z1646 80),(R (R (R Z5544 u36 36) u42 42) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2670,(R Z6470 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1231,(R Z4903 u72 72),Z1231,Z1231⟩,⟨Z1936,(R Z5716 u36 36),Z1936,Z1936⟩,⟨Z2820,Z6753,Z2820,Z2820⟩⟩,⟨⟨Z722,(R Z4236 u48 48),Z722,Z722⟩,⟨Z1385,(R (R Z5228 u42 42) u106 106),Z1385,Z1385⟩,⟨Z2234,Z5968,Z2234,Z2234⟩,⟨(R u60 Z3000 60),Z7032,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,(R Z7637 u24 24),(R u1 Z41 1)⟩,⟨Z998,Z4510,Z998,Z998⟩,⟨(R u29 Z1507 29),(R Z5426 u48 48),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),Z6274,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z260,Z3616,Z260,Z260⟩,⟨Z1132,(R Z4751 u72 72),Z1132,Z1132⟩,⟨(R Z1735 u36 36),(R Z5592 u43 43),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2734,Z6516,Z2734,Z2734⟩⟩,⟨⟨Z512,(R Z3986 u72 72),Z512,Z512⟩,⟨(R u29 Z1261 29),Z5101,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1970,(R Z5760 u36 36),Z1970,Z1970⟩,⟨Z2852,(R Z6821 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R u80 Z813 80),(R Z4294 u48 48),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1406,(R (R Z5271 u36 36) u43 43),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6016,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),Z7177,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3393,(R Z7673 u24 24),Z88⟩,⟨Z1023,(R Z4556 u36 36),Z1023,Z1023⟩,⟨(R u29 Z1554 29),(R (R (R Z5466 u36 36) u42 42) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),Z6380,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3675,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1161,(R Z4804 u72 72),Z1161,Z1161⟩,⟨(R u103 Z1798 103),(R (R Z5634 u42 42) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2768,Z6584,Z2768,Z2768⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4030 u48 48) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1335,(R (R Z5152 u36 36) u48 48),Z1335,Z1335⟩,⟨(R u103 Z2021 103),(R (R Z5802 u43 43) u48 48),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2879,Z6890,Z2879,Z2879⟩⟩,⟨⟨Z883,(R (R Z4342 u42 42) u106 106),Z883,Z883⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5305 u48 48),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2338 45),Z6070,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7320 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,Z7708,(R u65 Z126 65)⟩,⟨Z1039,Z4608,Z1039,Z1039⟩,⟨(R u93 Z1592 93),(R Z5498 u43 43),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2605 113),Z6430,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3800,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1184,(R (R (R Z4852 u42 42) u72 72) u106 106),Z1184,Z1184⟩,⟨Z1863,(R (R Z5673 u42 42) u106 106),Z1863,Z1863⟩,⟨Z2784,Z6676,Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4174,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1357,(R Z5182 u43 43),Z1357,Z1357⟩,⟨(R u103 Z2061 103),(R (R Z5849 u42 42) u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2939 113),(R Z6973 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z932,(R Z4399 u43 43),Z932,Z932⟩,⟨(R (R Z1464 u76 76) u124 124),Z5354,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2421 109),Z6152,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3211,(R Z7502 u24 24),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3310 128),(R Z7568 u24 24),(R u65 Z28 65)⟩,⟨Z981,(R Z4475 u36 36),Z981,Z981⟩,⟨(R u93 Z1495 93),(R (R Z5402 u42 42) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),Z6238,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z218,Z3566,Z218,Z218⟩,⟨(R Z1116 u24 24),(R Z4686 u43 43),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5554 u48 48),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2677,(R Z6478 u24 24),Z2677,Z2677⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1238,(R Z5067 u43 43),Z1238,Z1238⟩,⟨Z1943,(R (R (R Z5733 u42 42) u48 48) u106 106),Z1943,Z1943⟩,⟨(R u103 Z2827 103),Z6770,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z747 u16 16),Z4250,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1391,(R (R Z5240 u42 42) u106 106),Z1391,Z1391⟩,⟨(R Z2238 u108 108),Z5980,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3012,Z7087,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R Z7641 u24 24),(R u1 Z45 1)⟩,⟨Z1005,(R (R Z4526 u42 42) u106 106),Z1005,Z1005⟩,⟨(R u93 Z1527 93),Z5439,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z6288,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z265,Z3620,Z265,Z265⟩,⟨Z1137,(R (R Z4774 u36 36) u72 72),Z1137,Z1137⟩,⟨Z1754,(R Z5608 u36 36),Z1754,Z1754⟩,⟨Z2746,Z6528,Z2746,Z2746⟩⟩,⟨⟨Z524,(R Z4002 u72 72),Z524,Z524⟩,⟨(R u93 Z1292 93),Z5114,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R (R (R Z5772 u36 36) u42 42) u106 106),Z1974,Z1974⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6826 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4300,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1410,(R (R Z5278 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z6024,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7227 u24 24),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,(R Z7678 u24 24),(R u1 Z92 1)⟩,⟨Z1027,(R Z4575 u36 36),Z1027,Z1027⟩,⟨(R u29 Z1564 29),(R Z5472 u36 36),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),Z6388,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z3735,Z298,Z298⟩,⟨(R Z1170 u24 24),(R (R Z4816 u36 36) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z1809 103),(R Z5642 u43 43),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2772,Z6608,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z573 12),Z4124,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1342,(R (R Z5158 u42 42) u106 106),Z1342,Z1342⟩,⟨(R u103 Z2026 103),(R Z5809 u48 48),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u128 Z2883 128),Z6907,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z906,(R Z4350 u48 48),Z906,Z906⟩,⟨(R u60 Z1428 60),(R Z5322 u48 48),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2359 109),Z6084,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7334 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z7720,(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4651 u42 42) u43 43) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1604,Z5505,Z1604,Z1604⟩,⟨(R u113 Z2615 113),Z6440,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,Z3821,Z354,Z354⟩,⟨Z1191,(R (R (R (R Z4861 u36 36) u42 42) u72 72) u106 106),Z1191,Z1191⟩,⟨(R Z1868 u108 108),(R (R Z5689 u42 42) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2789,Z6684,Z2789,Z2789⟩⟩,⟨⟨Z671,Z4194,Z671,Z671⟩,⟨Z1368,Z5188,Z1368,Z1368⟩,⟨Z2068,(R Z5859 u43 43),Z2068,Z2068⟩,⟨(R u60 Z2950 60),(R Z6978 u24 24),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z941,Z4414,Z941,Z941⟩,⟨(R u29 Z1470 29),(R (R Z5366 u42 42) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2470 80),Z6178,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3235 u64 64),(R Z7507 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3246 128),Z7516,(R u1 Z11 1)⟩,⟨Z958,Z4434,Z958,Z958⟩,⟨(R u93 Z1484 93),(R (R Z5377 u36 36) u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2492 49),Z6190,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3510,Z7727,(R u12 Z158 12)⟩,⟨(R u93 Z1076 93),(R (R Z4658 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5525 u42 42) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u60 Z2646 60),(R Z6452 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3829,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1196,(R (R (R Z4869 u42 42) u72 72) u106 106),Z1196,Z1196⟩,⟨(R u109 Z1905 109),(R Z5697 u43 43),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2805,Z6704,Z2805,Z2805⟩⟩,⟨⟨Z696,Z4218,Z696,Z696⟩,⟨Z1376,(R Z5202 u43 43),Z1376,Z1376⟩,⟨(R u109 Z2121 109),Z5874,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6987,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R Z3315 u124 124) 128),Z7582,(R u65 Z34 65)⟩,⟨Z986,(R Z4491 u43 43),Z986,Z986⟩,⟨Z1500,(R Z5408 u48 48),Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R Z6248 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1121 u24 24),(R Z4702 u48 48),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5576 u43 43),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2694 49),(R Z6488 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z502,Z3880,Z502,Z502⟩,⟨(R Z1250 u72 72),(R Z5083 u48 48),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z1960,(R Z5745 u48 48),Z1960,Z1960⟩,⟨(R u103 Z2832 103),Z6800,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z758 80),Z4270,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1396,(R Z5253 u48 48),Z1396,Z1396⟩,⟨(R u45 Z2300 45),Z5992,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3042,(R Z7113 u24 24),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R Z7652 u24 24),(R u65 Z66 65)⟩,⟨Z1016,(R Z4536 u48 48),Z1016,Z1016⟩,⟨(R u93 Z1532 93),(R Z5449 u48 48),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),Z6358,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3641,Z281,Z281⟩,⟨Z1143,(R (R Z4789 u36 36) u72 72),Z1143,Z1143⟩,⟨(R Z1763 u106 106),(R Z5616 u36 36),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2752,Z6552,Z2752,Z2752⟩⟩,⟨⟨Z556,(R Z4014 u72 72),Z556,Z556⟩,⟨Z1321,(R (R Z5131 u42 42) u106 106),Z1321,Z1321⟩,⟨(R u103 Z2008 103),(R Z5785 u36 36),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2872,Z6840,Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4318,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u12 Z1416 12),(R (R Z5294 u42 42) u106 106),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2323 109),(R Z6056 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7245,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z7689,(R u1 Z103 1)⟩,⟨Z1032,(R (R Z4594 u42 42) u106 106),Z1032,Z1032⟩,⟨(R u29 Z1569 29),(R (R (R Z5488 u42 42) u43 43) u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),Z6406,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,Z3769,Z308,Z308⟩,⟨Z1177,(R (R (R Z4831 u42 42) u72 72) u106 106),Z1177,Z1177⟩,⟨Z1848,Z5654,Z1848,Z1848⟩,⟨Z2777,Z6624,Z2777,Z2777⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4154,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1348,(R (R (R Z5172 u42 42) u43 43) u106 106),Z1348,Z1348⟩,⟨Z2046,(R (R (R Z5839 u42 42) u43 43) u106 106),Z2046,Z2046⟩,⟨(R u49 Z2895 49),(R Z6947 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z922,Z4378,Z922,Z922⟩,⟨Z1440,Z5338,Z1440,Z1440⟩,⟨(R u45 Z2398 45),(R Z6124 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3182 u64 64),Z7350,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3294 128),Z7540,(R u65 Z21 65)⟩,⟨Z967,(R Z4450 u48 48),Z967,Z967⟩,⟨(R u93 Z1488 93),(R Z5384 u43 43),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),Z6200,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3528,Z7789,(R (R Z188 u72 72) u76 76)⟩,⟨Z1091,(R (R Z4667 u42 42) u106 106),Z1091,Z1091⟩,⟨(R u128 Z1639 128),(R Z5537 u48 48),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2664,(R Z6460 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z3856,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1200,Z1200⟩,⟨Z1924,Z5704,Z1924,Z1924⟩,⟨(R u103 Z2816 103),Z6737,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4227 u42 42) u106 106),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1382,(R Z5216 u43 43),Z1382,Z1382⟩,⟨Z2229,Z5960,Z2229,Z2229⟩,⟨(R Z2997 u106 106),Z7022,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R Z7633 u24 24),(R u1 Z38 1)⟩,⟨Z992,Z4498,Z992,Z992⟩,⟨(R u29 Z1504 29),(R Z5421 u36 36),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2522,Z6260,Z2522,Z2522⟩⟩,⟨⟨Z249,Z3613,Z249,Z249⟩,⟨Z1127,Z4718,Z1127,Z1127⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5583,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2720 113),Z6510,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3884,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1254,(R Z5096 u43 43),Z1254,Z1254⟩,⟨Z1967,(R (R (R Z5754 u36 36) u42 42) u106 106),Z1967,Z1967⟩,⟨Z2841,Z6812,Z2841,Z2841⟩⟩,⟨⟨Z776,(R (R Z4287 u42 42) u106 106),Z776,Z776⟩,⟨Z1403,Z5266,Z1403,Z1403⟩,⟨(R u45 Z2305 45),Z6008,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3046 u124 124),Z7120,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,(R Z7663 u24 24),(R u65 Z70 65)⟩,⟨Z1020,Z4551,Z1020,Z1020⟩,⟨(R u93 Z1536 93),(R Z5459 u48 48),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2554 113),Z6370,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z3649,Z291,Z291⟩,⟨Z1147,(R Z4798 u72 72),Z1147,Z1147⟩,⟨(R (R Z1789 u36 36) u43 43),Z5621,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2762,Z6572,Z2762,Z2762⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4024 u42 42) u72 72) u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1328,(R Z5143 u48 48),Z1328,Z1328⟩,⟨(R u103 Z2015 103),(R (R Z5798 u42 42) u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2876,Z6875,Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4332 u36 36),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u60 Z1420 60),(R Z5301 u43 43),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2328 109),Z6062,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7308 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,Z7702,(R u65 Z117 65)⟩,⟨Z1036,(R Z4599 u43 43),Z1036,Z1036⟩,⟨(R u93 Z1583 93),(R (R Z5493 u42 42) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2602 113),Z6420,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3794,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1181,(R (R Z4843 u43 43) u72 72),Z1181,Z1181⟩,⟨Z1856,(R (R Z5667 u36 36) u48 48),Z1856,Z1856⟩,⟨Z2781,Z6664,Z2781,Z2781⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4166 u43 43),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1354,(R (R Z5177 u42 42) u106 106),Z1354,Z1354⟩,⟨(R u103 Z2057 103),(R (R (R Z5845 u42 42) u48 48) u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2928 113),Z6960,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z927,(R (R Z4395 u42 42) u106 106),Z927,Z927⟩,⟨(R Z1460 u76 76),(R Z5347 u48 48),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2412 109),Z6140,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 Z3198 128),Z7493,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3304 128),Z7544,(R u65 Z25 65)⟩,⟨Z971,Z4467,Z971,Z971⟩,⟨(R u93 Z1492 93),(R (R (R Z5398 u42 42) u48 48) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),Z6214,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3540,Z7840,(R (R Z192 u72 72) u76 76)⟩,⟨Z1112,(R (R Z4676 u43 43) u48 48),Z1112,Z1112⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5549 u36 36),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2673,(R Z6472 u24 24),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1232,Z5057,Z1232,Z1232⟩,⟨Z1937,(R (R Z5718 u42 42) u106 106),Z1937,Z1937⟩,⟨(R u103 Z2821 103),Z6766,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z724,Z4238,Z724,Z724⟩,⟨Z1388,(R Z5229 u43 43),Z1388,Z1388⟩,⟨Z2235,Z5974,Z2235,Z2235⟩,⟨(R u60 Z3003 60),(R Z7056 u24 24),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R Z7638 u24 24),(R u1 Z42 1)⟩,⟨Z999,Z4511,Z999,Z999⟩,⟨(R u29 Z1508 29),(R Z5433 u36 36),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),Z6276,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z261,Z3617,Z261,Z261⟩,⟨Z1133,(R (R Z4758 u36 36) u72 72),Z1133,Z1133⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5593 u48 48),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2742,Z6518,Z2742,Z2742⟩⟩,⟨⟨(R u12 Z513 12),(R Z3990 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1281 93),(R (R Z5108 u42 42) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,(R (R (R (R Z5768 u36 36) u42 42) u43 43) u106 106),Z1971,Z1971⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6823 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4296 u48 48),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1407,(R (R Z5272 u36 36) u48 48),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6018,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u124 124),(R Z7203 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,(R Z7674 u24 24),(R u1 Z89 1)⟩,⟨Z1024,(R (R (R Z4563 u36 36) u42 42) u106 106),Z1024,Z1024⟩,⟨(R u29 Z1555 29),(R (R Z5468 u36 36) u48 48),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z6382,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3689,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1165,(R (R (R Z4806 u42 42) u72 72) u106 106),Z1165,Z1165⟩,⟨Z1799,(R (R Z5636 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2769,Z6588,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z567 12),(R Z4034 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1336,(R Z5153 u36 36),Z1336,Z1336⟩,⟨(R u103 Z2022 103),(R Z5803 u43 43),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u128 Z2880 128),Z6901,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z894,(R (R Z4343 u42 42) u106 106),Z894,Z894⟩,⟨(R u12 Z1425 12),(R Z5306 u48 48),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2339 45),Z6072,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7323,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z7709,(R u65 Z127 65)⟩,⟨Z1040,Z4618,Z1040,Z1040⟩,⟨(R u93 Z1593 93),(R Z5499 u48 48),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),Z6432,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3813,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1186,(R (R Z4854 u48 48) u72 72),Z1186,Z1186⟩,⟨(R Z1865 u108 108),(R Z5674 u43 43),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2785,Z6678,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4182,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1358,(R Z5183 u48 48),Z1358,Z1358⟩,⟨(R u103 Z2062 103),(R (R Z5852 u42 42) u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2942,(R Z6974 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z933,(R Z4402 u48 48),Z933,Z933⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5358 u48 48),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6160,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3229,(R Z7503 u24 24),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 (R Z3311 u124 124) 128),(R Z7570 u24 24),(R u65 Z29 65)⟩,⟨Z982,Z4478,Z982,Z982⟩,⟨(R u93 Z1496 93),(R (R Z5403 u43 43) u48 48),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),Z6240,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3572,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),(R Z4690 u43 43),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R (R Z5566 u42 42) u43 43) u106 106),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R Z2678 u124 124),(R Z6480 u24 24),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),Z3876,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1240,(R Z5068 u48 48),Z1240,Z1240⟩,⟨Z1946,(R (R Z5734 u42 42) u106 106),Z1946,Z1946⟩,⟨Z2828,Z6793,Z2828,Z2828⟩⟩,⟨⟨(R Z748 u16 16),Z4254,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1392,(R Z5242 u48 48),Z1392,Z1392⟩,⟨(R Z2239 u108 108),(R Z5982 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3025 u43 43),(R Z7095 u24 24),(R Z3025 u43 43),(R Z3025 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R Z7643 u24 24),(R u65 Z62 65)⟩,⟨Z1009,(R (R Z4527 u42 42) u106 106),Z1009,Z1009⟩,⟨(R u93 Z1528 93),Z5441,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),Z6350,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3632,Z267,Z267⟩,⟨Z1138,(R (R (R Z4777 u42 42) u72 72) u106 106),Z1138,Z1138⟩,⟨(R Z1759 u106 106),(R (R (R Z5610 u36 36) u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2748,Z6536,Z2748,Z2748⟩⟩,⟨⟨Z550,(R Z4006 u72 72),Z550,Z550⟩,⟨(R u93 Z1293 93),(R Z5117 u36 36),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R (R (R Z5773 u36 36) u42 42) u106 106),Z1975,Z1975⟩,⟨Z2867,Z6831,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4306,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1411,(R Z5279 u43 43),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6036,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3056 60),(R Z7228 u24 24),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,(R Z7679 u24 24),(R u1 Z99 1)⟩,⟨Z1028,(R Z4584 u36 36),Z1028,Z1028⟩,⟨(R u29 Z1565 29),(R (R Z5474 u42 42) u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),Z6392,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3756,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1171 u24 24),(R (R (R Z4819 u42 42) u72 72) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z1810 103),(R Z5645 u48 48),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2773,Z6610,Z2773,Z2773⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4126,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1343,(R Z5159 u43 43),Z1343,Z1343⟩,⟨(R u103 Z2027 103),(R Z5810 u48 48),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 Z2884 128),Z6912,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z907,(R Z4352 u48 48),Z907,Z907⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5327,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2363 109),Z6092,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R Z7335 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3501,Z7721,Z139⟩,⟨(R u29 Z1051 29),(R (R (R Z4652 u42 42) u43 43) u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1606,Z5508,Z1606,Z1606⟩,⟨(R u113 Z2616 113),Z6444,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z3823,Z357,Z357⟩,⟨Z1192,(R (R (R Z4862 u36 36) u43 43) u72 72),Z1192,Z1192⟩,⟨(R Z1869 u108 108),(R (R Z5691 u42 42) u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2791,Z6690,Z2791,Z2791⟩⟩,⟨⟨(R Z692 u16 16),Z4198,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨Z2070,(R Z5864 u48 48),Z2070,Z2070⟩,⟨Z2953,(R Z6979 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z942,Z4418,Z942,Z942⟩,⟨(R u29 Z1473 29),(R Z5368 u48 48),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6180,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3237,(R Z7508 u24 24),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3263,Z7519,(R u1 Z18 1)⟩,⟨Z959,(R (R Z4442 u42 42) u106 106),Z959,Z959⟩,⟨(R u93 Z1485 93),(R Z5380 u36 36),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),Z6192,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3512,Z7730,(R Z164 u36 36)⟩,⟨(R u93 Z1077 93),(R (R Z4659 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5526 u43 43),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2651 u36 36),(R Z6454 u24 24),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3830,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1197,(R Z4875 u72 72),Z1197,Z1197⟩,⟨(R u109 Z1906 109),(R Z5698 u48 48),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2808 u39 39),(R Z6719 u24 24),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u80 Z708 80),Z4220,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1378,(R Z5203 u48 48),Z1378,Z1378⟩,⟨(R u109 Z2122 109),Z5935,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),Z6989,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R Z3316 u124 124) 128),Z7585,Z35⟩,⟨Z988,(R Z4492 u43 43),Z988,Z988⟩,⟨(R u29 Z1501 29),(R Z5410 u48 48),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),Z6250,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3591,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1122,(R Z4706 u48 48),Z1122,Z1122⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5577 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),Z6496,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3881,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1251 u72 72),Z5087,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1962,(R Z5746 u48 48),Z1962,Z1962⟩,⟨(R u103 Z2833 103),(R Z6806 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4273 u36 36),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1400,(R Z5258 u36 36),Z1400,Z1400⟩,⟨(R u45 Z2301 45),Z5996,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3043,(R Z7114 u24 24),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3366,(R Z7655 u24 24),(R u65 Z67 65)⟩,⟨Z1017,Z4538,Z1017,Z1017⟩,⟨(R u93 Z1533 93),(R Z5454 u36 36),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2551 113),Z6360,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3642,Z282,Z282⟩,⟨Z1144,(R Z4790 u72 72),Z1144,Z1144⟩,⟨Z1765,(R (R Z5618 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2754,Z6556,Z2754,Z2754⟩⟩,⟨⟨Z557,(R Z4016 u72 72),Z557,Z557⟩,⟨Z1322,(R Z5132 u43 43),Z1322,Z1322⟩,⟨(R u103 Z2009 103),(R Z5788 u36 36),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2873,Z6842,Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4322,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u60 Z1417 60),(R (R Z5296 u42 42) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2324 109),Z6057,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3067 60),Z7254,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7692,(R u1 Z104 1)⟩,⟨Z1033,(R (R Z4595 u42 42) u106 106),Z1033,Z1033⟩,⟨(R u93 Z1580 93),(R (R (R Z5489 u42 42) u48 48) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2589 49),Z6408,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z321,Z3773,Z321,Z321⟩,⟨Z1178,(R Z4837 u72 72),Z1178,Z1178⟩,⟨Z1850,(R Z5658 u48 48),Z1850,Z1850⟩,⟨Z2778,Z6654,Z2778,Z2778⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4156,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1349,(R (R (R Z5173 u42 42) u48 48) u106 106),Z1349,Z1349⟩,⟨(R (R (R Z2051 u36 36) u39 39) u48 48),(R (R (R Z5841 u42 42) u43 43) u106 106),(R (R (R Z2051 u36 36) u39 39) u48 48),(R (R (R Z2051 u36 36) u39 39) u48 48)⟩,⟨(R u49 Z2908 49),Z6951,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z923,(R Z4382 u36 36),Z923,Z923⟩,⟨Z1441,Z5341,Z1441,Z1441⟩,⟨(R u109 Z2409 109),Z6128,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3183,Z7390,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3298 128),Z7541,(R u65 Z22 65)⟩,⟨Z968,Z4454,Z968,Z968⟩,⟨(R u93 Z1489 93),(R Z5385 u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z6204,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3531,Z7809,(R (R Z189 u72 72) u76 76)⟩,⟨Z1095,(R (R Z4670 u42 42) u106 106),Z1095,Z1095⟩,⟨(R u80 Z1640 80),Z5541,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2666,(R Z6462 u24 24),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1228,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1228,Z1228⟩,⟨Z1927,(R (R (R Z5710 u36 36) u42 42) u106 106),Z1927,Z1927⟩,⟨Z2817,Z6748,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z712 80),(R Z4230 u43 43),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1383,(R Z5217 u48 48),Z1383,Z1383⟩,⟨Z2230,Z5962,Z2230,Z2230⟩,⟨(R (R Z2998 u106 106) u124 124),Z7028,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R Z7634 u24 24),(R u1 Z39 1)⟩,⟨Z993,Z4506,Z993,Z993⟩,⟨(R u29 Z1505 29),(R (R Z5424 u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),Z6270,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z258,Z3614,Z258,Z258⟩,⟨Z1128,Z4730,Z1128,Z1128⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u113 Z2726 113),Z6512,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3885,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1255 29),(R Z5097 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,(R Z5757 u36 36),Z1968,Z1968⟩,⟨Z2843,(R Z6818 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4288 u42 42) u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1404,(R Z5268 u36 36),Z1404,Z1404⟩,⟨(R u45 Z2312 45),Z6010,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),Z7165,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R Z7664 u24 24),(R u65 Z71 65)⟩,⟨Z1021,(R Z4553 u36 36),Z1021,Z1021⟩,⟨Z1552,Z5462,Z1552,Z1552⟩,⟨(R u113 Z2555 113),Z6372,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3651,Z292,Z292⟩,⟨Z1148,(R Z4800 u72 72),Z1148,Z1148⟩,⟨(R u103 Z1796 103),Z5623,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2763,Z6580,Z2763,Z2763⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4026 u43 43) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1329,(R Z5148 u36 36),Z1329,Z1329⟩,⟨(R u103 Z2016 103),(R (R Z5800 u42 42) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u128 Z2877 128),Z6876,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4334,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u12 Z1421 12),(R Z5302 u43 43),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨Z3105,Z7312,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z7706,(R u65 Z118 65)⟩,⟨Z1037,(R Z4602 u48 48),Z1037,Z1037⟩,⟨(R u93 Z1590 93),(R (R Z5494 u43 43) u48 48),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),Z6426,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3795,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1182,(R (R Z4849 u36 36) u72 72),Z1182,Z1182⟩,⟨Z1857,(R Z5670 u36 36),Z1857,Z1857⟩,⟨Z2782,Z6668,Z2782,Z2782⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4170 u48 48),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1355,(R (R Z5178 u43 43) u48 48),Z1355,Z1355⟩,⟨(R u103 Z2058 103),(R (R (R Z5846 u42 42) u48 48) u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2933 113),Z6966,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z930,(R Z4397 u43 43),Z930,Z930⟩,⟨(R (R Z1462 u76 76) u124 124),Z5352,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6148,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u128 Z3199 128),Z7495,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3305 128),Z7559,(R u65 Z26 65)⟩,⟨Z979,Z4470,Z979,Z979⟩,⟨(R u93 Z1493 93),(R (R Z5399 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z6216,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3542,Z7844,(R (R Z193 u72 72) u76 76)⟩,⟨Z1113,(R Z4678 u43 43),Z1113,Z1113⟩,⟨(R u80 Z1649 80),(R Z5550 u36 36),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2675 u124 124),(R Z6474 u24 24),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1234,(R Z5063 u36 36),Z1234,Z1234⟩,⟨Z1940,(R Z5720 u48 48),Z1940,Z1940⟩,⟨Z2822,(R Z6767 u24 24),Z2822,Z2822⟩⟩,⟨⟨(R Z745 u16 16),Z4246,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1389,(R Z5230 u48 48),Z1389,Z1389⟩,⟨(R Z2236 u108 108),Z5976,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3004 60),Z7060,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R Z7639 u24 24),(R u1 Z43 1)⟩,⟨Z1003,(R Z4514 u36 36),Z1003,Z1003⟩,⟨(R u29 Z1509 29),Z5434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),Z6280,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z262,Z3618,Z262,Z262⟩,⟨Z1134,(R (R (R Z4761 u42 42) u72 72) u106 106),Z1134,Z1134⟩,⟨Z1750,(R (R Z5601 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2743,Z6520,Z2743,Z2743⟩⟩,⟨⟨(R u12 Z517 12),(R Z3994 u72 72),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1286 93),(R Z5109 u43 43),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,(R (R (R (R Z5769 u36 36) u42 42) u48 48) u106 106),Z1972,Z1972⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6824 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4298,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1408,(R Z5273 u36 36),Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6020,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,Z7207,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3397,(R Z7675 u24 24),(R u1 Z90 1)⟩,⟨Z1025,(R (R (R Z4564 u36 36) u42 42) u106 106),Z1025,Z1025⟩,⟨(R u29 Z1556 29),(R Z5469 u36 36),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2574,Z6384,Z2574,Z2574⟩⟩,⟨⟨(R Z296 u72 72),Z3691,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1167,(R (R Z4808 u48 48) u72 72),Z1167,Z1167⟩,⟨Z1800,(R (R Z5637 u42 42) u106 106),Z1800,Z1800⟩,⟨Z2770,Z6592,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z568 12),(R Z4042 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1337,(R Z5155 u36 36),Z1337,Z1337⟩,⟨(R u103 Z2024 103),(R Z5806 u43 43),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u128 Z2881 128),(R Z6905 u24 24),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z900,(R Z4345 u43 43),Z900,Z900⟩,⟨(R u60 Z1426 60),(R Z5317 u36 36),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),Z6080,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7332 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,Z7718,(R u65 Z128 65)⟩,⟨Z1041,Z4620,Z1041,Z1041⟩,⟨(R u93 Z1594 93),(R Z5501 u48 48),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2613 113),Z6434,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3818,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1187,(R Z4858 u72 72),Z1187,Z1187⟩,⟨(R Z1866 u108 108),(R Z5675 u48 48),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2786,Z6680,Z2786,Z2786⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4186,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1359,(R Z5185 u48 48),Z1359,Z1359⟩,⟨(R u103 Z2064 103),(R (R Z5855 u43 43) u48 48),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2946,(R Z6976 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z934,(R Z4404 u48 48),Z934,Z934⟩,⟨(R u29 Z1468 29),(R Z5363 u36 36),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6164,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3233 u64 64),(R Z7504 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 (R Z3312 u124 124) 128),(R Z7572 u24 24),(R u65 Z30 65)⟩,⟨Z983,(R (R Z4486 u42 42) u106 106),Z983,Z983⟩,⟨(R u93 Z1497 93),(R Z5404 u43 43),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z6242,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3574,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1118 u24 24),(R Z4694 u48 48),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5567 u42 42) u48 48) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2679 u124 124),(R Z6482 u24 24),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z465,Z3877,Z465,Z465⟩,⟨Z1242,(R Z5078 u36 36),Z1242,Z1242⟩,⟨Z1948,(R (R Z5736 u42 42) u106 106),Z1948,Z1948⟩,⟨(R u103 Z2829 103),(R Z6794 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z755 80),Z4258,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1393,(R Z5248 u36 36),Z1393,Z1393⟩,⟨(R Z2240 u108 108),(R Z5984 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3037,(R Z7107 u24 24),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R Z7644 u24 24),(R u65 Z63 65)⟩,⟨(R Z1010 u24 24),(R Z4530 u43 43),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u93 Z1529 93),Z5442,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),Z6352,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z3633,Z268,Z268⟩,⟨Z1140,(R Z4782 u72 72),Z1140,Z1140⟩,⟨(R Z1760 u106 106),(R (R Z5612 u36 36) u48 48),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2749,Z6540,Z2749,Z2749⟩⟩,⟨⟨Z551,(R (R Z4009 u36 36) u72 72),Z551,Z551⟩,⟨(R u93 Z1299 93),(R (R Z5120 u42 42) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,(R (R (R Z5774 u36 36) u43 43) u48 48),Z1976,Z1976⟩,⟨(R u128 Z2868 128),Z6833,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4308,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1412,(R Z5280 u48 48),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6048,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7229 u24 24),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,(R Z7680 u24 24),(R u1 Z100 1)⟩,⟨Z1029,(R Z4586 u36 36),Z1029,Z1029⟩,⟨(R u29 Z1566 29),(R Z5475 u43 43),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),Z6396,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R Z1172 u24 24),(R Z4825 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1815,(R Z5646 u48 48),Z1815,Z1815⟩,⟨Z2774,Z6612,Z2774,Z2774⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4130,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1344,(R Z5160 u48 48),Z1344,Z1344⟩,⟨(R u103 Z2028 103),Z5813,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2885,(R Z6920 u24 24),Z2885,Z2885⟩⟩,⟨⟨Z908,Z4362,Z908,Z908⟩,⟨(R u12 Z1430 12),(R Z5330 u36 36),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2364 109),Z6120,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3179 u64 64),(R Z7340 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z7723,Z141⟩,⟨(R u29 Z1057 29),(R (R (R Z4654 u42 42) u48 48) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5511 u36 36),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2617 113),(R Z6449 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z360,Z3824,Z360,Z360⟩,⟨Z1193,(R (R (R Z4863 u36 36) u48 48) u72 72),Z1193,Z1193⟩,⟨(R Z1870 u108 108),(R (R Z5692 u42 42) u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2792,Z6692,Z2792,Z2792⟩⟩,⟨⟨(R Z693 u16 16),Z4202,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1370,Z5196,Z1370,Z1370⟩,⟨Z2073,(R Z5865 u48 48),Z2073,Z2073⟩,⟨(R u60 Z2959 60),(R Z6980 u24 24),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z944,Z4422,Z944,Z944⟩,⟨(R u29 Z1474 29),(R Z5373 u36 36),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6182,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3242 128),(R Z7509 u24 24),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3292 128),Z7523,(R u65 Z19 65)⟩,⟨Z960,(R (R Z4443 u42 42) u106 106),Z960,Z960⟩,⟨(R u93 Z1486 93),(R Z5381 u36 36),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2494 49),Z6194,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z177,Z3519,Z7760,Z177⟩,⟨(R u93 Z1082 93),(R (R Z4660 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5527 u48 48),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2660,(R Z6456 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3854,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1198,(R (R (R (R Z4883 u42 42) u43 43) u72 72) u106 106),Z1198,Z1198⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5700 u48 48),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2809,Z6720,Z2809,Z2809⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4225 u42 42) u106 106),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1380,(R Z5212 u36 36),Z1380,Z1380⟩,⟨(R u109 Z2128 109),Z5938,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6990,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z7586,(R u1 Z36 1)⟩,⟨Z989,(R Z4494 u48 48),Z989,Z989⟩,⟨(R u29 Z1502 29),(R Z5411 u48 48),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),Z6252,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3594,Z244,Z244⟩,⟨Z1124,(R Z4708 u48 48),Z1124,Z1124⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2714 113),Z6500,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3882,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1252 u72 72),Z5093,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,⟨Z2835,Z6807,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z760 80),Z4280,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1401,(R (R Z5261 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u45 Z2303 45),Z6000,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3044,(R Z7115 u24 24),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R Z7661 u24 24),(R u65 Z68 65)⟩,⟨Z1018,Z4546,Z1018,Z1018⟩,⟨(R u93 Z1534 93),(R (R Z5457 u42 42) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3644,Z283,Z283⟩,⟨Z1145,(R (R (R Z4792 u42 42) u72 72) u106 106),Z1145,Z1145⟩,⟨(R (R (R Z1786 u36 36) u39 39) u43 43),(R Z5619 u43 43),(R (R (R Z1786 u36 36) u39 39) u43 43),(R (R (R Z1786 u36 36) u39 39) u43 43)⟩,⟨Z2755,Z6560,Z2755,Z2755⟩⟩,⟨⟨Z558,(R (R (R Z4022 u42 42) u72 72) u106 106),Z558,Z558⟩,⟨Z1323,(R Z5133 u48 48),Z1323,Z1323⟩,⟨(R u103 Z2010 103),(R (R (R Z5796 u42 42) u43 43) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u128 Z2874 128),Z6857,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4326,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1418,(R (R Z5297 u42 42) u106 106),Z1418,Z1418⟩,⟨(R u109 Z2325 109),Z6059,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7267,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7694,(R u65 Z115 65)⟩,⟨Z1034,(R (R Z4596 u42 42) u106 106),Z1034,Z1034⟩,⟨(R u93 Z1581 93),(R (R Z5490 u42 42) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2590 49),Z6412,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3774,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1179,(R (R Z4839 u36 36) u72 72),Z1179,Z1179⟩,⟨Z1851,(R Z5663 u36 36),Z1851,Z1851⟩,⟨Z2779,Z6656,Z2779,Z2779⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4162 u42 42) u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1350,(R (R Z5174 u42 42) u106 106),Z1350,Z1350⟩,⟨(R (R (R Z2052 u36 36) u39 39) u48 48),(R (R (R Z5842 u42 42) u43 43) u106 106),(R (R (R Z2052 u36 36) u39 39) u48 48),(R (R (R Z2052 u36 36) u39 39) u48 48)⟩,⟨(R u113 Z2921 113),Z6954,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z924,Z4386,Z924,Z924⟩,⟨Z1444,(R Z5342 u36 36),Z1444,Z1444⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6132,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u128 Z3195 128),(R Z7489 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3299 128),Z7542,(R u65 Z23 65)⟩,⟨Z969,Z4462,Z969,Z969⟩,⟨(R u93 Z1490 93),Z5386,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z6210,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3533,Z7810,(R Z190 u72 72)⟩,⟨Z1101,(R (R Z4671 u42 42) u106 106),Z1101,Z1101⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5542 u36 36),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2667,(R Z6464 u24 24),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1229,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1229,Z1229⟩,⟨Z1931,(R (R Z5712 u36 36) u48 48),Z1931,Z1931⟩,⟨(R u103 Z2819 103),(R Z6752 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4234 u48 48),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1384,(R Z5225 u36 36),Z1384,Z1384⟩,⟨Z2231,Z5964,Z2231,Z2231⟩,⟨Z2999,Z7029,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R Z7635 u24 24),(R u1 Z40 1)⟩,⟨Z997,Z4508,Z997,Z997⟩,⟨(R u29 Z1506 29),(R Z5425 u43 43),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),Z6272,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z259,Z3615,Z259,Z259⟩,⟨Z1131,Z4732,Z1131,Z1131⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5588 u36 36),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2731,Z6514,Z2731,Z2731⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z3982 u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1260 29),Z5098,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,(R Z5759 u36 36),Z1969,Z1969⟩,⟨Z2846,(R Z6819 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u80 Z807 80),(R Z4291 u43 43),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1405,(R (R (R Z5270 u36 36) u42 42) u106 106),Z1405,Z1405⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u124 124),(R Z7176 u24 24),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3392,(R Z7665 u24 24),Z87⟩,⟨Z1022,(R Z4554 u36 36),Z1022,Z1022⟩,⟨Z1553,(R Z5464 u36 36),Z1553,Z1553⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3672,Z293,Z293⟩,⟨Z1160,(R (R Z4803 u36 36) u72 72),Z1160,Z1160⟩,⟨(R u103 Z1797 103),(R (R (R Z5633 u42 42) u48 48) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2764,Z6582,Z2764,Z2764⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4027 u43 43) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1330,(R (R (R Z5150 u36 36) u42 42) u106 106),Z1330,Z1330⟩,⟨(R u103 Z2019 103),(R (R Z5801 u42 42) u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2878,(R Z6889 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4336,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u60 Z1422 60),(R Z5303 u48 48),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2337 45),Z6068,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7318,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,Z7707,(R u65 Z125 65)⟩,⟨Z1038,(R Z4604 u48 48),Z1038,Z1038⟩,⟨(R u93 Z1591 93),(R Z5495 u43 43),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2604 113),Z6428,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z343,Z3799,Z343,Z343⟩,⟨Z1183,(R Z4850 u72 72),Z1183,Z1183⟩,⟨Z1860,(R Z5671 u36 36),Z1860,Z1860⟩,⟨Z2783,Z6674,Z2783,Z2783⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4172 u48 48),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1356,(R Z5179 u43 43),Z1356,Z1356⟩,⟨(R u103 Z2059 103),(R (R Z5848 u42 42) u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u113 Z2934 113),(R Z6971 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z931,(R Z4398 u43 43),Z931,Z931⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5353 u36 36),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2420 109),Z6150,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3209,(R Z7501 u24 24),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3306 128),(R Z7567 u24 24),(R u65 Z27 65)⟩,⟨Z980,(R Z4474 u36 36),Z980,Z980⟩,⟨(R u93 Z1494 93),(R (R Z5401 u42 42) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z6224,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3564,Z7846,(R u1 Z195 1)⟩,⟨Z1114,(R Z4679 u43 43),Z1114,Z1114⟩,⟨(R u128 Z1650 128),(R Z5553 u43 43),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R Z2676 u124 124),(R Z6476 u24 24),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨Z1236,(R (R Z5066 u42 42) u106 106),Z1236,Z1236⟩,⟨Z1942,(R (R (R Z5732 u42 42) u43 43) u106 106),Z1942,Z1942⟩,⟨(R u103 Z2823 103),Z6768,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z746 u16 16),Z4248,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1390,(R Z5237 u36 36),Z1390,Z1390⟩,⟨(R Z2237 u108 108),Z5978,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3006 60),(R Z7083 u24 24),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R Z7640 u24 24),(R u1 Z44 1)⟩,⟨Z1004,Z4518,Z1004,Z1004⟩,⟨(R u29 Z1510 29),(R Z5438 u48 48),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2528 49),Z6284,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,Z3619,Z263,Z263⟩,⟨Z1135,(R Z4767 u72 72),Z1135,Z1135⟩,⟨Z1751,(R Z5603 u48 48),Z1751,Z1751⟩,⟨Z2744,Z6524,Z2744,Z2744⟩⟩,⟨⟨(R u12 Z518 12),(R Z3998 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1287 93),(R Z5110 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,(R (R (R Z5770 u36 36) u42 42) u106 106),Z1973,Z1973⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6825 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4299,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1409,(R Z5275 u36 36),Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6022,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3054 60),Z7212,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R Z7676 u24 24),(R u1 Z91 1)⟩,⟨Z1026,(R (R Z4570 u36 36) u48 48),Z1026,Z1026⟩,⟨(R u29 Z1557 29),(R Z5471 u36 36),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2575,Z6386,Z2575,Z2575⟩⟩,⟨⟨(R Z297 u72 72),Z3733,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1169 u24 24),(R Z4812 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z1808 103),(R (R Z5638 u43 43) u48 48),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2771,Z6596,Z2771,Z2771⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4046 u72 72),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1341,(R Z5156 u36 36),Z1341,Z1341⟩,⟨(R u103 Z2025 103),(R Z5807 u48 48),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2882,Z6906,Z2882,Z2882⟩⟩,⟨⟨Z901,(R Z4346 u43 43),Z901,Z901⟩,⟨(R u12 Z1427 12),(R (R Z5320 u42 42) u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2358 109),Z6082,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7333 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,Z7719,(R u65 Z129 65)⟩,⟨Z1042,(R (R (R Z4649 u42 42) u43 43) u106 106),Z1042,Z1042⟩,⟨(R u93 Z1595 93),(R Z5502 u48 48),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3820,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1190,(R (R Z4859 u36 36) u72 72),Z1190,Z1190⟩,⟨Z1867,(R (R (R Z5688 u42 42) u48 48) u106 106),Z1867,Z1867⟩,⟨Z2787,Z6682,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4188,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1360,(R Z5186 u48 48),Z1360,Z1360⟩,⟨Z2067,(R (R Z5856 u43 43) u48 48),Z2067,Z2067⟩,⟨(R u60 Z2947 60),(R Z6977 u24 24),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z936,Z4406,Z936,Z936⟩,⟨(R u29 Z1469 29),Z5364,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2424 109),Z6172,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3234 u64 64),(R Z7506 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R Z3313 u124 124) 128),(R Z7573 u24 24),(R u65 Z31 65)⟩,⟨Z984,(R (R Z4487 u42 42) u106 106),Z984,Z984⟩,⟨(R u93 Z1498 93),(R Z5406 u43 43),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),Z6244,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),(R Z4696 u48 48),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5572 u43 43) u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2680 u124 124),(R Z6484 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z471 12),Z3878,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1248 u72 72),(R (R Z5081 u42 42) u106 106),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1956,(R (R Z5737 u42 42) u106 106),Z1956,Z1956⟩,⟨(R u103 Z2830 103),Z6795,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z756 80),Z4262,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1394,(R (R Z5251 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨Z3038,(R Z7110 u24 24),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R Z7646 u24 24),(R u65 Z64 65)⟩,⟨(R Z1014 u24 24),(R Z4531 u43 43),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u93 Z1530 93),Z5443,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),(R Z6354 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z269,Z3635,Z269,Z269⟩,⟨Z1141,(R Z4783 u72 72),Z1141,Z1141⟩,⟨Z1761,(R Z5613 u36 36),Z1761,Z1761⟩,⟨Z2750,Z6548,Z2750,Z2750⟩⟩,⟨⟨Z554,(R (R Z4010 u36 36) u72 72),Z554,Z554⟩,⟨Z1304,(R Z5122 u48 48),Z1304,Z1304⟩,⟨(R u103 Z2004 103),(R (R Z5782 u36 36) u48 48),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2869,Z6836,Z2869,Z2869⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4314,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1413,(R (R (R Z5292 u42 42) u43 43) u106 106),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6052,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3061 60),(R Z7233 u24 24),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,(R Z7682 u24 24),(R u1 Z101 1)⟩,⟨Z1030,(R Z4587 u36 36),Z1030,Z1030⟩,⟨(R u29 Z1567 29),(R Z5476 u48 48),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),(R Z6402 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z302,Z3765,Z302,Z302⟩,⟨(R Z1173 u24 24),(R (R Z4828 u36 36) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1845,Z5648,Z1845,Z1845⟩,⟨Z2775,Z6616,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z579 12),Z4146,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1345,Z5161,Z1345,Z1345⟩,⟨(R u103 Z2029 103),Z5816,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u128 Z2886 128),Z6921,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z920,Z4366,Z920,Z920⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5333 u42 42) u106 106),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2365 109),(R Z6122 u24 24),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3180 u64 64),(R Z7341 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3505,Z7724,(R u12 Z146 12)⟩,⟨Z1065,(R (R (R Z4655 u42 42) u48 48) u106 106),Z1065,Z1065⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5514 u42 42) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2628,(R Z6450 u24 24),Z2628,Z2628⟩⟩,⟨⟨Z366,Z3826,Z366,Z366⟩,⟨Z1194,(R (R Z4866 u36 36) u72 72),Z1194,Z1194⟩,⟨Z1871,(R (R Z5693 u43 43) u48 48),Z1871,Z1871⟩,⟨Z2796,Z6694,Z2796,Z2796⟩⟩,⟨⟨(R Z694 u16 16),Z4206,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1374,(R Z5198 u36 36),Z1374,Z1374⟩,⟨(R Z2082 u72 72),(R Z5868 u48 48),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2979,Z6982,Z2979,Z2979⟩⟩,⟨⟨Z953,Z4426,Z953,Z953⟩,⟨(R u29 Z1477 29),(R (R (R Z5375 u36 36) u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6184,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3243 128),(R Z7510 u24 24),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40273 ok40273)
