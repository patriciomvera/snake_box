import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s30160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 1144050653250650179) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 900815588220796974) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355992209000575352874) (lf 16846028880) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1188989884648439812) (lf 12080930868) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282388627) (lf 100067235512366) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791076936) (lf 882790748243132424) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104664461525) (lf 8781532961585907662860) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295474325) (lf 100066832859171) (lf 14295474325) (lf 14295474325)) (node (lf 12416639145) (lf 136353669906516) (lf 12416639145) (lf 12416639145)) (node (lf 1728667) (lf 1130531059349127182) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 8560181045397803286550) (lf 2056435) (lf 2056435))) (node (node (lf 1843357) (lf 954868679756505152) (lf 1843357) (lf 1843357)) (node (lf 8523341855) (lf 819754099502661684) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 1071947981182058534) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 9003056051943247773766) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 117658213859356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249747592) (lf 7379562420672666271798) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 16509788278) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 1597518) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 116560312827956) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 698140415009931276) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538359) (lf 9002749776382260445198) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14429708439) (lf 878297596391964716) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558540946620442) (lf 918826693429919772) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 1071941933398343700) (lf 15101305037) (lf 15101305037)) (node (lf 8523849825) (lf 108862657576996) (lf 8523849825) (lf 8523849825))) (node (node (lf 99517413531813) (lf 918844288233209928) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559217) (lf 1144019869743693888) (lf 12953559217) (lf 12953559217)) (node (lf 2007269) (lf 1130531061630828592) (lf 2007269) (lf 2007269)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 91276186993368266130636814) (lf 123155906297886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027432139) (lf 9150593972437638709312) (lf 14027432139) (lf 14027432139)) (node (lf 16040730801) (lf 6124994647185017716744) (lf 16040730801) (lf 16040730801))) (node (node (lf 918828892453707908) (lf 17046683715) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855654) (lf 109964048269376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907527) (lf 9396248588) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957968232630) (lf 96766955749396) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1515657) (lf 95668451000366) (lf 1515657) (lf 1515657)) (node (lf 9224227824150015983770) (lf 774711505488019486) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6375989279) (lf 16845553686) (lf 6375989279) (lf 6375989279)) (node (lf 3293443) (lf 130853024677926) (lf 3293443) (lf 3293443))) (node (node (lf 100616656707719) (lf 1117004870861127756) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 1144030864859971668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1130531062167699512) (lf 16040927463) (lf 16040927463)) (lf 3359035))) (node (node (node (lf 4764917767) (lf 3244417) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783085) (lf 16912810108) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028331806735) (lf 9372063005305799114848) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528305913909) (lf 134149546344456) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675923) (lf 819741998096760862) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 139651399532616) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 1130494775464869902) (lf 778315) (lf 778315)) (node (lf 136905775554745) (lf 8560027923010472411158) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117414155484147122316) (lf 864791194952532022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 9371909846634584522782) (lf 12685058205) (lf 12685058205)) (node (lf 942181) (lf 1071946881670430756) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 134152767569976) (lf 3277077) (lf 3277077))) (node (node (lf 128104447402121) (lf 1144030862041055299) (lf 128104447402121) (lf 128104447402121)) (node (lf 118210990497927) (lf 900814488709169196) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 1107993270875504708) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 1144052856904466556) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 7084369478396991160372) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1098992668690514000) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520455) (lf 12886237248) (lf 11342520455) (lf 11342520455)) (node (lf 1482805) (lf 11677581358) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 936833943771676680) (lf 15101206729) (lf 15101206729)) (node (lf 9298276040563618513076) (lf 127552744914956) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136348821) (lf 112163273637964) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 136353804124246) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 1107970730014720014) (lf 1810525) (lf 1810525)) (node (lf 16980549821) (lf 130851950936086) (lf 16980549821) (lf 16980549821))) (node (node (lf 303139) (lf 1008911876090257472) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 1116991674909655092) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 1107976778201088038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 135253889826896) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 11879686309) (lf 139648446742556) (lf 11879686309) (lf 11879686309)) (node (lf 13758980235) (lf 9150449851752004452406) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 1099005862830047336) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143932939) (lf 14362632278) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424759972) (lf 138550545711156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 792718755963994124) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775440087) (lf 101164599672846) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100615985488019) (lf 963864884029186092) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 7822203199355556839452) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 738675561106538518) (lf 14832803997) (lf 14832803997)) (node (lf 8523620417) (lf 9076689887159191650340) (lf 8523620417) (lf 8523620417))) (node (node (lf 125906229469349) (lf 963880284506996808) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 963880282695057480) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 1107982275759226928) (lf 16443547813) (lf 16443547813)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 11544100908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432133) (lf 9372062987713613070400) (lf 14027432133) (lf 14027432133)) (node (lf 15638077617) (lf 7305658325498614562824) (lf 15638077617) (lf 15638077617))) (node (node (lf 25840603750407) (lf 878297595318222876) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802505339063) (lf 117660629778496) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856248672278) (lf 1130531059214909452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 107762072190996) (lf 2039929) (lf 2039929))) (node (node (lf 253979) (lf 1116988373153112110) (lf 253979) (lf 253979)) (node (lf 8389140541) (lf 6641611579735509680158) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 1130534358420930582) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 107763951239216) (lf 3514795) (lf 3514795))) (node (node (lf 6715398561535624495238) (lf 116553870327875) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 1144037461929738336) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 891820488761327684) (lf 16577847527) (lf 16577847527)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (node (lf 12953460911) (lf 100067101294636) (lf 12953460911) (lf 12953460911)) (node (lf 100949364644900102929465414) (lf 90170356359204) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104933028083) (lf 81373255860236) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 918821190502998046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405158271937331252) (lf 123158993305676) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 104576584825608356753915930) (lf 828740405016592398) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933496) (lf 91269531746326) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960982613777399830) (lf 1008906383028650038) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091037) (lf 810742502201393196) (lf 16980091037) (lf 16980091037)) (node (lf 843811) (lf 1130500274633703462) (lf 843811) (lf 843811)) (node (lf 3293463) (lf 114362363281476) (lf 3293463) (lf 3293463))) (node (node (lf 101716168319113) (lf 1117010368419266646) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035937878814244998) (lf 7527091332868290822190) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257865) (lf 13288824902) (lf 15638257865) (lf 15638257865)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 95667980976156) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 9298023803242437673012) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772262573) (lf 15570526312) (lf 15772262573) (lf 15772262573))) (node (node (lf 110512261111941) (lf 13422362691) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325255864357) (lf 136351119769646) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040562678857908) (lf 8781695091172493295628) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47830836371475) (lf 136350717468792) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711622837) (lf 138553498501216) (lf 16711622837) (lf 16711622837)) (node (lf 6510321693) (lf 747682760227078164) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 91270471270436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 1116999922857476160) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 1116992774421282870) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 1130511270421233712) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 135256305746036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349415) (lf 98966650126366) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 9298276005921082507318) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485231) (lf 1130537662861443182) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049483) (lf 15033983072) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 112162400469046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 828739305504964620) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 127552879132686) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1237141) (lf 1144008871808360492) (lf 1237141) (lf 1237141)) (node (lf 1564827) (lf 6715425576528734748700) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1130500273559961622) (lf 1826911) (lf 1826911)) (node (lf 8120967233) (lf 134151425392676) (lf 8120967233) (lf 8120967233))) (node (node (lf 8412526040113556504708) (lf 1135017070347386952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 1144024267790205000) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 891813885987192859) (lf 7986815079) (lf 7986815079)) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959233624260750) (lf 12886278208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738501) (lf 9150593976835685220424) (lf 14832738501) (lf 14832738501)) (node (lf 16443662547) (lf 7674728314962298044424) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911371) (lf 1116999920441557020) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 139650862661696) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130537656284774412) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147497) (lf 9002947938064399990804) (lf 8121147497) (lf 8121147497))) (node (node (lf 1269899) (lf 900827139937992756) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 7822203200455068467230) (lf 4094009373) (lf 4094009373)) (node (lf 1144037465621446814) (lf 792723704772952100) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227913) (lf 130853695766576) (lf 3227913) (lf 3227913))) (node (node (lf 8486322024707295297670) (lf 138546787237955) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 6715398563727063498796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 13154345028) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 1376323) (lf 13355835527) (lf 13355835527)) (node (lf 12953460905) (lf 11543363628) (lf 12953460905) (lf 12953460905)) (node (lf 100949364644900102929432590) (lf 698136016694919176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576181) (lf 7305649320498383061004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46731190509573) (lf 963859941058854942) (lf 46731190509573) (lf 46731190509573)) (node (lf 1405189058732695606) (lf 14227767374) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2056413) (lf 891797947900542990) (lf 2056413) (lf 2056413)) (node (lf 136905574121656) (lf 8781442895090918227990) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14966579343) (lf 1144021519950659638) (lf 14966579343) (lf 14966579343)) (node (lf 4362592303) (lf 954857690277511212) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 891803996086911014) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 134153572876356) (lf 3473693) (lf 3473693))) (node (node (lf 128105521160329) (lf 1135030262339436640) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 8264961095818015064110) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016101) (lf 1130531063107223622) (lf 16712016101) (lf 16712016101)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 109961632350236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747652) (lf 7822338320538517733428) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2072781) (lf 16846274670) (lf 2072781) (lf 2072781))) (node (node (lf 1006739467) (lf 13690830915) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 105565196386356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1130538755527983112) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 8781325797102559870990) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777044238822162438) (lf 138551552704636) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622825) (lf 139654889193596) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 1130512368053829652) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443547838) (lf 7305739405685070168100) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 1144019869408149568) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 105564391194688) (lf 4362543153) (lf 4362543153)) (node (lf 1908965) (lf 1130517867491098672) (lf 1908965) (lf 1908965)) (lf 3375405))) (node (node (node (lf 4630814725) (lf 3457387) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 112160789856286) (lf 25841409253391) (lf 25841409253391)) (node (lf 12248998395249496195084) (lf 1116998268757852224) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958097) (lf 5460866824533992112136) (lf 1958097) (lf 1958097))) (node (node (lf 918820095354028164) (lf 16912769148) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508519) (lf 123157516910646) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 891797947766325260) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310192311) (lf 82473304375316) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416376969) (lf 864786790463569966) (lf 12416376969) (lf 12416376969)) (node (lf 2056371) (lf 7527172387765978988572) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1130512368188047382) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192639614982) (lf 954875276826345539) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 1135019267558703180) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 936849887965347896) (lf 7449927719) (lf 7449927719)) (lf 3506487))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 167129056133164) (lf 14228455508) (lf 167129056133164) (lf 167129056133164)) (node (lf 44535523139655) (lf 1135043453861691470) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 114358336749576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95667109314694) (lf 92369916772382) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 117661166649416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 698140415144149006) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131065) (lf 6789140491931134230550) (lf 8121131065) (lf 8121131065))) (node (node (lf 10478164998020038606860) (lf 1008905283517022260) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 9150395795362336374814) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 1130512369127571492) (lf 15101305041) (lf 15101305041)) (node (lf 3195149) (lf 108863999754296) (lf 3195149) (lf 3195149))) (node (node (lf 128104447402149) (lf 1008922871206674499) (lf 128104447402149) (lf 128104447402149)) (node (lf 47834058006599) (lf 7084360466799689891884) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 1071964473856475204) (lf 66527500738633) (lf 66527500738633)) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 13087637548) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691405331) (lf 136350985551916) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412365) (lf 747682759421771784) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104933028021) (lf 96766418878476) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925139) (lf 1116979577060089886) (lf 12147925139) (lf 12147925139)) (node (lf 136901614297269) (lf 16912449614) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056415) (lf 10403037198) (lf 2056415) (lf 2056415)) (node (lf 1007731) (lf 107762206408726) (lf 1007731) (lf 1007731))) (node (node (lf 1581215) (lf 105564055650368) (lf 1581215) (lf 1581215)) (node (lf 4228309023) (lf 95668786544686) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 11141341222) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 127556637229126) (lf 3408159) (lf 3408159))) (node (node (lf 8560118005452542083208) (lf 1135043456478969976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120453641) (lf 9150449847353957941294) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016041) (lf 1130537660177088582) (lf 16712016041) (lf 16712016041)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 11745468587) (lf 1144050657881211000) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 963865983540903982) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958123) (lf 1044949473161969744) (lf 1958123) (lf 1958123))) (node (node (lf 1188989884648439812) (lf 12215148598) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16308953267) (lf 105564793733166) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 1130511267736879112) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461493) (lf 108861046964236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408773) (lf 105564391891008) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297257) (lf 138552693194836) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056395) (lf 1071941932995690510) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 114359276273686) (lf 2056427) (lf 2056427))) (node (node (lf 15101075613) (lf 963875884313002048) (lf 15101075613) (lf 15101075613)) (node (lf 12953575607) (lf 864790095776448564) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 1130534359494672422) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 127557308317776) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 123155772080156) (lf 11611234469) (lf 11611234469)) (node (lf 1044949476249731208) (lf 7527136373262611120182) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438094895) (lf 16846340214) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7453250302387237781643) (lf 14228414548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 117659824472116) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879364) (lf 738675560435449868) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204444672231) (lf 91268994875406) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12282159239) (lf 810742495423397932) (lf 12282159239) (lf 12282159239)) (node (lf 1564861) (lf 1144006674798854172) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 1130534358286712852) (lf 16980386013) (lf 16980386013)) (node (lf 8523849793) (lf 8560181053094384680996) (lf 8523849793) (lf 8523849793))) (node (node (lf 95119098552453) (lf 109962102161480) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953526449) (lf 918844286421270600) (lf 12953526449) (lf 12953526449)) (node (lf 1876165) (lf 1071953478740197424) (lf 1876165) (lf 1876165)) (lf 3506479))) (node (node (node (lf 10000375941) (lf 3195253) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 136350046027806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980293) (lf 9298167925027583557696) (lf 13758980293) (lf 13758980293)) (node (lf 1908945) (lf 7305586267904576503816) (lf 1908945) (lf 1908945))) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 112163071557696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 16845471756) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150697582724241866934) (lf 9002803822876323872788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101165137297544) (lf 107214061289518) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362575925) (lf 900812295054622750) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 1044920335768289302) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 135251071254566) (lf 3350935) (lf 3350935))) (node (node (lf 127004935774343) (lf 1135019269370642508) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 1117010366607327318) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 1071957876786708536) (lf 16577798375) (lf 16577798375)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (node (lf 11879702701) (lf 17047027838) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556295) (lf 9372081019704308629600) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329169461) (lf 135249057988616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422740499) (lf 864780749256523806) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136309) (lf 13690847308) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 792718756098211854) (lf 680011) (lf 680011)) (node (lf 136905775456441) (lf 9076536757075279380502) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302559) (lf 900827140072210486) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9150593953745941037086) (lf 16980091061) (lf 16980091061)) (node (lf 827459) (lf 1098968479434702884) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 135252279214136) (lf 3162391) (lf 3162391))) (node (node (lf 101716705222821) (lf 1008923975214694486) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023044231) (lf 6715425586424339398702) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361843598311496) (lf 1130538759554515012) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 86871887822876) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 7527091336166825705524) (lf 128107132035271) (lf 128107132035271)) (node (lf 2072811) (lf 1130537660848177232) (lf 2072811) (lf 2072811))) (node (node (lf 13490004103) (lf 12885450816) (lf 13490004103) (lf 13490004103)) (node (lf 29140480991253) (lf 116559910174766) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 10402988040) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298276040563618382004) (lf 130851279847436) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7822230220957683957892) (lf 11275624526) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184565) (lf 138552827412566) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510321749) (lf 1130538755930636302) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 134150485868566) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 900819992307105846) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 130857453863016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 11611185293) (lf 11275583518) (lf 11611185293) (lf 11611185293)) (node (lf 15772246155) (lf 900819986267308086) (lf 15772246155) (lf 15772246155)) (node (lf 17114718439) (lf 1130537662458789992) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217674757) (lf 14362001475) (lf 42334217674757) (lf 42334217674757)) (node (lf 9002857885867424759956) (lf 139650057355316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 792710508485935116) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775440055) (lf 107761669537806) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 100615985488007) (lf 1008900880973979692) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 7895990175650529263644) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 747682760361295894) (lf 16980353229) (lf 16980353229)) (node (lf 8389599329) (lf 114360215797796) (lf 8389599329) (lf 8389599329))) (node (node (lf 8412526040113757855906) (lf 1117002669690388552) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 1008916278968844360) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 1130538758212337712) (lf 15369543845) (lf 15369543845)) (lf 3260721))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 11678318638) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 9372081002112122585152) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857454665904) (lf 91268592222216) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 43433863667727) (lf 864780749122306076) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 123158187999296) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1071941932861472780) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147509) (lf 108861583835156) (lf 8121147509) (lf 8121147509))) (node (node (lf 1286299) (lf 1135002771931029550) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 7379481342685233922078) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1107970730551590934) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 108863462883376) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707362447522) (lf 117653516173379) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747289221) (lf 1135043456814514296) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 1130512371275055172) (lf 16040911047) (lf 16040911047)) (lf 3408193))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (node (lf 106114751766697) (lf 105564659515436) (lf 106114751766697) (lf 106114751766697)) (node (lf 100948774286038799349235726) (lf 130852286586990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641320661) (lf 8559955859918876213260) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220629) (lf 86866653634590) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242404404) (lf 136353133035596) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1827037) (lf 1130504671069667342) (lf 1827037) (lf 1827037)) (node (lf 136905708437688) (lf 8781397859094644441110) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10551960982613777399822) (lf 1008906378532118582) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9298023808193998979228) (lf 900814494748966956) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 106994141370981130044981282) (lf 1130504672680280102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 8560226106682844512324) (lf 3375389) (lf 3375389))) (node (node (lf 128105521160357) (lf 1135024762163740739) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 819750794927980590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 16845946950) (lf 15638257833) (lf 15638257833)) (lf 3440973)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 98966515908636) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 7527172400960118521908) (lf 114912455598217) (lf 114912455598217)) (node (lf 2072805) (lf 15570264168) (lf 2072805) (lf 2072805))) (node (node (lf 13490266249) (lf 13423370312) (lf 13490266249) (lf 13490266249)) (node (lf 64325255864341) (lf 138550143057966) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1071941932593037320) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 6124994650483552600078) (lf 2023543) (lf 2023543))) (node (node (lf 47830836371463) (lf 136352529449080) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526441) (lf 139653010145376) (lf 12953526441) (lf 12953526441)) (node (lf 6241820749) (lf 792718756500865044) (lf 6241820749) (lf 6241820749)) (node (lf 140204310388959) (lf 7305703376888051138596) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1368227) (lf 1135012670153392192) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 1135007172930797622) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 891809493645049904) (lf 7852564549) (lf 7852564549)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3260777) (lf 4630618117) (lf 4630618117)) (node (lf 26941189316623) (lf 100066161770526) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 9372062982216054931510) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1108016360619688046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95118293049477) (lf 16644333688) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 12214452278) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 1130504670935449612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805995245751) (lf 130851414065166) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10134659209) (lf 810743594935025710) (lf 10134659209) (lf 10134659209)) (node (lf 2056383) (lf 7822230220953321111580) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 882790749182656534) (lf 6510338135) (lf 6510338135)) (node (lf 1729451534465302624) (lf 135250937036836) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 1368103) (lf 1144024267454660680) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 112161460961356) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 891813891691561016) (lf 7047274567) (lf 7047274567)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 1450033) (lf 13423149128) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 9371954905720602493000) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 107761266884616) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 1144003926019784732) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 112163608428616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1107970729880502284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147449) (lf 127553281785876) (lf 8121147449) (lf 8121147449))) (node (node (lf 1286173) (lf 918833285130903604) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 9297942726354516951070) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 828752501791981604) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 134152230699056) (lf 3260681) (lf 3260681))) (node (node (lf 97318121824421) (lf 139646433083459) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 7379481350381815316524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 16845930564) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 1597608) (lf 11208417415) (lf 11208417415)) (node (lf 864788446912544936) (lf 116559775957036) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100949364644899552838074382) (lf 1130484879457419272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 134706483601589) (lf 90169349013516) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 46732801187861) (lf 963857187447791646) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405189058732695604) (lf 14362001486) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1810587) (lf 1130512367651176462) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 101165136543766) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 900827140743299136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 819750800967778350) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 135253084520516) (lf 3490077) (lf 3490077))) (node (node (lf 6789194545579406164104) (lf 1135030259721961539) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259987013) (lf 9297978763947629002798) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 1071965573368102982) (lf 15638241481) (lf 15638241481)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 11068316686594672508964) (lf 112160655638556) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 936859236700815496) (lf 954862082686828596) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2072749) (lf 16375832692) (lf 2072749) (lf 2072749))) (node (node (lf 9597722763) (lf 13691805772) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 109963242962996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 698136016963354636) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 113039213253971786519593014) (lf 6125057700878335901710) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 12282159251) (lf 139649252352126) (lf 12282159251) (lf 12282159251)) (node (lf 9150449853405433594024) (lf 6420178592157042720796) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 6241755165) (lf 936833944576983060) (lf 6241755165) (lf 6241755165)) (node (lf 1148555359906676926) (lf 101166076067876) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 29140078338053) (lf 1144019866924638272) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806208975238779568176) (lf 1008911880922333248) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 11812429872) (lf 16443580645) (lf 16443580645)) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 10603839518) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249052440094493458444) (lf 1135012667535769664) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1958065) (lf 76974940848136) (lf 1958065) (lf 1958065))) (node (node (lf 918828891447050372) (lf 16912449603) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508503) (lf 136351656640566) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 1130512367516958732) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805189939383) (lf 7305649324896429572116) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220745) (lf 900827139535339566) (lf 1220745) (lf 1220745)) (node (lf 1400987) (lf 9371846795140289593372) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 936833944711200790) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139))) (node (node (lf 100617059377319) (lf 963882476215304259) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412128261) (lf 1144026466813460556) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 12349300792) (lf 7986798663) (lf 7986798663)) (lf 3178809))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 167130062790702) (lf 14362673238) (lf 167130062790702) (lf 167130062790702)) (node (lf 44535523139599) (lf 1144050653250650190) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 95668115988618) (lf 783713201077731358) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 1130485979371716622) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077753) (lf 7231862349700968775702) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663780156267462668) (lf 1135006073083625524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 9371756724247253647390) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095056) (lf 11007123492) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244301) (lf 114361557975096) (lf 3244301) (lf 3244301))) (node (node (lf 97318121824393) (lf 1117009263874179139) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217785703672605851654) (lf 7379508371979579588652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 1130534361507938372) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342661))) (node (node (node (lf 1122313) (lf 11678277678) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 138550008840236) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 1130494775062216712) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641205973) (lf 7231952416195958210572) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408787) (lf 1134993975838007326) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719529) (lf 17046683726) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826971) (lf 9530466318) (lf 1826971) (lf 1826971)) (node (lf 1007723) (lf 8560172038198548529174) (lf 1007723) (lf 1007723))) (node (node (lf 1843359) (lf 105558351306816) (lf 1843359) (lf 1843359)) (node (lf 8523341879) (lf 1008901985317683246) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 16845684774) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 130855172161606) (lf 3440927) (lf 3440927))) (node (node (lf 8560118009301034123400) (lf 1135043453861691459) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 9298023799943902789678) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 1107994370387132486) (lf 15638012073) (lf 15638012073)) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 11611234443) (lf 1144052854756982908) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 9298113871936450363438) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925323) (lf 1071971070926241872) (lf 1925323) (lf 1925323))) (node (node (lf 145140366778374) (lf 12214362166) (lf 145140366778374) (lf 145140366778374)) (node (lf 16308920467) (lf 109962840309806) (lf 16308920467) (lf 16308920467)) (node (lf 14027432137) (lf 891797947497889800) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 8560181039900245147660) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670933) (lf 109962438402120) (lf 14295670933) (lf 14295670933)) (node (lf 16711622839) (lf 139652204838996) (lf 16711622839) (lf 16711622839)) (node (lf 1663131) (lf 1130534357884059662) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 8560226081394077073430) (lf 2072701) (lf 2072701))) (node (node (lf 1843393) (lf 963875879145463872) (lf 1843393) (lf 1843393)) (node (lf 12953575599) (lf 900818892795478068) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 1098969578946330662) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 130855843250256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 136349911810076) (lf 11611234445) (lf 11611234445)) (node (lf 5302231115) (lf 7822284278442500816950) (lf 5302231115) (lf 5302231115)) (node (lf 13503516619794991923246) (lf 1071984265065775208) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 747682759690207244) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204444672215) (lf 9002758783581515202574) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14429642887) (lf 900814494413422636) (lf 14429642887) (lf 14429642887)) (node (lf 1548467) (lf 9297933718055750565916) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 1098963531162615828) (lf 14832804045) (lf 14832804045)) (node (lf 8523817057) (lf 8781541981979301953572) (lf 8523817057) (lf 8523817057))) (node (node (lf 125905692598437) (lf 954873085252239432) (lf 125905692598437) (lf 125905692598437)) (node (lf 869299194305118384) (lf 109962437705800) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876133) (lf 1130534360165761072) (lf 1876133) (lf 1876133)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 138549069316126) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 9371954901322555981888) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908913) (lf 82472499068936) (lf 1908913) (lf 1908913))) (node (node (lf 25840603750411) (lf 734173611149213724) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730988573316399126) (lf 12885540928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248672326) (lf 1044920335097200652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372063017957162926262) (lf 7674674278363839266836) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269787) (lf 954858784151855150) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 1008898686111711262) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1130531059885998102) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 101166881374256) (lf 3449251) (lf 3449251))) (node (node (lf 100617059360903) (lf 1144026463994478659) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 1117015864165466208) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 1130534360702631992) (lf 15638257863) (lf 15638257863)) (lf 3506491))) (node (node (node (lf 9597689991) (lf 10940022812) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783081) (lf 95669054717996) (lf 106114751783081) (lf 106114751783081)) (node (lf 43435743043599) (lf 9372081032898448162936) (lf 43435743043599) (lf 43435743043599)) (node (lf 112434676557187077582389300) (lf 78074720927756) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10134659219) (lf 864777994370547742) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 116561923440716) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007699) (lf 1130500273023090702) (lf 1007699) (lf 1007699)) (node (lf 136905641238713) (lf 6494001593950499291158) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551816850382935736334) (lf 100060793167926) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 9298167906335885885470) (lf 12684992669) (lf 12684992669)) (node (lf 827427) (lf 1107975678689460260) (lf 827427) (lf 827427)) (node (lf 3211543) (lf 7674737355146901635140) (lf 3211543) (lf 3211543))) (node (node (lf 97318121808009) (lf 1008923970718318659) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035945575462789314) (lf 7379508373079091216430) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1621361843598295112) (lf 936857584546742342) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 11275567132) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 8264961099116549947444) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925325) (lf 1107999867945271376) (lf 1925325) (lf 1925325))) (node (node (lf 11342520453) (lf 13087801408) (lf 11342520453) (lf 11342520453)) (node (lf 64324987412501) (lf 117659421818926) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 16845438984) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 134149814779916) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1237015) (lf 116561320149076) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 139652339056726) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 698140415546802196) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 135249997512726) (lf 2089087) (lf 2089087))) (node (node (lf 352291) (lf 1116998271643877440) (lf 352291) (lf 352291)) (node (lf 12819292319) (lf 963870387090407478) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1130504673351368752) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 134155988795496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 94568603549726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053954476615417994) (lf 9150593966940080570422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911023) (lf 1108013062084804712) (lf 16040911023) (lf 16040911023))) (node (node (lf 42334217805837) (lf 15033720928) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 105565330604086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 1130500272888872972) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 108861181181966) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 1116987273641484332) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 9297942725255005323292) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 1130494776001740822) (lf 14832738461) (lf 14832738461)) (node (lf 8389599297) (lf 127554355527716) (lf 8389599297) (lf 8389599297))) (node (node (lf 8412490009117514285188) (lf 1117002671837872200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 1117002670025932872) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 882806692436803640) (lf 1892455) (lf 1892455)) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 12080971828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832771277) (lf 9371864833728054919240) (lf 14832771277) (lf 14832771277)) (node (lf 7986913395) (lf 96766150443016) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961448981879698046982) (lf 900827138327379996) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135802102669479) (lf 136352327729216) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1130534357749841932) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393833) (lf 8560181044298291658772) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302683) (lf 819754092724666420) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 7527055295275178770462) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1130538756467507222) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 114361021104176) (lf 3178761) (lf 3178761))) (node (node (lf 8486285992611741450374) (lf 136347495546947) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 1144050656069271672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 936856485035114564) (lf 16040911015) (lf 16040911015)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 1376291) (lf 10134610055) (lf 10134610055)) (node (lf 11879686313) (lf 109962706092076) (lf 11879686313) (lf 11879686313)) (node (lf 100949364581849158054887438) (lf 698134917183275016) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 136905641320629) (lf 6789077436038792790028) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29139004465171) (lf 954852741804097566) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308769138242404404) (lf 138552156323916) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810643) (lf 882790748645785614) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933496) (lf 6789194535126662774806) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86441664369572064459407374) (lf 1116999922186387510) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 918828893258481708) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 882796796832153638) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 127556503011396) (lf 3391773) (lf 3391773))) (node (node (lf 128104447385737) (lf 1117015863829921888) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 7822239238048180518958) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835915977) (lf 1044943975603830854) (lf 136904835915977) (lf 136904835915977)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 100066027552796) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 900818886755680308) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876173) (lf 16846225512) (lf 1876173) (lf 1876173))) (node (node (lf 900812293645844612) (lf 13690830883) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987297813) (lf 139649654702126) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 69827109511255) (lf 6493929531958414721038) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447049751) (lf 138549740724348) (lf 47832447049751) (lf 47832447049751)) (node (lf 136902151184553) (lf 138555109113976) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369941) (lf 882790749048438804) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678942) (lf 96768029491236) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1400995) (lf 1135012667535679552) (lf 1400995) (lf 1400995)) (node (lf 9371810785588483047582) (lf 1144014372185554998) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564517) (lf 1130512369932877872) (lf 7852564517) (lf 7852564517)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 105563719991326) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249052440094493458500) (lf 8265042170506912530496) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1144045712696983726) (lf 1130538762373087342) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552966797) (lf 16643981379) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 116560447045686) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 882790748511567884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323415) (lf 134149948997646) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1237129) (lf 819750794189783086) (lf 1237129) (lf 1237129)) (node (lf 1466539) (lf 7822284264148849655836) (lf 1466539) (lf 1466539)) (node (lf 6510338127) (lf 1130511268676403222) (lf 6510338127) (lf 6510338127)) (node (lf 1729451534465302592) (lf 96768163708966) (lf 1729451534465302592) (lf 1729451534465302592))) (node (node (lf 10846928735012479320070) (lf 1144024264971190339) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728707) (lf 954875282463555660) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 891813889544077368) (lf 7047274535) (lf 7047274535)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622125) (lf 13691584588) (lf 35737416622125) (lf 35737416622125)) (node (lf 13758931085) (lf 9298276015816687157320) (lf 13758931085) (lf 13758931085)) (node (lf 16577880275) (lf 7674737322161552801800) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206178758790) (lf 1144000075715338268) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 13422411848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 1130538755796418572) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440295481) (lf 134150351650836) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164980977407000588) (lf 98961281540148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 9371729702649489375262) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 882795697320525860) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 135251742343216) (lf 3293449) (lf 3293449))) (node (node (lf 101716168335525) (lf 963886874261880899) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 783720898397323308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 1044942876092203076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 11544059948) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1130485978969063432) (lf 1712209) (lf 1712209)) (node (lf 139104933028069) (lf 91268860657676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981059645083369476) (lf 1008895937332641822) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107974313) (lf 15033172046) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827027) (lf 936833944174329870) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 7305793441184017317910) (lf 1024123) (lf 1024123))) (node (node (lf 1302685) (lf 918839882200670272) (lf 1302685) (lf 1302685)) (node (lf 8523358271) (lf 900815594260594734) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 936839992360697894) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 114362497499206) (lf 3522845) (lf 3522845))) (node (node (lf 8560118009301034123428) (lf 1144037461594194016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 40136939708425) (lf 9371765740242601426990) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241449) (lf 1130534361642156102) (lf 15638241449) (lf 15638241449)) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 11068316686594672508940) (lf 10469621788) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8560226109437932765320) (lf 9150593965840568942644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1679533) (lf 16846323828) (lf 1679533) (lf 1679533))) (node (node (lf 11476770955) (lf 1335374) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 698139315498287116) (lf 1744981) (lf 1744981)) (node (lf 140204444672243) (lf 90169483231246) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14429642899) (lf 139651064332414) (lf 14429642899) (lf 14429642899)) (node (lf 1007679) (lf 774711505353801756) (lf 1007679) (lf 1007679)) (node (lf 8389369885) (lf 16845537300) (lf 8389369885) (lf 8389369885)) (node (lf 9408965512754617893054) (lf 9076626836764408348708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348923200854310916) (lf 1144021520621748288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575601) (lf 1116998271979421760) (lf 12953575601) (lf 12953575601)) (node (lf 15638241477) (lf 16845766704) (lf 15638241477) (lf 15638241477)) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (node (lf 34637770711055) (lf 116558836432926) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052438445024641036) (lf 1144019866924728384) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040927441) (lf 78074452492296) (lf 16040927441) (lf 16040927441))) (node (node (lf 918828892453707914) (lf 16913031292) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 138550679928886) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 936833944040112140) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363734) (lf 90169885884436) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1515669) (lf 918829992434565166) (lf 1515669) (lf 1515669)) (node (lf 2056363) (lf 7822338307344378200092) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1130517865746268182) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 114360350015526) (lf 3219847) (lf 3219847))) (node (node (lf 96218610196615) (lf 1008918473160097859) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926090784102505085681668) (lf 138549740404814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 16845832248) (lf 7986798631) (lf 7986798631)) (lf 3211577))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 167130062790700) (lf 15033761888) (lf 167130062790700) (lf 167130062790700)) (node (lf 61028331806791) (lf 1144052852273938510) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867093) (lf 127552476479496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95668115988614) (lf 810734798842003486) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653868811560468630) (lf 136352864600136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 738675560569667598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121032761) (lf 7305649325995941199894) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537312397) (lf 1135006070465912884) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 9371765731446508404766) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 16845668388) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 9002947957855609290808) (lf 3162383) (lf 3162383))) (node (node (lf 101716168335497) (lf 1117009268907638868) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821732469624815622) (lf 7822230229749414133804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621361843598311524) (lf 1098986071620747332) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162439))) (node (node (node (lf 145136138895364) (lf 11677491246) (lf 145136138895364) (lf 145136138895364)) (node (lf 12148170899) (lf 139649520484396) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1130500272620437512) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905641205941) (lf 101164465455116) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312389) (lf 94569275613228) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 117661971955796) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 16845488142) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 7674737329858134196246) (lf 2072827) (lf 2072827))) (node (node (lf 15101075615) (lf 107215269249088) (lf 15101075615) (lf 15101075615)) (node (lf 4228243487) (lf 1135002774884286510) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1044926383417786406) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 134153707094086) (lf 3473695) (lf 3473695))) (node (node (lf 8560118009301034107016) (lf 1135043458626453624) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874309) (lf 9371810776238875213870) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 1130538759688732742) (lf 136904835670185) (lf 136904835670185)) (lf 3244369))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 1144052852273938499) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 9372080992216517935150) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925291) (lf 1130534362313244752) (lf 1925291) (lf 1925291))) (node (node (lf 145140366778372) (lf 12885426211) (lf 145140366778372) (lf 145140366778372)) (node (lf 8929043885775664726162) (lf 112161863598126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 1130512367248523272) (lf 15101206733) (lf 15101206733)) (node (lf 9298276040563618513108) (lf 114358605185036) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99516339626117) (lf 109964250382408) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703145) (lf 123159664394326) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956932425629850) (lf 1098963530759962638) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 127553416003606) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 123158188507292) (lf 1008911880586788928) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575583) (lf 1008905283852566580) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 1130537658029604902) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 134154378182736) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 138548935098396) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 17114718443) (lf 1130534363923857512) (lf 17114718443) (lf 17114718443))) (node (node (lf 24740957888523) (lf 14362001443) (lf 24740957888523) (lf 24740957888523)) (node (lf 6936804533563976614036) (lf 136351522422836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 1130494775330652172) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672183) (lf 96766553096206) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14429905047) (lf 954857684640227372) (lf 14429905047) (lf 14429905047)) (node (lf 1548459) (lf 6715398554930970476572) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1107970730417373204) (lf 16980353237) (lf 16980353237)) (node (lf 8523817025) (lf 9002902910864219226148) (lf 8523817025) (lf 8523817025))) (node (node (lf 99517145063557) (lf 963880282359513160) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 954873083440300104) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1098975076504469552) (lf 16443547845) (lf 16443547845)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3277175) (lf 13221601413) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 139648580960286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980237) (lf 9298276011418640646208) (lf 13758980237) (lf 13758980237)) (node (lf 1712305) (lf 90169080578056) (lf 1712305) (lf 1712305))) (node (node (lf 43432789794827) (lf 783715955829489692) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802102669491) (lf 116561118134336) (lf 135802102669491) (lf 135802102669491)) (node (lf 12617996332616565440534) (lf 1044912087619141644) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9372058511608756486326) (lf 101165002326036) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 1008901980485607470) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 6420241643651337650206) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 1071941933532561430) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 9002839867066505691184) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 1144026468625399884) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 1135030262674980960) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 1130538758749208632) (lf 15638257831) (lf 15638257831)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 10469531676) (lf 10134560903) (lf 10134560903)) (node (lf 11879702697) (lf 98967589650476) (lf 11879702697) (lf 11879702697)) (node (lf 61028197523471) (lf 137997836312584) (lf 61028197523471) (lf 61028197523471)) (node (lf 112434528969722038816768052) (lf 7674512144379207122956) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 900827138461597726) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 117661435084876) (lf 66524816023605) (lf 66524816023605)) (node (lf 679963) (lf 828747553117241358) (lf 679963) (lf 679963)) (node (lf 136905708437736) (lf 7305658333195195957270) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960965571011592206) (lf 963877534855512118) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091053) (lf 783720904437121068) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 792724804284579878) (lf 843843) (lf 843843)) (node (lf 3277079) (lf 108864805060676) (lf 3277079) (lf 3277079))) (node (node (lf 128104984289445) (lf 1117010363385823299) (lf 128104984289445) (lf 128104984289445)) (node (lf 963880284776317062) (lf 7084369475098456277038) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16712016103) (lf 1130517868967493702) (lf 16712016103) (lf 16712016103)) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 94568469331996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 8265006135112823734324) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925293) (lf 1130538760359821392) (lf 1925293) (lf 1925293))) (node (node (lf 13490004101) (lf 13423108168) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 123156980039726) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1044920334828765192) (lf 5839167571) (lf 5839167571)) (node (lf 9298262528114529304756) (lf 135249326424076) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650327059) (lf 123156577935456) (lf 30238650327059) (lf 30238650327059)) (node (lf 136901614280873) (lf 136354475212896) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389402717) (lf 738675560972320788) (lf 8389402717) (lf 8389402717)) (node (lf 8523800687) (lf 7305658340891777351716) (lf 8523800687) (lf 8523800687))) (node (node (lf 417827) (lf 1116998268757762112) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 1008906383364194358) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 882802294390292528) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 135255500439656) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 95668115193886) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9298167919530025418806) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 1130538761970434152) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797121270128132100) (lf 15033172035) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 109963377180726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 828747552983023628) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 114358739402766) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7896026205551422750854) (lf 1116999921515298860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 9371729701549977747484) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 792718756635082774) (lf 16980353181) (lf 16980353181)) (node (lf 8389402689) (lf 130852890460196) (lf 8389402689) (lf 8389402689))) (node (node (lf 8412526037914533249156) (lf 1135017065582231619) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 1135017068535447624) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1130511270958104632) (lf 7449944167) (lf 7449944167)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 12215189558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 9371900862525073948744) (lf 14027432077) (lf 14027432077)) (node (lf 16577896691) (lf 101164197019656) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593105863866925062) (lf 1008895937198424092) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505322663) (lf 138551351017536) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1098963530625744908) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393785) (lf 114359142055956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269907) (lf 864790095440904244) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 783713201815928862) (lf 8389107765) (lf 8389107765)) (node (lf 17114587295) (lf 747687708499165220) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 127555160834096) (lf 3211529) (lf 3211529))) (node (node (lf 8486322021408760414342) (lf 136352529055822) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 1144052855092527228) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 13154607172) (lf 16577781959) (lf 16577781959)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 1376419) (lf 11208351879) (lf 11208351879)) (node (lf 12953460909) (lf 112161729380396) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465358) (lf 1130480481410842632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576213) (lf 82472767504396) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190509587) (lf 954849988058832926) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405189058262908980) (lf 139651667968076) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810635) (lf 1130511268139532302) (lf 1810635) (lf 1810635)) (node (lf 136905708339384) (lf 96767089967126) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10671546511) (lf 1135007169977540662) (lf 10671546511) (lf 10671546511)) (node (lf 4362592311) (lf 94569274916908) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 1130511269750145062) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 130855037943876) (lf 3440925) (lf 3440925))) (node (node (lf 128104984289417) (lf 1117015860944044099) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 7896026214343152943150) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 1044943973456347206) (lf 136904835915945) (lf 136904835915945)) (lf 3539277)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 105563585773596) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 9371846808334429126708) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876141) (lf 15973179502) (lf 1876141) (lf 1876141))) (node (node (lf 1138699) (lf 13691543628) (lf 1138699) (lf 1138699)) (node (lf 93089501971846011145191444) (lf 100067638165556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 1130537656016338952) (lf 16309215443) (lf 16309215443)) (node (lf 66528440148023) (lf 82472901722126) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256632915856606773254) (lf 138549740404803) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 139654620758136) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 891797948303196180) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443678910) (lf 9002803831672416895012) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1466531) (lf 1135014321366990912) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 900825489865244736) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 936845489918836784) (lf 6778560549) (lf 6778560549)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 109961766567966) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 7822338327135587500096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958121) (lf 1130538762775740532) (lf 1958121) (lf 1958121))) (node (node (lf 774704907278172292) (lf 16644595832) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772698647) (lf 117659958689846) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364884) (lf 1130511268005314572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323383) (lf 135249460641806) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1515671) (lf 864786796906020910) (lf 1515671) (lf 1515671)) (node (lf 1466523) (lf 9298023790048298139676) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 891797948437413910) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 101166210285606) (lf 3162371) (lf 3162371))) (node (node (lf 10847144907794593103878) (lf 1144024269602144328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 1117004869049188428) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1130512370469748792) (lf 7449927751) (lf 7449927751)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381430828) (lf 1376334) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8117504253868195217548) (lf 9372062992111659581512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16309182643) (lf 108860778528776) (lf 16309182643) (lf 16309182643))) (node (node (lf 86871016292486) (lf 1144021518205829148) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925142) (lf 116561655005256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 698139315632504846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131113) (lf 6125057705276382412822) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164998020038606868) (lf 963869282075697204) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 7379508364282998194206) (lf 12953559221) (lf 12953559221)) (node (lf 15101321425) (lf 891802896575283236) (lf 15101321425) (lf 15101321425)) (node (lf 3326217) (lf 107764488110136) (lf 3326217) (lf 3326217))) (node (node (lf 92919941079177) (lf 1008922875703066708) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 6715425585324827770924) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1130531062973005892) (lf 1908841) (lf 1908841)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 11543273516) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 123156845821996) (lf 3691421747) (lf 3691421747)) (node (lf 44535523156041) (lf 738675560167014408) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028053) (lf 7231916387398939181068) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537312403) (lf 1008893184392585246) (lf 10537312403) (lf 10537312403)) (node (lf 12416639157) (lf 16643981390) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1130517865209397262) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 7674728322658879438870) (lf 1040507) (lf 1040507))) (node (node (lf 15100797085) (lf 918841539252813888) (lf 15100797085) (lf 15100797085)) (node (lf 4228309039) (lf 918829992770109486) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 1130517866820010022) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 8560226107782356140102) (lf 3359007) (lf 3359007))) (node (node (lf 8560081976655523119240) (lf 1144037459110920259) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874311) (lf 7379562416274619760686) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016073) (lf 1098987171132375110) (lf 16712016073) (lf 16712016073)) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 116558702215196) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044945627757707400) (lf 9298167918430513791028) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135035764260307116) (lf 16510050422) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 13624254603) (lf 639043) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 12080234548) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 1130484879725854732) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538391) (lf 8781388847497343172622) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12282224791) (lf 783720904101576748) (lf 12282224791) (lf 12282224791)) (node (lf 417835) (lf 900812294920405020) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 1044920335634071572) (lf 15101305045) (lf 15101305045)) (node (lf 8523849849) (lf 107763145932836) (lf 8523849849) (lf 8523849849))) (node (node (lf 10773348927598900822020) (lf 918844280247222307) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559225) (lf 1135012670488936512) (lf 12953559225) (lf 12953559225)) (node (lf 15638241445) (lf 1044931880975925296) (lf 15638241445) (lf 15638241445)) (lf 3359023))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 117658348077086) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493409292) (lf 9298113881832055013440) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040927409) (lf 81372987424776) (lf 16040927409) (lf 16040927409))) (node (node (lf 7527046286980775231620) (lf 17046986878) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93694038668630720082395158) (lf 139650191573046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 10403020812) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968363702) (lf 91269397528596) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12416360585) (lf 918841538044854318) (lf 12416360585) (lf 12416360585)) (node (lf 2056347) (lf 9298113862040845713436) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 10403102742) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 127554489745446) (lf 3260675) (lf 3260675))) (node (node (lf 127005338443943) (lf 1117004865827602499) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 1117009267095699540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1044936279022436408) (lf 6912794663) (lf 6912794663)) (lf 3277113))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 97318524526761) (lf 16644374648) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523106831) (lf 9298276029010826690656) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867061) (lf 130851011411976) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 783713206178758790) (lf 819744752982736926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 138551887888456) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 747682759824424974) (lf 761931) (lf 761931)) (node (lf 136905775554793) (lf 90170020102166) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14832345229) (lf 1144013269854871604) (lf 14832345229) (lf 14832345229)) (node (lf 12685058221) (lf 963857187447881758) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 1044925283906158628) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 127555697705016) (lf 3244303) (lf 3244303))) (node (node (lf 128105521160359) (lf 1135023662652096579) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023060679) (lf 9297969755648862617644) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 1130537660042870852) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3211591))) (node (node (node (lf 1188989884648439812) (lf 13087653934) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16308936883) (lf 98967723868206) (lf 16308936883) (lf 16308936883)) (node (lf 1513254010252525640) (lf 1130504670667014152) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 136905641074869) (lf 107761535320076) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12147990677) (lf 107213927809068) (lf 12147990677) (lf 12147990677)) (node (lf 136902151184567) (lf 123159530176596) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056403) (lf 1044920335231418382) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 108861718052886) (lf 2089211) (lf 2089211))) (node (node (lf 1581213) (lf 954868685058244672) (lf 1581213) (lf 1581213)) (node (lf 8523341871) (lf 1144009974139043886) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 1130531060959739942) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 135253218738246) (lf 3490079) (lf 3490079))) (node (node (lf 1400875) (lf 1144050655733727352) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7527172397661583638574) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 13959913552) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p30160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433627e84f709a5432e831838b066a091a864c03b0129431e0db825b204f409c3c650c58b8e0784861c41521511d8e4258762a1830adc0dc4453875e011c22940878316021a85fc70f046a2dfa85ec4bd0d8105be0b780d6a17715ec2be8022a1730ea415e90812146424e84987e4a16f015404150b587621664023840708a711541e8444588a6111428344cb8996141a859c22f01b105c60b880d6a1631a742c450af8ca60d02415c39905d115ae426882b0ad5073e0c981cea15b1d3c03f50ab8b8a101c854c59d0bfd1f563ea807e854312c4150868ca097062c02a80878b7a412a042c0850002021a853c2cd039d42961d3802d078140ce3b687788fab40cc3ea50a3831616fc0dc50038b8e400a84fc755103a1eb484f50a190a620842aa509f8732096a84cc18b056e06e484c878ca13b08cc0db509b845e037a84cc84b0e9a021284bc7e5212606da84ac04b028542168428796a0e30adc36d82930e3641c241bc0830eae1f1c41b85dea12720743ca50918b921b1c2bf8634a11f407c416508d846a06da26dc5fb0841136626c84f509b53f6603b8fd8a117124426b50898c9e169c2c45083a1060462414c3af105100160298119000a020a843c2bd20e142163e388370bb9420e3b387e2a10316ec26183dca0ff41a402b907d906a020c83dc81d0ea90b6e2e7806b07d50b6616c832d05b541e62cd86e50bfd1eee0c487baa0e3062c838507783160ae40dc902b0bc51d7e422875ea0eb062c0db9073a072020a838c5b500be06e21f2c3b107c941be0c580e1056e06e4836c1190f261d9e41f8766856301c41f442ad85620c941564fc580ee3f12608c1210a9a135a5efc1010a5212da5eccbdf18220d4c5ec4bdf86920d0c1a28bde978f2f1c3978729179d2f1e5e38723179141ae27884eb071e1c62348c6a71ffd1a2e34885710d151e76420879ca0d316cc2f050678b5606c2255c4ab0a0d419632786888593193c2d38688858f0b241638340a0c70e2c16950618b0e008a82ed05d1f05417e3e38836a0bb3e1c36d8f5a8d8b193c34646c18d8215e4362505b832607462e881d0a0b30ebc28f852107a91ede42487b6a0af026c05c505582a2052c05c505389261962421c84d1085414604d80d6a09f06541028022a09b015c814504b857206e2824c0170b11411e2df83db87520f6a822cf910db63d8a821c3a900c60f72820c27b068140fe3678f5ea07b0ca419d822ca077064c2e68588a07303743a6502387f2408a81bc233151140d681a8aa90cba2a8281ac65f0cc22c0a3c2c0810f0a40ce426874ea06320c43d4c8450f5140be2ef902d836e40ae06e882ca04f212c3d25023a046409c040502987520f6c3eec0810fba409e425874c9007212440150258b121c0432a8506a0470ea40c5878d0fba06e434b83dca0430c843e4885b0f810efe1d383bea03f212c3ee501d89e6141422b419d83120672328c7010ca1406e1d3858f07fa0efa328c6510a0d1eee1478591006a067a38dc2ef0f1a212c3dd46858d0a1c2a060c54f07261c6a05ec0bd0016030280cc5250786115a80bc6ff0a961ae438c501582920df4065816a8d031a043378588a0271bfc1c485470e3217241ae85230c06402a21fc547202110e621c84df087d404637f83890e35403e264900d8e8a1dea805c6fd0e16193c2d08588a013064401f85a9053e07a40d7473d80960f3a39dc0070e7a1cea1f6c07507d9401e37f869d0e3213d432c43ed876213442e783eca00b16741e6500383260b2c0ef81cea00316440ce4fff871e1c5a256c4a9095a141a7fec553030d3fee2d785e28ddb19fc3764ff98dde2e427fbcf5b1f061b547c447bd9fce1ef27faceb71d621b54754471d8dfe1c723dfc83f0f7d3fce377870f18653fc61d78191009a008a7f7c4070f153fb62d1845107a920ee425883a9a0b341468185069fd710147f14fe98b5601341e847d9903a1f627f3c84d0f09102e205878b8b8a3f8a3a1c7430f15028e0a880a29fcb028406b43e787620f9a7f1c3b107d13f862e982489fb30ec47ec477784d20e141d2410382061dda7efc46b10bb1d1c3be47f590ba1fd27eec6ff0e353f6e37f81d10b9a174438e4fd98ba60fa27ebc19303a109ae1ac826b1fa5040e42d881e81f703ec08180229fab149425a4fd386260e927e8c3b107d93f3e1d885d307d93f360c985d303a11d6e422875a8fe3216c3f84761907e1d827e5c64f0d0d3f26290845690c321144304fc7909a1f527e2c5d3039d203e40f880990b62022406c76d10411d1e3a387f48f37214c3cd47458e8a20323dcc80f104e1ee27e1c26507493f063ec881d0f113efe3d888490edd1c5e37f87169f7b17847ddc7d5109a20ba7dcc14d02a2035a7dbc20304913ed63a488549f670b7419a82509f6306540cb83409f5f0c9c1244fad80ca025400580d69f571f2c3b6c8530ed93ea60d0835f04591ebe42987ae9f4f0ecc1da8506911f224c44780229f4b123c2644fa384f6080c1af83409f43051c28e81569f3f09dc1614f9d861a1a22414c5a707a51f3e3c180dd90961e3206dc0db002603723a5c74b0f9d1ce639c88290ad52176420885c8f4321043d0479f90b61e7a7cdc491096d214642988509f331f247cbc85b0eed1dfe413877e90b3216c42c4f95864a0b523a4c7490ee53e4e53c80ad15d5) (ReplayFast.packedGroup 6 0x17479685b307b61f8480f87fd105a11fc86c85df085e3c7c2c583d09dc7130c7994c039e563ca4229808697d7300c08a8bea8bcb17941284ee183c201a404a4edb89ea156a76bc5c30dbe437a2f2c33505a512a654f8af705ce2b12043ce9d1e5612a479480870b7a1792043cf2b09523ca42f28f2b09523ca409a806b05b640b40a0808700b23c7c7968f331e223cc478d40879dc23b6476d8ee31dae163c02d80869e63163c0434f29a05e01ac8118f1f07fa3cb2254c4a91d393c9e2df906e895339c42548f2b0bcb2b5422f8f208bc717942ae85e29d77118422f8f249ce712c44144e7180d60f9a6aec6d5200112a62548e9c8b7b01ac81144a9895201a4035808920ee04d431b8f2b0276050473985bd0b861b7c86145bd9e360b64790845f1e22447c55944a9808241dc8738041012a41dc81180410b3a0f441e981351e5607c409d85bd0c6e170c73984a90c9e1b7c36186bd071a211e2a781728b7b3b7c2de8f331d7a3c4407088468b7b0b647388ebb1e1e3ca407085bd224112a62928f2b1aba170c739864f0dbe12a435e8f1d8a8e156a739cf1b055a3c7422f8ebd1ce63cc278ecebb1e4a3c9c2308e7385262a7a6aecedf05b23c747398f331d7a3c4404c85bb01c24472254c525095235742e1864f0dbe1b0c35e838f05a6065c30688389abb110c6ae4f1d85b239c475d8f251e1e0264070802f0b723c726aed1230aa2356c6ae8506a2471c5c191838902c2061a83bcf2b224601ac83b4d599aae35642834fb387163eca892c33505b9448e79583e720ed448604c911d805e3c7602d9121223a3b6415e8f1ca243016c88e911f856e0ae4771511d8316221487787410f29446e21983bea2330efc2ae83daa22f3eec86c50f980b643e2872c5b5036d43662c785dea17310cc80d50898de2193c37750819d363a7478a8f110b7e08cc3cbc797208d41fe2d183d09d3f117c22e8e9ea0ef3c841fb8f2ca0db13d425b47e780ba44542df82330f2f1f9c3cb81b6a07f17340e6502f9e420fc478f47618ec2001a816c5d307d5408e2e283eaa02716f481150018b6a41da7edc05520e9216e1fd907e90a716d4817484d8b6a40b2425c5b50bc5021e2da808685a316dc168484980aa4392423c06320d921160c98fda88970ebc225484180a243e241fc055213920e61d79088904f018c85c48258752420240ec06321b1206e366903e8fa3062480046858dfa1a1221fd013087d055e0a3815682cb05240b2416b829205aa383c6f50e0d067e0c4819e82b3051c0ac415b828e056a0aac14702a90ef61d383bc82db05240b64169829205a20b3c14902cd06d60c581b487bb0ea41ee41b7831606da388c6f70e211e063e887808eeb1f443ba4819904e20923a0c81d0e811f9640e87e48ed320743b44601908218023f6c8410fd91ec642487b08f87214c3e1473f90a61cfa3e2c85b0f891ece42d87b2902f20fc42347fd908a1ff23acc84d0eb11cde42587368c0320e430044e9903613a240ac81709d1204e40c84e88f8b204c27447c3902a13a2190c7c506411cfe3e18320800f1cfc00347378e6e001a3a0c741000d44562df806308be0f6a889c5cb07c9436e02e90daa147018c85142db87620b6a158c3b10561419e0c89066a0a71c04829504780c6411a80ac54120291cf61d7873c9fdb0ebc7f65005875e4012074c14f01d119663808658841f065410747158dfe1c5238cc6ff0e3107360c981cc8397064c0e5442d876610b20b0c14b02c106c60c881b0835f06440d741ab832206aa0d6c191035907260c981c8879f0ebc1e743d5875e0f52385c6fd0e150fae1d883ea850f065c143449b876a126a0b9c14d02e50f461d783d0879b0ebc1e650eb8b9e43aa801c0732005405e1c7901681831bfc0604fcd80ee3f327f4c3af1fd13a6e02e80631d35112e22583d0a2230cd419782d4a21f1244269510d8abe1892815c64f0d8d06e62da818b205606e2885c4091fc544260358fe2a20f01ac7d1c5cb1fc5114e2d184528f8f0e2c7d147738ee60c8441387c48f2f1f1c3cb502d83163fec11a902ca05f062c11a902ea20b17243018588810f1b54043902ba0561782881d08f0bbd44060c982cd0ba2072a853c193214d43fe410880190a62002150c6e1054143f641a8755903a1d540424fab805a020a257cfab0735039e0738506895712bc25550fb831608fc0db43c1874e0f02877c18b037143060c585b52181425e1b1834085a3062c86d823f212d0746039819305a207423abc7c70eae02127e2c1931f891e36877878ca11b062c8464fc585963f1287cc5b5213943de2c785af0bbd428625290a1100143d62c686d720d10a8632785a70541429e2e890a6a1e701dc7e750f19f7641a282fd05f0ead43be425874d0109133e81c807c8997133c26550ed8eaa096440e87ac87d317141d883e8a1d70ec403a84d107d541be02f906ea1d3149425b43e987de0fa2873c1e10129439615c871b010d1d76425875c907b211441e50e3a04e0962870c0df045e0962836c2bd098641b485150c78316431a3e0c85b0f820c8284ec18b2139437e32786bca1bb00a404150db8b6e119c1ed50d9856e428a86bc05f0b7a41ba86ac3b10b8a103c1f450d383263f1225dc6ad05b112e625c84ed0975434635684d887a70ebc1e950cf87b61d7e067875f0fc1)) (q (ReplayFast.packedGroup 6 0x38ce71985cd0b923622719ce330ba2360291dc05707b948e6301903aa46f0ebc1d8841e934f053c0a889a71352008a91ac5a3246541860a781510b0a4182919c44907a148c633b870aa177053c0a890ba989b1c3c626522f8aee187a916c43314dd20ae159882aa457014c03e522982820a9a057c099015d1d5e3ab87daa44f3ee467f424599e209146b852259bd20fe46ff522382a20534122c24501bd488606b824c8f4f3f9c3d3521f846e096290ec0df1a09486e90d82370466360290dc50509f613cc2808cdf046a341290cc151029a037a90bcd6d046633b290ac14f02a24852909c45f242548560d681910ae6008a8abc5b322ad24860a781511242247c01152139f72326a342c52706c61a12908c0ad02b1483e0dd830103f54836082830d0285482e30686150b1148261da83b109a9474623c850d015a05648cf91d0a40f168c2d084b2a40b14bc8f986690d05182638186090a0d480e24283c70845480615291f0a3a314348e846838c26182c2c446718ce21a0c2c451ff8af215b434651fd8846106c2e28fd0a3f717a41ef8418a3ef13f427b84d69ed7099c8fb4e5b9ed6396c1fa8f76a3f314a433b91f2a3ef06ec12551f58c0a10b28f9c3690e1547b61a2825523d947c62d481b089c717e4377443189c610c425251ef8722093e352854b0e31092e127832f049547b6100821ca3d7123c3e251df8c5e479235cc6b923bd47a608084b4a223444412451e78a8e47961c88fdca3c7198c14d40e9893203a28f0c4ed09ad072603781c8a3bf049c16b51dd8a9640428edc5a50359475e1a891a10cc61dd442b91d48f3308043cc421384260a5a121d1d7048547663538718a3af1dfc3d151d58a321c1a14cc31f04260a628e9c62f0d214746212843aa39f19e438551cd838a418a8e5c6b10d6e472630b860f0b11471e0d0827d054d47160d082a6a387168c1e951c18a461c2a8dfc105096d46f63db877aa377169c1e851b980de09328dbc775100d05b62a080cb02d946d62d281aea367124426a51b1884a11ba8d7c08903f946b642e846ea357173c1f251a9892212ca8d3c803094546961c2824ca34709dc3e051a18696144c056815b81e6056a8cfc7ed0ee146762e79108a33710b42835199896e12cc773c04b20fd39260dd82469c8701d41f34e419dce390c03180611c81390e7738e4900be390a773c05300aa015c77351978b2e00c22dec03f0359103e20785bca27b450c148913ca32b014403e518ba31644ca072c0e51fe1464e2df81b6a12f1a34343827b212d46463c28030a31f43f42f1511780de445a8c6c02b0f0a45d28c5c7550f1146262da85910bbd461e1c9854f0e3146160388fa29e2712847894f0f897a0acc7875183a12643ba8c0c747102540fe037903ea2ff043c39d423d8b2200ac2da80510e9e1d347f380dd0fa2067c42090e521de09dc1a58239047a1e663e08799043945f602281aca2bb100c2ef47b98b564572264c7b90991453e024914ea2f707640d751238b5601348915179809216a415281aea2ef202c26251758b2200c28b9c5ab009a0f528b8c217149145be3918ac2a2db41ec41a85e2a2d71ea412c51698b660fec01588378b2220da8b3d07b106a3c628b2c57f0ade1a328b1c5910b5e449c0185161804e0144040515f804e020a8aec04d07a5456e21783bea2b3101422551578b1e20da881c5af08ba440a739c04b1ce5112e023844aa2ab0f041df8513091e454e21d87ed102542362dc908ca2a31d3403e514f83d6167c8a6c29d035d452e2dc883ea2870a448a1514980ea1e2a8a3c42f228b165c1df50758b72009c83a51438b2a067a88dc5972235450608282aaa27f09ec16b513d8f7a0bba89dc5b900aa41d611f9074a273101c1e851378ba60732814c5b700ae009c22e90288fbb01443ee90daa26b0fdc2ef5103a2060f6a018c031042e0672899c037051e067a898c05f056e43ba897c27b07160b5a896c259206340c42f1512b89d6135a894c11d01d1449e7f3882f0bbd0bce14787bb0f7a0bca891c1cf039a06bc3e381aca24316ac0d7511f8b5606b286ac06b21a944667f3882f0bb92e3616f82d9056e2e323dac7b505851e5e2df8063046a11743cb50b38b7e018c06e90b3036d43c62c790f11e35445e12285cd1fad40fe122903e9dc73b8c76f4e9da22e3c6a08bc0e1022d021e0438e9c844b0894303820e9e5f00cc219847f0ff61fe47e3901f22311d7e02e90db046e1d7a043cf2f1e56117c043511d84f60a9a873c5d10399437e36885da9e5f3cac7978086a1970a0c8294087810e024c52b50c384161622860c4b107a942e611b8a88a10316bc3fc87fd107620c4312855f0bb5083e04e820e9e5f3c840358f2ea0ef0e3c1a050018b963f42799c05f21813cbe2308fd10b963cba798c7c50ed53ca628f84b49e4b180c41c4f1b806642e278cc6dd0bc53c4e2c983c09e1f43bc84983dc9dbb16342ef4ebb8b1e214a615c32305b9300e02087e18b3a0f422f2c5c30dc617fa043ce9d0fc239c46018087007604d479581411dc21794615845f210130ae3f081ef1e5604d46018e71010e050401d8ee10bca117c5d245e59e563b7478c8f0f056e3c4c31f8f25047e3aec6158c0107161792789cf191dba3c3c15b8f1304662abc8658a848fc33a747388c03010e00ec7958f2108be) (ReplayFast.packedGroup 6 0x486c31b85931afa337c6b683f708be017479745938b7e08cc67683f11d3a33fa2b2c93f128610cc22f8cec878f329464d845f0466250a1dec3b11972372412dc433113505be12c825b0422085c1cc8f2b1b7200fc0f4921481bf3ee46ba8cbd014e366c19d814f06520cc40a8824719ea08cc43f887b004600fc1168f2b042e2992053d2631bfe15942c980a716ee0f1c06f816f0866484c65c416fa2c6372206fc0a70aca164c1e384771b36498c0b78b77077a14140a784fb09e614040a88ff10c6e1fe406f8d591be6085c3ac87550f59037e28284fb09e614040a8814d00ae117422f8d611a0a085c06f8081045e43b23fcc8ff1971164e0a7815124ae3fc492e43c78aca2ddc1e38cb907f2366c931816f077a41342db926e878f366c0b7926316ee0ef405384330b2615946e483f9078d164e2b28d9b24c605bc5bb83bd0676053c19481511fe208b40a8814f1fe2141427d84f30a02164c6ac8217244a1fe22c9c151029e3fc41fc87f9042e164a3fccbe10bf62dba2b2c0a71b3605bc9318b77077a0cec0a7832902a231b4642843319023fc41168c770c6e085c59c40a79b3605bc9318b77077a053c0a880a718da2c8463b8ff1190218dc64283f1006605440a68c9308ba16dc91f856518e21fec3fc80df1f8e20ec117910d077d2c860538329067606641168c6d1b36085c5bb8c8516422ce6649845d14e12c866cd816f24c62ddc31b83bc814f498c5bb9225014d1d660a8814d243e096484d8cf0814f366c931816f16ee0ef40538759197123fe22e8cca8eb3015c0a781510eb2328c7f8925d196a02043a78fc7077e1574909904c8eb3015c01580810ea21ff42b2926e814f366c0b7926316ee0ef401387591912029c6e483c78c6e2c82053d263014e1d64194833b033208b447f8a6f075e0ca419d8199045a366c931816f16ee0ef40a78151078e008c2fd8924878f0ca419d8199045a0f1c53648ff829e054447e8b6d11fe2dac91e901c8eb3366c931816f16ee0ef428284fb09e614043ac8d590b2740a42c94759814e009c6cd926302de2ddc1de8505029e13cc0a88ff108ae3fbc59c81d91ae20154040874f0e9a1d6406e80af211a347a59cc151029e3fc459c4fc59bb23f146764fef80ae498c0a8814f1fe2029c0138d9b02de2ddc1de808120521d3c3ac80af1fde347e0ec8d1e9fdf141493184f308ae29527e2d03f1ad9347e31b8c8f8a0a0cec27d833109e614040a8814d04924872590d0291bb1159622e847e814f02143a680dd0e9e366c10b802724c605bc5bb83bd191e029c81485650b2718dc6b04565a0523f1c0138505029e13ec279850102a23fc431b8dd9077e1574826845f01df3ee468240a79f8e085c1088505029e052c27981511aae3fc422b8dc90c6e0e9c1df8df30aca164c8468df71ae23f840ec8d171642029c0774c8f9b36498c0b78b77077a14140a784f302a2015c02a8d711aae3fc40ec84571673106c5d1499f9ac2370c8a78d20877b14140a7814b09e605446628c8f1c0637b401383f90752015c7e28fef042e357c0c88ff108ae10746ea8b39133e268405380230092347c85680ef9f8e1cec07783bc9fdf33146478e031bda3f1402b83f9004e02043a78759015e489a7e2c05707f2009c0a78151029a10cc6ea8ff11abe085c04091910ea215743d4904d08be438467f4b7782de2ddc7084c8987fe446a5ffc6690cb12dde5bb926309f614047f78bff03be3f1485384d723fa408a5ffc3e917fd31e66e783ff1bfd2ffe5bb8d9b0f16322c2fd9137045e36ec84f808497a71ea41cc825c96ef49341f4924d0c6e499c63c926318da49346cd833b029e0ca419881510492324c11a8b771fe2101c1168c77042e2f4a5bbcc8918da14142798457190210cc5bb85fb17fd499e6cd924d24ce329402a926b24d24974040874d01ba4234937c637199549a69359267194a01546cd814f02a23fc49349257199649b60409039211949ae9338ca524c632f46cd814f02a20ffc65a8ff124d2495c2678ccaa4cf49341f49266a4d318dc92644cf80aa133c84652679b36493431b80271af20154040874d01ba423470b5265804e49946ba8d6d1a9e446e8cb8fc122354996013805501021d3c3a68fe701ba42346b091971bb14936931816f1b360cec0a7832902a233146478e031afa49346ea8ff1045a357c0fb9170a49b0154013843307fe02043a7874d1f8e03741df855d107e06dc9268cfea4c705bc3218e10a4c332946c08d71247e337a92fc24924314976013802d1969496e17c82aaa4af00ac0138ca29fc3012490047a79b9e0fd46f4416f8f4e18e40b78c8b080637fa3d3c16f07de366c92b8c8b07f632fc6f48e171fc2356c67c821722ea1e9c90f525782de495c6455259815a299292bc151029e3fc492ac4011b9d3f8619d833102a2053406f8fe10561494e3a7807ca4a3385c87b8dcea49f0374420524d845e4862925cdc922d235528b1c45f1f7233b20b7cc8b1b3605bc65f814f02a237fc8b18d5b1fe2373c3ab8f1aa2c746348b1805500a2385c6bc922319f149262bf861ea48f402c3455245994632e48b4c05722d105be31c8d9b1916053c0a88cbf1c2e009c2d791631ab63fc46e790d9106a41ec8b0922b19f205bc69f524384aa29b2920c06310a548fe04c875f88ce1d7a91ec3c70045))) (q (q (ReplayFast.packedGroup 6 0x159c087873696d3100c2da8836967308cc54348718a8605aa03fc07f0c8e21c2590cb9b17921c9c5e24b1d923e2b2c58787271625247e48f8ad10e622c5a48fc7290e4a2b3203fc14d00fe0cec198891f006201bc12480da934f365c702908d1ae926966cf83fb1b2501fe43886470062013c004891f0c86052c0a681870912121c0a0907f19164974708833b0662093428284fb09e6140492a807f20f6269441a8d0521ee33b24d2d255029a2e945ba80cb1685268e492846108be37ca4a8c077226d250e2308cca92833e4c512493f94c629843918a50927b291451a893b8e46291a492c50509f613cc2808cf51a0a11746784921829605340c3491f8c7221c60a584fb09e60534436c55b030d02a648f8a5d0062013c194814b066205340c38397074a0c5c184813d0282297c5268c8b197e052c506887110da009c03e874f0ea21ea40548a550c3203b63958a60815302b4054825d0e7603b4689491f89f613cc2ad490b829a28ac282833b09f60cc42798501049a295c52580cb19c633d4682921b08ba01dc67848fd86120e92473d245198923361fc9028911f08d4871908c834708440d147f9829a036a3b0c2d3056e2dca07ac76101e9068e18681b082df2d040658b6e814f117c544405d805204f464e40318062029c0b78091012601720b7c0a70062024402e832906761fe411681a3217606940c8906102de18442c483b103d207b40eb81a1029613ec19883370a02053409a813b1faa21fc16984d5134a2334473895112c6269c07981151a191fe60538031012201740a781510ff2064401f81ed00460ec4048814f02a221fc44747f9814e00c4048805d1b36053c0a888fd077a21d443c87f891fb32fc0198d9b02de356c2179197042e1e1c3ad80af1f7233e2464c4d71ce105be053803101220174046816e90ff373c70883f31bd115962ba802282df00c43218cbf02a2053c0b780230762029c018809100ba366c19483310aca18e443f81dd03ae0e9443c83bd01be085c6af8d5307e6231e1cc897290ff0cec0a583310492486490d88c9124202b449f456582a2053c0b780230762029c018809100ba366c19d83290662084411681d7118e15946e48d6d0c7209246ec9219046a21fc67648c78c720ec46f68d7d06760cc41248e25243208d467f887f88ce250a2b2c3b106760cc431c82492432486c49d83f31ae233c46f990f9204e487a0b7c0311b360cec194814b066206440c9822d0c72092490c921b1242231c49e80ad197d02462d18041082648ca02ec86f06520cec053805d007e08b46cd8091007a05bc8b88c9c82df1404279803d096a00fc0b78217197d05be194814b066e2dc458e80f324522da2048c03f1ab501760a7815110fd00c62b2805d006218dc7014031814e02440c9814f02a200c40b7803f10ff21cc011416f80ba32f46cd80910aca00c42e681cd045e029c79591750f0e1ea40b74031814e02440c9887f00ba37342c78cbd1b36053c0a881d71e5600c47f3882f011a008c1d88de507e6096e2d990d880bb029c048819310fe366c0a78151197e01740f081d704b60ec43fcc08d0045096e12d8dd51abe37b42198033042e165c0ce83f11f820efa12dc50509f613cc280825b0ff23c6c74e87db0b661d0c8ba8d588ff337246aa85b322ea1644893405d814e02440c9887f11fa242c02e825b87ee0ff46e4405d921623f404885650b9a07341178cbf0c42029c0c9887f0366096c6e48fc50b66017404c845f219d096e0a8814f0122064c3fc8023197e141427980a710fe115c12d47f99216366c47e80910a0a13cc053819310fe115c2b2903f197e0cec194803f045a1fe42198f1b0fae1f6c3fe874308fe45d466e845f1aad242e04880a7032615942e6814f02a20ec4011808f1fc51fe601f814b077a1fe45b548fd8aca18dc70847d9851e29322b2c5650c951d666e4845d1bb1164e66282171abd1596053809106760cc40a8814d03c2171c91081cc877b164c65a40919f72024206fc50509f613cc2808cb9042e3562048c3290676159411680df014e366c3ac8091243618dc1de8217078e45d43c487d911fa3c6c90b48fd90ea21fa1e3ccff046635f21decd4f04663372048cd9b0eb20cc419d8247078e0ca42b2822d014e052c048857d123e231c10b80ad1aae24f4885901c8123037c198833b048e0f1c0538505029e13cc0a8887f08ae0ef4048802290ff053c0a883af0082008a3acc3310676091c1e380df014e366c65c8ca5193608cc1d8814f02a2024443d802281231414279804108ae2a1c5448a4b08ee024454243c781be366c19d83311f72091c1e38ca51936117c81b43c786620cec7dc82470a0a0f1c1948565045a037c0538d9b09e61d6447e845710fe242c10b922c9217353c74d8cdd0b7e117c04c8233219d23f6198833b048e1d640a781510082008c47e8093124a25044d148fd91fa242c4a0c21711ff117c66e4759829e05441f8887f0082008c3ac86372436247c4a082171d3d21fe6aa8ced1ada085c22f823317a91fee5698a19015a29b23fcc0910f5b283452a80ad14911d661fb8e108eab0cec198925e878f3ee41e34593842e35521e3c33b0a0a13cc1d7845701be366c19883c68acb037c0538d9b0a0a0cec0a7833109e605440c88ff1007e115c01183bd1f720f1e12383c70aca) (ReplayFast.packedGroup 6 0x32bc1508cce82df00c402780810e9a03748728e17046a366a067c031009e367c6628d7d1c4a009c936405d8c0600c403c806d00de02a4027863902de070c067805d045e18bc6848031009e02a403c806f00da033c2b881c5198a329408785b321ca193c06e8ccf105a3b720e2c03100f201bc054804f00f614140a584f3004e02043a6875101ba1ea40e2825b08ae10745698a19015a09646cf90e51acd096e018807900de002403d825b14a63fa457081fb0c32187456f81b1061e1c7c56e425b815201ec21041c583ee108452941c3806201e403780a9002e006403d814b241616242d185a50c2e10741de81f711ce2c7c5b580ad174505be31c85c902de37b465c8d711a6e37946fd8027080641cc843416f821e009c0b78d091afa350c4138e2c82df0fec040874d20f6407c41a85e302de34ac69d90131a9505be4128e1e821f33146508ca519a60fec413405d8c7200c403c806d00de02a402780cf021e009c6628ca1194a0fec2d9909900ba32ba087c031009e02a403c806f00da18e40678e110af2180c018804f09f60cc41fd85b3010241ec41a86350bbe1c642c6864f1c35033e6f68cb91ae234dc6f28027080602043a6907b01ba20d484385e31bf61b5c3278df680f302a46f480a90062013c03c83fb0b66033c65f8027010241343a6907b203e20d467c803100e6117c233810f1a7618e46a3410f809e005c412825b021e18e470b410f836638cc6e68e051c1a180c41c90f51c11033e1fd8031009e033c0138ca91936329416887e7199618e465e40cf99f20fec2d98031009e02043a6901f01ba413486d845f1a3e16cc1fd904d08be43e493086391ae903362c783be80f300c40278d9f198a33fc0138d0901021d3406e80791a8601cc6be85bf107d01e66cf8cff198a00c4684923f1c4a180c027802701021d3480f80cd0b4a02a400c807b021a209403c8e2d0b9a40ec3278e29019e08bc31c810f1c0618d40ea845f0d3a36fc36c8af6819f342491f8e25009e009c040874d0eba0264067845f1aa503360548031009e0cec198814d207a495c1de80810e9e1d347f3901f03860ea40b7822f048e071403981bd019a367c6af8cc519fe350c0c49191042e026439d855d168204441ee40cd875200c4027925701021d343ae901f0b660f748b48cdd194634a404c80cd022204544808736838737b46c980df0fa2355a0b7c03102de013c92b80a9077a02043a6901f038616cc82688ff22d231b247fc63922d223fc79541c3806201ec0fb81c300e6013c92b80a9077a02043a6901f0e9e3f9c00b8d9f1abe331467f8d43232e464491f88251baa16547128e2d1e4a38a21decd091bd105be92b903d015205341de89a51a0e342406f8cf102de2d9a684c3fb1c21341e0549257077a141427d8031009e13cc28080810e9a407c5258d0718da3562683d257134a40f4018804f029a239c8c6821702de33fa636ccdd21b635824d2c9a51b26338c6cf8da30b5e133e233904c877b18e4087ce9f006102a6018807b00ee043c0fb80a900f600c403b810f03ee0cc4038833b048e013c00486390b260ef46be8d4f1ace32942678d6c8b27101491a43bd8062013c1de8da31c4a35846658dd9099f10048c643bda4ae40f4018804f03461e5483d8081099e08fc5b38c6d077a10042c94c6d9b3e10046c741a38b7242340db823f19c5043e018807100ee01d4027807b1f2607ec0d1863917aa043c6d18d8f1ace338c6cf8ca9080241d2087c10f18da340c67f8cdf1d7633b2636cda70e9a41ec06e883517c221048a58e2497c335f46c090f71ad92f562028f2e821f0fbc797925d099e043c2008d6d1a6621043ca907b2455043e267925d198a350c6be83c7021d133e67f840119d9068e03d803100ee3e4c0fd833100e20cec1238075009e34bc0d184cf19fe100c67a44cf899e100c69d8cbd1aea009c04c8c6c899f33146a18d7d078e009c087c099021d068e038807500ee013c0d18cc51a8633fc6be83c717c1068e027807700ea01c443681a324362a245ea8cdf1a06326c01384ce97ab369c230874d249e3602436ccf51a7632f46ba8da7004e02641198bd48347005c30185a50032172c2c4807100ea01dc02781a319be336464d85b5004e02043a6907b01ba20d484385df1a1216343278d068347013c6d387510f52169400481a3029613ec279814d04ba0e5c4364da78102458402e4d2f806201c403b8075002e359c6718d9f195234bc6cb85b5004e100c89d91611b461d3c3a6907b0c06172c7e380dd106a3c6c8438d8f1b5220e476e8da69f2700c40388f931b3e3f0474fce9f12153f06654803100e2338c03b8d67009e3f0483a8e9f1b453f061f784011e5e363a7c9c031066201c419d8077048e3a7c90d8a4a9e5f11247f44e9f8c7202a274dcd75046633d26a9c6391c05347e6d18d138c72365a686d2611acd32260228c88996b0cec19891012372429a649c04d18e132262d2822b035932160a58151006231dc82a4c81883202525f5c44f20a92d3e11f846717d62d3a63bc61d016d31c611491da98db08cc087c10f22a12f86013916101322f56087874c979308cc15b9195207206d25d2ca67015a2a725ccc14f02a2064c03b802296ef00ec05c4b718b2e00e43c2819c96df0e645cc4b6d853a12da087c18b0eba03740db81b5019a)) (q (ReplayFast.packedGroup 6 0x36ca168c74f0e9a3f9c80f83db0aba16dc0ce8d60854300240e28030847b18dc00041c3838601740008637001200c40238d6d1ae20fd40128d810eaa16dc2678cde8387000432180090062011c02e87a7000218dc0d9802500121d540668cf119ea1e5c68140cd80aa06cc040874d01ba407c84689a7222a37ca054c0090062011c32180a907ea0ffc6f240a99b920fe46e6405d801200c4000805d0c8601540218047004a31e405480810e9a037484686371a4102a60238c7900aa43743a680dd211a18dc70b405d80020024018804500ba35e402380a9019a373c6ad8dbb021f165c8c540ef8b2e44ca066c501001213ec06640a980ba02a2066c1df200618dc65a84d71f9d02a60048031008a010c68780471a2a165c012814b010a1d3c7e38fe7228a067421782110179017600483e90003017400083ef08a6495470840018002384203dc597005a052c0a8808116e21d3c1088fc722b602fa001c45520a9000602e807b0296054400083b1019a03bc012802d005600a45cc8003015202fc150822b1e5503be066800100ba03bc08781c3077a0ec45cc80470c7237320e1c05d000203bc1d881c31732011c02282d08387017400080cd01de043c0a78151047a3fc41508f2b1c0a365c6ba8591038508f66b68fb900aa08f404042a18b46456211ecd8f243608f2087c00300124152077c0cd0002017408780ef0012013c0388beb1b2e0a846ba40ef821e033407783bd8c7235d402a8d130c723ee4150ccf520e62102077c10f0b1e0edc6cd8fb9243603bc0288081047b1d3483d80dd106a43945f040ef99be03bc0e1c05510a5043e02e800107622e6402180cd21fa043c68d90f70c723482087c00107622e6402e804521fa064c1db80850e9e3f1c11e40ef8a0a13ec279850101dd0336000805d019a043c004804703860a8491190fd24a10b466aa85911bb216bc87e85de8543011c022804307620b446aa8d1519da164402880810e9e41ec7f38835033e177c14a85b10b5e37746f082a11bb10b4602380450086003c3ab82d10e9e0212168d0fd1fce163c1e0849d21b2178c2d886c9047a343c693819f0512198469285a10d8908f62f186c921b216c487b8fe70b1e0f0424e85d307623c4c168819f05120ca42798e1b24a208f470f42d19ac235946b182a18c06193c2d0903a847b180c92341c5829a41420e1c08500ba043c0228043008e003c066800120f620d40e181c500aa2da20e2d07b106a1d3c7e383b11ada2f8468886030b963c4c86c8d850b6216846c4864f0b11070e6aa8d4f02df163c0a2c5b50bbd043e0668001076201740a7815117320514217845503860714040874f0e9a3f1c06e816f203635546b681911082008c038810e838b053c0a8804f00aa008c0c88d4e83870174066814500020ec45cc807b033207dc0e281c30101071622a842f0e9e41ec7e38835203646246b641c3829e0544027886f0045051682a805c819b00041d8805d00f6052c0a88025005a00ac0148b990152115405f822b1ab502a66aa8d150b4a322411581b1053a07ea000c05d00f6052c0a8800101520094016802b038611d40668455054103360a58151017e08ac1de8d548153052c0a881c5028a02e45f580b7019a084411587db01523caa066c42f019a000a0a2c1c5028a1d3c040804f047905160528505029613ec279850102a23f1c7f386f905a2406c21780bf042208ac3e881451ab11be623a807b077b108422942d182960544150d24b048b08ac05b41c58012011c02282a1038a10bc1228fc7019a492a150c045008e0024052850509f613cc2808211048a3f1c7f387d11ab205146aa4245a15a08f60a8814d00ae01540288244838b052c05e41458b1e0e9c0a280570b660204826874d20f6407c41a83dd047a1be437d8c6903121ce20b7c42f089e11546cb901b1b1d02a63a187d080f3052c0a88c770171000602e8079032602a4000816f1be616bc0e2825ba1fa43da0e2c14f02a237241d780470046033c027883682df02940a2814b02a2015c2d9904d01021d3c3a6907b1f8e3f9c80f883507ba0714635825b047a37640b784550fa2084405f423d8a7616cc2c79135047a0efa12dcc6b0a7616cc0528145008e01146ec8d610b1e451489a823d884a45520e2c45d21ee070c02380452495070e82a8003889e11546e640018326053c0a5815100020094001802d005600a40b780cf0ebe043c0378023075e492c68a822b240202fc6ee844f0b1a440c6e640cf8a0a052c27d84f30a0205446ac80cf1b9105be0a581511bb2033c6b0410f8296054467680cf19b902a603c805d0296054405489a5004a043a054c06f1f7101e619d8331049201e402a80a91b26368c16887f919c5043e016802b1b1e3544067c455045602fa054c07900aa0cec198824900ba02940a280a918d6033c0048025008a02046b0823d191d033e5f580a91be6141427d84f30a02053470287e701b63412054c5b500aa052c0a88235211a214c44787910f2a157c2c78211107a41ec3128081004a02fc22784550eb2373203cc05d00f6052c0a88d711b02015c8b48d4f0b4a3224115804503f606c405f829f089e36146ba858d22050176018807900de35e4018807900de017405483bd019e01b402785b502de49740138029195232e4650810f1996327492090990b1a) (ReplayFast.packedGroup 6 0x18b42c444df870a1572067c1d7019d10c626f8430904b0d448e8429986960a623fec3f721e11fe62d991348fcf0ff474e41098cfe04223eec5331f4902a62c680a880f7165403d46b9871e1ae23edc49123d11f56014922a8df7016c84e46018df618023a1c25f0e851ce61a8873887b70d541ed47d180c6464a3d3c0371e251e461a991d48f0b0184412475fa08a1b3436a8f60838b16940e2410f8b4e043a3aec04d223d1d6629791f28eaf1054601475580ee40b23a9c04d20cd1d3e1c49011220a1c623a1c3910c6606fc7db47398a364842257c51b095e4842084c27b0212496a39bc1bb20c51be635086ab24151b162a3838f0e31189629084870ab515a631780c08abf330c65f850681eb403c0b4402f813200bc07a455d84d23ebc1d244cf8716392223fc4250a2613a2228c4eb09ea110e33f91be87d3047c1c682d287b714740ac43c78d4a1baa1dfc3910c5e1c5a1dec5410e321c541b68621235a05aa19bc3190ddd0b4635190b0856b0e4c2a780c10e3218ac85842a18726211a122c36f04aa08041cd8321047b0ad412041df807e079463841c5808a08ac0d841c38886114428341a38a823f7c0b3419d80aa4392087c04b2181037e2e881ce819f01a42e89122819b3ad436b8eb0815316c436685e080f70a540cf407980123f8a015c2b703710006000802b191501766f48dcf07e237fa015c0a9190a022c6cd807900620cc4034833b00ca091c02e802b00d60f1c03d808914a501ee43f809100f60fdc6f4405d8112292a015c079006201ac27d850100ce135419880690676019412386370056486c02e81ed149500ae198806906760194123806b0056359a02ec03100d6019419880690676091c90d805d150a2a3454483d901bd01e60548078817f04d426b40a9801200ec018407b9d36365a02ec33b0652299452581ed0459013e01c8597033900ae6c98da300ca338c233823f01122de2001c61d01710006000805d000600ac3d380a9244900ae6cd805d00020cec19883b1173200ac018807500e2091c31b921b021e242c544807b1c2e0cc419d82470062013c19b81a30f2a41ec05f82d3150203342308d3b056e36e2066ccd9056e339a05fc031009e07ac92b807c80f735d466f84611b0100ae00183ef08a631e402e8bea8007000432180cd1b360174000814d0386071400181df1aae00ac11e8df3017e372403d804f00a2414467840bf8326053c0a58151075e115401180bf009e01bc108808119e21d4411b916a8007366c06681c5038601740008d7100aa000c0cc80cf005a02043a680dd0779000e0e280cd1ae201540e1805d1aae01ec0018dc8838b070c15081c5076201745cc824500aa014466f4245876201745cc8d9b02a2053c15080230322070c00090b50c6e0912150c1c3000242d41d8805d1732366c0a58151009e01d4038863724360914644822b03d602fc21782a1005a02043a7874d1f8e037441d83bf134e15740db8cdf1b02157c2308624854334cc6b68dd91b5a16e484c4245854209146e689a7005a41ca150c14b02a235846ec802b16e20204108874f017e3f1c8a34245829605441228211017e10bc150908d0f221e543fe907b08fe0204230802d19d90a866a78d6d00561f548a24245911e353c5b88d6c838703346cd805d0002166419d83310062006412281c305a22e6403891390542091c31b921b24ca2a244a18c9a85a301746cd80cd0062091402780011972009c040874d01ba0b440378d71077b423431b8df285a30cec1988cf10c6e37cc4d1824d21710a8602e8d9b019a00c412281c3009e0064000859906760cc45cc807500e244e4123925d01021d3c1ed82a1194a328464d8bc9195d0a8619b833105a605341508d6d1a56337c1d384330132225451c917f15610a861de82a11a660b4466c43db806207ac31b890a877b36b467382d188662ce2150c331066e0b7c15b8bc905a633b42198ab0848b013c00c8de5197a2e6403a8071004e35d469d886d19ea2f246dc41c3885e00c400c8d9b00ba000419d8331048a070c5cc8071048e2a1431b921a838700c402780cd1b36000465c8637004e02043a6875101ba1ff40e14245a03a033400084071bd1070e0278df3211a11fc6b8806f134503360668027197e0174066802b005a070c0018d54838701740a581510489033602e81c317d608f40e1805707ae366c02e8001019a077c15080810e9a407c63682d1124a268c86d8e0485a3015c040874f1f8e052c0a8904d05a216dc10880bf085e11548a28dd885430534037905083bf076464440cd86760cc40a6824901b6077c1eb904d124a268c0668d748397006482441c3800218dc02b80810ea61efc3a6901f01ba1d3c01883a91b36017400085990a0a0cec27d833109e61404150824d0386171c03983bd0aba15a42db8ccb1a0a351c8c8809918da1cec0ec917b01c2072c144882b133d0ef68268e1708ce33e2150c05701021d3406e803100de385c8468d7883bf16dc2df8d8083870f5c686921b2325043e32180008153104491a405d9b36002401880450086011c012800106760cc402e81c30b8e08f405482a1049a07340ef810f00ae0f6c1f484cf01060ef43a6901f18d9133e6ec87dd19d90fa600480310086009469087dd19ad0f6e6e187dd19cd0ef63c280ee821f372468b8d57021e)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc1198f409ea308fc7a84fc58af215b43434ce78322065c2c3857519cd3f0e5168255145d3f06155864f18c334dc6304fb79f6e292a7dcc53309893ede12a8a488d8716142bd86c29f5f36047d2d033107d359e00a8009021505961be814902c935963358d648f6716142b9868c8427051c07982131b010d6e29386810e150a5e07982971b0108e63308d6682cb3e5c3d987c102ca08e415f42fb86b60bea792c5a90d111f6e29487da9c07380c79285889f4316940d84f93971e2e1c1708b9a83530c3c0d44c5f8726052c37f836918bd3cbe005800901ad3c960e5801f01a90a1e14383409e270a441478ec29dbb0bf41d24ebb84ee35c61bc8d709d6b0c64378415b869a145c0ad4da38b421a3a08dc11b1b453a7e33f9140816b0d9405a437b82821bba095c37b02553a761ae8de18706378274dc2771acd1cde1ae8ddc85370d0c14d428185021cda724c69f1c91395634f86a923913926354920a9c6708c415f4e2d8b9e4092714c7791c4b08041a5873e9c3f0d3c3834e1b8ada16946954d298276058239bc3030e6d15462a885068f431de43be873f0f4209d469482409c2f0b844854e0d834a07d2704c3190bf207ea6b3c34d1acd38162d390969acf359c6c04e03803a005c06a4dff8d4a422a6ecc2c9096d36261bb91a298830ddc13b8772984f0d346c08fbf1b11195e32b8499050d307618b83a4981b309c6078c1d1819309e6138c1d1bb1309e62082e3184d37ee14182d484bf097c0dd838b1f6d37de377902b0de114f62c8911922e904ae29e812a9be7196c3834ded8322064c0fa4de98d5a1bba6a5cd4b13e137960f281429bc30bfc1d24ddd8a4e48c26b3c0f31acd036606c8172983b0b841728c1c9bb30b9c6164dd5803a003c05b4d9f83ea367c0fd4dcd823e0a826e4c64f0d7d370e1c282651fa536fe18a83a49b7309c41898d1a9b670d743854dad87060bee17d83a49b5317142c4438d8cee1bc2096c38d0259369e26783350e6d368e140873684271dac3b787c10f62084a6cfc03f23e1366e2cf81ae9b2f0a0c335905292a31ab409384bb12a213626c9c6450ddd363e6a784fd2031362607991e29b0b19ec3784d81869a145c0798156907f0de441f4d7d8ada1a226bac04d22410a5e3b787b1052d35c608a853f058646f40b44d6d8b361a226b3cfbf0535359633d85889ac713fc27c84d49ac314741aa8cf107b5357e00e800f0171010e0228043054d086e1a2821a9ab70d1410e4d4382ba350a6acc3851f85355e2a1838102d121c61c088709aab0f7c2104d5386de0e6a6a8c59f0b360ab26a7c3c31fa9352e4c3872313e9351e032905099c706fc125412b8d321c42094c12b0252008a0e7c24d048e17340e7484186c6473a0d3c1a71081317e7d8852f0296343c30180c09083318c62f8c42834f338c420410786c2041c0d34d439a6e45f41534d3b871e476269bc2a70b520aaa420c8411889338e3918ce29a671dfc19041ad855216940d64d2f90be1c42695c1f503fa01a47eb4c7798ee0872694c1b305a9349e04985fb03f5349635382d69a4317dc378412d8a9a04b40b94d1f8b9e1afa11ec7790efa1cfc3d0823c99e31dd46784d1b87120e9268bc2010ee5345627f84f10969344e34b8d11891e03d629f80f48247048c8e64d0f8dfa461c060854f0b921c72130c38504c20e9266ec38919b9037e26c806901bd34361aa8fa09a13179c3774d07892e1a7c3368be09a0b04ec1534d038a96479267fc35f01fe02d267cc3f31ca933d613d82d299e3215c3834003800608b2676c13503e5339e34382a899c71c7c6204cdf84f61a9c16a4cdd84de0e9266cc06921cd0b168de82c499af0fbc2f04ccf83fa07d4662c06920b5330e353918680df153c1c9806e997f17e43784cbd8cfe32e608282ac996b1a4c310871098bf1c9c62f4caf8c421a425f5c6790eb106a633e81a905590ad6060862705692d960ba8b648e3b3e9c80541a7834e0a9a037c06f17d61c72654cfd909b1329609283e109b1328e1318203072218bc1df8b1f0ba23eda650c61d20ad2f7e5ef84e28a5b019404a40b5816a14b264ec27f054d326e8358160991f19b41554c858cfa17c43784bdf8bf209b40d08bdf235e416a5efc5f904da0c7e0d081f4858312445ef423b863e08ec1604c79a3da31de3ce877098db12148b94c6b83a207e2634c77d1f2e1dfc3d087c90489073609a841e80e701cc0e64c618d0e0aaa601c5f70d4e1bba5f8c4eb02c12116247847e80df0744422806f05412fae88b884500e605ca1e2c3c511fd2ce619a832706762ce25f0c27f0cb106b615482ab009206b25e4c67d0de12e6613f866d200d2dc613e802296d719f43744243a02a0df41214b6990a21c1a296c52d02c12d9e317864a91cf1adc4734b4191fe00240208fd108412c7e1248b1f04992ce67d890c3068126961b889a4963f01bc0e749a78bee192a4d2c36f17e1057e0af8fa693470ebc1d88418933f04540b249438ae215b4361492586823ec4103858892173e641cd4901808e0f5247fc423083201ac7e8471d8a9e0e4c38e48e78d62162244ac493096521b63968c1c90a70dcc0b548478a5a0d9405a813d02c121063968c60907f045441ec53f02d120ee08284b8906f0f0c25c482b8b121aac0e382d48d571a843558588904f17dc377455d8c52) (ReplayFast.packedGroup 6 0xfec2b088330572412c3c988170e1e1a6a419cd771ade2f546b942ef8daa20b4419883501ba1efc83d904b1a5a014c15d82ef03720a243a98d6e903b0014464802b103a18ec6c1481d80aa357420083fb0f1b37ac6e98e190b9645c2015c1b51919001646481e706720ccc16981b5000a32346bd802b0b9e388a0dcc4011f5500ae02a83b10e061c0437f819122e216242c585a903723854015878d0d8d00ae6a68e370db600aa3c6c0550e0213e437f84ff09ae1afc364802b1a8106e670a84011ba5001646481e706720ccc16981b50f1a45c46c38e410e021bfc40e8005192231ec64c8c83056e1afc2c786c90371001640e800510b5207638086ff1a8a353469c8d3522d61b1c35f84bd0d920f748479144800b0adc002881d1e6637c2002c7010dfe1e4c3ca876720f6001404184bd005a1b1c6f1485b8e021bfc6bf8d731b1635bc35f858f005a1b2442d478d9af606d446481e712e217247178c991a9a37f41fd878d1e6525c60da8e411192079c19c833305a61bfc2ea89a9056e31d46a28d3907f6358c36090fd12e126a627c84ff09aa37ac37f86c10d9216b487780dd105a1e5483d87930f7e15b40f381b504da259c0da85e319220bbc0418289004a06c24b8c6c918ea35146a483fb1ff5259e70a83fb191923260da81fb0bd623224b1c2b90dfa1bfc3698c2918621c8c61948c983220ce419982d3036a07ec2cf88c90e061c048b8858907620ce419982d31b0e258c2fe8dbd1af60ec427c84ff09ba350437f82b712e2259c4b686951c45258e27c84ff0762137419c833305a61bfc4b189a9136e1a646e38d8b056e35326c3cc8d1bd60fd46e948c98e061c0427c86ff0b861b1c9048588836b06d41f79169119246746c348c9a2d206d44648d878fa2361c6f548c9826a06d41f784f909fe23226c3c3f722b11f466f583f31ba51e9612c87a50f52037441887d10bba16346c341b78e061bfc8bf41b583da075c0f281e9036e368478c80dd1b8235fc0da81351a8906d638186ff00be44c415b908d0b5a06d48b08e26836f3c6406e81e903ca075c38186ff22f604d48c485b51a82017c8989087036e42346e28dc7045e45d28c4c1d71af545fe2e58634a2fb1b546de517b9ad203746c68f33026a34c278cc1e51b3a07b40eb81e9105a3c6470a51758b9218d28b8c7030e0206441d785ab0b1145a60f68e14a2c308bc31a4f198e06140c19f84f909e2064478c83b102de16ac7168dbd0bc3178c36a8e2282df17846b5816f1b5d17861d887030a061c0419f84f909e206442d28e2d0b1216b42e585e11bb6378c36a8ffa8bc3163c87b85e10daa38d278cd16122d245ac78c90d91b5d45ae2d985b51ae545a6381870103220ebc2d585890b9245a46b58d8b0daa178a8b4cdeb00c636f46ae8e22a2c337ac8b08e18a2c71b748a251619ff643dc8ad86dd1b5d456e6bd879722b3024470051578b1e16346ef46fb8b7e1bec3e7804ea2ab3a0c1f98e7ea2a301a401f81d70129452e2d3911aa28f0c2c3bb51458b1e0fcc834513b8b6a178289cc6df20c905961b9834304ee0e6c0b287c8a26f150c1bf90150c4634be3bf8d2ea26b0d8c29191cea26700b48ab471b8e36428a894c063046a4234813d02704ad449e15980dd2145410e2df90429ebb3cac7ae8ec5852a3b12891c5452365448628f8edb0965432687690c8a23f20342aa511b8a3e3e6a88bc3171a414456686903302d1443613d82f72281442e3948a28a20b1a547c4510387221c5a86dc5c507c9433e86d8619219d404e06591ac99bf0d340ab4c0385f2337a4cfc2f918051e8e1bc899e82370c0408d410986c2042203dc03500f509163d18244971b04345c64f5180c6404a257c351095d3d060f985fe9e6b42e48148ea79ca60ff472e4ea39e6a3a8c75982351d4d3cd67a08f511e6944061a88158a1a3049c8684565a46e15942114cbd8b9e1b1a13ec311197903e607c827c96c314dc29c853316c143d62d383d4a1e314dc29c8a46a09b413451750ed8026002405b50e78ba61622480c4551201439685c90bb9ca642ec72e43eb8ada0faa871c4fd09de12da870c32d06460aa286ec0551ab9006e00d800d0175436e2878511144d433e288850d143519ce13f8672a18710047b4489b913611f4449509d846a4272860c34702b142e685c8f6d07ea3de285dc3f31cad42e61fd84011ecd30de286850b186d42d62d2861e84fb126413e50b18a1a142c57250ad9fd20f3439e85a70559427e7e78ac2a13b16e4863509b8b3a0f4a61fc50f0a1630fa84ccef31ec60af479b509794fa2a5412a8ad0967b1444286850b167941de2b89248a0eb184c30c83d4a0e706440c981f8a05b0644816506790f6095443a506384f60e3c16950578aea160c30f45bd8b4a16f213ec27d225141562b6922ea09b2a0441f8a8c8ce719cc8295049865a414a822c50f0a1a2bb281ed2070c3d24961af8924a06f125c35784d6967f143c288850b167d15962b283d4a05b064c0f9502b8eda1ce2814cf751f060fec72c50258b460f32480c5a31201408e1968323055d40761c786b11bf5406e0188506964b0d1c1a283491649403e0359003807e02527f8c10302d13fbe01f852c9fab1bfc13d90769fa7169c3434fc39f8628d27e7ca8704aa29ba7dbcfb714a12dc67d88b7106810c7e186831e9e83)) (q (ReplayFast.packedGroup 6 0x1480141d59ba637ac1f88e0081370fbc002809b201e32320dbc1b5032216ac0f18d7f000a079c3ae40e5800a324a04dc09b036a06dc6eb84f90762064427887030a060cfc2d58e2d1c5e078c6bf800507de1ee47f48d7501ca075471540e585120a7c07241d5851213fc32d90e9053a03962b08dc0813706dc1f78403013603946e986d109f20ec40c884f10e06140c19f85ab03a738b471141c58d921b543668daf005a377a072c3d70322374c2d581e3106645c42d685dd00aa20b406e83d7000a2f5464980e4813706dc1d883d707de1c0c281833f09f213c40c8858b0bb2078c71688331ba6001419983391aea1ee404d829f0cfe0b546de8e2305722e420dbc1b708020fbc0e28c8c8057325463d833d066609240158c7c838b001480741b79c2a06d60c8859f0d3500ae11a8b72800b001401583ef1fb206d46f5402b836a00140ea81d90056089c6db8df1038a16a40db8df8838b071400281d9036a089c6f881d303aa00ac177825b1be90bbe3818701207636546db832b06660e941cc888c844f00140ec81d5005606440f185a91c2a36f4042907b106a205c2f141c5844e00ac0da800503aa07640c88dcb1b5e375c0f185a90389089e01581b5000a07540ec81910b5645c40f185d11b6e37c46fe81eb8daa463a0f1c7030e020ec487341c59bbe06de36d918e836b06d464681b7000a076470a41b7800a0fec0db91710ba207142d885e0838b00140ea8dbc836f374c1fd8057226500160028d7a833b1c0437f8d1e828b0fcc3d3402d8e021bf417740058056089c002802d0f1e3f1c0e281b7044e00b406e882d033a0fec0a281c5800a089c016879520f60374416819d07f6078c3f29043097a01548af850309f213c427f878d03d607142af41eb8d9245c41eb8227000a07ac37f82f510b61b042c686cd0baa1fe431c8e0e8f1b089c463906883c71c0437e829f1e4a1b24425419d805a0374416879520f6089c2da80050e021bf40ce81e3076e25c414f8f250d9238043c684031ff525c62d583af032201b4463c58d1c3906760ce81e380aa06e46e941b78e021bf414f85a90d1e12746e9858f080242920cecbd51bd501b68ae87030a060cfc27c84f11bce382c7168e0f0d9a1772016c055044e00140f1802d08020fec03640e59b3243e48468e071bce461467b409b8b1a382c5ea8df880db3674846878c805b089c00287010dfa026c14f8f250d9200b4036884a805b00b41e0409b80aa089c0728145106a41ec0dc806d80aa00140f1822701ca367441a907b22be20b484690f9033a08bc6ed8cef196e026c46390871a6a01b40db90b31b95231e6ed87030dfe45d46f14145a2ae05121e0c58f0e021bf414f85a90d1e3c9424e86c907823eec89d40e5800a078c6ce8055044e16d4002908d01ca231c14f829d1c62348c2c680290bbf177c82f90b6918f015484685ab075e16d487782b30e06140c19f84f909e21bfc0c888c71c6a38b46fa808511931d3483d901f106a410c2f184bd0d921b02463c055211a1c0437e81c5199a457c83d88350152178c71886c91e49216e2d587030dfa0a7c0d08cd108aa187a072c227000a16d402a90ef22e217240728085109316d438086fd0e9a41ec80f88352086178c2ef86c90d2e16341778e3681cb45c42e485cb21f21c0437e8cf31bfa421c69c80e520f620d405485e31bf21b24177c29f1e490396036805522be020465d80290136039468c4227800a07ac70a41e7a2e2172c713821100aa223c6d04005844e38542f581910b3e1a6c0f3885b1b7a00140da87030e0245c42c482ef1b9600b46c387010dfe212446388c91b2921266b98dfd20961e5483d90b685df21241fa82ee918f1af409386be90931c0437f8d6f0b7e21246f188c70d7a1afc25e82b31b0e428c849923a918f364419583330bfa0e946c388c6909321246b7485b844e36f40da81911922079c2cf85eb22e21a6c6438c7b0e061c042c4885b1932361c2df80630e021bfc4b886bd1e1e1afa4b8cc7d11930cac19985fd074a231a42dcc7b10930ccc19c869305720b542fc86d312d91a6e3818701076236a2113c02b044e374c42484010b1e1a6c83d8835227635ea34dc69b1af5212636e8dbc8d3701540dc44b18e06140c19f84f909e2378c6e583b11c59089e6de869b005612c411388178db63872113cdbd0d3600ac25883fb1af6089c013916d216d12c640b84b11091089e0da85d703f6216c8b886fd0b1a3344113845520a9216e34d802b1af60fec87e913a902f35ec1fd805722e216b437f88170d921b5468e8e230052020c3a680dd203e428c1ee82b32179205e40b80291a39205e1fd8057102d21261eb85ab009a175c0da83d50f721214210481d804e00a464f469b8b560ebc0da85d71b7a1c0c281833f09f20ccc278833903221a6c63d8c871c5a0b5464c86d5057245c42e58c9509f216ac0c883af09e21c0c281833f1c5a326437f8ff28d3745c40da85d703f636f437e869b1ae6015411490550c8e11546f38cbb08061b740138817a0fa178a34dc1b50bae07ec2d583af0e06140c19f84f909e206447168bd504e21bbc2ad86ff163916c61fd90fc85df1bf437f85fb0bf226c44db871f135900166de88c9000a0bba2b0c6d310910bbe0f38e14800b2324002881d0daa16c4015826d05de178c2ee84030802) (ReplayFast.packedGroup 6 0x8d47ed413f9c0200b40b78dcb000a190c6f886471b2a18e46fa82bd190e16f410885a5007e06bc032832b06661bf437f90f710621ea490f8cf31fde122447e813e857b190c6f88065057a43dc31c8df4857b019487e416f80ca0014381870103220ec40da816f1bae32242d286471992078c2c48da1006635fc2d685cb1c4e08d47ed82bd192105be1d887030e0206440b782dd8b9616942c4416f8c8e05ba15ec40d201d05be15e816f00ca001414e848514a50af60168065000a0cf419981911bb636442d281e3096235bc12481c5046a21345ba8055081a320a0b7c3b100ca00143818503067e13e42788191057a43dc64485a5199a078c71680331b0605bc71a83c1015238c215ec1b50762019400287030a060cfc27c84f10dfe064415e8da51912169465681e31c5a00cc6b48dab0da21c3c5e686e707821bba15ece1907621c040c882bd0b9e472215ec8310f520844002833d06661bf437f82dd04920af46c5823516fe2df4391825685bb0ec438081910ba6472215ec33d066609240028d7b0dfe42fa14ec7030dfa42d2114c9a1138e270c2fb871f1381075638186fd0b4a08a430f40a797a620c2016c02d03aa05cc03280050e061bf40c885a50c3e08441148d91014e375c37e829d04b6298214ec6ff14c5096e391871f20620972113c5f70bd2244c2c441d5805a075470040a78e061c0437e86ff014e17dc2f485891232247438f891283ab0194002819103aa16a40a286c9044e1c0c3808e150bce17dc4838588844f001428184f909e213fc3fe81d99912157a0eac1d501d6345401683d700ca00140ec85d708322e9c2508e1c83b307540758d15005a05cc032800503b2089c2508ba7121a00143818701032232242d2825b199107660028433176a12840ec86371c55075600284f109fe34748bc84b303a9096e2f48588844f00146448cd083ab07540168e0083cf17dc20c41d5800a3474024832b0666075421981e7229e32246388cb3195a18dc66683a508ba2dba0f3c433000a45e403281e7044e2e9c1dd813b04b632cc6688cc918de1b6c02b907d2289096e0028c88844f00b41eb841883cf00142d281ca83b338c422e8bb283ab001401681730dfa2ee437f8bbb121201945d183d70e061c040c884190b3e16242f6871f176d07362fb89a2828b16a40ea413f978e079a04dc80f0aa900b60168065000a0cac19986fd0dfe36f43238d9d074a0e640ec8ba0805b051404d83d71c2a388c2d9802d1c3a374c70a8065027e07341138d1c805b1b84016422780ca001427886fd09fe45e414e84b31c3a2ebc5d38663170907362c781cc827f374c70a858f00ca107c8048e1d027e34740e6c7a71f8e20bc36b85da828b026c1eb81cd044e38540a2841e844f16ec04d80651c2a374c2c782271a821e143f2883521bd089e6e9809b1c2a0734032800509f20f5c34984ff09a616ec37f90d917622ea4416869901ba428c5c582cb1af507362dd809b07ae01940028dd31c2a45f42c785db105a407c3c28d41039a38548be86930dde2eb20f3cba117361c845cf41d9972e2e7c2448721173505166e9858f0b7601948048e1d0d9a176c417882d1f8e407c0a287851a3a04cc6a041cb8092453204dc1cb0136167c1eb8065000a1c0c38084f9066613c437f833909fe06440ec869309a617dc0ea84b31ba638740f38d1d229e36f43678bcd1786244c34c85891722171c16a41e78b76015c37f84a10f4e1f4c80f83dd17821a545df41d98b3e001438187010322388c2e188730b11075600287010dfa45e468a8686839700142cf80650e061c0437e86ff0322029e5d88907175e162438f85e71759026e646859f07ae0014381833d0e020cac27c8333067213fc01f84170c7a3fbc04a806722a209440e586490b86179c26e82dd02820e9412d8d691b56258c6c6406587de026c03280a71fd2361a0b9c0050a0613c46448456814f029c0028c89000a140c278861d0eba190c22b40a7814e019404d89671be1029e032809b191a0fec6f540658136001401f80651b3635d405387d11be1029e04d800500ca35d401f8d9b014e0fcc70a40a78fa2375a032c09b02e6019407281d480cb026c0b981d51b3a07640348d7b00ca33f415e800503b205cc8b88333067a0194034824700ce0ce411980a71a7a2de42338e070b82079c11342bd813607640b9917106660cf40328069048e379c6798d7305de36541198df1151217042308df482e70ccc0ec806500ce01a400c809b0e060cf43808339032205cc6798d731a720bbc6f8859f0c9216241238d950b8608cc16e8dfd057a2a02177c1d900ce026c69c80691ae60014199833903cf079c16f82b705a6293a0b9c1d905120ccc0338069000a1bf437f833902e6079c16f82d31af6350415b871b17261c7c5ca41e781360fbc27884ff0fa236f43dc900916d905ce0b986491c2905ce0ec833300ca13e4033817300d2026c002833d067213fc12381e7044e170c2e082dd09ba050412d8da519ca35a45a78d3084b70ccc19c82dd09f205cc12d8d2d1a92336c119846716f1096e1778ce119d6096c68542ef85de35ac6c58d8309860aec11b8bee85df2d3c6e28e3504b7130c5c6422786660cf41238d011b4235fc11981411a8a35fc19983390ec237020f3c1d900321c0c38081910b12167c70a41d987de))) (q (q (ReplayFast.packedGroup 6 0x186c0a083af1e9215cc0088f570dba22dc3788679036214f478f41e3875e03bc1f983ef01ca074c2c085730c3e08440ed81411eae0e6409a813b1df23b241798f1f22a23ce411a90271e65076e2b98585075e1b2436e86d71eae3e747b841d987620ebc3e88e1483ab03941d883af10fe07bc00040ef81ca0ec40e980ef1e7607747ac81db1e96075c79081e11ef20e6436e82f303b103be1d880e501de05047ac40ef8762075479081d301ca078c1d88f21075e3d9c1cc813502763bfc76582b701de0a3c3de82e883c73d2c0f78f79026a04ec77f8ecb1e661f3c3dd41d982763b2a0eac3b1075e3d9c0e980e503da3de42da858f03d23d6409a8eff1e66037441686dd0bb9074e07283ef0032004404a41cb87e63d220e4cf4d07e23d220e2c3b1075e40bc79541b7836e3da41f98f82836f0fdc1f88f6c836b3e141f88f6e827f08d486340e581ca0ebc1d8813f0c8642e20b9cf4907ea3d2a0b7c54b0a0d04fe072864307620ebc85d40e587620ebc0728e531cae0fc472c40e587620ebc07283f907fe3d9a072c3b1075e3da41fa8f74815f09c46df40a9880233e2053c357228d020e1d883af0bfa024c20f40818dfe151c7d3406d8a8e1892032cf5509863bba02bcf1b07fa3ef2019c4b5237612da016c6db171100ae36d913c8053173c41c4005805638040028487005100160198005005a35d4036867f053e36f48b88065010200a6002803322f234740168d75053e36f40328fe9082610442028c8d1c2a37ac014805722ce020a040c6fd0dfe0f0c04086d30dba388c2e18e148103314462b872118a901b6036802c8067001401685ab09e213fc01981cb096e01b2019c02d006601b663687b8806700140168d7506560ce48a0402b805a45c401985d10b92173c0158065000a324c6f58d9d22b63862019c06d000a00b46ba80330bae0204376875d0422019437e86ff1c46324c8be8d9d179a096c5e5408180da00ac01685ab000a13c427f9009015d01b60169173000a18743ae4033805600b401984151c2900ce016800503aa1d72015c02d0b560014054802b03963234019806d192606da036c02d22e216b403280051be2346464985c10b8e00a46ca8df502de35ca019cc8d000a00b42d5802b039635d414f80a908ea45c42d6875d04220ebc03287030e0206440408df91a32324c2c680291b2a00cc0368d73106220d481d87a920f637d412c921f0faa08bc6798d3905960722040c191005a16ac0f18d7b005a45c40028d75191a06442d581e309f20ebc27887030a060cfc716802b053e02a423a85ad00ca01540da808120f620d44b8402b815200b48b885ab075e00143818503067e13e419984f10672064407280a7190e31fc0f18e2d0b9631ec16a8c99057200aa053c0e501520014016875d042245c42d583af00ca1c0c380813f0b8e174c81d85d11be236546db8df51bfa1b540538ffa827f03940548005005a1d741089171027e06dc6f88d951ae6170402a888f1be904fe07280a9005a45c42d68065000a322409f8cbb1b2a36dc6b980271fb601546ae82351bfa17246fa413f8bae00b48b885ad000a1d7410885ab075e01943818503067e13e427881911c5a172c09f81731b1a37140b78d6a82e705cc0f58d8a82e701546ae8dab111e38d2072c0e5005902a601680e508ea1c0c01683af0e0216ac054903b22e2171c32540a9805a45c40328005015207140b98da11912170465688cd1b4905ce032802d22e202a40e283d708ea00143ae81730b8218742108fe882e700140b9802d22e216ac002875d00ca1c0c38081910f2e389c64485c303a638d40138f51044e075630e8fe8838b0cf41998c7d18f632442e08249192a117411a85e9180102a603280a9038a31f463d8797192907162eb83d7005a45c42ea800500ca1bfc02b81c503aa02040138c8903a507563a691271191074e65687971999071600281739b0632244668ca6815302a46bd802d22e217240da8d9d00ca05cc85b41b58bae0014644813e82e700b48b885c9000a1d7410880650e9a1d4483d80dd203e1ea441a90a3208609742f182e50d2e21246e3413f805a16ac0328005004e20740e5813e815300b48b885c90c420ea42d680051aea0a243ae82110b5601943798c6718fa31ec64c818b00c6357463f829f0396325c639864d0d9a02a42c687a5105e20b411888430ad6407c33286672086411c28a849f098211643008812828b1354360413f9992329c66a90dd196502be0e584b6806716d42ef402d806600b40da8dcb0b3e04fc23a817300ca001438187010dfa1bfc0c88c890c6e32ec6fa8433045216242e185e9189a37f2019c145005a37c40168dcb027e11d40b98065000a322414e8cbb042200cc2198f1b0fae3f1c3ad882f015e33cc0e2903f21ee37d20e2d16b0fcd051615e8145038a0ec409f80050e061c040c88c890b4a16242d685cb0fce33320e2c3b10e061c040c882dd1bb5051609f847502e600b40328191028a16940ea829d03c612c46c882111ade071411a912c828b16bc09f80650b1e05142ed882f1f8e3c6c002850309f213c427f81d8828b1b240a283b10e06140c19f84f909e2064470e85a50d9a074a15ec3b1027e11d40b980050e060cf438083330322375c64485a503aa33240f185891b4210cc6bf85cb1c4e092411a8a8682df) (ReplayFast.packedGroup 6 0x1be22b0c0112471157600891c88a9f0044415453d80221572295c0110d55140e008874e81f7004407d44f980224812278c0110d051376008920a8983004433844b18022413a24fc0112075117e0088680887f004421f444f8022402a226c0110b11008e008802288673f8c2bb842c883b152c35287148837106c759845f1ef5106e22e84611d59045e01f8116882301041e743bb8b6a41ba0a2c4f90dfe13fc0ce8144876b1c0427886fd09fe1a2434585a709690ece296808687632f7459980ad18310ebe2da9118867f38943e542658b861af20f3cb8117060b945c440d98ada1af2027c335064e0a9a008c04f1162036400841cd81fe47120e2c2f7225d004602788b1082200440e6899d01b207120e6c0110e1a013c20d88b08273151c38a40578b1e015a041c38f1fb9007e1c4833e803309c46d6401190e609c40c281cd0712004400c8083077622c200cc185027222c2008c0190af6007c0e683831fae061418980110c32349c24541cd839a079c1ae8dbe83cf073404183ae839b0c4c0c288b1074a0d7409cc0d90765007e189838504ca079c00c801f1ab20c9c0bc922081530e2438b403982721362008c1cd0072061445880d9002218641da4011830a22c40e6889b002207340c288b1007203644db8725135a17e44834011839a0064008843304e202540548906875f061445880d9077507361d8801900220ebc0e6841d086609c464041cd830a073445880d90bf6127c48e44338c96079e0f381c4886310c43e241e7889a113c31c80d90e52079c219444d889e113439088bc889b1134227835d0eee0c5c189849f8e4a244a227c0d91185113606c85810af618d2219c433133a1c944c844338e521cc4501441b911a104639488c287830c5c3bb43bb80720ed64d88721136d0ece1d987250e5628221d9ca030e4227f219fc35d07490af61ab82bc85f7447c6c041dd822a3442054c3b1075e02a472d83f307f63942077c30503b902a61d883af1eca02a47bb40d981de0362165c55503ab1fb441140dd87b211a206cc0d901ba186c1b486190a5e004400f80bb02c203fc0ea40dd81ba0b2a115c3910455036616583970aa6061c8c380d90242047c36142f38726093a177c74710461552175c81f1f2e20fa174c1032029079e1d883af0072079c4b940d98032007c2a783930ad2036216ecced05a50b2e44682cb117a0d746dc8872859703bc39588b68207040c2aa42bd86160e9214fd015084a032c23c91ac83ab1d643d9810103a90a7605d8d2884bb36048db84a684b7095412cc2010487032c121422b8c5e0932114c389049d089e1b4816083d314ac42041e386c60aaa0eec27b071e34920edc27705c61a5c6b841d989863c2a0eac3af076a074e29384b48393050469041c5809e22c2077c0ef010621ca0dbc67f1075057e1c78c0281bb1cc439789fc809f060402781851119013e07780dd0bf617dc48980ef0912013c07280dd0bf61cb448c404f81de122406e85fb0bee057c291861b0c32013c2ad85310a8a06dc46b872711a106de0a3891d0dee1c9c4e789e9125e27044ee848f0e7206be3ba847e82bf057c501872d1411057e391872713f9013e07783b1075e1224027841a822f07b40d7404f8276013a06ec0dd01df00e444940e58a463c7206ec3b1075e122420c40818d1e1bc2032c0651e9501762a284d4809f0ebc1da8f28807303941d781d301de013c0db81ef03e2072406e8399075e03bc02781b703a617e401c80e503e203740f781e10762017408b815f13221b647b881c503aa26442b98585132e1a1c395898b0a3e02020eac15f075e013c01c8f690c3225dc23b897c838b26442bd8585133a1af438f8725132e262c0dac52302e315142ad415f83a603941d780ef009e06dc0f781e103e2037401c85f9022e3ce40f681c5039215ec2c2817102be1b647b881b51a3636b435f41b586ba0d5c6b64171875e03940e980ef009e06dc0f080391e7207c406e82b7026a3be20afd0a312da1e4c1c18dad0f7e0bec1ac835d05d6234449789fd0522085c6b04117875e3ce47b986d3057226444b683831f2a36b201cc0ef07e2013c07281d3075e06dc0f08f3d00c607b40e280390b2e07c406e81ef039200442c2801f0bf218dc0da8399211a44a43c78211042e3f9c7439143033e02ec7c382890c3235b206ecf5707e23d6a027c1d301ca004400f81d5022e113c32180bb16ee07643238639042208ac30d804f02e2057a027c0ef03a603941d7804f0b660fcc7558f491e3e3dbc0ed82370b221774416883101ba1ea487c82571e720e640ee8f56809f3db47a78f8b1e5a3ac402782370df61e1c79f87a903ba095c1cc8f5e822f074c0ea80ef07660ed408b844d03c6190c31c81d91f16141c0b881e91d6105c600c801f02e107ae74784c31cdd07a623388a083c703bc1d783f303c6191c7a441e381de0fcc07283af0c723dbc0a08f57073200641d7801f11422234233817901ae3aaa08bc1d301de03942c0857b0ae600641d7801f0c86191c31c81e31e9e3a247b68f8b02823d7c1cc81e90c3e08448948f3f03ae3cb48cb87830f0e1d8c3d4921f04ae3ac411780d51a5604d409d816305663c1c7698061022d07a607785b707de039430d8879042e3cb48a88f3f00c604fa0f1c0e501de0ec41d785b307e645547a48f6f03c6)) (q (ReplayFast.packedGroup 6 0xa9a3fec011102e2562279d1e10ab50046279801102ca0c440c8857d002e065c3fe86a5049e1bbc19185f7054e3f8c09884d8901f191c1164011802213ce45c872d1165004643280110646059445c851d068e065c0c8831121c20a9c32d80eb19e23432008c7fd0042005c2a381650dfe160c2c38191003a3f740368d5f085a09f424d80110ab2190480d40118aea05942be8587032e156c279801120ad1ff645c8723117d08560a387c90f961f043b6821522011e1e3c38a050e5a27fa3c3c7270e4627e23c2c3190f091bee0828ce6870f09541cd42dd829a1bea05bc1151a2500c616e830d00621e1c16e8387016d1f9e39488be8f770e3c4094387910215d40078587003a0c0418c8137027a05d444186890d1a22cc1da886906d214bc0ed816111520e1c05d40b7910202dc444878705ba0b7c2ba858710ca0c0418c88830d1222cc407836f0f76076c30c88a9112e15143fe47878f0e1f9c0bd88ac8fcf20ac39887e6905720ac45947878fce20ac16e82df06020c3409e88b3105e210c3ac87870e6225623c3c787105a1cc447a482d84ee076c4168731119d20b611c882d0a4e12dc248873113c5210e0c08881110621a4432827703b608e4454911b114520ee12a84ae906718bc124482f8e5a22e2416c73113ad20ae18c82dc90473ae478582951dbd20763908992902f1cbc4ad47a58e5e1ca450246fb8dfe0e4c7d846ed92c2253c4c6857d0aea161c0bd851f11c6076c4c185450922446c8d9908b096a1a2435f87a501c9111637689ed0e5a27c21c3c57d0b0e1f6c24883c3088a1bec2a586be85bb064c0cb8191205a1e143f3838705ba0e3c45988138e4e22fa1c3c8b3070e203e39888ac870f22cc44182e506de21d409a819103021eec6ea8865070e045445485450ffa1fe444b47fd90ea12bc393906723be22fa3fcc5450c491f9e05b88888faf1c9c4d947cf87361cc44d242278a5e089a3c3c73112d10e1e7768ed9042e39b205bc387061202dc437439f93f21ef44f640b7a05a0e1c0c880b70646065c68243878f0e02dc1c4891b070e1f3c3c3839e8f9f1e1c05b8389123605943c387cf070d1e1e3eb83870f0e1c7c45947d7816e0e2445f4787862a1e121c3c0b7070e21a405b8389117e1e1c0c288b30e4a22b23c3c7d7016e0e0c0bf8881110602dc1b688b910ea1cdc3c388a28faf02dc1c2887a8fa71dcc8d0478784ee05241a586f704021f043b58d8110c902de0c28787016e1bfc3e987bd13da1f5638f89f48fa702dc3c381850dfa1bfc3e8ca0513f21c944f847bd8e561c844ff4787816e1ef418a878702ca1bf437f891512361f3e390890e8f7b02dc19583a48f0f02dc19588fc873f1c7c48840b7832a065c05b835d00020d0205bc0011f6221bc1cf878511720614456872b116500c60078017003a052c05b80308f070f4425a42d386b2003c0ca8191003a09bc00141658f06061416988b90f0e05923ddc17b10d105960b288888f671a646b841658dea22040c0817b10ca21a439188bf0a8e16f48ef888310f609dc1708165184e043408a88a30e9a22a23d4c18111a51e9e24489a68f4b15f400b8fea8f2f353c0ae90188f2709dc613478f8a3e156a169c18105a51d6e0a485410eb51e36241855a8ec712242ad42d382f621a40bd82d30ec61e0c432878d0c3621d23c6c3730c32225c257878790de094c3c2c5f91bd91e0e18c886e8ec7061444444419dc63c82169c2df1102148c0c98441118a0b4c1918ddd0e1623b432d818511c60b8446f84bb11e21d86247808e85a7061416f88e305c2237c46c819703260b4c09a876288831104440818505be064c0cb819111120b84441886f05a604d43b04763832606443b0c5f903f1110644087610a4611042ad80e50a620c8c6ee88810c32227443288970292146c21288a3117e22a46c086f7091e3cc2220c3231bba161c01087610936148c19886fd0b0600742ab8507088210b23b0c19305be12ec0c2888305c2222225dc12709751d6e21291528e9f19dc7cd474d8a9637fa38dc14b0dfa0da47d846fb8afa005c7f184d88df3151c8ef46f38dda264c395898c8ddb1cbc39889f88dab1a8c34e84f08da70b8475d46cf8af63ffa366c6b50c0115861708e9a848f09342b082468d8728ec23c8a388173004c00480b88d570454171869706f23e7a34dc1b71fd209f2347c27b05ee0aaa343c6f50a2a1f0a341c5db0ed51a0680a8255121519c629780f702c118ce35186332205199e2cd8fca8ccb175c38c464d8d6a1abc22644a7891e155487f84a68c6b0ee421a46018a961c522f0c5230a8a156c33b911b235246cc02585928bbf0d8c38545db9f2e40522ecc5470a461c642eb8fdc84bb404c80a408f8a2e03cc12e408b811e022c01141b98e1613ac27987191f620b4202ac58f00aa06e482f913a8a9f15dc17c827b0af215b42a745d78b92180c22745bd8d4e1b1203ec07107cd014630185cb0899009e028802700f916ee2fb86e68b6337741928323200e1c5c31584f0805f343401783da8b5f123c29984c68b530ce437e832b000a0a9c34745978a723fc42aa409f8c0a027c2164011802224922c8c01116e10d6e008835a8b1700446b24129802204a22c4c0111c9116160088e548b03004459c42b580220ad22bdc01111cd15ce00891ca85a30044168456b8022) (q (ReplayFast.packedGroup 6 0x1a4c26245758aea45da36ac62b02711b3e2b7842c87d70f3c1e6800907d5199606586648d730cc419484c08bb3148c2ad408f8cc2023a2c2c27b05ee1ae2110c22102f621aa241c5751016131a21ec7ed0879088611083a90756176407284750906226444f85410b0a21f41c891e7098218841b4836708d2219c43b902b0fe519961d483ab0a823f7c0b545d9918208842ec86191131176611085430dee05242ebc3ad0756176428d87c50ed6186c2d8c73910ed088645d85b1113e088437c887c8b6322ec2eb85b08c9b14843c645d98302219a2ebc723118116c60c2888a8b230eb41d48115098e20443c0883e81eb1a5c1bc811501e9162e1c784c08b13469c40a422189120eac0a482210a820eb437a87c30a321474284868701960ea42ad84f509ee151c80a877d0e8e11cc31189c511aa1e5c4f045858a82032c1d483ab08ea11ac3fb8781202908863bc9014834b09b40d285f503f9069e0d382210e5e1cc43948c648443069c2c28c470e4a312a05dc2210175161e576847915f11616390872b1891160e566872b159d15f65658b110af71cb458741e384f6078a2bac3ab075a1f0a2b9c5e9084515ae2fb848508450346224902480030004068455d800222da2a7c0010b6114f600086648a57000443f450380021b5227cc0010d9d022e000808a80a3000402844f18002193226ec0010bad130600085d888bf00042a74029800200a21adc00106b5113e000858a82530004094444d80021622222c0010b090ad600082b4887f00042bd43e9800215ca1d0c0010e390b4600082d0873f00042b5439d800215721a0c0010a790b76000852a85a7000428140fb800203ea145c00109f108c600084f0832f000426e4195800213020c9c00110710646000845e82cb000421f40318002113a011c001089900760008022802f42bc3854011864a1c2432c400f8c460962000c01710de00c430d886f073e003c0008444801f005c437803102fe0b4a000c01710de00c430d8000800715147e84001802e21bc018839f00020c3440b835f0df500060c281810022264c432886f073e000400b85750326161c0c886890ffa0b7478b800303e63d1c09d8f1280070614000886f002e04dc09e83010dda3b0c079897e800300041cf886e8003000c0c2801710de00c41ac80010682186c1ce87d08007005c43780310c36005c43780310b0615f42ba81930b0e064422281651056065c4c989370dea0604465814706aa000c1af87fd0d120b744bc817b1c06238c1d0837d202a3a94750877904621db439f828b1a19000e00b886f0062003c0ca8191003a000a1d0c89d10d2032c43d439f802e1e1216ec98d0cbe253a0b2c2dd0f0e264a06bc34310b500860568c790e71005e1d0801701ae05941348021073e1c8c00881530f510e860b282691111005e00b816481af05941d08017832a064c317839104a2005c00e856901ad0e860b2802104d2264c3d283a1073d05960b2826d00420fa448a872f032e243a1f4c16504da09bc48143a1830220b21cfc7a51a950e761cf87bd0fa90b763c3898d0e3e266214ec51f0ec5065e0c0801082cb008445c887510f61bd41a9816511121cbc3968723115a22cc45f81970b7a21a444e88830292032c634901482cb21ec43a8201004222e4129839d0742059445f834105ba13ec4348fdd0c42090c44e41658e4205920cbc17700210086010839d032e0a741c9817b16390a760cb88b300420e74444829d0f76220a14ec021073a22240cb88b3102600841ce81970de621a41b68889030221941a3825311660b941cd87c91f2e0e4443d90151139065e4378021073a065c29783230326003c0c8801d0632191430d8619053a07e20cbc843115a22240c383930fcd05960c288ac804321bc129826704e209b443a881d05be094c437826704e21c6c13688751112207437e800f032a005c00e816506c61644010892082cb22240c9819711020b84173888311660fa40b28186903b222443d83710e3621942578619112d1bce44488ad0e6222ca222c6f3088a261a3d2c7a5103a2662140c7291631034e301864a81a3034c068802302520a02462c5f904ce00fe0fd803f03e9230e350828305ad22f62ad813d20d922de29386770c26182c38586e7064a179c829844c916317c46c248a98a32109427446d58d220c1435386270c56162c37545b18daa19dc2d8414d85ba05322d4c7010b5102de1bc80b6819f001406741718a3e05c225dc30509751d3e293874e84c30d6413048a38a3e46a22c0c59b2271111e1978580813f111c04f41178b3e045a450c40d220d084e1a88212847b0ddc11e471d8dfa1c72122c7cd0489226e1b08d42829b053468748938b32386a11dc3770475223e1888e9e911b0c146f44581867a160243fc54b0c9a1c62332c54b06ba0e24332487985061962332c66520210d060ca81970dfe0e241a0487387220d0242dc3731c2e20fa426c6930da5212e1708277053520ae0c9819510551f5e09e84b48acb126c8cd40218c8e191430c88430afa003c00b8021003a1a1483a884b028203942b28fe31e6a1f5c4d5484b8afa003c00b8021032e064400e82a7027615948398fe31e6a2412424c6390c8e092a421d13502c920ce1828950905f0d1c28d8156905b00444f847fd8ffa253a415c3911065205e0cb819106be) (ReplayFast.packedGroup 6 0xeb41d586f70a6e13a2165c6190c3622642d88220813708843cb8511075a0ea404d8fb884fb09f43cb82cb0a6614e429a853d11ca08a447942cb8faa09f42b184a505960c7437a827d097a08a440a854f0cca2602165c27d0faa158c25286f51156164447288fb0e6e06e447782cb11b9129611087970a22051c1d683ab09d21e0425285dc8ffb11ec2aa44a58452093c472897b072212922eec221028e1e5c28883ab075a13a43c088ab107e21aa2b1c70d0d920bcc8c382b50d4617c415085631156159e11081470f2e14448c386930ae9158e2b3856307521bd439a8861106217746f742a19fa20fb403882a08fab2214271c3050d4e1a441c783bf0c56189c3ea84e300451f562f886ee89c7230c6fd84e300e51bce22786e90be2365c0114473a02a032c23946118d4e34ec27a84690ffa1a42234c28317fd09f63cb872f0e5209f41b9836f08d21f5447d8cc312dd11a61d3836f06e20dcc23488e10ad224d2234ccc30d4e0efc379427d8f2e1ca4397827d08d2184440888130596257a409cd070cf20c4411886a90dd5204613e86110f2e1cbc39484690ccb093c1c882f303721864165879712aa2374499895308f21992308c7970e5e204c3ea427d8f2e1cbc110851104fa18443ea89df13d60b2c299895d062220444b7859111f6030415a862113a219f4177847b1a4226ba408c2210f2e1444348899f13a218844d7847b05dd184613e87970e520e9c30881b910220b2c30d89229023186c4934611837218444ab81b90f2e14cc4039187077e237449989550b22080412a894d195e090a403c69d0d4608c20dcc6fd10820d8c33c84ed09d6184c30581b905a20cb432c87150ffb18ac11846118c220b2c4ea461184420b2c308876b0e7218644dc46118f2e0eb41d48f9710123ee43499187077e23bc4a2901513910b2e3cb82211b0203cc3b7880305950e9e30d89310ffa08843cb8511074e0eac308427d8f2e1ca439782210a220e9c1d5827d140e186430d89c512621846056843d0e7109f62a787970e5e27ac281896f036e2574308827d0632245a308c7970a66461c2c888fa84fb1a4c45886d3056a23ea0dbc311036e09f433f85ab0dd6348437882d10d3617e4308875c887b10f43b844698f2e201c12782f306460e444098ddd11de251430c89c908d226e2403c9e1140e157430987ff8c161fde354869f004504a61048128847309dc17182388fcf023408d8089003911ce42e8472840f081c102919a8f9f17dc226c44d0ddd15ae1e1856a8ce30da4113867101fa00722c4c5a10d1914f61c9824f1395129680a893885970e9c1d6850b09490886433822102fe222a110c2210e520b2a110c2cb0442219a21ac28b0d523422110c22102fe262421a8589044205fc4c483690a791626110817f131205d447b854302921bdc1d383ad0756276439189f30eb2196c30c87e70b1114f611087271bba27ba21ac72313e50b2e43382cb044210d43fb87ff13e627944fb822113de0884297853d1312152c1d383ad0c32186c40e91df0fce24ac3ac901713b2251c1a2865b12d6095425182e5100e1d2c3e747ff90ce10d43fb88110ffe27ec500854b1056276c2858c5f11f214e430c89bf0c16184c2788715139a1884402482b903a219a3ffc81110ce10d43fb87ff1182207445d47ff9182219c21a87f7117620442a5873110ce0e9c1d6852f0eb214f462f865b130223948ef850b094624e43ff8f97202a25ea40ec7590c16064440bc62b0d99204616588aa8fef1fdc397872b02fe263a3fbc22113de05fc3968988886b219c1658221086a1fdc4088815102e27941148988902f22ac28786f5075a0ea41d5854b0d4a08a48ef841d230e25ec49c862111ca14d40658149230211ca40ac9eb04522652408c81113d6204e352854b044227cc1d483ab23be10748c389d112961bcc31088fb0a6a032c239885d02d52046110872f115d202e29a880588f20bba3fbc2cb10ce10d4503822113ee05fc397899a886b10d43fb87fd8c3227123fbc4350fee18644dd47f786d237743ac87f70c321eea3fbc6690b420e9c1d4841d00a23d9a21ac42f04420e9c1d683ab23f21d6414587bb0fce196c3fe84a3100a1fb421a87f713ca1ef44fb47fd93aa1ef44f047f788ea11f423c89cb0f7a47ec4da47bd8c561072234c4790f0d0b2e4338221115e1ef42998469074e0eac44c850d0fee1ff416582268ffb14341d383ad01d6040485088a48fef11e444f47f3862e209a3f3c2210fce276428989bc8fcf142c28689b88f7b1864234c797117605fc3de42ef87520eac17784688fab1cbc3948a068fa322ec39088c08f7b1cbc44547bb9202089c3d4c04b0b460f5221bc4151ef1078e17c81e28597029416584368f4b088447b847911d51e5e4578221830a08844454575875a0ea42ba478d90ba11a23c3c37d0cc9120e1d683a909051d8e3b181688f0b43b41f343cb8a8a422a07dc0fb003a0f2c25a4763a01a131a37dc66906810886110806d0c321bea110c22111311c761f283e70ada00241e8422182f608822ebc3d1114508862eb854723be088438e46d587ca46ac36a471d91221bcc435889f10fa11dc332471b8a3e156c27a867722423b9c25b42b18b9e0ac237dc6fb1181175e0bd88c110d605242a186f70bae1bee39188ba8de70dc41b988da8ddb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefa0eac50d077215540ea84388ac70b4488140b38166007229ec0e10a2b04643b38006894b1d0c31783910e2e128e34e839c893f174436341bd837a02247044159869a0562241c2b508e717c41888bc888df17d413387e7241d0a6629c8298874b196c88b43a384da383214cc53516bd00be2fc86e8802f005c0174007802e001a11ec0170e8108ee00b873a843f122478e421986b20e8a0e3c5150cc6387a0cdc4190b9e23fa0c1c3b7094505f613782bc82ef0d4c100823c81c7038c0bb823b16121be4546817d04a6066c564872d06e2060c5858a75068a08640e38a208433066c5648183043e29d20bec17d14ea08640c1c23b16121cb430d8b0a82fb08ec584817701c605f4510818315921cb41b8834504aa2c2c0e3cc5f06d228fc2c58ab705ca0a620bec17d159208ec584872d161618640e3417d84762c24071817702ca2c2c57983a51546197c0be83a98a3a40543bc88511c3d0e960bb838906ae0e941838a5a85a71a8c09c42a98ef21dec39f87b71c6508ee11d818101c508ee1698a8d04760aa455142d381c61be40bb429987520e6a11dc17701c6066c564817b147e16f455b82e104ee0a645108347028e0dbc2a3861b00da2c2c57386f5184e2bf428f8f1d15e611d480a80cb0a8210943bc877d0ef60ef439f87470f6e1a4c11d846e85530a6407181770b7a151c8ef831117be296a14cca751442066c564821f81c605dc2a391df151a01b40e3c02115cd05de586821f1616186c586821f16161bdc0718a7503362b243938375161244d455181771442071c54684830c320a645738ab705c209dc257821314b62bf42fc86771d690a660718a5b0bf244d40dd830303ea231430981b0838f2b2412a81c7055228fa0e3c17b01c505de586821f1616038c53a819b15921c9c584913515460dd437b81770eb247e41458619147e196c2d0860b15fa179c573814905a62a3431681c7156e0b8413b8299090611cc2128af288e7144c071864b0f4e11d431a8ad885330d143f487eb0fde1f043d8874b05320e6a0e3c62d0e4e2c242f380e305ba071c2ea84730907099c52d447384961e9c03e42d384aa0aa60078af282fb05f451f421f8e460866564819b830a038e1698b0b0c36038a0ccc26f1839038e53a8b0701c6433c51082d3161618645738af30e7211e429a911e81c70b4c585819905a62c2c3ac85a101c62c3462f8a3f160e05fc56483730e620d145848beb0c22182c5518ab705a20b841df8af30d022a32071cb070e522b240bc82d31616038c0ccc61b14e9038e51f838108e628840a38b070e522b241698b0b0c322b9c1ae872516121bdc1a880ad0e721dac3b88f970f3a355c438831701c61ddc54640e3802e0c5c02c88a7040203143e0827501c606645518277156e046474e876504a61cec0cd821883330d7433c82a90332087a239cb070e5205fc56443ab8a6e11e41c9c425202a032c31191ac85a72c1c390872f0e562c345648b0905a60e4c53a42d3960e1cbc5648179160e1c84586872f15921cac584817f14420b4c573850f147e0eb4546837d07550eb61df86a30d3a065a1d5ca3f06aa051c57983890dea405410087790e7e296c3b68851015e34341ab8aa3051b0a3438343a98f923e5c80a8af2874f0d7460e43a384de37821c9c26f06b20bbe18b8d1a85a7209457942a18b9e0a82165c54b06460ca47ee86090a5509f62d383cc84431bac37786690137179c1184017874e1e5c392809b0c4211cc1108511002e18644e2880b13a5005e00b81790725005e00b87970136188423982210a22186447488eb0f4a0bba00bc3930712026c25280170c4e14aa00bc7970a72026c31084730442144400b8619137620144e540178f2e14e404d86210b2209f434986d1002e259431783ab1269005e04d847307260e2438c84eb0c0636cc27d87970a720d7437e84a5044214440a382cb090604341698017093e0bf416c42d387260cd41d142cb8726026c25283a9063a0b2c32982d3021a0e8e17e82d685a71e5c29c83ad07521d8a165c603004601442e08dee84fb1e5c29c85910726026c25282210a22051c2ba88851c421c4c35882d2813711cc13e87970442186430d809b137e2734412892c81370e4c16580a90a7a11cc1ae901109d600c42e785c30c361a4c29884a5071214ac30c82210f2e14440a383a90ac615d404d8def08ea1b7432583a31b69158e3cb8221125226ec41289ca85970b2c239453d8aee15fc118847391760e4c2b183890f2e14f4252827d0e56159c31086270c5e14ac4a483ab08e5159e3cb872b0dea158c29e8535072609f41108511028e4044054854b0d2615d44f344738ac61e5c29e853504fa1bd439589e70ace23e21d5c7970a6a0ea41d584728ac709f43cb856313f61c94503456384fa1e5c395872114010bbe29a82ee8a7b274413e87970e562732252c7970c260e9c39588ba874f09f445a439384fa1e5c1c983a7131e1c94395899b132a25ec29a853d1fba1c5c2a58693130a129404d453d84fa1e5c1d3898f0c4225ec39589950f2e14d4110851105de129623c861912e90e9e3cb827d0e6222d21c9c27d0f2e222c398872f0e5227ec500861907260e444df88f912920e9c23c89cc874f09f43cb87310f0e273213ec3a70f2e09f43e843a784fa0b2e1658775074e08843cb8511028e) (ReplayFast.packedGroup 6 0x198442547898922244221fcfa50e71063e21f90ca811f123c047418d831a063c3e0473f99961c3c669453b8a7647aa260c36309811a8e31783bf0d462c7a06ec53b084a11dc06e41af891e06ba2cac51f096d0b4e42f883e84f30fa4362423d8f0222a210dc54108ee09720cfc60f09e1032613b87b2818b18ac16940ab8dea052419f825504020d241b887790efe1e6c428873f048a356c10d879104f2032406280ab0b2a08f43c4819e925f1a6436942ab85561de219fc37105c209dc19f83448d071a0c39c492d84aa035a007c255001d24ae28d90c09253172c7ec824a8447088c027401781c2005a3d2c14b06ca1e92493c6a5027124961bc8d1091a7182c46984f98ada13e2491c6b1046113e631584f88d23186c01743879f320d161a28371070d1736310829e82bf1a440af85cd01dd24861a988e4923b0d5410088e492372aa43958aa692330d6466e42e995ee076c55941ad88f20ba2017c3630cf20be413d86130c1606b416e802e90bf1dfc42f812a8557214415549178c1616463098590894b18bc25286911945231650f873914e5133e2978db30b42162c1454303841223e2094ca9317d62a42000c30304ce06ec4628001099e04a46d3491594d61ce450b41e38cf2078a489c55d0c26182c16e482b905619f2488c527240d243e24b8bfe921b291c3948a349217291c3908a449213291c483c725148518b6133862d19c524163948a16920729ac3948a7c92032aac3908aa891fb2afc3908abc91f706ec0fc48f98716410247bca0b015a28b247ac1bb224a133a479ca2911e31c8451348ef8e7211f488f48ed95ca08e450d48eb944e1cac51248e994f21cac53d48e79f2e22aa472c739015a31da155c355222a03ac6f982aa91c711e488f429f8a720a7a470c47d14d921a623e88688b9b173403948df86ba19e430d82bd06160cb40d648dda4b22842439ca29015a29f2258c4b110e522a637a88a8894f14cc253489d84e2227229ac4790a69162e2bb858a8aeb0e2c2ba48db86be471a0e6c30d039906f613381bc886f102421b48d98806463a403c373100d235e1de80e288d31a8423446678dbe199a22fc38b08bd08561a88214848b0d1412244a78a16129a1bac37106ea2a5246ac3bd14dd065630588d3032a13b4309823109e22f82415c72910551f9e3f3841c91a70d8c0ca870a8fcf1ef431387e691a309dc68b47d386a2051c13b87d290d70954549467d958611e456240499a0e19f40114045836201240228226807b00ec01e4867964a21ac5ec4055880201520ebc1d702850ef61de88670c36180c1c488cf84d603b2466c8b501961cac57c489d812617ec44e4867877a186c11488671171232e570872115bd23265498a45118f032c57c48c1952a291c0658afa917322e453148bf95761cac55e48bb95221cac549482d9522290c4168aea91731c8453048ab91562a5245bc75f1f1922d654880cb15ed03b60768a5e91672a4480a8af6915f290c3958a44915b2bdc5788ab3143a08e454f48ab95f6405452348a7a1621cdc82240e98162057407448a59462360450548919122136229ac535236113462688142913f0a44762489d862607ea0b7c6ff02dd074e24881d291330f7c2e184d88387125c0e148978d760b62448c4970d7d22360d0804f1f5108162e78dc881470814051406780ce01ac8d94885892e2212445cfd9233a0b62444c4ed09d61d048ce84d4910b1acc43c488391021bc22a6c54d1ea5220620c887f0841113e3fb844f0dd521fe02090f490fb452426947838cf61e0a43dcfcd20b6136201cc3df0dde00e420f4081a112020243bc7f70ddd21d62d2822c90e7007405880a2877b0ef430d85f58b06161e398872f16290ef630e861b0502152c8ef82f30d4a161c3978ac315062b1451a84790779161e576858715262be41de8a44874717d41d1486f8c1613c4011862b0c0121ae1a7834d166d21a628882fa90cf17e418c84450ddd21962fc8319074521761878bde8fcf113c3f343bd884a032c1de485b984a308c1dc8c209087152c8ef48418c96179c1ce483986de0dc4540482d87562bda415caef08f22bea40ac5cf0b861082408c4f10c01202e24884d300ea422a3f3c6a50dce17dc3f3480786ea0dbc5ae43a18c0a0e82402c54b1a751fbe54d847b153d1f9e248854b0d4a1d343f386008fd714442858b348fd3135c3f3c4d3024a3e8a2a6cec109423d22158c8330bf22232090c1210a9a304415884d48e7740d439d47db808241fa39dc73b16011e4e17087928fab305c59d80f3189d1f4629c853514751ec6541901515891e9637f820310e51e761b2801d016203f40b04797826e1bba2eec5dd14991e1e0fc9173083d1d968688fd909751d8e572847915e11d0e29a8afa8e331c643ed474189da44aa39dcb150cc62a9a38cd1bb05811c4e3968a448d03143c2858b028857028c8fb842b0fed196624b84d6807b00f411341c5892e1962059c127038902c605880b28ce3028c3384665885a15fc2bb86be8c6b080c131822c8c13124429284428c07180c58b872b1631180e390872516290a06301872f0501180e5688721159d17761708a4e839b0d940e645d587063b722a8c09f0aa116c634983be8b2310fc1df458b85a218ac054457583760c046fd436786ce37722b3c267037e0c640fa4439900e)) (q (ReplayFast.packedGroup 6 0x237e1b988de8eef0d743bb409d897a027227cc57709f1238634f890e8b1715b42c5417d851205f2154c37705510e8627783a0906f2384537468999be03ac34485a1106d2556577882515f51a2641b8d4f09261a224a9cf391eda3ccc77c412b84ce04aa4a6c5a10d1100e63548038929304f4113491582021d3a47dc30111f5237e1c0837d17f90b0e0a481150585158e581872d160110a613b8d33107d053e0a88428821718bc5b385990ac5039e085814f01cd1ba618b852591620ad2214c5250a0e10a407d44e588f62bea264c87315dd0c0e5148a170e4e2892161c37704ee14cc17186970f6a0b0c27284c8845719e437885f90c8a237a0c6c6e9167d048e08a8ab2802f213c42a8f970e9205a47cb86f5029205ac0c68016820f0d841868107000a447208dc31101fe06f4133822a820f0c341b0827b02360c0c0918107003908ae1b0822b23be41445f848f1a1d61bba374c17f187d026e1b186790e1613b43748be101350cd61b188f0845708ac1df8335064e082c69b82d0920f0d5c478c3090eed02ce35680b28607054418148c5918a2b92448c9151585117e22f8196853314cc14c40dfa1a6037a336c45f0cda065a363c3f91ef118fe22c86868c57398c72284c31cad182624f86ee8bfb3c0c2618f7483ab075457c45879122135211ec23d02d90c2e2b8856d0d8d02a61c482bd17320c2c05486270c5618fc5b5802284b3117412c42ab8bfa07f20bec0e3013b02740be80dd005e0ef42c3860902fe0aac53d872114f90aae15585870c120df429c88f30e721dac7cb901502d62bec39088c691cf055c57047fd8ed61ce44784609845211f22c3c2ab02fe06542c383ab0e4a204c57b4587877a28a453e873911ce1daa155c2ab1216204c4838a47055708a40ca88ae82fb05f404e802f01ba161c155860915de1c84576460990262bbc3928aea85570c240bf86190c06182459f82aa8b0f08a40ca847d817603b2183c539202a11ec08142ab8c32180c29c82ab0e422bec4558f97103e155423d87cf15c10aae29c8af9202a3e5c40f87cf0ff9075623d8ade82fb027406e817d147208a40f4890a82fb28e430c88ae81770d5c183409d81c602741e3894c813b247c0ca85f480b3032c562402f94fe016418880dd01760d5c23e802f0c3608640be83bd11ae05fc196836d16c219fc04e81d50e422d545fa8b2f107e045415541d596a6301c5f988d3180900be0178721152900be4a48a93005e19e40f491170be614e45328a8703aa2a12017c17f165a2fac409802f165e161c5958b270702234a4a4cb53168e2d545f586790e6e07a429b8b1b16a22d340568157222e2d2a23ec0bb00b20e2415e822901ba11f451781b704e2057c545814901c614cc287848f209a2a0454487790ef60de408a86870e8a165c22c85ae901b0de43f5c1150b2d11f623e80588be72a4c39b8a8a8b0f2cb439b8b2888fb06e454940bb81761cbc54143c786221ef41e3841d0c4e01220eac0ad02af11f40ea40bb81ba154c05d81868253252454140bb80b21b24094405995221cac05d401780b2005c0ab40bb81ba28bc54980bb0b072a443928a9481771a1435b81951522038c54080b715150276288850b1651010e17b827b06c6052c07f82271faa0a9c021809d01750c1e18382711a35037606e858702f22a0a241c5791af9037606e858702f22a6201fc1f5007e3e8206ec1790b0e03742f984830c36160a2f9c1790b0e03742f9848302ea1fac34280dd090617d23f5c0e30a661fac2c186190cfa2b0c2aa880d122917ce1798179032a160a1e2c5f30789254623285ae81bb03740bc891e929f1a5c55f40dd82f2161c568858701ba186c14040dd929a038c1888ac50502188c30c8679005e2b0c6908aad01ba2b024a6c8130501251e34a869915751ff63fe8ade928b1cc45534587928a0e5c2a98587163a1cc430c8c5f144a2bac30d8a79104a2bda3a1c5370e85060e32d81828b0f25142c34819903215524a2c9450c36251a4a5c7291555251e4a2894714fe06e44a4c7291529251e4a2894714ce25240ba8a12929314443948aab05e618640718a9f153a14cc471c8e30e71251e0ba89470372442a4a3c397037207a4394890300422bba447c6a11b2d19fe188867f111e443437586f104fe179c3634945928a1cbc554494586220e5c1408c8505691fde07580b489bf18bc26f47b584ee0ddc71287b484eb150c37b837d04020d2c39c876b1f2e21643e08d5710e209d408682d70d261c4411b87f6927315a40d3416d86fa05b2223c38b0c5e4074223824881f7149407d412f864a30aa006c00d001204ba49bc63b018124d67538e589267012c1e84931968243d2491d0f303f123d609e8dd90fad23962e4802291a70454437c6991a211fde100834b11c90d46100835111c91fd6305861304621fdc487418f8c1613e40c7412b87023e5c42c88711aae030c0868f6b196a04aa1c9c54307250b1608a82c5107d1ece3d98b8682570e2c47a40458b4a011206ec12b0fea0372123c32d066a09fc12348178c160efc8ef84eb00610646305878910de14ac278866f2091063e30581910c26063c1184387870e40520cac81703291ade469906b0d6e248a003c7bf000d2446052892a8f670b9c5e2415b8f663efc0ad485f80a213623d9c0f30f65212e11d92528f67) (ReplayFast.packedGroup 6 0x1c945758a2504ea29e2174c61904dd0b8e4828a28858b2b1c3948b0485872afc3948aac8543433c06088f30ed60a840ac429f8c1a0e7c68486f284df0a7c13742ab8bee0f0c0cd8826853f03040bc828084df09bc060817f050109be06081b10ef21db47cb86030502154c47990cf02b20c5c14f82a1077a09bc10c88b90bf21bbc8449091093e192c44e848a854313243908aed0ffa29ea14fc0c103621de43b688f31b020a648678159014a337c0758f97103e1d0c2aa84751b1e0a3214ccb030e422c12146c1d511961c8427241b1921622ac3908871118e2a4a0b5c53305f503b60a48428818303b40bc80c081db03041c480ed0e0a0d7430c816b036208a439b8439099e02bc515829901c6295c506828d0be63ebc540428d87d23ebc52c41b181821f440b580ed0c3205fc0d88a3b1472282c30d8825145906c6060817f03620a7c071861b05190a7e421819115022a44508823915150a36060861905d20a341df87770d260b7c75d8ab114d2209450a428d9502076c54841b18c320a34071861b03610a360608619051247740c88621115a0a7c55888ed15d506c617481b1141e28541618a248363433c80a87790ef61db43db815912821aac1d1416b8182405c071829901da0d7400c8917031e184430c82fd02fe24640d8816b147628b451c820b141506c65488a8b011e28420b5c16b143a06b450d416b82d606c453c808f14e506c639c876b1f2e405452b416b95d6023c57240ed81821f4407681b102d60aac474817f11d60b14146872b15ee2094575428d95da082c57c416b836222bc0a480ed0fa222ec150837d02d61de4428876d01820bf40bf891911d6433c474834d19be1ce417186f5051a3892171c7790eda36048678f97103e0a245768b030d1207542aa41b189c603b606081b1117e22bc07683bf10861a4c0718ebb057e0b7c0d984de81db06c44578149117e09dc06087d1071222ec06d8377054205ac3bc88cf11d2389407686f506262c541718ce88543233445d41b181820e241448553036209a41778327037a1a8a0d8c0c107120a840cc858b05120c5c1a181b114ae292c0a4837d202a1dfc5068a49149e29841a6832086870c5c14481b1145506661ac81988643080413b86f506410b161df86b109f2065a15fc27706f20b120d8c2710bf206c2150c17f01830a8415f8c5f01822b1450b86190c362b0c4128a6a857f0d0c80b82bf01820a840c780e309f228d45668ac70a16023c50b83690c32205c33e86fe8687030451a8aad06f209dc15f8acd03b6038c46b8843068629aa1a7c239158d0d0e5418a3502922b143d880db01961de467d8e24857f030415085ed0a9e184430c80e3186e19f451a880d155903061508731057e15a40608c5f0c420d0c5488af7144a0d3c55d818f1b9a2c040618d810ed61fc430c853515d50d3e17083710c32186c575883b14f10d0e15f82a10c260ad215fc7310542182c1a18a43057e2aec57b834f0b222a42223c65b0ec10d3e29c81ad0c322baa15fc2e10e620d0c5218af7057e038c46b884314f20e1c54842bf86861cc457b82e104ee290c1b98553107e035c36981150efa1dec34987470f6e0efc15f80db152222d411a82a9070e14d46748a7915d6211c0c34343854217b421c861b0a9e184430c80e3053220e48588343150e28bc5448a8108f21faa1a1c839069e0fa41a1909f035a3f0a1a1d0b101ae1b0c1a143e994660e8e0d68ab086870d0c170839b10321f321a7cab3147624b453842eb8b621b4a150c2a10be9092627c824885570fa41df424983760c041248447041211ba150c2890aa61bb415081bd863217e438b84a507220efc31981bd04ce1a740cb8fd10216122c049841f0ea60aaa150c74d15061d3437683190bf21c5c17582a1198601bc29291870d260ad41d180e30a662b145568acf158229ac1ec847b04ee0ddc37a850f069e08042aa881f10121f0427384c48e9b1cbc54983430e5e1bb418c85f90e2e0bac1508cc300de149415a83a301c60dc420e8af915be29ec13b82e107b20954100839b1b6a36c48104525856a17e418c8093078a14943c347178d4a1bba175c4e30e2e1bb4071874d01c628d45628acf1582143c23d82ea8e9b2a0c18c80930bf214cc51a81490dde1a4c1be8ac5155a2b3c3d881ad04ee045437a877915863894688861d0ad629ca38bc4e301c61bb418c85f90e5e1bbc349841d0da629121e2c56d090a0f1202cca8300b228d2376c6ed14a11bfe2998555103e3e5c3d846ed8e5e2982318c3431aa5107655e872f15590cb679f8f390802392a127c24f065a238419186a5083a217c3a086750e1517b63de824f065a1fd222ec27704021dcc6c0401189ea0042105c51111c5042e8e98b670216082c2fc86a2836334ac01f8893036200247eb42ed8a2223ba003c00705d90aa641f811502920d0c06b82e104ee0aa2121c20108ba090a286cb3d0a6615542cb881f104204547cb876d202a2fa40178b2717da46845e842a18542461a22ec62108ba1bb438b42eb8a660c1c2aa82eb17cd06b628681ac89df13f4277878321c514ae68186310a55026604c884a829f1a943f4841c81f71bfc2a584910e9a0474092814f01f500e62f68038852f0d3414b490f8716444212ec54104b90e8627b83a08e37186438d48bd8a3e22f2083c0ff020d))) (q (q (ReplayFast.packedGroup 6 0x1a1435b817d015e20fc3bc879b01ea03fc11380a502062b3405b8ac682071cc48f68a7881eb029c00d802f0152186435b817d0d0a058c07a40dd81521a148588596815f027455d8731155902a604e801b128a2a62053c5f5013b027405783090456029c057801b120e03740548908815f029c00d81791461029e04e80a7061208ac05740c1907e04543bc8d110eda2312057c0a7120e02740b1861901520dda053c09d0c3605fc00d809d14ce186454e85391426082c54f409d815e02a430180a702fa0d5c00d809d0cfe0a642478397031a14cc06e81b10ef23e5c400881f0aaa11d414687f30bee445c0c1819a815f02a400d8900815305fc05481570216038c1ae90cf0712006c060861b0372153c057810314cd030605481570036042c07180c10246057c35b861b14d229e451680b714e5057e054801b0c36299a091c61b0d0a299a085c61902ae006c0ca884323ba2a7c5188a9d0b9a00ba060c0a90c32042c10881570fa2006c06086b7066a00bc07a8a0b1476082c51c40f586fa1f440918763091e057c57b80f51565057e1f481ad016e2baa091d0cf0b2e143409140c180360302085c1570fa2006c34280c194262a7c1058a9c8153030411480e302ae0e240cc801b0216299c51680a7017602a40db802f02be1a4c539837d03ba29a20abc01b0ad20372085c0c10452038c0ab8533062e433c00d8553020602ec0de8a13153e28c4017820b060e2a741268a9a8207162c1c4801b020611d4271810b005e086451886c31732065a085c38904d2042a10cc2190ef61d1429983890036293405482bd0d26094c11281150fba2962112cab51566123c1214103945614cc0818219803620fc10c8a971566029c80a802e8433006c8e9802f02be405454f4157862e08a4867801b0a0606dc3748a97142628c41bc883f022a1de43b68739153a09bc3f78596818311f400d891a80af17bc177401b844a186c060805712060304112805705120aac0ba861b21e247e4162861921621d64334865b0f760a2c297814b0dfa154c4158219014a006c0ab872904ea00e41434157814a20ac878890d0aa62b445628ac30dee1d6c0ab848d158200e42a84219844e2524075843504310aae060805705c60aac112861b05f61ca4562882515850aae30c82248513015c060891e850f126c2a840578182089402b817921e205fc1ae83c10c320c82112c2ab05620a1c2fc8315044a0a2404085a10de10ac606088b8849b17dc30a8080844b0304140817f044a0934155c0c10501093602b835901820f04301422581820a04112824c85430c542fc844c849b030447980c100ae038c12682a10e422bb453d882515f10a8606082fa850f0304301424d8c0609a41c283c1062e1f3c1938765089a17c42fc85e7089e18a458f4225850e089402b8269070a030430182a107820c5c7cb832702f2242c4388d57107e030c08688fd049a230c4588340844b030411288f2850f03041438a29018214cc3018aef1632132453e8d610cb6445c17688ca850f030451482258182180c18b81791216030430184bd04de0a34112426f890a0aaa112c0c10c0614442998555103e3e5c41f829f11f9087617086308433129c07141298de21bbc6cf8ccf198a07447f0814280af015c0ba80c105d209bc02b81790252154c58e90cf05c6051c1a6821d058a3604079876b0ede1db4401882104321bdc39485371586089407188d70562240c16182011b11089624784310aa90866060826f00ae0ba40bc812901820b8c30d82191205087606082e3069a051c2a98b1d06ce244c48182c30402086437b87291b121dac448421995de0084568416b929e2c5a02bc26f0dfa0304144855305d205ac58e890d0d9204a410c814b051647e41b4861b0f7616b42bc856d0aee179c858890304020bbc1ca82c300ae038c21a89490036089414340578696237c41f811501da1de42cb86f71c2637443cd909700ae0872177c30505ba1bba13ac8e715dd08667fe816b82fe09bc177873701820ba4878828902d6291c5178a0b147228f41bf88a510d21dac51b88590fe61a4c3888623147505ae17782e9018243c4137870502d62a1c50885f310d22a1488b865b0ec2235c532820b151105ae17482ef04de1cdc1cb80c121e21c141be816b01c6235c158821904ea286c1d58a1c84eb1bdc1be8149069a09d41d582fd1b021dac5598d89040229c217ecab514e623444624275869a2354558845d15c9086605e86c901822bbc5148b050e6a29f42648abf10d221841008ae110621f4c2fb85e3198d05ae1be826f05de1cdc17480c121e20bf40b5821904ea287c4698a1484eb1bdc39b834d0686186c13a434390d23ebc1a18aae84eb0df45398ab5040203b210cca1b15623ebc572416b818243c417482ef04de1cdc17e835d00322954506821907060c5c453827514e605ac41b8343888e445a13ac14904e90bf65778a29160a21a43b083a515c10bbe0bf826f05d203042c1890905de235c87882fd0e4a0d0a17ecaef145229f41058afa85df05fc1ae861b01820df417782fd0dee1c9453c8abb04020d2c07642fd962e076c55f42ef81820e0c17e85d505de094c5778a2906a229f21bbd0f106861c945778a47152a06b457d4343905a2c5a190c61b05f61c945758af7144a082c53c42fb94fa255451442ef8292) (ReplayFast.packedGroup 6 0x15c07181430202043c8ff84230062191c31c81fd0c022c820ccd1ff0d1a193c88484d8831b006c52e4183926a3d7c2008f5682c3006c61a801b18a21c9c629415780361ecc5cd411d80362b2c53b8255151d03a600d8aa515960b9c58740b1951e0cfc55c402f82fe015c0718157088a060c101802f02ea015c071815706ca03a41318161026e0474058863510ea183c797818d23690586131817500ae038c074820306ca1d0479790510c6a21d40b0860f236a04f40c6c5f910ed060e017817501b503a6092807109b100be30d80fd01d2015c071815706ca152c3528183005e04c408e80b102c213b426987bd1fc5060e02b80e302ae060c352854b0c3605d40c081251016135c24686570f4a006c5528a8f15962c445208ab915fe2bd437a814905c209dc3318541202a1de43c087af08fe0a6c3fb8ae883071a942a581270976434403b802e81d3055c02b80e3088a055c0be805701c632941b280e881fb006c0c080fc82fb04dc41341678d2603de00d8a8f1626290489b8af481d313648fb874107be03dc0b080e901620a141ce40fd959603d607a8b1081ef03f407b84b0805f135c8fb8741093200ba0abc181020d046e7a786db1e89042e00d857c820f006c5658b0f0c361cb4588405782fe010e0ba801b0216060456580f50036015c0c08043020e046c52e410b82160604081410b80ae2fac083c01b020e06042be410780ae03fc02187050dfa05d41138167021609ec08382f71135042e00d8057030205d4085815682cf015c0c0804302961f1c085816682db099c18c85f90212367c844860882d71a8443c40578302015a0afc6d71f1d048e091871f0e4e2e7a091cbcf0e5a2e8202bc01b154a05fc00d80af00ae1c8c0918043162606f452e4123815e015c021812300361c140d3872d12720efc616884d16c5048e00d80af00ae1c1402181a70e5a026c5e24109863232fa077c5f7078a020206ec25f037621941a0409b8c5e0e44133824880af006c588801b0136015c02180dd0c3605d4022828b0bce04245a2801b01de2e3a084c5e70acd03be00d869901920afc16f8f930366099c0fa40dd80ae1d6414586750c16179c177409b8036015c021809b01ba318c5b2801b23a60bac61740dd8036010c21c8b128137006c62184391889015e02b809b015d02d6297814b0eb247fc04f80dc8137006c3938b0e80af05d400d8a4116222c3c589805703b62ae202bc9170087060400d8a8f02fe05d400d8057008602d403980ef14822ae40848a770036052456586f5107e1dfc04d82448213006c18880ff06c229740d088db04da17e4027822d235e02c2077cbeb020502d60bf81750086015c03980ff03c6040c05a801b01ea2b2a05ac36101fe0c14084814b071e3f5435380ef03fe043400d86f514822b2c57f8af5029214fc1be8349091e032c0b681230f422ba412a80b514ed040e00d8b10808705d4021817f1639010e02b804302fe006c081801b02be01ca0b3c01b02bf2c440abc68515fd040e2bd80ae8087042c02180570206029c382849d0296055c1b080ff04f63f5417b8fc118c215fc1078c9a8207015c039801b02061864588407380362a92021c0570086042c00d8705093a0e3c039815702fe303a039c36501fe09ec17b868f039a3f0416a8fc500e644fa0abc01b10d9010e021810b8036290458780b71571010e00d8057021633fc021410b8036186c60f41038036010e0218b1080af05d402b40dd8ca208c202bc1810036015c520409b81962bd202bc1810036037404d805701eb1c8c58940dd8136037402b818100362a3c37a82a909c62ae206ec1810036015c2bd809a8183251c0b540af80362b2a053c01b02fe2b2a02bc01b00ae060454740578302006c588801b013629040a480a716261bdc3938b0f0eb20a2c30d86750c1629dc02b8ab9022a1a6417087b480af006c02b8a5c814f006c30d8a7704aa02bc30880a6815f006c53b8b0f05ce006c1c38af48153144c3ad40a781ae2ae204ed01515e9026e0bf801b03022b2a017c79d001612c200dc02f003602742a98b1d014e186c0f48beb0cf21a1448182c50622204c69080e30a66026c39484c904e9026e299809d05c62b0c1768ac0805f0274140801b805e006c0ab809b0e6202a451881b9148502a604d872f02ae00bc522409b82ae00bc04e8a34805f00bc04e855305022c74053861b03d21a445f586850586204c18880e301361a4c06040a7813a006c4a58a98805f029c29c8149013a006c05481b902160ef425280e3005e02bc1be81b70622037424780f502d234443bc877b0d261d142d781030e5e209c0ea4123829208f2085c0a7015206e404e801b036e0f1c07180af01ba042c01783bf23a61a4c492841c821703d404e80a9014e0f1c07181b9036e037424780af0a7205241be81690ef21dec3a285af02061cbc53d8af904aa0962081cac50c7e2b3a07ac09d0152029c1e380e3037206dc06e848f015e1a0429c81490aaa165c40f831d06e63e5c40487c5158a25440b340dd813a2c0c3978ac6815f0274086811501de1072054c0a70a72027400d8a990e5e2aa421c8619153e00bc0d68a9c814f029c30d80f51086038c1df8693014e02a430c86850d6e02bc1bc811501ba34443b140dd815e04541bc80dc81830de406040f5803600bc053809d0152)) (q (ReplayFast.packedGroup 6 0x5e4057800102de03b6396810280df063c80b81b1011e038a000c0ed02f203b400080f500de03dc0b0406f894a0ad40378865031903d607a861b000103d607a80af020609c466180ec81eb05e407640018306069c0768147000215a415a8cc3037a006c04e86f502f202bc19f847300e5000607680f501f600040c640fb82c203b40bc80f781f602ba07ac0ed01ea06ec0bc80f7015d03ee391809c81ef058430c80fc81eb03b40c1842f037a05e407b40ed81da06ec07a818701f606b40b0822f02ce1fcc0ae8175084a188c10d40fb830e0c5c07681bb030606f40cc8385074e040c13081a7015a358432d8109031903de05781bb0042069a07ac0ed037606b40c180f7030e0c5c07a8919034d03de07681bb035a060c0de91ef094a474c07181a7087e006a076c0f701da0eb40de40ed830603dc30c810306aa1bd40d681dd00e603b40578175202a1de43b68d81036203ec28180e30552006a076c37d062e08a448c80e302ea069c80a82010ef203b43b6801b1b02140c0d841dd81ee061c05dc0bb0319071e6c08fb5038d03de0ee8073050206f40c38317035a060c30c81030a3a05d407b90150d261de442886eb0cb6387a0eec187030606b414081bd03d2040c1aa851d062e05d407b90150d261de40ee86ea8503061c117838503320af40c38183050208bc0cc8161035a01cc18b83c105061dac6c0829f03610a0e1938325070a150c1c08f9710b205a4438810d01860b5c65a91a48503061c1e08359050205b40c64281854206320a5c1270d660a0c845814a84e31c8c0b0421382fe00ba0adc6170682210204ec103003f027430d81a7003e0cd40bf818302f206b40de8619037603d639c876b1f2e40540ba401f834e006c039817f030606340a3834b0c3206ec1ae83131b8609c40de801f0402058439c86f71881027607a8043813a00bc02180e3032a2c7204ec61b02de03a400d815b03621a140398277163a069c0578183068e051c1b7819101c61a5c6b881ad0ad218640de811d017a0a0449b8cab0139056e0d380af030605bc00d8619017a0a040ad8073031a03a41868e7c81eb02bc00d82870306084c16f80f50c3619e434281e9031a069c69081b1215a06ec05e828102ba0ee41cc8e770042099c0de4213815e0a1c1098182850f2fac017421382a60a1c039861b0c32084c18c818c8427069c0a9836f017a0a04658818d042617e41c681b0850f186c0d386790d0a07a41888d21036206ec05e8281215a05741dc8e7a848724a4884423da05208f41218e56845708ac1fe83f71de903662b880d8850b34bc4384281837602b40c1427b891217dc20c86ef211232f213ac5f70912172c2e488810b7509be12c85d684d316e487d425f8e5a289a12cc8a30096446a126cecb049a3b4a0e5cf4f03963d2a126c3f31d9109260209094848b3d5c7ad83fd1ebd090e1fb8e5c847b100c363422da2e61ea4157422b9e0a3c041f88efa840f0cec10342158bc204c43a7421385c209dc14b85170426085410e42278a46177a112c30f0ddd086602387e0841f3ce47b7823f1d5505ce0b98e4c841739347a583fb1e9d080e26686650a0d07fe22c84c683c705ec516419984d206620eec65b16d106661388198836f118484081b6800b0ce400282a683af179c2f8860f05ba1bca06ec0dd0d4215d2074c1d7163a03a435b810a83af02bc0b782e50035075622286590739073613f8311191d02ce1888127097602cc0eb8832838b105402083d28383124429186fd0a8a1ae43c485070c0a0b2c278835b0272172c887401b80362ae20dec01b151d06ee00d8ae88373006c39941b7803612020d8c01b15fd06b600d8a40834f006c53b419980362dea0c1c01b144505d600d8af482df006c587416180362c4a0aec01b15b5055e513872d1449052e34581c482031c04381802281eb006c5658ab905c22a92058c26d19423ea204ec2550f3100be00d803d005e015c071818102ea02745528acb14ee2904588814901ea006c37a91ef100a02c207ec01b0e462c4205ac1410de1027630c8039803605d40c0803d005e015c07180390582245432d8af514ee29045888ae90f2202d442785db151d00e600d8175030200bc01c8aa514ee29045888aff15d2198c3c8884f1f2e02d404e8a8e816b00f402b80e323de03f201cc01b0f7600e40c0805701c600f43ac84350dca0c640a0848b008a2eaa01cc05701c600f401c828a815302a445b403d830200f2054c65b10361d7c7c7409f8dee02a201ec10b007a015c071814b0a5e25240808491013e02d2080c52f0eb247fc1b491650062015c071803d026e16843468497029647dc05ac16f1639011649a80451f060ffc7b640458806430a01ec10b0036015c07187590b4201146068157024e186405a8143007a024c38c8198816b006c022860b00ae038c606812702ae1d642d083690a5e05d40ae810123fe1a3401886530aea47dc16c82d703820cbc06d8670808b015c0718045027602d2022c05701c6069c0d6860b0c321d642d0802f008a0da4297805701c6052c0a181011ce647fc3468031092e13648fb816f1fb2122c0b086451e8105860c18160834f015c07181a70bd214bc1b4860b006218dc3008b1c834f015c07181a7035b04c405ac227163a152c40e80b4834f006c30586190eb200bc02283690a5e) (ReplayFast.packedGroup 6 0x297c3938a6280df108411e8054803f439402a401987720152000c00100322c7400f80850d6e00640858001810a007c17c800106c201bc07f80b32239007e0538085003e0f1c037401f803e00040bf810a814f0584000801f02061c8c053406f80de03a602b80e2810b084c000405580aa021456040d782e211240e9409d96d21de2042c18502b9015602a815d00da0574076808515ba02743968ade813b02740a983970c36047a042c055010a057404e817b01d102ee2fc822480ab0154570409d80aa2b8437c815c80ab1c8c02a8ade810b06040ae405580221c9c56e403980721b2c0af40399f1a1b447c8402989da3b6a00ac54509e500463828039013a148c0148085063200542f386e320f21c2c32182310022156a00ac0850632186401487050072027430d91350d9206040a0813d017a005410a9025017605948728fd900aa296450680f31749015671d8e891cfe015419640bb8e0a00e404e80290c32005410a902501ea249c30d8181017a021409e8141226a1b243fd8e691c763a2c7448e7f0faa01543878e751d1e174434f8230802b00e4382809d226a021418b80e302f600a40c0801501760c640a740158e0a00e404e8085062e0c6430c861b030202f403f813d028200a40bd80150e3619dc6ee855d09720c8c1938647235641fc10580091e5e073c7db40158a461bf4812804521ca155c1f285790aee0052042c0850c8618643828039013a060430d80bd010a17e42f385f1030a00a4291817b226a03d40da871b01c60f941e682310c8a19a4110870b0d260c8c1938b1f1f6e03f409d8e7901f615340b340858e0a00e404e8185005205ec30d9135071a422437886ef0cea035c24383cd023a03dc875813521ca02143ff80e2810b12f424f800d23e2021207bc7050072027437786f10cea0474014838d01ae121c1e6861b211206140bd913501ea1ffc07191ab093e04a40a18647007e053c07b8fad0495059e1d88ab50da62b1a094c13b1fc24394042411d8c160b4207dc8f7147103de0948fb70395035e3828039013a1bc433a86ef21120e340c08185005205ec30d913501ea06d430c864b01ca038c24f91ab079a047406b822f01b609cc0b680f701f6079487240fb848a038c0b3813b010e093414780fb022a28c20b6c22f023d0476006813523e2059a06bc0f50c961c1401c809d0de219d430d913501ae06ac7f08de481af03d4325825300521c1401c809d0de219d41c68619079a1bbc0da91ab2112039424f818501c6196c0c0817b0c3644d40b3813b023a05b406d808702de2abc5a58bf701ae2f920b7c24d048a03dc14780fb022a2d220b3c23d010b07e40a740298e0a00e404e85230c3603d424485f7043e1e9c0da86190c26182c042838d0de21bbc441802904f502160c281b502f61c1436481410632108c139822f010a0f5433b88bc810b10841f78b411e5e173c0b380850ea241ec43088350372178c7c5870f1f1d059e72e8e5f1cb206dc71e41659da638fc2008ec8802b0f9c00980150ac9053e5578b9717622e144978b428073182c30982ef0072148c32185e704623b6c234411f94322b045368ad300422a1201cc03905fe184c30582dd1b263a7201cc0010c321a4401c411d941a29643b08a4c81eb03d408e85e70516000208ec70501ea0274309860b05dd041e49888fe81eb18ec30586190c2618dc31c8523036a186c31081070e36444c1e6811d023e03d438484dd030a0cdc7db80fc823f08f4291855b0a9203940da91350d921d6437386f1017a1fec07182dd063204f4557811f0faa0b4c5a1411f9cd638e446c8e66823b18dc08e87090169047631b852309ba0dea083c619020e072433b866904ea08c2083c6130c6e18e40da84210846400402880090cd2422445e907481fb05cc52940f7845603da07dcbe316622f5c6058021181103de7828ef707e63bf207ac6750df503b60c08a1881d3286405d8adf146e147437a85bd155e01b42a3814715a62b545428425202a1504341877914da1f0c2468a5310ba2a6c154814f01c502ee50c80bb0df22a1205dc1651582186430d817b226a03a492180ba81d32d5c5ed8c150d06304a05dc17b0b7a2abc17086310f961db46c08a3715ae035c10a80e2815f109412e409b87a2452c1e740739052169c0c984ad084e0f42021d0851e65006e37a8176803305fc000c00102de006400d871f02c1006e04d801a8033006404e401b803202740c18001008602bc037801902de006c38f8161071209ac0c6401b834e05bc00d807304ee06b41bc8147003e040c37a871f02c2210c0ba81bd1c52405200cc06f202e05840578001003205ba037c0af000205bc03781610176006638f810306ba00640c640bb8e3e0272037c06f00e6026e05d80ae80df038c0218001030601bc0d680e302de076c00d80e9037a026c0c640e982ea05bc081865f075206b2037c00102de060c02181ad03b601bc00d40af830e010e0bc8043034e0004083404382f2000458e80ed0362010c08f821101ea00040bc80e9015e060c6e680c30ad206f408e837104020d143e487cb0f3e1db41208d810366418c03940ed808605e4057800102de03dc0c780ec808705e4000804281eb00040bc80f50087010c08540f5800205bc0c182f700e603dc80b80e301ea023c0c781b081ef05e40008b1c81eb)))) (q (q (q (ReplayFast.packedGroup 6 0x2a7427882a901c502be0008547015e18e404140af88ea00042438241033608840a7817301ee02bc5628245804229c207bc00108ea0884243814f1512299421280f682e711d41108001090e053c0b1861b02e62a0c5448a930a821094122824d805e1cb4548424581c6413407e878c82e7000430d84750442121c0a780af15f22b1455986f5048a038c29f82a9022a20fc54f8a5702e61de4136830d01d61db4488888c848b00bc0e9c72d15ed053e5718ac3150e08fc80a825b0efa29bc3a3814f01fa038c01781d315d5090650d8a11015e287211fcae301962a1a078c64301e1068e21281a281cf0924073423d9dde0e647794237830200020becf691cb205f47ba4121926612ac2b6812100263f8a11ad1ab2226390c7d9418782a200720b6c9230841009e02a8f6f1d5639fc79c816d2072009a096d173080e07e2090c56f079210b201ec121007a1ab40938740824313b428f85290242061a01ed017045613ac276803d024e135409081870a461e2c6b38143060202ca090c121025908ce17a81ed055908ae00084ed024e13ac26b80ff0d5a06142c280ec84533d247a681a71c99089e07e846a834b0c040d240f78a361ce48cf80f6844b3d3c7a481791e9508862448000843f12b47e9421b8bfa3e2210aceb71d2e130c7564213851e3b42105c3992251081e370831a83ff3abc756817f1d6107a67558ead02f23ac20f2ce8903bb39fc0bc8e8283b70d7c64e41d997f21c7c5fd4099956a2c140648aa080a70384029809883af00a402e41d38c36073e3968aec8397072c0e7823704663baa0e7ce93046a3a620e5cee51de208fc74a41c59de63d642618f62837706ec7be41c3891206d20cdc18500010566377819b020e21fc40a412b95de29f45148a95123a2c62089cb1515d6289458091d714f1044637886ef0386192a02bc35506a6283a003d0591e39000e000854501c6001c56680030002151c568871f0c322b3a001c0010a8a038c0e2800300ad03de056843a80af2b0c02b8a170a3600042a280e30a8e2b4456284250a9228d437b814901ee2b1c29d876b01da186c44840f78002151c0768057142e146c56686850c3629ac056800115321514071854715a21a542a48a35158a056489b81db0ed62a0c556812b14a1015e000854501d1001e0e280038002152451a854501c6000c5638007022a2ab4182829f00222b3c0008549146a15140718007022a2ab40018ac7111e054c07b80a5017a0f6c3b58f9700ae1ec207bc001158a2b0c212800700222b3c28e8549146a151c56883810dee05242a280e30a6203dc1ed876b1f2e21643e28871097e1c4423085571d0d03de56180010a9228d42a280e3000e0454556830500062b1c27584f5015a29ac90381d701e3183c17740578aae056a003c011159e0d5428e800100062b1c2a48a350a8e2b441c0853109ea355c88a877901d621446f98594800700042a280e3091e152451a8149158a151c568853100222b3c00180071aae1de43bd86870e8a07fa003c011159e00042ab854501c6127402b8a17091e151c56886f70a9228d40a48ac50a6213dc0868115155a0c1400387790ef61e043b686870e8a11fc68683db039e131456180eb014a1a4c0a18fc902d61bba003c0010a9228d42a280e3022a2ab4182810d0006155c02b8a170a2e123c2a38ad10dee0524562853110e21ec422d838b09d2230c3ba815b1b02224407b8a988007004456780010aae1514071849d00ae285c28b848f0d92151c56886f70a9228d40a48ac50a62221c0e580030226044408a87c309d22ab43bc8775060a21c46868d811eb6031c0788006800700045628425158600442ab8ac70a8a038c2a38ad10a9228d429881cb021a04545568305039e3dd400182d90d2646ac350913701de117c54141cf8702119423184c30509072e24783811aae3444781877b0d2604dc3a286ef098e17dc07e41c9827a22c20e2c057142d070e32788e4837b196c330865d1532059c56741bb83b23e420dcc041013506de04189428367010401983ce83633df47c381771ee100ce28f803280e7151403991b2835b0fbc1ee4055880201520d5c47700a9069e1ff805483330ff402a418d87f601520c1c3f900a905fe1fb805482fb0fd402a417987e601520bbc3f100a901de03b8f78808716d4021415b84c6056a0bac33d040d05ce1b9911482df14141d0410b8a4e042a0b6c05b04d10016195800482d716740e24167844e00020b2c4c10001058689a8000802f147400b412b8a8604aa0afcc3d0e3e30e20aec15d18b61cb462e415d8e4e1c8c62c41559ce2436c02240758b3a24ca039c51f0a8a0f2c248911b0b9e12d47f1800900e500be01789270a9601d42ad863d0d4a1bbc09b83c70fce1a94373854b049e048c6d14075805e249c2a586a509da1d04269807502fa3e8a017c2f3005d053e23884e108d900be1148187078e08a40174129a116124443e41238d3e196203bcf0709863e3a026c5ab009a3f64202800120b2156c001c5d300ee000a08fc491219a141a08ec8b51485042e3378894808b011421180548207146c21e815481ff148c00040fd87b2015207bc66d005205ac22f40f58182038a079c1c3032d03b60768b19162a1c9c56740ed81da2c5c3918acc81db1c7c3968ad08167048c5e68b9d0e462f2a053ca51010b) (ReplayFast.packedGroup 6 0x70e2a48000832b121c000418f8ab600020c2c559000106062ab800082f7148400041719e920154726416f82e200020b4c0ad142d007e20f801e82cf0e4429541659c9a060c7a5412f83ee3f3403740d18932017201ec491032e0e74903903d02021814265403181a2000401e8031024e448c12c85931145034609387650062000406881411116136435d8185202e22140b440e79ee23df40bc8f8c81a3059401e8559030a08dc0188765024e059c073830102de190c80b80d11fc61aec09791c101650346068801e82df0b3465440e78a8a049c0a1816f02f6017400f84fd09fe039a0bdcfd9112e3f8a0b7c127202e00f401888850eca102c26c86bb02d308c40764167830a405c018876502cd05960c28237202e00c43b281651ace059e0b380ec82cb405c01e8031110a1d9409381430602190c2a2800902ca061400f83e3046202ca0b2c625079d00f6093819b000215140c08171002a075c2ad86bb233a14841158fe3007a00246b3809b0089054e7af817f1eb1035e7ac8ecb1efa3de414986db154d00c600090170eca049c2a281530062422c8d981850d661aec7ec8fe30012035c0a1810504623c946b681f90165035e2488545024e422c28f82f711ea04f406b80328063054c3b2812702ca0bdc180916523fe41e401884d90326007a018c68b23fe45942a2803109ae125c2c440319fc6004c29186fd0a8a00c419484cb0c4a10b20b2c153202e1d940938143030206147398165003e01147ec855905b21aec7f18d6705460a9467a81f906620ccc265816f016505960b2864303ad05967ec85c505b21acc118866682a7054c09381411116136435d86b30461054e0938141111613648918765029f16847e540bb956a2a5c0e38abc8037006c0cd8ac28037006c54e80bb0e461c9c0a740bb80362a740008aef017616f41c78aeb02ca073a05dcaef046e02ea00dc01b046e286a00dc19b1586054c00d8ae50e4e023c11c8aef01c6405c558401b82a6066c561872d15da1c9c577801b031e2ac20a9caeb02a60044576415395d6054c577819b22dd054e00085bd030202ee5588a1b0037053451c81630002006c0728aec8037066c561814d00021be45438a390dea1cb4575802f01c60aa454e801b0176295200dc14d1472000437c8a8706fa066c0a982b302d20cbc00d416983362b0c0a68a3900021be454385471fba18843138ae304b629bc3968aeb0c2e0b42088c5f904ce121c086c0d3022102ae05b800101560b941b785450e5a18940868b1915da1be443584ae821b00042a28625016e0e5c0c080ab05ca0dbc0e181b502f606542648aef148e2bec31c892b095e15043b58a6304a6425c7cb816910a60434061862d049607067ec8586832b00040da81c1032a058c51e8239146102ae0008abf0e5a2af442181b5015605ec51940b7833629ac53c81e3033602dc0718a790002148c535854502f6156c516872702c629f205bc0b7033629aa05bca79016e078e3968a7a829b05ec00040b783c6299c53c83630002148c393868514fa29cc30586b7029a29a405b8a2c83c729e400082e70302090c534869704ee35c40f14243941e29e43968727011e29ec53e818f14e5068e00081a30483058c0bd80fa834713240cd81a314d507760ee8091015a058c264819b047f068c50b41dd8122058c264819b1586068e3938173843a0586391819e812302f431c816115c60244324824b03c22952048c2210c8e090c048817282c3066c0b18475047e10940b08a2903462b420b9c17303ba3a120b9c4671d0205e4748416182c6066c11f842508ea058450b88910a3605ca0b0c163033608fc21282410e461c9c0b0424188ea068e28d81a2847f2bec113cac50e461c9c57c801115ed087630d80111281032e55980cb1501074e548839315ed067e5768a27015a29ea0b1c0ab015f1be400040ab80020604041c19b0002151c243822108ea02bc3108fdd0e2a020c191832f06da006c0558163033e1ec4562877d0e8e087411f419f82c600042a380af0c421c540418fdd0646121c0cd832f06da006c055861b044211d40e98af9202a1df43a3821d01c6185c0cf41d382c600042a380af0c421c540418fdd090e066c197836d0036088423a81d3156640543be8747043a038c017872d1575074e00085470e2a020c7ee8323090e066c197836d003602ac1108475044e074c11fc0e30d9a1abc1ce41d3907e1df43a3821d03a5089e00080c50945087629f80cb084a089a0b1c0010a8e02bc310871501063f74191848703360cbc1b6801b0156186c0a48163044228445418a891526146c2a084250dea08fc417892b01d602944078fe9043a1de43e1848d0e5a2a440178f2901c6123c545421d82c6087211fc76b1f2e0876126904c8157066c000848708ea03dc0558a111512237428d8425034743040b9c7710fda10ea07bc7b120662242055c0f710c628745078a15202a0e1c05582e502c3289c0088a2481ef088423a80f7048a15040658425202a1a0c3be8a7b0e8e11ac07e80e3005e1cb453c40f78002088423a85230c1600c435a802101c629c4534811501fa032c0d1401b82922b8c5618a87143608fc5589015068e1de47cb8a550eda1f2407b8fcf14de08741cd8a9d00360b940a7caed02c22baa07bcac30c3609b457686f507b6029430b8fa90c1e)) (q (ReplayFast.packedGroup 6 0x38425e8f3900be04643b4879512a6435477c84bd1e4e3d9a073cef905660adc06f8f3881af374c09d8ec9026a3be40a08f571b9e001425e8015030a1034018802321a6132c79c90d71ee502c641a8cd6814302847b4822111423d9c09d8ec9026a3be40a08f57000a12f401880df1e4e3ce2050c475002901fe0178a510022012614e8a60807f058c515400584ee024c044808d026a050409d8237029a066c04d807f000a00fc37780a1003a467405880490177191c11240498de21bbc3548049041a004411580bb03aa02f40f240bb84a606a401780a5111a10ac07d84c9018621c43bc876d02c22242058c0110de208ac09181131b45028609a80b0807f17e4002c07f0c86001403f813b0126023404d81130062022409a8141046e053405086fd0c3602f406b80bf048200fc05d8fe323fe02a201fc61b045613642c385d10c8e00fa06bc61b017a08ac10e80f304ce477c01f81bf03810286002807f0276024c046809b022605040cd868b01421cec7b086471ea60e6456640bb830a024c044808d0176008c0c384ca804713f401140bb8932008a050c13b0126023404d80050112050405040b18932008c00040a182261a2c05080b11eda3d5c36d8f7081631a2c06b80e702f21b647af40a185063f8a002c01b0112023407c801d028204ec002807f030a024c04d8113006204d411b814d045602ec3218647016202f44a080f31486250405e847502c602840488e64814305440508507091a027e5808af7013e2c5a079c0db023a399205dc01b00fe04ec049808d0136044c0188089026a050411b814d0336190c32380b1017a02ec0b180bf0992068c069c0ad047d02fe74486dd1cf902ee05e8a3d01f6006600c8e7e8163185c11181a106be02c418f82a7048e21ea03fc09301e5015e136804c80a3289412f8a16804708ac8ce80be802b008c0cd8237045606d4028813501a619140c78245002a075c28485cf00fe00bc0ea86f10cb6006c05d80570e0e215408087491ac22244093c7230991040650b8723145102ee5138acf14f60084549826714c101fe0698051026a00540ef813b00fe044c0da80230336053c156810100a204ec06981df004606d403f8113026a00540a782ad033608dc05d901701d9034e028813501a643540eb40bb824e055c39d80bb0ac2158a093cacd142e0d3c5564101954e2aa43968a9881a7014401181270202024c09a81b503360054069814b09e202ca0a5c1b500a204ec03f81130046049c09a8015029e0404049819b0c2e1694156814b015e3edc7a28f151e2629320a5c1b50336014401181270202024c05941278de216840864113892209e2080c05101e704d41158889031d01fe028822b0082168c11c818e80a3014403f816f053501fe03f80510b4606d40118237045603cc20382450bf605bc0c7802909a60a248b98fcb055a28345308a4d038e2962026c1fb009a07f2079c06f00fe01440da8023033608ac0b7818f048a0a248b98143024e03345308a5f0e5a2942066c1f903fa099c7e6407f80a2008c115824502de063c81282890bee220c26886ee80a3008c0cd80450c8a01442fb85f9045201fc1cc8a5080ff3d6c7ab81a71c9d0146022816f0c6e19142cc81b5033608dc02885fb006208a407681391022183c0b38fcb052e01fc56681bd158d01fe05b819b01da1c340ab825501562a42028c22b008a091431b86450b3206d40a6819b046e03b4408860f00a1008e0a6819b046e08ac0a08137036a0a6414582a10046166432285fb04de044c1ce80ed00a3059c7db80bd1cf225040cf80fb0e5a03da011c141026e0a64145822b008a01bc2d183e10202008c901819720c203ca011c141026e0a6414580450b46040403782a1036a04f40a6819b046e08ac011830d05ee434c06680bd20ee187c3ae807f00a21814303821f049a408c1ea8f2f04a209cc06940cd84560e741af8497051a09fc26b8dc9049a08b2011c14105320a8409b828b036a04f40a6819b046e008c18080cd073a044e14680ec819b01142d181b520ee253412683d51e5e052c0b38113019a232439680f71469044e0898aa6829706d483b86bf0029008e0a0813705320a2c02285a302020a840da819b046e08ac18d814b073a008c05e836b0c0e01fc1638014854306d40cd802f063224fa14ec72314c50a660a0829902de011414dc22b048a409214cc1b5026e0504115859902de005412290250dc63f2c2f2830d0e760a5e7c38e61034e3dc2146c22b206d0a2e44c8d548513012c7f64287845612b2142cf8b1f0a05fc7bd42838b9e3f1405442819eb23d6c0bb8f5683333d2c7a681771e9103460688f691ece05fc7b640d181a23dd40bc8f8281a305dc0cc8f7880030344000411182220002120c241000106e60dc800084f7448c00041d783ae0002003c0070001017602e8000806700cc00041b38366000213ccf29000101ce039800084ef1fe400042759f920002138c595000109be326800084d709e400040298052000204dc09b000109a61378000802b005400042638f1e00020dac1b5000109862ec8000818b031400041398272000212ec6d50001096e78e800084b30a74000424f917a0002036c06d000103960728000849b446c00042458c4a0002121c6c5000108e682c80008457151400041e38a3e00020e7c5470001) (ReplayFast.packedGroup 6 0x1e5c84541238922002401981c907a100be03f80010336004413b802f021a09ec09b8119127d01fe0088277005e043403f827d0212066c49f407f821a0484000801f00fe04dc478407f833604340908001003e08dc008802f006201fc37786f102861aa47f18d67054a033449f407f8632066c03f41218c86005208cc5f90dde0fb400f8fe903f207f413381d080f3043400a90250c86191c03c4111833603b2086c2210029041e05f8a5e81cf169c11088150326182c7e5404f9d1a1b5c744404795a21cb458c4039809e01bc02283eb03361b2411b803901c643d408380470b963f148ff81390c36098417b80e71d1e1324393800281cf1b24060404f80de43cc02283eb033645cc36480a9025a43d42d3810f020e09242d482830b9647fc0a6861b04c2192c1b1804f001a13ec47c827280d7039c02f819b044d01a63938ac4802f066c0208141002e05ac41486f0802f050405a806b04ee038c1228041026a0f2422881110a5a02546ba83b300d2005c0e282d90bba000a00bc141022204ec01482710cd6196c1228451093a08dc13b80e3038614c4008817b04b61b7c08681ff04a6000c08c88c102b6219c591829f100e2c6428e870710aa215c3a4874b1a1a0e6c147801716b50466008872311920d041428bbd01fa11847ba4111848a070c008817b04b617e408880db03fe23244608723000501ae035800107cd0406249864f04e102d602084110fc20f4433d80b481f324ec52240e780be2bea002c0051eb901566458e1100aa373a070c3991589037e2d3827d07a2002c004871d08660a1a04dc5cf2356037c7f180090135037e090873c81af05740af8c3a80cf019c74340cf82a63d6a063ce4703063c82058ce871cfe05dc74140a185a204e204bc54101fa3f7c3d1408b9cc63e3c0c68f7e8047008c7ac407982e23d3a033ce8302fe3a22031d005079a10441e7856d00f201ba02fc1ab003501760a68d4680b700ac030803b1dc2010c036817b031e070c11586450c6e18646a380e300ba017c7ba8f3b1e963dec20d8ead00b6057484e406182f6115c27b818e80bf05dc07e817b0056050409a813b0502086c76785c30d82036435e8ed70bfe195425981b1046612841498c1a80bb00ac0718f67008601b40bd818f0c3a13dc32286370c3209d401d8ee102f6063c27b82750386351c12580fd03363d24107815d03b2425a021c2450bf2187427b8275006f08dc8644035805204ec13c402b82fa00ac72981771cad00ae0be8183034e3d9a011cf5f02f23d5a002c89f042500060118043000200dc0118135000a018c01880df1e75000602f8037004604d4002806304f601040a0813b00023afc03387b910520ab43ec8f108003017c09a80050046018c02e84970a0213fc26c827b02d600040208141027612f4067806901be33641678095003a0acc8688209012e3814156802a805b0a44553402b80563c1c7698f2d00c203840c480350a2900ae0158ebd1daa0a44016402b8b66022c76f8f0b006a00aa045c06101cd017e09a80050046018c02f8037026a00140a0803101be3cda033c135000a008c031805f8826075a01bc0050046018c09a8141027600dc02f8f5880c7010403584090129017e020822b097a017c04a806700d605ac4148eff1d963de48388f7c80bf102421b8eff07763b2a01bc0230082001409a814102760f5c13d816b006e010c77983d704f6066c01887b91052208c15686f103cd00de2df8063000a12f401b82b700be06b40188a4e80bf0adc8c14037804604d41eb827b028204ec01b80438826005201bc16b1ebe06e40bf81951eb5008e09a814101420054011805f006e010c03185bf02f2022c15b86431ebd022e78386490c7a3bbc11e813f1e11010e01b8141026a03e4011805f0202005404582b71a8234fc0218efe811700dc0a0813501f2008c02f8101002a36f46dd80431eb100de02f8023002a028409a8141027612f420684170002022c04b80371dfe0adc7ac40378316018c2df81ad0fbe1f9441a8037056e458c78340379d8e3bcc01b80e10475017e00a80f9014204d40a084bd1dd23cdc02f840d082e3cec79f85b300c2163c36e81ad0fca02c202fc0f90046050479b81351dd20aec7a18d7b1af2005405080431e7605e43218f3e8087061402f4023802a061407c80a1000a04d40a0813b029a12f40218d791d7e3ba479b8d7b01c2031c018814f1e7e05e436e8f3b0046132c7fc40c7881a105c79d8f3f0b66018406b4043802a04d425e8043018e103477f80630b7e460c0d640c7802a04d40218d3f02823bcc6a0818501f20284002814d0062053c78381790dba2e4477f86ef00bf008c26540438316005407c80a10276044c0028141029a066c25e805f029600c402180e1024604643b48795029e2acc7d68151018e28ca0a8cea91e663ac20a7c6490c7a3eb41258ea31501010e7638043032a192442d83991d81010e769858f0dba010a0a5c05f031600540508135028204ec25e840d082e0004045809702463b1c7658ed30b7e06b48498f32824700dc29e4101a1320adc15c8f0c81f30054002813501be088401840e781c2035e84181ac8143001409a8141027612f47ab8ef91d92038407380f901be00c406b8f67014201847b781190b6e1d9c3f181ac81f304d400281411eae039c09d8ec91df2))) (q (q (ReplayFast.packedGroup 6 0x81c73985a708960f440a680251e5e003410a80770882004c0c6862a8027062472b8ecb1d06014c77f400b828200140ca86f1001601048dd400b800a000473880230022038c07481950302066c0a6813b001602340448013002a089400c81e5017a01740f480590002477c06e862d1bed006600886c9032a11d405280170422185c446808104f21254277801d0146030c06d822f04ae1eac3df82f1003628d45628425012d005e00d816914d500561368267017a079407b80fa802700140008e7101d206541cc822504da099c05e80db03ca07a412081271191002e0028647000a00040748e710336053431c8fad03d2065436481350302422437886ef044a16840058fb71456477c0ee8a6b012205cc264400b80020044071839d01e203142e888491456232446080cb0e4604540e58a82800b0004002800b002e050400980d105b61bba009c0050016005c0098001081e02c40a082810086179c2fc813b029a03a43d680150bf23eb42f88117149a021c14786370c1e3b3c050806a802b0d7c0e6839c80170014008819b001617e400c806d002a091200cc005001600040cd90db005617e4008806303c6098c12d8014801700140088001033601bc02291ab04ba1c74377824506320052002c19b000200140a081370016436c02283e704ba0f9438e80090c32470c1278483241a02ca005c005028200ac037800b039e01b40c781e32009002e002814100de00ac00080e30016401403580328017066c01840058336001400c800b00021d541f383e521b639c472180090ada015c0fc814307a604143a9400b801600ba018c61901d900be00c803100de0104017800101d23fa420883d10b4e185c65c894120ba033c02f84a88063191400285eb0032000401b87b91fd201b40cb803504221d4c08280310ce500d600c8037006a3fa201bc019005e00142f58037007a3cac7a68217007602da01ec165007602dc10b80c6807718dc30d861d204a0e740768075020204e201bc02f0032001400080e303de07b43ab816b00da04d409d803100ca110410b80358c3a02da017c019000a004c01a806703da43140f7802e806b3a1c74181831c7500be00c80050002038c00981f303ea1d5c0b5806d026a04ec01881eb1d050066002800100260554068802b050207bc0f681e10162066400980d100323cac10b8f751e7a18dc1058f8480330664030805f01c10016002800b00be295a005c61900da03b2002c005001600048d590ab1fee297a005c00101c60014005861900da02ca005c14d001601bc09d8018801700043f090a90016002412485c30b8e1704322800d0272243c06a80371d5d001600080e302aa034401581350276086c2e185ff0b3e166c6a88f2b000a293200cc0290365004e00c801308a60342016c135027605040dd8441055a02a401681c4803300bc01d8013006a426c02d802f007600d4009800101d202e404a819b017a038c00c813b007a017c07e8f74807b07c42f581ed0076426c140839d03b612a201ac02f007a1d5c01a403d8026115402d40379182441408e4033827a04dc10d803182020992017c01308a600aa00cc013000203a4017861d0062091403785f9003100c601b8017006100be05c802f016a00ec04a80318bf20342017c02b043201ba00cc06d0022066c00ac0490005004e00080e90f0a0004074861d01720f9a000c22b048a08dc009810d204a066c019816f029a00bc00d80b7000202bc0418a2f146a00845054001833600bc01980b70036000406988728003043401980bd09220004009802f006208ac00a803d211604a409b80be800304340178013204a05340b78033148602f44a0863902c6005400080188067078c0b78491002604347f4802f006208ac0ba803304e209a4098856d09aa422c0a28fe3013602e4194880e806708ac24881e302ea05bc7f48e730b4e00cc225800b101e0ca419582cb01be047c10180728003004c0868491005e00c4115803d0d0a0434009800103363fa401780310456422c8878129026e0334059401980260434739800109223fa4017803104560ed400c803d2116443c0948137019a037c39f8bcc807b39cc019800b03c637242bb842d0abd0066009802f03220b2430040158922078c0869198802700bc086822b007a005423a81950242004c37e80ff0c3608dc0a680bd0002007c02a8fd900f201fc1298019043a03cc31c824b00e23f94283848d0036027c521401980f2004c0868015032a08dc30d80bd033600f40178031003602dc0558a17158e02b400c407f800201fc00a40ab8e4e02ac5144079802600040a6819b0c3600540ca803d015e058c7e1807880ff065401e8078802704340908001003e015400a8195005e00c40c2807f033a173c2658fe3002647d203fc0150c72066c017813901d900f6089810503c61244259802f021a00c4115803d0252160432785c303221afa01ec1e3092212cc089802f021a00c4115807f007a000437e819100aa141c098820523ed01fe089827b0266007a01ec113020a00bc0f184910966120c0868031045644247f18055008a004c092880b032a051483286cf099500be0868277002201fc0f1869b09220004091802f09661f5c00f80550cd61bbc354803c8247004413b822b0be204a42c08268805f043413b807f024608ac0178fe30d52) (ReplayFast.packedGroup 5 0x7e391801d80122982008c00914c20044002806d0442007400f872d162e15ac014813b1a9d007e391801d8336005200bc71f159900460cd8011002b000c1224011800a05340368009000203a40cd80ed01de0b7c18280f9002a02640088a2916321e4c55540118e46032455440098c320022005c0050442024c26d4009800a066c11082610006004430d80b701ca0004074801b017a0024342830300161d4c00b801d084243cc04281f702da094c13382df06ea12ba00ec0ad012605040834017800a006c30d800101d2002400880b7033608840728303015a002c2fd85e9076e00a4118866f04e203ac081842514ad002e0028221005209e4085813b0ae608c2004c0050336088413080030a62004430d80b701ca00040748009001601a457d400b817a006c00587270991002e00587271451002e21281470a361ce43b58727160a330429d40098036004410e8a2515ee2c5c580892b028e1bdc0d74005800a190c000800501d2065423a800900161d5438e83e72356097403e80b90026066c0a680170036290c0768b1703a6087411a80f51d1d005e8d58e71002e398c3688e5c802f01f488991ab0eaa009c7c78eb10d2e1a5455f82351181004e00080e280170004071800b0012000400280e9002600740cd81410046005c56683990175005e0ca801f01fa035c30d80bd03ca13243938016803f1b747bc401d8026002c0048001000a06540208fe907a2169c06c802c8027002c00281950fb6004c0a6800502c6002c0cd814100460e6451a4013802602ec0024013800a058c0e7814d001600240ca800100823fa41e885a7027605040098641036e04e2009c2ad1d823c547a9811b052a2d62005c14d000a065400f8fe90012004c045800b0002038c00e86950d2e009406081631465009647d830101b63fd412188c0803b065400d800108ea290c0b180f5162e23ec0e94013803e0024000800501d206540058013089602f40d289428027000400280e3003e002407481950336004c0b18a43146a28ec07e8e8301f6186c38940139fd20364360893311f60c046358142801700140048a2b0336058c0534009800200140ca80110016002437786f12356007c73985a702860f440a6819b02320034271893e8013002c00080e305be0c4418c83050012007c12e814d0025006600a8115127900565568abd0e462afa009ca2b149e29340648a6280130c1418c8311062e002c000800501c6065438e80130dce00241e8830b029a00fa004c6e71fd20c6418886c90012012c853801500323df47908ecb1e7616341d7807a80333b347918f81052a293200ac31901fa295a009c71d1fd2)) (q (ReplayFast.packedGroup 4 0x66c56785fb0442024c022800b063205340268057148a099c53d8a93001e2be200ac005002217ec1108093008a002c00481cf00da09648b98015162a0c6427180cc802b0024002806d002217ec1108093008a073c12c9173160600040748a270016023c554830d124500460048a61002a1c8c00b814d002a0044004800101d20014110819b003220fc00e8a29157e22ac07685f7060a3484844865b02b613246b0401d8a7e214c41f801d015e1cb4459401d815e138c0654019829a28aa00bc14d145614fc0a487810dea004400d800101d2001400b8a29143a211400e4017800a088401480150ef21db4008801b0012066c39c882f01d6005c00c801d160a29f40f184b701da196c335844302b62aac1d48a94803b073c12c8a5880332bec57881cf04b1005e29f81490ef21db43c08005091e1cb46c088a900322bdc54f83110cb6348200ac0110036000407480050336285c0018147002a2b440a68259146a2b1c29f848f002e1e044548ac4802f28d405787b0802b00140cd80030002002411080170bee053412c8ac7002a0c140ac8d2080330d5428c8b68802b28d41c0870d155a006443740118336005400e8011000a05340368009000203a40cd8349003e28a4523851d06e603b42fb83111a42422432d809d148e20f4455845f0031) (q (ReplayFast.packedGroup 3 0x66c00080e90012004404985fb008a000c003800b003600340e780af04b245cc00780b7017a005400b8acd144a00845484017800a088402280010072039c0274015816e02b4028400f815e00142fd8093044209ac136812e801b00240088003000e0442005c0090022000c003819b00da011c58b4007800a17ec1108093008a002c0008109063205343779089009a015c40a825304ce065c2d380e9021e04ac0a184e3001a001a001c00f000a00442fd822101260114005800101d2066c00a8319009a015c12982670e462a0c50b800314d6091410089210035005638680090221003e00880090336005458c80ed000a) (ReplayFast.packedGroup 0 0x980050442)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30160 : (runProg 6 (evenMask 217) (s30160,get4 s30160 0) p30160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h64 h72 h76 h80 h103 h108 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z4727,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5543 u103 103),Z1834,Z1834⟩,⟨(R Z2705 u54 54),(R (R Z6604 u44 44) u108 108),(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z3998 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1292 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5990,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2989,Z6997,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z498 76),(R Z4265 u20 20),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1447 76),(R (R Z4886 u8 8) u72 72),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2324 109),Z6148,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7364,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4527,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1569 29),(R Z5340 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2516 113),Z6434,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,Z7784,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1127,(R (R Z4762 u8 8) u72 72),Z1127,Z1127⟩,⟨(R Z1869 u108 108),Z5653,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R (R Z6647 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,(R (R Z4831 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨Z3029,Z7092,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z545 76),Z4316,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1483 29),(R Z5079 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),Z6218,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3267 64),(R (R Z7532 u44 44) u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z920,Z4556,Z920,Z920⟩,⟨(R u80 Z1646 80),(R Z5372 u20 20),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6472,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1169,(R (R Z4779 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u118 Z1953 118),Z5744,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u120 Z2876 120),Z6766,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4047 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1382,(R (R Z4849 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2206,(R (R Z6075 u44 44) u108 108),Z2206,Z2206⟩,⟨Z3048,(R (R Z7231 u44 44) u108 108),Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4390 u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5193 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2397 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3325,(R (R Z7614 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z970,Z4612,Z970,Z970⟩,⟨Z1736,(R Z5402 u20 20),Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6512,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3889,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1229,(R (R (R Z4797 u8 8) u20 20) u72 72),Z1229,Z1229⟩,⟨Z1987,Z5867,Z1987,Z1987⟩,⟨Z2962,(R (R Z6866 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u1 Z408 1),Z4207,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R (R Z4867 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6120,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3082,Z7314,Z3082,Z3082⟩⟩,⟨⟨Z722,Z4470,Z722,Z722⟩,⟨(R u93 Z1532 93),Z5302,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2492 49),Z6386,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R (R Z7715 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z1025,Z4671,Z1025,Z1025⟩,⟨Z1800,(R Z5465 u103 103),Z1800,Z1800⟩,⟨(R Z2652 u20 20),Z6562,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z4732,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5587,Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6618,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4006 u8 8) u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1307,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1307,Z1307⟩,⟨(R u120 Z2073 120),Z5998,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2994,(R (R Z7016 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z504,(R Z4280 u20 20),Z504,Z504⟩,⟨(R u76 Z1451 76),(R (R Z4891 u8 8) u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2329,Z6162,Z2329,Z2329⟩,⟨(R u118 Z3202 118),(R (R Z7379 u44 44) u108 108),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4535,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5349 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),Z6442,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R (R Z7801 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 Z1134 118),(R (R Z4767 u8 8) u72 72),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u109 Z1906 109),Z5660,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2817 120),Z6662,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z256,(R (R Z4026 u8 8) u72 72),Z256,Z256⟩,⟨Z1355,(R (R Z4836 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2170,Z6054,Z2170,Z2170⟩,⟨Z3033,(R (R Z7121 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨Z550,Z4347,Z550,Z550⟩,⟨(R u93 Z1487 93),Z5108,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z6238,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3274 64),Z7537,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z924,Z4568,Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5376 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z6486,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,(R (R (R Z4784 u8 8) u20 20) u72 72),Z1196,Z1196⟩,⟨(R u118 Z1962 118),Z5751,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u120 Z2885 120),Z6809,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z317,Z4136,Z317,Z317⟩,⟨Z1393,(R (R Z4853 u8 8) u72 72),Z1393,Z1393⟩,⟨(R Z2212 u44 44),Z6080,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3052,(R (R Z7250 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4411,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),Z5222,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z6280,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3337,(R (R Z7645 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z983,(R Z4623 u103 103),Z983,Z983⟩,⟨Z1755,(R Z5411 u20 20),Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z6534,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3982 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u120 Z1236 120),(R (R Z4801 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1998,Z5899,Z1998,Z1998⟩,⟨Z2973,(R (R Z6910 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨Z455,Z4219,Z455,Z455⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4871 u8 8) u72 72),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2312 45),Z6127,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3100 u128 128),(R (R Z7325 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4494,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5314 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2498 49),Z6404,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3428,(R (R Z7741 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨Z1029,Z4684,Z1029,Z1029⟩,⟨(R Z1814 u103 103),Z5523,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2660 120),(R (R Z6574 u44 44) u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z4754 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1856,Z5606,Z1856,Z1856⟩,⟨(R u118 Z2770 118),(R (R Z6630 u44 44) u108 108),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z183,(R (R Z4011 u8 8) u72 72),Z183,Z183⟩,⟨Z1322,(R (R Z4823 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z6008,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2998,Z7023,Z2998,Z2998⟩⟩,⟨⟨Z525,(R Z4302 u20 20),Z525,Z525⟩,⟨(R u76 Z1455 76),(R (R Z4896 u8 8) u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2333 45),Z6182,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,(R (R Z7494 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4544,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5360 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6456,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,(R (R Z7830 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1149,(R (R Z4771 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1925,Z5705,Z1925,Z1925⟩,⟨Z2828,Z6692,Z2828,Z2828⟩⟩,⟨⟨Z281,(R (R Z4032 u8 8) u72 72),Z281,Z281⟩,⟨Z1359,(R (R Z4840 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2182,Z6059,Z2182,Z2182⟩,⟨Z3038,(R (R Z7152 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4367,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1491 93),Z5115,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6248,Z2382,Z2382⟩,⟨(R u64 Z3283 64),(R (R Z7549 u44 44) u108 108),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z934,Z4584,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5381 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6497,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1200,Z1200⟩,⟨(R u118 Z1967 118),Z5780,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2927 113),Z6840,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z340,Z4180,Z340,Z340⟩,⟨Z1406,(R (R Z4858 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2235,Z6092,Z2235,Z2235⟩,⟨(R u64 Z3057 64),Z7269,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4432,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5228,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2433 u103 103),Z6354,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3353,(R (R Z7669 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z988,(R Z4643 u103 103),Z988,Z988⟩,⟨Z1761,Z5419,Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R (R Z6543 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z3987 u8 8) u20 20) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u120 Z1245 120),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2002,Z5958,Z2002,Z2002⟩,⟨Z2979,Z6950,Z2979,Z2979⟩⟩,⟨⟨Z477,Z4230,Z477,Z477⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z4876 u8 8) u72 72) u103 103),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2316 109),Z6134,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7339,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4512,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1555 29),(R Z5320 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6414,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,(R (R Z7751 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z1035,Z4702,Z1035,Z1035⟩,⟨Z1819,Z5527,Z1819,Z1819⟩,⟨(R u120 Z2665 120),Z6580,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1116,(R (R Z4758 u8 8) u72 72),Z1116,Z1116⟩,⟨(R Z1865 u108 108),Z5618,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 (R u118 Z2774 118) 120),(R (R Z6640 u44 44) u108 108),(R u120 (R u118 Z2774 118) 120),(R u120 (R u118 Z2774 118) 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4015 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,(R (R Z4827 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z6024,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,Z7064,Z3018,Z3018⟩⟩,⟨⟨(R Z536 u12 12),(R Z4308 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1459 76),(R (R Z4903 u8 8) u72 72),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2337 45),Z6200,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3260 u128 128),Z7513,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z883,Z4550,Z883,Z883⟩,⟨(R u64 Z1624 64),(R (R Z5365 u20 20) u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6464,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1160,(R (R Z4775 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1947 u54 54),(R Z5729 u103 103),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u120 (R u118 Z2869 118) 120),Z6714,(R u120 (R u118 Z2869 118) 120),(R u120 (R u118 Z2869 118) 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4042 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1369,(R (R Z4844 u8 8) u72 72),Z1369,Z1369⟩,⟨(R Z2186 u108 108),Z6066,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3044,(R (R Z7181 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z599 76),Z4379,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1495 93),Z5148,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z6260,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R (R Z7590 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z960 u20 20),Z4595,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1723,(R Z5388 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6502,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z4792 u8 8) u20 20) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1978,(R Z5835 u103 103),Z1978,Z1978⟩,⟨Z2942,(R (R Z6856 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4190 u20 20),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1410,(R (R Z4862 u8 8) u72 72),Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z6106,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3065 64),Z7309,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4450,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5244,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2476 80),Z6368,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3373,(R (R Z7698 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z1019,Z4655,Z1019,Z1019⟩,⟨Z1770,Z5432,Z1770,Z1770⟩,⟨Z2642,Z6554,Z2642,Z2642⟩,Z3639⟩⟩,⟨⟨⟨Z139,(R (R Z3992 u8 8) u72 72),Z139,Z139⟩,⟨(R u29 Z1266 29),(R (R Z4810 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2032,Z5978,Z2032,Z2032⟩,⟨Z2985,(R (R Z6975 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z488 76),Z4243,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1443,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1443,Z1443⟩,⟨(R u109 Z2320 109),(R (R Z6142 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7355 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4522 u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5332 u20 20) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,(R (R Z7776 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z1039,Z4722,Z1039,Z1039⟩,⟨Z1825,Z5539,Z1825,Z1825⟩,⟨(R u120 Z2672 120),Z6592,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),Z4728,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R Z5560 u103 103),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6606,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4002 u8 8) u72 72),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1293 93),(R (R Z4815 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z5992,Z2067,Z2067⟩,⟨Z2990,(R (R Z7002 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z500 76),(R Z4270 u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1448,(R (R Z4887 u8 8) u72 72),Z1448,Z1448⟩,⟨(R u109 Z2325 109),Z6154,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7370 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z819 80),Z4530,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1580 93),(R Z5341 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z6436,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,(R (R Z7797 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u118 Z1128 118),(R (R Z4763 u8 8) u72 72),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1870 u108 108),Z5654,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2807,(R (R Z6648 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z244,(R (R Z4022 u8 8) u72 72),Z244,Z244⟩,⟨Z1352,(R (R Z4832 u8 8) u72 72),Z1352,Z1352⟩,⟨(R Z2157 u44 44),Z6046,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3030,(R (R Z7100 u44 44) u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u76 Z546 76),Z4319,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),(R Z5087 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),Z6220,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3268 64),Z7533,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z921,(R Z4558 u103 103),Z921,Z921⟩,⟨(R u80 Z1649 80),(R Z5373 u20 20),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6478,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3843,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1172,(R (R Z4781 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u118 Z1956 118),Z5745,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u120 (R u118 Z2878 118) 120),Z6770,(R u120 (R u118 Z2878 118) 120),(R u120 (R u118 Z2878 118) 120)⟩⟩,⟨⟨Z300,(R (R Z4048 u8 8) u72 72),Z300,Z300⟩,⟨Z1383,(R (R Z4850 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2209,(R (R Z6076 u44 44) u108 108),Z2209,Z2209⟩,⟨Z3049,Z7235,Z3049,Z3049⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4392 u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1501 29),(R Z5198 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z6270,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,(R (R Z7616 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z972,Z4616,Z972,Z972⟩,⟨Z1749,(R Z5405 u20 20),Z1749,Z1749⟩,⟨(R u113 Z2603 113),Z6518,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3977 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u120 Z1231 120),(R (R (R Z4798 u8 8) u20 20) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1989,Z5868,Z1989,Z1989⟩,⟨Z2965,(R (R Z6867 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z420 1),Z4210,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1417,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1417,Z1417⟩,⟨(R u45 Z2306 45),Z6122,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3087,Z7318,Z3087,Z3087⟩⟩,⟨⟨Z724,Z4476,Z724,Z724⟩,⟨(R u93 Z1533 93),Z5304,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2493 49),Z6390,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,(R (R Z7716 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z1026,Z4674,Z1026,Z1026⟩,⟨Z1811,Z5509,Z1811,Z1811⟩,⟨(R (R Z2653 u20 20) u56 56),Z6564,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R (R Z4751 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z5589,Z1850,Z1850⟩,⟨(R u120 (R u118 Z2762 118) 120),Z6620,(R u120 (R u118 Z2762 118) 120),(R u120 (R u118 Z2762 118) 120)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4007 u8 8) u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1315,(R (R Z4819 u8 8) u72 72),Z1315,Z1315⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6002 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2995,(R (R Z7018 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨Z510,(R (R Z4282 u20 20) u103 103),Z510,Z510⟩,⟨Z1452,(R (R Z4892 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u45 Z2330 45),Z6164,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),(R (R Z7380 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5353 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z6444,Z2522,Z2522⟩,⟨Z3496,(R (R Z7819 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u118 Z1140 118),(R (R (R Z4768 u8 8) u20 20) u72 72),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u109 Z1917 109),(R Z5664 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2818 120),Z6664,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z266,(R (R Z4027 u8 8) u72 72),Z266,Z266⟩,⟨Z1356,(R (R Z4837 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2171,Z6055,Z2171,Z2171⟩,⟨Z3034,(R (R Z7130 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨Z555,Z4351,Z555,Z555⟩,⟨(R u93 Z1488 93),Z5109,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z6242,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3276 64),(R (R Z7539 u44 44) u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z931,Z4578,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5377 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z6488,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1197,Z1197⟩,⟨Z1963,Z5752,Z1963,Z1963⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z6811 u44 44) u108 108),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z320,Z4146,Z320,Z320⟩,⟨Z1394,(R (R Z4854 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2229,Z6086,Z2229,Z2229⟩,⟨(R u64 Z3053 64),(R (R Z7258 u44 44) u108 108),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4415,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z5225,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6286,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,(R (R Z7653 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z984,(R Z4627 u103 103),Z984,Z984⟩,⟨Z1756,(R Z5415 u20 20),Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z6536,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3983 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1238,(R (R Z4802 u8 8) u72 72),Z1238,Z1238⟩,⟨Z1999,Z5939,Z1999,Z1999⟩,⟨Z2975,Z6911,Z2975,Z2975⟩⟩,⟨⟨Z459,(R Z4223 u103 103),Z459,Z459⟩,⟨(R Z1435 u20 20),(R (R Z4873 u8 8) u72 72),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2313 109),Z6128,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7328,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4495,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1552,(R Z5317 u20 20),Z1552,Z1552⟩,⟨(R u49 Z2505 49),Z6408,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,Z7742,Z3451,Z3451⟩⟩,⟨⟨Z1030,Z4687,Z1030,Z1030⟩,⟨Z1815,(R Z5524 u103 103),Z1815,Z1815⟩,⟨(R u120 Z2661 120),(R (R Z6576 u44 44) u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R (R Z4755 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1857,Z5608,Z1857,Z1857⟩,⟨(R u120 (R u118 Z2771 118) 120),(R (R Z6631 u44 44) u108 108),(R u120 (R u118 Z2771 118) 120),(R u120 (R u118 Z2771 118) 120)⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z4012 u8 8) u72 72),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1323,(R (R Z4824 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z6014,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,Z7055,Z2999,Z2999⟩⟩,⟨⟨Z530,(R Z4304 u20 20),Z530,Z530⟩,⟨(R u76 Z1456 76),(R (R Z4897 u8 8) u72 72),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2334 45),Z6186,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3254,Z7503,Z3254,Z3254⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4546,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5361 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),Z6458,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,(R (R Z4772 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1937,Z5706,Z1937,Z1937⟩,⟨Z2831,Z6694,Z2831,Z2831⟩⟩,⟨⟨Z290,(R (R Z4038 u8 8) u72 72),Z290,Z290⟩,⟨Z1360,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1360,Z1360⟩,⟨(R Z2183 u108 108),Z6060,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3041,(R (R Z7154 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z593 76),Z4371,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1492 93),Z5120,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6254,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R Z3285 u56 56) 64),(R (R Z7550 u44 44) u108 108),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨Z936,Z4586,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5382 u20 20) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6498,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1201,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1201,Z1201⟩,⟨Z1968,Z5782,Z1968,Z1968⟩,⟨(R u113 Z2928 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,Z4186,Z343,Z343⟩,⟨Z1407,(R (R Z4859 u8 8) u72 72),Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z6094,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3059 64),(R (R Z7272 u44 44) u108 108),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z671,Z4435,Z671,Z671⟩,⟨(R u29 Z1509 29),Z5233,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩,⟨Z3355,(R (R Z7670 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z1016,(R Z4647 u103 103),Z1016,Z1016⟩,⟨Z1762,Z5421,Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z3988 u8 8) u20 20) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1248 u72 72),(R (R Z4806 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2003,Z5964,Z2003,Z2003⟩,⟨Z2982,(R (R Z6952 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨Z478,Z4231,Z478,Z478⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R (R Z4877 u8 8) u72 72) u103 103),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),Z6136,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R (R Z7346 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z776,Z4516,Z776,Z776⟩,⟨(R u29 Z1556 29),(R Z5328 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,(R (R Z7752 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z1036,Z4703,Z1036,Z1036⟩,⟨Z1821,Z5530,Z1821,Z1821⟩,⟨(R u120 Z2666 120),Z6586,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1117 u54 54),(R (R Z4759 u8 8) u72 72),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R Z1866 u108 108),(R Z5625 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R u118 Z2775 118) 120),(R (R Z6642 u44 44) u108 108),(R u120 (R u118 Z2775 118) 120),(R u120 (R u118 Z2775 118) 120)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4016 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R (R Z4828 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2133,Z6030,Z2133,Z2133⟩,⟨Z3021,Z7082,Z3021,Z3021⟩⟩,⟨⟨(R u76 Z541 76),(R Z4310 u20 20),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1461,Z5059,Z1461,Z1461⟩,⟨(R u45 Z2338 45),Z6202,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3261 u128 128),(R (R Z7515 u44 44) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z900,Z4551,Z900,Z900⟩,⟨(R Z1627 u16 16),(R Z5368 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),(R (R Z6466 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1161,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1161,Z1161⟩,⟨(R Z1948 u54 54),(R Z5730 u103 103),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u120 (R u118 Z2870 118) 120),(R (R Z6724 u44 44) u108 108),(R u120 (R u118 Z2870 118) 120),(R u120 (R u118 Z2870 118) 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4043 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1370,(R (R Z4846 u8 8) u72 72),Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z6068,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3045,Z7206,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4384,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1496 93),Z5156,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),Z6262,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3319,(R (R Z7598 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z967,Z4599,Z967,Z967⟩,⟨Z1730,(R Z5389 u20 20),Z1730,Z1730⟩,⟨(R u49 Z2589 49),(R (R Z6506 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z4793 u8 8) u20 20) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1981,(R Z5836 u103 103),Z1981,Z1981⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4199,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1411,(R (R Z4863 u8 8) u72 72),Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z6108,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3067,Z7310,Z3067,Z3067⟩⟩,⟨⟨Z696,Z4462,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5246,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6374 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3375,(R (R Z7705 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z1021,Z4663,Z1021,Z1021⟩,⟨Z1788,Z5433,Z1788,Z1788⟩,⟨(R Z2649 u56 56),Z6556,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3641⟩⟩,⟨⟨⟨Z141,(R (R Z3994 u8 8) u72 72),Z141,Z141⟩,⟨(R u93 Z1281 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,Z5980,Z2035,Z2035⟩,⟨Z2986,Z6982,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z489 76),Z4247,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1444,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1444,Z1444⟩,⟨(R u109 Z2321 109),(R (R Z6143 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7356,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4523 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5335 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R (R Z7778 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z1040,Z4723,Z1040,Z1040⟩,⟨Z1828,Z5540,Z1828,Z1828⟩,⟨(R u120 Z2673 120),Z6594,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1076 93),Z4730,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z5570,Z1845,Z1845⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6614,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4003 u8 8) u72 72),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1299 93),(R (R Z4816 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2068 120),Z5994,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2991,Z7003,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z501 76),(R Z4274 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1449 76),(R (R Z4888 u8 8) u72 72),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2326 109),Z6156,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z7371,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4531,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1581 93),(R Z5342 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z6438,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,(R (R Z7799 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R u118 Z1131 118),(R (R Z4765 u8 8) u72 72),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u45 Z1873 45),Z5656,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2810 u56 56),Z6658,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4023 u8 8) u72 72),Z247,Z247⟩,⟨Z1353,(R (R Z4833 u8 8) u72 72),Z1353,Z1353⟩,⟨(R Z2158 u44 44),Z6050,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3031,Z7104,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z547 76),Z4330,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1485 93),Z5100,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z6222,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3270 64),Z7535,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z922,Z4564,Z922,Z922⟩,⟨(R Z1654 u128 128),(R (R Z5374 u20 20) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6480,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z4782 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1957,Z5746,Z1957,Z1957⟩,⟨(R u120 (R u118 Z2879 118) 120),(R (R Z6772 u44 44) u108 108),(R u120 (R u118 Z2879 118) 120),(R u120 (R u118 Z2879 118) 120)⟩⟩,⟨⟨Z314,Z4122,Z314,Z314⟩,⟨Z1386,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1386,Z1386⟩,⟨(R Z2210 u44 44),Z6078,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3050,Z7240,Z3050,Z3050⟩⟩,⟨⟨Z618,Z4395,Z618,Z618⟩,⟨(R u29 Z1502 29),(R Z5203 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z6272,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,(R (R Z7636 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z979,Z4619,Z979,Z979⟩,⟨Z1750,(R Z5409 u20 20),Z1750,Z1750⟩,⟨(R u113 Z2604 113),Z6520,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3978 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1232,(R (R Z4799 u8 8) u72 72),Z1232,Z1232⟩,⟨Z1990,Z5872,Z1990,Z1990⟩,⟨Z2968,(R (R Z6894 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),Z4211,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,(R (R Z4869 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u45 Z2307 45),Z6124,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3093,Z7320,Z3093,Z3093⟩⟩,⟨⟨(R Z745 u16 16),(R Z4483 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),Z5305,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2494 49),Z6394,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3424,Z7733,Z3424,Z3424⟩⟩,⟨⟨Z1027,Z4675,Z1027,Z1027⟩,⟨(R Z1812 u103 103),Z5511,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6570,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4752 u8 8) u20 20) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,Z5593,Z1851,Z1851⟩,⟨(R u120 (R u118 Z2763 118) 120),Z6622,(R u120 (R u118 Z2763 118) 120),(R u120 (R u118 Z2763 118) 120)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4008 u8 8) u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1317,(R (R Z4820 u8 8) u72 72),Z1317,Z1317⟩,⟨Z2083,(R (R Z6004 u44 44) u108 108),Z2083,Z2083⟩,⟨Z2996,(R (R Z7019 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨Z512,(R Z4288 u20 20),Z512,Z512⟩,⟨(R u76 Z1453 76),(R (R Z4893 u8 8) u72 72),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2331 45),Z6170,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R (R Z7381 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4542,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1591 93),(R Z5357 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6452,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R (R Z7820 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R (R Z4769 u8 8) u72 72),Z1142,Z1142⟩,⟨(R Z1920 u103 103),Z5699,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2820 120),Z6666,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z267,(R (R Z4030 u8 8) u72 72),Z267,Z267⟩,⟨Z1357,(R (R Z4838 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2179,Z6056,Z2179,Z2179⟩,⟨Z3035,(R (R Z7138 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z557,Z4359,Z557,Z557⟩,⟨(R u93 Z1489 93),Z5113,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6244,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3277 64),(R (R Z7546 u44 44) u108 108),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z932,Z4580,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5379 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z6494,Z2575,Z2575⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1198,Z1198⟩,⟨(R u118 Z1964 118),Z5760,(R u118 Z1964 118),(R u118 Z1964 118)⟩,⟨(R u49 Z2895 49),(R (R Z6822 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4152,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1395,(R (R Z4856 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2231,Z6088,Z2231,Z2231⟩,⟨Z3054,Z7259,Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4423,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z5226,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6288,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,(R (R Z7660 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z985,(R Z4639 u103 103),Z985,Z985⟩,⟨Z1759,(R Z5416 u20 20),Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z6538,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z3985 u8 8) u20 20) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u120 Z1240 120),(R (R Z4803 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2000,Z5954,Z2000,Z2000⟩,⟨Z2976,Z6921,Z2976,Z2976⟩⟩,⟨⟨Z465,Z4226,Z465,Z465⟩,⟨(R Z1436 u12 12),(R (R Z4874 u8 8) u72 72),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2314 109),Z6130,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3102 u108 108),Z7332,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z750,Z4504,Z750,Z750⟩,⟨Z1553,(R Z5318 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6410,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,(R (R Z7748 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1031,Z4698,Z1031,Z1031⟩,⟨(R Z1817 u103 103),Z5525,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,Z6578,Z2662,Z2662⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z4756 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1860,(R Z5609 u103 103),Z1860,Z1860⟩,⟨(R u120 (R u118 Z2772 118) 120),(R (R Z6632 u44 44) u108 108),(R u120 (R u118 Z2772 118) 120),(R u120 (R u118 Z2772 118) 120)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4013 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1327,(R (R Z4825 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6016,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3005,Z7056,Z3005,Z3005⟩⟩,⟨⟨Z531,(R Z4306 u20 20),Z531,Z531⟩,⟨Z1457,(R (R Z4901 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u45 Z2335 45),Z6194,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3258 u128 128),(R (R Z7505 u44 44) u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4547,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,(R Z5362 u20 20),Z1604,Z1604⟩,⟨(R u49 Z2531 49),Z6460,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R (R Z4773 u8 8) u72 72),Z1155,Z1155⟩,⟨(R Z1945 u54 54),Z5712,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2839 u103 103),Z6696,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z293,(R (R Z4039 u8 8) u72 72),Z293,Z293⟩,⟨Z1362,(R (R Z4842 u8 8) u72 72),Z1362,Z1362⟩,⟨(R Z2184 u108 108),Z6062,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3042,(R (R Z7155 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4375,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1493 93),Z5141,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2384 45),Z6256,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R Z3286 u56 56) 64),(R (R Z7571 u44 44) u108 108),(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4587,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5383 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6499,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1203,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1203,Z1203⟩,⟨(R u118 Z1969 118),Z5786,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2933 113),Z6848,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4187,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1408,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z6096,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3061,(R (R Z7275 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨(R Z693 u16 16),(R Z4439 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),Z5234,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6362,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3357,(R (R Z7671 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z1017,Z4651,Z1017,Z1017⟩,⟨Z1763,(R Z5423 u103 103),Z1763,Z1763⟩,⟨Z2626,Z6546,Z2626,Z2626⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3990 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R (R Z4807 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨Z2983,(R (R Z6964 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R Z483 u12 12),Z4234,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1441,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1441,Z1441⟩,⟨(R u109 Z2318 109),Z6138,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7353,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4519,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5330 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),Z6418,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,(R (R Z7769 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z1037,Z4706,Z1037,Z1037⟩,⟨Z1822,Z5531,Z1822,Z1822⟩,⟨(R u120 Z2667 120),Z6588,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1119 u54 54),(R (R (R Z4760 u8 8) u72 72) u103 103),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1867,Z5644,Z1867,Z1867⟩,⟨(R u120 (R u118 Z2776 118) 120),(R (R Z6644 u44 44) u108 108),(R u120 (R u118 Z2776 118) 120),(R u120 (R u118 Z2776 118) 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,(R (R Z4829 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2136,Z6034,Z2136,Z2136⟩,⟨Z3026,(R (R Z7088 u44 44) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u76 Z542 76),(R Z4312 u20 20),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1476 29),(R Z5073 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2339 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3263,Z7520,Z3263,Z3263⟩⟩,⟨⟨(R Z906 u20 20),Z4552,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5370 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2551 113),(R (R Z6468 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1165,(R (R Z4777 u8 8) u72 72),Z1165,Z1165⟩,⟨(R Z1949 u54 54),(R Z5731 u103 103),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u120 Z2872 120),(R (R Z6741 u44 44) u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4044 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1380,(R (R Z4847 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2189,Z6070,Z2189,Z2189⟩,⟨Z3046,(R (R Z7208 u44 44) u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4386,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1497 93),Z5158,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z6264,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3320,(R (R Z7605 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z968,Z4603,Z968,Z968⟩,⟨Z1734,(R (R Z5395 u20 20) u103 103),Z1734,Z1734⟩,⟨(R u49 Z2590 49),(R (R Z6508 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z4794 u8 8) u20 20) u72 72),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1983,(R Z5837 u103 103),Z1983,Z1983⟩,⟨Z2958,(R (R Z6863 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4203,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1412,(R (R Z4865 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2241,Z6114,Z2241,Z2241⟩,⟨(R u64 Z3070 64),Z7311,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4463,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),Z5257,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),(R (R Z6376 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,Z7709,Z3382,Z3382⟩⟩,⟨⟨Z1023,Z4664,Z1023,Z1023⟩,⟨Z1789,Z5436,Z1789,Z1789⟩,⟨(R (R Z2650 u20 20) u56 56),Z6558,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3642⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z3995 u8 8) u72 72),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1286 93),(R (R Z4812 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z5984,Z2041,Z2041⟩,⟨Z2987,(R (R Z6985 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z496 76),(R Z4254 u20 20),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1445 76),(R (R Z4883 u8 8) u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2322 109),(R (R Z6144 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7362,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4524 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1567 29),(R Z5338 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z6426,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,(R (R Z7779 u44 44) u108 108),Z3464,Z3464⟩⟩,⟨⟨Z1041,Z4724,Z1041,Z1041⟩,⟨Z1830,Z5541,Z1830,Z1830⟩,⟨Z2674,Z6596,Z2674,Z2674⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),Z4731,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z5586,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6616,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4005 u8 8) u72 72),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1304,(R (R Z4817 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u120 Z2070 120),Z5996,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2993,(R (R Z7009 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨Z502,(R Z4276 u20 20),Z502,Z502⟩,⟨Z1450,(R (R Z4889 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u109 Z2328 109),Z6158,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3183 u54 54),(R (R Z7377 u44 44) u108 108),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4534,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1582 93),(R Z5347 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z6440,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3491,(R (R Z7800 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1133,(R (R Z4766 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2815 120),Z6660,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z255,(R (R Z4025 u8 8) u72 72),Z255,Z255⟩,⟨Z1354,(R (R Z4835 u8 8) u72 72),Z1354,Z1354⟩,⟨(R Z2159 u44 44),Z6052,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3032,(R (R Z7111 u44 44) u108 108),Z3032,Z3032⟩⟩,⟨⟨(R u76 Z548 76),Z4343,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1486 93),Z5103,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z6226,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3271 64),Z7536,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z923,Z4566,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5375 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z6482,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,(R (R Z4783 u8 8) u72 72),Z1195,Z1195⟩,⟨(R u118 Z1960 118),Z5750,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u120 (R u118 Z2882 118) 120),(R (R Z6799 u44 44) u108 108),(R u120 (R u118 Z2882 118) 120),(R u120 (R u118 Z2882 118) 120)⟩⟩,⟨⟨Z315,Z4134,Z315,Z315⟩,⟨Z1390,(R (R Z4852 u8 8) u72 72),Z1390,Z1390⟩,⟨(R Z2211 u44 44),Z6079,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3051,(R (R Z7241 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4403,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z5208,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z6278,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,Z7640,Z3335,Z3335⟩⟩,⟨⟨Z980,Z4620,Z980,Z980⟩,⟨Z1751,(R Z5410 u20 20),Z1751,Z1751⟩,⟨(R u113 Z2605 113),Z6528,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3979 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u120 Z1234 120),(R (R Z4800 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1996,Z5874,Z1996,Z1996⟩,⟨Z2970,Z6909,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z441 65),Z4216,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1426,(R (R Z4870 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u45 Z2308 45),Z6126,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7323,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4492,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5313 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z6402,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3427,(R (R Z7734 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z1028,Z4683,Z1028,Z1028⟩,⟨(R Z1813 u103 103),Z5521,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2659 120),Z6572,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,(R (R Z4753 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨(R u120 (R u118 Z2764 118) 120),Z6624,(R u120 (R u118 Z2764 118) 120),(R u120 (R u118 Z2764 118) 120)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4010 u8 8) u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1321,(R (R Z4821 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6006,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2997,(R (R Z7020 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z524,(R Z4294 u20 20),Z524,Z524⟩,⟨Z1454,(R (R Z4895 u8 8) u72 72),Z1454,Z1454⟩,⟨(R u45 Z2332 45),Z6178,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3216 64),Z7492,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4543,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5358 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6454,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,(R (R Z7821 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,(R (R Z4770 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨(R u120 Z2822 120),Z6668,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4031 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1358,(R (R Z4839 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2180,Z6058,Z2180,Z2180⟩,⟨Z3037,(R (R Z7145 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z564,Z4360,Z564,Z564⟩,⟨(R u93 Z1490 93),Z5114,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z6246,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3280 64),(R (R Z7548 u44 44) u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z933,Z4583,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5380 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6496,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1199,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1199,Z1199⟩,⟨(R u118 Z1966 118),Z5773,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2921 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4170,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1404,(R (R Z4857 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2232,Z6090,Z2232,Z2232⟩,⟨Z3056,(R (R Z7265 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4426,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5227 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2424 109),Z6350,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,(R (R Z7667 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z986,(R Z4640 u103 103),Z986,Z986⟩,⟨Z1760,(R Z5417 u20 20),Z1760,Z1760⟩,⟨(R u113 Z2615 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u120 Z1242 120),(R (R Z4804 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2001,Z5956,Z2001,Z2001⟩,⟨Z2978,(R (R Z6925 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z466,Z4227,Z466,Z466⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4875 u8 8) u72 72),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2315 109),Z6132,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7336 u44 44) u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4507,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1554 29),(R (R Z5319 u20 20) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6412,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,(R (R Z7750 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z1034,Z4699,Z1034,Z1034⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨Z2663,Z6579,Z2663,Z2663⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,(R (R Z4757 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1863,Z5616,Z1863,Z1863⟩,⟨(R u120 (R u118 Z2773 118) 120),(R (R Z6638 u44 44) u108 108),(R u120 (R u118 Z2773 118) 120),(R u120 (R u118 Z2773 118) 120)⟩⟩,⟨⟨Z194,(R (R Z4014 u8 8) u72 72),Z194,Z194⟩,⟨Z1328,(R (R Z4826 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z6020,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3009,(R (R Z7061 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R Z533 u12 12),(R Z4307 u20 20),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1458 76),(R (R Z4902 u8 8) u72 72),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2336 45),Z6198,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3259 u128 128),Z7509,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4548,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R Z5363 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6462,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,(R (R Z4774 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1946,Z5718,Z1946,Z1946⟩,⟨(R u120 (R u118 Z2867 118) 120),Z6704,(R u120 (R u118 Z2867 118) 120),(R u120 (R u118 Z2867 118) 120)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4040 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1368,(R (R Z4843 u8 8) u72 72),Z1368,Z1368⟩,⟨(R Z2185 u108 108),Z6064,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3043,(R (R Z7156 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4378,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1494 93),Z5146,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z6258,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,(R (R Z7581 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z959 u20 20),Z4588,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1712,(R Z5387 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6500,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1972,Z5787,Z1972,Z1972⟩,⟨(R u113 Z2939 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4188,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1409,(R (R Z4861 u8 8) u72 72),Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z6102,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3063 64),Z7307,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4447,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5237,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2470 80),Z6366,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3359,(R (R Z7690 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z1018,Z4654,Z1018,Z1018⟩,⟨Z1765,Z5431,Z1765,Z1765⟩,⟨Z2628,Z6548,Z2628,Z2628⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3991 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),(R (R Z4808 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2031,Z5974,Z2031,Z2031⟩,⟨Z2984,Z6972,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z486 76),Z4235,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1442 76),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7354,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z807 80),Z4520,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1564 29),(R Z5331 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6420,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z7770,Z3460,Z3460⟩⟩,⟨⟨Z1038,Z4707,Z1038,Z1038⟩,⟨Z1824,Z5532,Z1824,Z1824⟩,⟨(R u120 Z2671 120),Z6590,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1120 u54 54),(R (R Z4761 u8 8) u72 72),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R Z1868 u108 108),Z5645,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u118 Z2785 118),(R (R Z6646 u44 44) u108 108),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1348,Z1348⟩,⟨Z2146,Z6036,Z2146,Z2146⟩,⟨Z3028,Z7091,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z544 76),Z4314,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1477 29),(R Z5078 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z6210,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3265 64),(R (R Z7524 u44 44) u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4553,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1644 80),(R Z5371 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2552 113),Z6470,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R (R Z4778 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1950 u54 54),Z5736,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u120 Z2873 120),(R (R Z6757 u44 44) u108 108),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z298,(R (R Z4046 u8 8) u72 72),Z298,Z298⟩,⟨Z1381,(R (R Z4848 u8 8) u72 72),Z1381,Z1381⟩,⟨Z2205,(R (R Z6074 u44 44) u108 108),Z2205,Z2205⟩,⟨Z3047,(R (R Z7220 u44 44) u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z605 76),Z4388,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1498 93),Z5176,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R (R Z6266 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3323,(R (R Z7612 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z969,Z4611,Z969,Z969⟩,⟨Z1735,(R Z5400 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z6510,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1228,(R (R (R Z4796 u8 8) u20 20) u72 72),Z1228,Z1228⟩,⟨Z1984,Z5866,Z1984,Z1984⟩,⟨Z2959,(R (R Z6865 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R Z352 u103 103),Z4206,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,(R (R Z4866 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6118,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3080,(R (R Z7313 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u80 Z712 80),Z4467,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1531 93),(R Z5286 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z6378,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,(R (R Z7712 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z1024,Z4667,Z1024,Z1024⟩,⟨Z1799,Z5441,Z1799,Z1799⟩,⟨(R (R Z2651 u20 20) u56 56),Z6560,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z3996 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1287 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5988,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2988,(R (R Z6994 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z497 76),(R Z4256 u20 20),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1446,(R (R Z4884 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u109 Z2323 109),Z6146,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7363 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4526,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1568 29),(R Z5339 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z6428,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R (R Z7780 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z1042,Z4726,Z1042,Z1042⟩,⟨Z1831,Z5542,Z1831,Z1831⟩,⟨Z2678,(R (R Z6602 u44 44) u108 108),Z2678,Z2678⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30160 ok30160)
